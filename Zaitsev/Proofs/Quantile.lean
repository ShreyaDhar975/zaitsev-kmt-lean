import Zaitsev.Imported

/-!
# Zaitsev (1998): quantile transforms and the dyadic scheme (WP7a, WP7b)

* WP7a: measurability of quantiles of kernels of d.f.s, the one-dimensional quantile /
  probability-integral transforms, and the multi-coordinate (Rosenblatt) versions.
* WP7b: Claim 5.0 (the joint law of the dyadic scheme).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

namespace Zaitsev.Proved

/-! ## One-dimensional d.f.s and quantiles -/

/-- d.f. in the paper's convention (monotone, left-continuous, limits `0`, `1`). -/
def ZQ_IsCDF (f : ℝ → ℝ) : Prop :=
  Monotone f ∧ (∀ t, ContinuousWithinAt f (Iio t) t) ∧ Tendsto f atBot (𝓝 0) ∧
    Tendsto f atTop (𝓝 1)

theorem ZQ_le_one {f : ℝ → ℝ} (hf : ZQ_IsCDF f) (x : ℝ) : f x ≤ 1 :=
  hf.1.ge_of_tendsto hf.2.2.2 x

theorem ZQ_nonneg {f : ℝ → ℝ} (hf : ZQ_IsCDF f) (x : ℝ) : 0 ≤ f x :=
  hf.1.le_of_tendsto hf.2.2.1 x

/-- Galois connection for the quantile `sup {x : f x ≤ s}`. -/
theorem ZQ_le_quantile_iff {f : ℝ → ℝ} (hf : ZQ_IsCDF f) {s : ℝ} (hne : ∃ y, f y ≤ s)
    (hs : s < 1) (x : ℝ) : x ≤ quantile f s ↔ f x ≤ s := by
  have hbdd : BddAbove {x | f x ≤ s} := by
    obtain ⟨M, hM⟩ := eventually_atTop.1 (hf.2.2.2.eventually (lt_mem_nhds hs))
    refine ⟨M, fun y hy => ?_⟩
    by_contra h
    exact absurd (hM y (le_of_lt (not_le.1 h))) (not_lt.2 hy)
  have hne' : ({x | f x ≤ s} : Set ℝ).Nonempty := hne
  have hq : f (quantile f s) ≤ s := by
    have hc := hf.2.1 (quantile f s)
    refine le_of_tendsto hc (eventually_nhdsWithin_of_forall fun y hy => ?_)
    obtain ⟨z, hz, hyz⟩ := exists_lt_of_lt_csSup hne' hy
    exact (hf.1 hyz.le).trans hz
  constructor
  · intro hx; exact (hf.1 hx).trans hq
  · intro hx; exact le_csSup hbdd hx

theorem ZQ_quantile_lt_iff {f : ℝ → ℝ} (hf : ZQ_IsCDF f) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (t : ℝ) : quantile f s < t ↔ s < f t := by
  have hne : ∃ y, f y ≤ s := by
    obtain ⟨M, hM⟩ := eventually_atBot.1 (hf.2.2.1.eventually (gt_mem_nhds hs.1))
    exact ⟨M, (hM M le_rfl).le⟩
  rw [← not_le, ZQ_le_quantile_iff hf hne hs.2, not_le]

theorem ZQ_cdf_quantile_le {f : ℝ → ℝ} (hf : ZQ_IsCDF f) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    f (quantile f s) ≤ s := by
  have h := (ZQ_quantile_lt_iff hf hs (quantile f s)).not
  push_neg at h
  exact h.1 le_rfl

/-- the measurable "discontinuity" set of a family of d.f.s. -/
def ZQ_disc {Γ : Type*} (F : Γ → ℝ → ℝ) : Set (Γ × ℝ) :=
  ⋃ n : ℕ, ⋂ r : ℚ, ({p | (r : ℝ) ≤ p.2} ∪ {p | F p.1 p.2 + 1 / ((n : ℝ) + 1) ≤ F p.1 r})

theorem ZQ_mem_disc {Γ : Type*} (F : Γ → ℝ → ℝ) (p : Γ × ℝ) :
    p ∈ ZQ_disc F ↔ ∃ n : ℕ, ∀ r : ℚ, p.2 < r → F p.1 p.2 + 1 / ((n : ℝ) + 1) ≤ F p.1 r := by
  simp only [ZQ_disc, mem_iUnion, mem_iInter, mem_union, mem_ofPred_eq]
  refine exists_congr fun n => forall_congr' fun r => ?_
  constructor
  · rintro (h | h) h' <;> [exact absurd h (not_le.2 h'); exact h]
  · intro h; by_cases h' : p.2 < r
    · exact Or.inr (h h')
    · exact Or.inl (not_lt.1 h')

theorem ZQ_cdf_quantile_eq {f : ℝ → ℝ} (hf : ZQ_IsCDF f) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {Γ : Type*} (F : Γ → ℝ → ℝ) (c : Γ) (hFc : F c = f) (hnd : (c, quantile f s) ∉ ZQ_disc F) :
    f (quantile f s) = s := by
  refine le_antisymm (ZQ_cdf_quantile_le hf hs) ?_
  by_contra hlt
  push_neg at hlt
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
  rw [ZQ_mem_disc] at hnd
  push_neg at hnd
  obtain ⟨r, hr, hr2⟩ := hnd n
  simp only [hFc] at hr2
  have h1 : s < f r := (ZQ_quantile_lt_iff hf hs r).1 hr
  linarith

theorem ZQ_disc_section_countable {Γ : Type*} (F : Γ → ℝ → ℝ) (hF : ∀ c, Monotone (F c))
    (c : Γ) : Set.Countable {x | (c, x) ∈ ZQ_disc F} := by
  refine (hF c).countable_not_continuousAt.mono fun x hx => ?_
  simp only [mem_ofPred_eq, ZQ_mem_disc] at hx ⊢
  intro hcont
  obtain ⟨n, hn⟩ := hx
  have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hev : ∀ᶠ y in 𝓝[>] x, F c y < F c x + 1 / ((n : ℝ) + 1) :=
    (hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by linarith))
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 hev
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show x < u from hu)
  have h1 := hsub ⟨hr1, hr2⟩
  have h2 := hn r hr1
  simp only [mem_ofPred_eq] at h1
  linarith

section Meas

variable {Γ : Type*} [MeasurableSpace Γ]

theorem ZQ_measurable_uncurry (F : Γ → ℝ → ℝ) (hF : ∀ c, ZQ_IsCDF (F c))
    (hm : ∀ t, Measurable fun c => F c t) : Measurable fun p : Γ × ℝ => F p.1 p.2 := by
  refine measurable_of_Ioi fun a => ?_
  have : (fun p : Γ × ℝ => F p.1 p.2) ⁻¹' Ioi a =
      ⋃ r : ℚ, ({p : Γ × ℝ | (r : ℝ) < p.2} ∩ {p | a < F p.1 r}) := by
    ext p
    simp only [mem_preimage, mem_Ioi, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro h
      have hev : ∀ᶠ y in 𝓝[<] p.2, a < F p.1 y := (hF p.1).2.1 p.2 |>.eventually (lt_mem_nhds h)
      obtain ⟨l, hl, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).1 hev
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show l < p.2 from hl)
      exact ⟨r, hr2, hsub ⟨hr1, hr2⟩⟩
    · rintro ⟨r, hr, h⟩
      exact h.trans_le ((hF p.1).1 hr.le)
  rw [this]
  exact MeasurableSet.iUnion fun r =>
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_const ((hm r).comp measurable_fst))

theorem ZQ_measurableSet_disc (F : Γ → ℝ → ℝ) (hF : ∀ c, ZQ_IsCDF (F c))
    (hm : ∀ t, Measurable fun c => F c t) : MeasurableSet (ZQ_disc F) := by
  have hj := ZQ_measurable_uncurry F hF hm
  exact MeasurableSet.iUnion fun n => MeasurableSet.iInter fun r =>
    (measurableSet_le measurable_const measurable_snd).union
      (measurableSet_le (hj.add measurable_const) ((hm r).comp measurable_fst))

theorem ZQ_measurable_quantile (F : Γ → ℝ → ℝ) (hF : ∀ c, ZQ_IsCDF (F c))
    (hm : ∀ t, Measurable fun c => F c t) :
    Measurable fun p : Γ × ℝ => quantile (F p.1) p.2 := by
  refine measurable_of_Ici fun t => ?_
  set E : Set (Γ × ℝ) := {p | p.2 < 1} ∩ ⋃ r : ℚ, {p | F p.1 r ≤ p.2} with hE
  have hEm : MeasurableSet E :=
    (measurableSet_lt measurable_snd measurable_const).inter
      (MeasurableSet.iUnion fun r => measurableSet_le ((hm r).comp measurable_fst) measurable_snd)
  have hout : ∀ p : Γ × ℝ, p ∉ E → quantile (F p.1) p.2 = 0 := by
    intro p hp
    simp only [hE, mem_inter_iff, mem_ofPred_eq, mem_iUnion, not_and_or, not_lt, not_exists,
      not_le] at hp
    unfold quantile
    rcases hp with h | h
    · apply Real.sSup_of_not_bddAbove
      rintro ⟨M, hM⟩
      have := hM (show M + 1 ∈ {x | F p.1 x ≤ p.2} from (ZQ_le_one (hF p.1) _).trans h)
      linarith
    · have : {x | F p.1 x ≤ p.2} = (∅ : Set ℝ) := by
        ext x
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
        obtain ⟨r, hr⟩ := exists_rat_lt x
        exact (h r).trans_le ((hF p.1).1 hr.le)
      rw [this, Real.sSup_empty]
  have hin : ∀ p : Γ × ℝ, p ∈ E → (t ≤ quantile (F p.1) p.2 ↔ F p.1 t ≤ p.2) := by
    intro p hp
    simp only [hE, mem_inter_iff, mem_ofPred_eq, mem_iUnion] at hp
    obtain ⟨h1, r, hr⟩ := hp
    exact ZQ_le_quantile_iff (hF p.1) ⟨r, hr⟩ h1 t
  have : (fun p : Γ × ℝ => quantile (F p.1) p.2) ⁻¹' Ici t =
      (E ∩ {p | F p.1 t ≤ p.2}) ∪ (Eᶜ ∩ {_p | t ≤ 0}) := by
    ext p
    simp only [mem_preimage, mem_Ici, mem_union, mem_inter_iff, mem_ofPred_eq, mem_compl_iff]
    by_cases hp : p ∈ E
    · rw [hin p hp]; simp [hp]
    · rw [hout p hp]; simp [hp]
  rw [this]
  exact (hEm.inter (measurableSet_le ((hm t).comp measurable_fst) measurable_snd)).union
    (hEm.compl.inter (MeasurableSet.const _))

end Meas

/-! ## The uniform law and one-dimensional transforms -/

/-- the uniform law on `(0,1)`. -/
def ZQ_unif : Measure ℝ := volume.restrict (Ioo 0 1)

instance ZQ_unif_prob : IsProbabilityMeasure ZQ_unif :=
  ⟨by simp [ZQ_unif, Real.volume_Ioo]⟩

theorem ZQ_unif_congr {S T : Set ℝ} (h : ∀ s ∈ Ioo (0 : ℝ) 1, s ∈ S ↔ s ∈ T) :
    ZQ_unif S = ZQ_unif T := by
  rw [ZQ_unif, Measure.restrict_apply' measurableSet_Ioo, Measure.restrict_apply' measurableSet_Ioo]
  congr 1
  ext s
  simp only [mem_inter_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨(h s h2).1 h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨(h s h2).2 h1, h2⟩

theorem ZQ_unif_Iio {a : ℝ} (_h0 : 0 ≤ a) (h1 : a ≤ 1) : ZQ_unif (Iio a) = ENNReal.ofReal a := by
  rw [ZQ_unif, Measure.restrict_apply' measurableSet_Ioo]
  have : Iio a ∩ Ioo 0 1 = Ioo 0 a := by
    ext s; simp only [mem_inter_iff, mem_Iio, mem_Ioo]
    constructor
    · rintro ⟨h, h', -⟩; exact ⟨h', h⟩
    · rintro ⟨h, h'⟩; exact ⟨h', h, by linarith⟩
  rw [this, Real.volume_Ioo, sub_zero]

theorem ZQ_unif_compl : ZQ_unif (Ioo 0 1)ᶜ = 0 := by
  rw [ZQ_unif, Measure.restrict_apply' measurableSet_Ioo]
  simp

/-- extensionality on `Γ × ℝ` via `B × (-∞, t)`. -/
theorem ZQ_ext {Γ : Type*} [MeasurableSpace Γ] {μ ν : Measure (Γ × ℝ)} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν]
    (h : ∀ B, MeasurableSet B → ∀ t, μ (B ×ˢ Iio t) = ν (B ×ˢ Iio t))
    (hu : ∀ B, MeasurableSet B → μ (B ×ˢ univ) = ν (B ×ˢ univ)) : μ = ν := by
  refine Measure.ext_prod fun {B T} hB hT => ?_
  let μB : Measure ℝ := (μ.restrict (B ×ˢ univ)).map Prod.snd
  let νB : Measure ℝ := (ν.restrict (B ×ˢ univ)).map Prod.snd
  have key : ∀ (ρ : Measure (Γ × ℝ)) (S : Set ℝ), MeasurableSet S →
      ((ρ.restrict (B ×ˢ univ)).map Prod.snd) S = ρ (B ×ˢ S) := by
    intro ρ S hS
    rw [Measure.map_apply measurable_snd hS, Measure.restrict_apply (measurable_snd hS)]
    congr 1
    ext p; simp [and_comm]
  have hBeq : μB = νB := by
    have hA : (inferInstance : MeasurableSpace ℝ) = MeasurableSpace.generateFrom (range Iio) := by
      rw [BorelSpace.measurable_eq (α := ℝ), borel_eq_generateFrom_Iio]
    refine ext_of_generate_finite (range Iio) hA isPiSystem_Iio ?_ ?_
    · rintro _ ⟨t, rfl⟩
      rw [key μ _ measurableSet_Iio, key ν _ measurableSet_Iio, h B hB t]
    · rw [key μ _ MeasurableSet.univ, key ν _ MeasurableSet.univ, hu B hB]
  rw [← key μ T hT, ← key ν T hT]
  exact congrArg (fun m : Measure ℝ => m T) hBeq

section OneDim

variable {Γ : Type*} [MeasurableSpace Γ]

/-- the kernel equation for a family of d.f.s with respect to a measure on `Γ × ℝ`. -/
def ZQ_IsKer (Λ : Measure (Γ × ℝ)) (F : Γ → ℝ → ℝ) : Prop :=
  (∀ c, ZQ_IsCDF (F c)) ∧ (∀ t, Measurable fun c => F c t) ∧
    ∀ t B, MeasurableSet B → Λ (B ×ˢ Iio t) = ∫⁻ c in B, ENNReal.ofReal (F c t) ∂Λ.fst

/-- **Quantile transform** (conditional): `(C, F_C⁻¹(U))` has law `Λ`. -/
theorem ZQ_target1 (Λ : Measure (Γ × ℝ)) [IsFiniteMeasure Λ] (F : Γ → ℝ → ℝ)
    (hK : ZQ_IsKer Λ F) :
    (Λ.fst.prod ZQ_unif).map (fun p => (p.1, quantile (F p.1) p.2)) = Λ := by
  obtain ⟨hF, hm, hk⟩ := hK
  have hQm := ZQ_measurable_quantile F hF hm
  have hΦ : Measurable fun p : Γ × ℝ => (p.1, quantile (F p.1) p.2) := measurable_fst.prodMk hQm
  refine ZQ_ext (fun B hB t => ?_) (fun B hB => ?_)
  · rw [Measure.map_apply hΦ (hB.prod measurableSet_Iio), Measure.prod_apply (hΦ (hB.prod
      measurableSet_Iio)), hk t B hB, ← lintegral_indicator hB]
    refine lintegral_congr fun c => ?_
    by_cases hc : c ∈ B
    · rw [indicator_of_mem hc, ← ZQ_unif_Iio (ZQ_nonneg (hF c) t) (ZQ_le_one (hF c) t)]
      refine ZQ_unif_congr fun s hs => ?_
      simp only [mem_preimage, mem_prod, hc, true_and, mem_Iio]
      exact ZQ_quantile_lt_iff (hF c) hs t
    · rw [indicator_of_notMem hc]
      convert measure_empty (μ := ZQ_unif)
      ext s; simp [hc]
  · rw [Measure.map_apply hΦ (hB.prod MeasurableSet.univ)]
    have : (fun p : Γ × ℝ => (p.1, quantile (F p.1) p.2)) ⁻¹' (B ×ˢ univ) = B ×ˢ univ := by
      ext p; simp
    rw [this, Measure.prod_prod, measure_univ, mul_one, Measure.fst_apply hB, Set.prod_univ]

/-- **Probability integral transform** (conditional): `(C, F_C(X))` has law `Λ.fst ⊗ U(0,1)`
when the d.f.s are a.s. continuous at the observed point. -/
theorem ZQ_source1 (Λ : Measure (Γ × ℝ)) [IsFiniteMeasure Λ] (F : Γ → ℝ → ℝ)
    (hK : ZQ_IsKer Λ F) (hD : Λ (ZQ_disc F) = 0) :
    Λ.map (fun p => (p.1, F p.1 p.2)) = Λ.fst.prod ZQ_unif := by
  have hT := ZQ_target1 Λ F hK
  obtain ⟨hF, hm, -⟩ := hK
  have hQm := ZQ_measurable_quantile F hF hm
  have hΦ : Measurable fun p : Γ × ℝ => (p.1, quantile (F p.1) p.2) := measurable_fst.prodMk hQm
  have hj := ZQ_measurable_uncurry F hF hm
  have hg : Measurable fun p : Γ × ℝ => (p.1, F p.1 p.2) := measurable_fst.prodMk hj
  have hDm := ZQ_measurableSet_disc F hF hm
  conv_lhs => rw [← hT]
  rw [Measure.map_map hg hΦ]
  have hae : (fun p => (p.1, F p.1 p.2)) ∘ (fun p : Γ × ℝ => (p.1, quantile (F p.1) p.2))
      =ᵐ[Λ.fst.prod ZQ_unif] id := by
    have h1 : ∀ᵐ p ∂(Λ.fst.prod ZQ_unif), p.2 ∈ Ioo (0 : ℝ) 1 := by
      rw [ae_iff]
      have : {a : Γ × ℝ | ¬a.2 ∈ Ioo (0 : ℝ) 1} = univ ×ˢ (Ioo 0 1)ᶜ := by ext; simp
      rw [this, Measure.prod_prod, ZQ_unif_compl, mul_zero]
    have h2 : ∀ᵐ p ∂(Λ.fst.prod ZQ_unif), (p.1, quantile (F p.1) p.2) ∉ ZQ_disc F := by
      rw [ae_iff]
      simp only [not_not]
      have := Measure.map_apply hΦ hDm (μ := Λ.fst.prod ZQ_unif)
      rw [hT] at this
      rw [← hD, this]
      rfl
    filter_upwards [h1, h2] with p hp1 hp2
    simp only [Function.comp_apply, id]
    rw [ZQ_cdf_quantile_eq (hF p.1) hp1 F p.1 rfl hp2]
  rw [Measure.map_congr hae, Measure.map_id]

end OneDim

/-! ## Coordinates, truncations, the uniform cube -/

section Multi

variable {d : ℕ}

/-- uniform law on the cube `(0,1)^d`. -/
def ZQ_U (d : ℕ) : Measure (Vec d) := Measure.pi fun _ : Fin d => ZQ_unif

instance ZQ_U_prob : IsProbabilityMeasure (ZQ_U d) := by unfold ZQ_U; infer_instance

/-- keep the coordinates `< m`. -/
def ZQ_tr (m : ℕ) (x : Vec d) : Vec d := fun i => if (i : ℕ) < m then x i else 0

theorem ZQ_tr_fin (j : Fin d) (x : Vec d) : ZQ_tr j.val x = truncBelow j x := by
  ext i
  simp only [ZQ_tr, truncBelow]
  split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; simp only [Fin.lt_def] at *; omega)

@[fun_prop]
theorem ZQ_measurable_tr (m : ℕ) : Measurable (ZQ_tr (d := d) m) := by
  refine measurable_pi_iff.2 fun i => ?_
  simp only [ZQ_tr]
  split_ifs
  · exact measurable_pi_apply i
  · exact measurable_const

@[fun_prop]
theorem ZQ_measurable_trunc (j : Fin d) : Measurable (truncBelow j : Vec d → Vec d) := by
  have : (truncBelow j : Vec d → Vec d) = ZQ_tr j.val := by ext x; rw [ZQ_tr_fin]
  rw [this]; exact ZQ_measurable_tr _

theorem ZQ_tr_tr (m m' : ℕ) (x : Vec d) : ZQ_tr m (ZQ_tr m' x) = ZQ_tr (min m m') x := by
  ext i; simp only [ZQ_tr, lt_min_iff]; split_ifs <;> simp_all

theorem ZQ_tr_zero (x : Vec d) : ZQ_tr 0 x = 0 := by ext i; simp [ZQ_tr]

theorem ZQ_tr_of_le {m : ℕ} (h : d ≤ m) (x : Vec d) : ZQ_tr m x = x := by
  ext i; simp only [ZQ_tr]; rw [if_pos (lt_of_lt_of_le i.2 h)]

theorem ZQ_tr_succ {m : ℕ} (h : m < d) (x : Vec d) :
    ZQ_tr (m + 1) x = Function.update (ZQ_tr m x) ⟨m, h⟩ (x ⟨m, h⟩) := by
  ext i
  by_cases hi : i = ⟨m, h⟩
  · subst hi; simp [ZQ_tr]
  · rw [Function.update_of_ne hi]
    have : (i : ℕ) ≠ m := fun h' => hi (Fin.ext h')
    simp only [ZQ_tr]
    split_ifs <;> first | rfl | omega

theorem ZQ_measurable_update {α : Type*} [MeasurableSpace α] {f : α → Vec d} {g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) (j : Fin d) :
    Measurable fun a => Function.update (f a) j (g a) := by
  refine measurable_pi_iff.2 fun i => ?_
  by_cases hi : i = j
  · subst hi; simpa using hg
  · simp only [Function.update_of_ne hi]
    exact (measurable_pi_apply i).comp hf

/-- independence of the coordinates `< m` and the coordinate `j = m` of the uniform cube. -/
theorem ZQ_U_split (m : ℕ) (j : Fin d) (hj : j.val = m) :
    (ZQ_U d).map (fun u => (ZQ_tr m u, u j)) = ((ZQ_U d).map (ZQ_tr m)).prod ZQ_unif := by
  classical
  have hind : iIndepFun (fun i (u : Vec d) => u i) (ZQ_U d) :=
    iIndepFun_pi (μ := fun _ : Fin d => ZQ_unif) (X := fun _ => id) (fun _ => aemeasurable_id)
  let S : Finset (Fin d) := Finset.univ.filter (fun i : Fin d => (i : ℕ) < m)
  let T : Finset (Fin d) := {j}
  have hST : Disjoint S T := by
    rw [Finset.disjoint_singleton_right]
    simp [S, hj]
  have h2 := hind.indepFun_finset S T hST (fun i => measurable_pi_apply i)
  let φ : (S → ℝ) → Vec d := fun w i => if h : (i : ℕ) < m then w ⟨i, by simp [S, h]⟩ else 0
  let ψ : (T → ℝ) → ℝ := fun w => w ⟨j, by simp [T]⟩
  have hφ : Measurable φ := by
    refine measurable_pi_iff.2 fun i => ?_
    simp only [φ]
    split_ifs
    · exact measurable_pi_apply _
    · exact measurable_const
  have hψ : Measurable ψ := measurable_pi_apply _
  have h3 := h2.comp hφ hψ
  have e1 : (φ ∘ fun u (i : S) => u i) = ZQ_tr m := by
    funext u i; simp only [Function.comp_apply, φ, ZQ_tr]; split_ifs <;> rfl
  have e2 : (ψ ∘ fun u (i : T) => u i) = fun u : Vec d => u j := rfl
  rw [e1, e2] at h3
  rw [(indepFun_iff_map_prod_eq_prod_map_map (ZQ_measurable_tr m).aemeasurable
    (measurable_pi_apply j).aemeasurable).1 h3]
  congr 1
  exact (measurePreserving_eval (fun _ : Fin d => ZQ_unif) j).map_eq

/-- reassociation of a product with a split second factor. -/
theorem ZQ_prod_assoc {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] (μ : Measure α) (ν : Measure β) [SFinite μ]
    [SFinite ν] (f : β → γ × δ) (hf : Measurable f) (τ : Measure γ) (τ' : Measure δ) [SFinite τ]
    [SFinite τ'] (h : ν.map f = τ.prod τ') :
    (μ.prod ν).map (fun p => ((p.1, (f p.2).1), (f p.2).2)) = (μ.prod τ).prod τ' := by
  have e1 : (μ.prod ν).map (Prod.map id f) = μ.prod (τ.prod τ') := by
    rw [← h, ← Measure.map_prod_map μ ν measurable_id hf, Measure.map_id]
  have e2 := Measure.prodAssoc_prod (μ := μ) (ν := τ) (τ := τ')
  have : (fun p : α × β => ((p.1, (f p.2).1), (f p.2).2)) =
      (MeasurableEquiv.prodAssoc (α := α) (β := γ) (γ := δ)).symm ∘ Prod.map id f := by
    funext p; rfl
  rw [this, ← Measure.map_map (MeasurableEquiv.measurable _) (measurable_id.prodMap hf), e1,
    ← e2, MeasurableEquiv.map_symm_map]

/-! ## Kernel equation from `IsCondCDF` -/

/-- the law of `(conditioning, coordinate)` for coordinate `j`. -/
def ZQ_Lam (Q : Measure (Vec d × Vec d)) (j : Fin d) : Measure ((Vec d × Vec d) × ℝ) :=
  Q.map fun q => ((q.1, truncBelow j q.2), q.2 j)

theorem ZQ_measurable_C (j : Fin d) :
    Measurable fun q : Vec d × Vec d => (q.1, truncBelow j q.2) :=
  measurable_fst.prodMk ((ZQ_measurable_trunc j).comp measurable_snd)

theorem ZQ_measurable_CX (j : Fin d) :
    Measurable fun q : Vec d × Vec d => ((q.1, truncBelow j q.2), q.2 j) :=
  (ZQ_measurable_C j).prodMk ((measurable_pi_apply j).comp measurable_snd)

instance ZQ_Lam_finite (Q : Measure (Vec d × Vec d)) [IsFiniteMeasure Q] (j : Fin d) :
    IsFiniteMeasure (ZQ_Lam Q j) := by unfold ZQ_Lam; infer_instance

theorem ZQ_Lam_fst (Q : Measure (Vec d × Vec d)) (j : Fin d) :
    (ZQ_Lam Q j).fst = Q.map fun q => (q.1, truncBelow j q.2) :=
  Measure.fst_map_prodMk (ZQ_measurable_C j) ((measurable_pi_apply j).comp measurable_snd)

theorem ZQ_isKer (Q : Measure (Vec d × Vec d)) (j : Fin d) (cF : Vec d → Vec d → ℝ → ℝ)
    (h : IsCondCDF Q j cF) : ZQ_IsKer (ZQ_Lam Q j) (fun c => cF c.1 c.2) := by
  refine ⟨fun c => h.1 c.1 c.2, fun t => h.2.2.1 t, fun t B hB => ?_⟩
  rw [ZQ_Lam_fst, setLIntegral_map hB (h.2.2.1 t).ennreal_ofReal (ZQ_measurable_C j), ZQ_Lam,
    Measure.map_apply (ZQ_measurable_CX j) (hB.prod measurableSet_Iio)]
  have e : (fun q : Vec d × Vec d => ((q.1, truncBelow j q.2), q.2 j)) ⁻¹' (B ×ˢ Iio t) =
      {q | (q.1, truncBelow j q.2) ∈ B ∧ q.2 j < t} := by ext; simp
  rw [e, h.2.2.2 t B hB]
  refine setLIntegral_congr_fun ((ZQ_measurable_C j) hB) (fun q _ => ?_)
  simp only
  rw [← h.2.1 q.1 q.2]

/-! ## Multi-coordinate quantile transform (target side) -/

/-- the iterated quantile transform `u ↦ (F^{(j)})⁻¹(u_j | x^{<j})` (first `m` coordinates). -/
def ZQ_rq (F : Fin d → Vec d → ℝ → ℝ) (u : Vec d) (m : ℕ) : Vec d :=
  rosAux (fun _ _ s => s) F u m

theorem ZQ_rosAux_gtr (G F : Fin d → Vec d → ℝ → ℝ) (v : Vec d) (m : ℕ) :
    rosAux G F v m = ZQ_rq F (fun j => G j (truncBelow j v) (v j)) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [ZQ_rq] at ih ⊢
    simp only [rosAux]
    rw [ih]

theorem ZQ_rq_tr (F : Fin d → Vec d → ℝ → ℝ) (u : Vec d) (m : ℕ) :
    ZQ_rq F u m = ZQ_rq F (ZQ_tr m u) m := by
  induction m generalizing u with
  | zero => rfl
  | succ m ih =>
    have h1 : ZQ_rq F u m = ZQ_rq F (ZQ_tr (m + 1) u) m := by
      rw [ih u, ih (ZQ_tr (m + 1) u), ZQ_tr_tr, min_eq_left (Nat.le_succ m)]
    simp only [ZQ_rq] at h1 ⊢
    simp only [rosAux]
    split_ifs with h
    · rw [h1]
      congr 2
      simp [ZQ_tr]
    · exact h1

theorem ZQ_measurable_rq (F : Fin d → Vec d → Vec d → ℝ → ℝ) (hF : ∀ j a x, ZQ_IsCDF (F j a x))
    (hm : ∀ j t, Measurable fun c : Vec d × Vec d => F j c.1 c.2 t) (m : ℕ) :
    Measurable fun p : Vec d × Vec d => ZQ_rq (fun j => F j p.1) p.2 m := by
  induction m with
  | zero => exact measurable_const
  | succ m ih =>
    simp only [ZQ_rq] at ih ⊢
    simp only [rosAux]
    split_ifs with h
    · refine ZQ_measurable_update ih ?_ _
      have hq := ZQ_measurable_quantile (fun c : Vec d × Vec d => F ⟨m, h⟩ c.1 c.2)
        (fun c => hF _ _ _) (hm _)
      exact hq.comp ((measurable_fst.prodMk ((ZQ_measurable_trunc _).comp ih)).prodMk
        ((measurable_pi_apply _).comp measurable_snd))
    · exact ih

/-- **Multi-coordinate quantile transform**: applying the conditional quantiles of a system of
regular conditional d.f.s of `Q` to i.i.d. uniforms reproduces `Q`. -/
theorem ZQ_target (Q : Measure (Vec d × Vec d)) [IsProbabilityMeasure Q]
    (F : Fin d → Vec d → Vec d → ℝ → ℝ) (hF : ∀ j, IsCondCDF Q j (F j)) :
    (Q.fst.prod (ZQ_U d)).map (fun p => (p.1, ZQ_rq (fun j => F j p.1) p.2 d)) = Q := by
  have hcdf : ∀ j a x, ZQ_IsCDF (F j a x) := fun j a x => (hF j).1 a x
  have hm : ∀ j t, Measurable fun c : Vec d × Vec d => F j c.1 c.2 t := fun j t => (hF j).2.2.1 t
  suffices H : ∀ m, m ≤ d → (Q.fst.prod (ZQ_U d)).map (fun p => (p.1, ZQ_rq (fun j => F j p.1) p.2 m))
      = Q.map (fun q => (q.1, ZQ_tr m q.2)) by
    rw [H d le_rfl]
    simp_rw [ZQ_tr_of_le le_rfl]
    exact Measure.map_id
  intro m
  induction m with
  | zero =>
    intro _
    have e1 : (fun p : Vec d × Vec d => (p.1, ZQ_rq (fun j => F j p.1) p.2 0)) =
        (fun a => (a, (0 : Vec d))) ∘ Prod.fst := rfl
    have e2 : (fun q : Vec d × Vec d => (q.1, ZQ_tr 0 q.2)) = (fun a => (a, (0 : Vec d))) ∘ Prod.fst
      := by funext q; simp [ZQ_tr_zero]
    rw [e1, e2, ← Measure.map_map (by fun_prop) measurable_fst,
      ← Measure.map_map (by fun_prop) measurable_fst]
    congr 1
    exact Measure.fst_prod
  | succ m ih =>
    intro hmd
    have hlt : m < d := hmd
    set j : Fin d := ⟨m, hlt⟩ with hjdef
    have IH := ih hlt.le
    -- Step A: law of ((p.1, A m p), p.2 j)
    have hrqm := ZQ_measurable_rq F hcdf hm m
    have hA : (Q.fst.prod (ZQ_U d)).map (fun p => ((p.1, ZQ_rq (fun j => F j p.1) p.2 m), p.2 j)) =
        (Q.map fun q => (q.1, truncBelow j q.2)).prod ZQ_unif := by
      have hG1 := ZQ_prod_assoc Q.fst (ZQ_U d) (fun u => (ZQ_tr m u, u j))
        ((ZQ_measurable_tr m).prodMk (measurable_pi_apply j)) _ _ (ZQ_U_split m j rfl)
      have eG : (fun p : Vec d × Vec d => ((p.1, ZQ_rq (fun j => F j p.1) p.2 m), p.2 j)) =
          Prod.map (fun w : Vec d × Vec d => (w.1, ZQ_rq (fun j => F j w.1) w.2 m)) id ∘
            (fun p : Vec d × Vec d => ((p.1, (ZQ_tr m p.2, p.2 j).1), (ZQ_tr m p.2, p.2 j).2)) := by
        funext p; simp only [Function.comp_apply, Prod.map_apply, id]; rw [← ZQ_rq_tr]
      rw [eG, ← Measure.map_map ((measurable_fst.prodMk hrqm).prodMap measurable_id) (by fun_prop),
        hG1, ← Measure.map_prod_map _ _ (measurable_fst.prodMk hrqm) measurable_id, Measure.map_id]
      congr 1
      have e3 : (fun q : Vec d × Vec d => (q.1, truncBelow j q.2)) = fun q => (q.1, ZQ_tr m q.2) := by
        funext q; rw [← ZQ_tr_fin]
      have e4 : Q.fst.prod ((ZQ_U d).map (ZQ_tr m)) =
          (Q.fst.prod (ZQ_U d)).map (Prod.map id (ZQ_tr m)) := by
        rw [← Measure.map_prod_map _ _ measurable_id (ZQ_measurable_tr m), Measure.map_id]
      rw [e3, ← IH, e4, Measure.map_map (measurable_fst.prodMk hrqm) (measurable_id.prodMap (ZQ_measurable_tr m))]
      congr 1
      funext p
      simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id]
      rw [← ZQ_rq_tr]
    -- Step B
    have hT1 := ZQ_target1 (ZQ_Lam Q j) (fun c => F j c.1 c.2) (ZQ_isKer Q j (F j) (hF j))
    rw [ZQ_Lam_fst] at hT1
    have hq := ZQ_measurable_quantile (fun c : Vec d × Vec d => F j c.1 c.2) (fun c => hcdf _ _ _)
      (hm j)
    have hΨ' : Measurable fun p : (Vec d × Vec d) × ℝ => (p.1.1, Function.update p.1.2 j p.2) :=
      (measurable_fst.comp measurable_fst).prodMk
        (ZQ_measurable_update (measurable_snd.comp measurable_fst) measurable_snd j)
    have eL : (fun p : Vec d × Vec d => (p.1, ZQ_rq (fun j => F j p.1) p.2 (m + 1))) =
        (fun p : (Vec d × Vec d) × ℝ => (p.1.1, Function.update p.1.2 j p.2)) ∘
          (fun p : (Vec d × Vec d) × ℝ => (p.1, quantile (F j p.1.1 p.1.2) p.2)) ∘
          (fun p : Vec d × Vec d => ((p.1, ZQ_rq (fun j => F j p.1) p.2 m), p.2 j)) := by
      funext p
      simp only [Function.comp_apply, ZQ_rq, rosAux, dif_pos hlt]
      rw [← (hF j).2.1 p.1]
    have hX : Measurable fun p : Vec d × Vec d => ((p.1, ZQ_rq (fun j => F j p.1) p.2 m), p.2 j) :=
      (measurable_fst.prodMk hrqm).prodMk ((measurable_pi_apply j).comp measurable_snd)
    have hΦ1 : Measurable fun p : (Vec d × Vec d) × ℝ => (p.1, quantile (F j p.1.1 p.1.2) p.2) :=
      measurable_fst.prodMk hq
    rw [eL, ← Measure.map_map hΨ' (hΦ1.comp hX), ← Measure.map_map hΦ1 hX, hA, hT1, ZQ_Lam,
      Measure.map_map hΨ' (ZQ_measurable_CX j)]
    congr 1
    funext q
    simp only [Function.comp_apply]
    rw [ZQ_tr_succ hlt, ← ZQ_tr_fin]

/-! ## Multi-coordinate probability integral transform (source side) -/

/-- `W(q)_j = G^{(j)}(q.2_j | q.1, q.2^{<j})`. -/
def ZQ_W (G : Fin d → Vec d → Vec d → ℝ → ℝ) (q : Vec d × Vec d) : Vec d :=
  fun j => G j q.1 (truncBelow j q.2) (q.2 j)

theorem ZQ_measurable_W (G : Fin d → Vec d → Vec d → ℝ → ℝ) (hG : ∀ j a x, ZQ_IsCDF (G j a x))
    (hm : ∀ j t, Measurable fun c : Vec d × Vec d => G j c.1 c.2 t) : Measurable (ZQ_W G) := by
  refine measurable_pi_iff.2 fun j => ?_
  exact (ZQ_measurable_uncurry (fun c : Vec d × Vec d => G j c.1 c.2) (fun c => hG _ _ _)
    (hm j)).comp (ZQ_measurable_CX j)

theorem ZQ_trunc_trunc {i j : Fin d} (h : i ≤ j) (x : Vec d) :
    truncBelow i (truncBelow j x) = truncBelow i x := by
  ext k
  unfold truncBelow
  by_cases h1 : k < i
  · have : k < j := lt_of_lt_of_le h1 h
    simp [h1, this]
  · simp [h1]

theorem ZQ_W_tr (G : Fin d → Vec d → Vec d → ℝ → ℝ) (q : Vec d × Vec d) (j : Fin d) {m : ℕ}
    (hj : j.val = m) : ZQ_tr m (ZQ_W G q) = ZQ_tr m (ZQ_W G (q.1, truncBelow j q.2)) := by
  ext i
  simp only [ZQ_tr, ZQ_W]
  split_ifs with hi
  · have hij : i < j := by rw [Fin.lt_def]; omega
    rw [ZQ_trunc_trunc hij.le]
    simp [truncBelow, hij]
  · rfl

theorem ZQ_src_last (μ : Measure (Vec d)) [SFinite μ] (m : ℕ) (hlt : m < d) :
    ((μ.prod ((ZQ_U d).map (ZQ_tr m))).prod ZQ_unif).map
        (fun p => (p.1.1, Function.update p.1.2 ⟨m, hlt⟩ p.2)) =
      μ.prod ((ZQ_U d).map (ZQ_tr (m + 1))) := by
  set j : Fin d := ⟨m, hlt⟩
  have hupd : Measurable fun p : Vec d × ℝ => Function.update p.1 j p.2 :=
    ZQ_measurable_update measurable_fst measurable_snd j
  have e : (fun p : (Vec d × Vec d) × ℝ => (p.1.1, Function.update p.1.2 j p.2)) =
      Prod.map id (fun p : Vec d × ℝ => Function.update p.1 j p.2) ∘
        (MeasurableEquiv.prodAssoc (α := Vec d) (β := Vec d) (γ := ℝ)) := by
    funext p; rfl
  rw [e, ← Measure.map_map (measurable_id.prodMap hupd) (MeasurableEquiv.measurable _),
    Measure.prodAssoc_prod, ← Measure.map_prod_map _ _ measurable_id hupd, Measure.map_id,
    ← ZQ_U_split m j rfl, Measure.map_map hupd ((ZQ_measurable_tr m).prodMk (measurable_pi_apply j))]
  congr 2
  funext u
  simp only [Function.comp_apply]
  rw [ZQ_tr_succ hlt]

/-- **Multi-coordinate probability integral transform**: if the conditional d.f.s are a.s.
continuous at the observed points, `(q.1, W(q))` has law `Q.fst ⊗ U(0,1)^d`. -/
theorem ZQ_source (Q : Measure (Vec d × Vec d)) [IsProbabilityMeasure Q]
    (G : Fin d → Vec d → Vec d → ℝ → ℝ) (hG : ∀ j, IsCondCDF Q j (G j))
    (hD : ∀ j, ZQ_Lam Q j (ZQ_disc fun c : Vec d × Vec d => G j c.1 c.2) = 0) :
    Q.map (fun q => (q.1, ZQ_W G q)) = Q.fst.prod (ZQ_U d) := by
  have hcdf : ∀ j a x, ZQ_IsCDF (G j a x) := fun j a x => (hG j).1 a x
  have hm : ∀ j t, Measurable fun c : Vec d × Vec d => G j c.1 c.2 t := fun j t => (hG j).2.2.1 t
  have hW := ZQ_measurable_W G hcdf hm
  suffices H : ∀ m, m ≤ d → Q.map (fun q => (q.1, ZQ_tr m (ZQ_W G q))) =
      Q.fst.prod ((ZQ_U d).map (ZQ_tr m)) by
    have := H d le_rfl
    have e : (ZQ_tr d : Vec d → Vec d) = id := funext (ZQ_tr_of_le le_rfl)
    simp_rw [ZQ_tr_of_le le_rfl] at this
    rw [this, e, Measure.map_id]
  intro m
  induction m with
  | zero =>
    intro _
    have e : (ZQ_tr 0 : Vec d → Vec d) = fun _ => 0 := funext ZQ_tr_zero
    simp_rw [ZQ_tr_zero]
    rw [e, Measure.map_const, measure_univ, one_smul, Measure.prod_dirac, Measure.fst,
      Measure.map_map (by fun_prop) measurable_fst]
    rfl
  | succ m ih =>
    intro hmd
    have hlt : m < d := hmd
    set j : Fin d := ⟨m, hlt⟩ with hjdef
    have IH := ih hlt.le
    have hS1 := ZQ_source1 (ZQ_Lam Q j) _ (ZQ_isKer Q j (G j) (hG j)) (hD j)
    rw [ZQ_Lam_fst] at hS1
    have hφ : Measurable fun c : Vec d × Vec d => (c.1, ZQ_tr m (ZQ_W G c)) :=
      measurable_fst.prodMk ((ZQ_measurable_tr m).comp hW)
    have hupd : Measurable fun p : (Vec d × Vec d) × ℝ => (p.1.1, Function.update p.1.2 j p.2) :=
      (measurable_fst.comp measurable_fst).prodMk
        (ZQ_measurable_update (measurable_snd.comp measurable_fst) measurable_snd j)
    have hg1 : Measurable fun p : (Vec d × Vec d) × ℝ => (p.1, G j p.1.1 p.1.2 p.2) :=
      measurable_fst.prodMk (ZQ_measurable_uncurry (fun c : Vec d × Vec d => G j c.1 c.2)
        (fun c => hcdf _ _ _) (hm j))
    have eL : (fun q : Vec d × Vec d => (q.1, ZQ_tr (m + 1) (ZQ_W G q))) =
        (fun p : (Vec d × Vec d) × ℝ => (p.1.1, Function.update p.1.2 j p.2)) ∘
          Prod.map (fun c : Vec d × Vec d => (c.1, ZQ_tr m (ZQ_W G c))) id ∘
          (fun p : (Vec d × Vec d) × ℝ => (p.1, G j p.1.1 p.1.2 p.2)) ∘
          (fun q : Vec d × Vec d => ((q.1, truncBelow j q.2), q.2 j)) := by
      funext q
      simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id]
      rw [ZQ_tr_succ hlt, ZQ_W_tr G q j rfl]
      rfl
    rw [eL, ← Measure.map_map hupd ((hφ.prodMap measurable_id).comp (hg1.comp
        (ZQ_measurable_CX j))), ← Measure.map_map (hφ.prodMap measurable_id)
        (hg1.comp (ZQ_measurable_CX j)), ← Measure.map_map hg1 (ZQ_measurable_CX j)]
    rw [show Q.map (fun q : Vec d × Vec d => ((q.1, truncBelow j q.2), q.2 j)) = ZQ_Lam Q j
      from rfl, hS1, ← Measure.map_prod_map _ _ hφ measurable_id, Measure.map_id,
      Measure.map_map hφ (ZQ_measurable_C j)]
    have e2 : ((fun c : Vec d × Vec d => (c.1, ZQ_tr m (ZQ_W G c))) ∘
        fun q : Vec d × Vec d => (q.1, truncBelow j q.2)) =
        fun q => (q.1, ZQ_tr m (ZQ_W G q)) := by
      funext q
      simp only [Function.comp_apply]
      rw [← ZQ_W_tr G q j rfl]
    rw [e2, IH]
    exact ZQ_src_last Q.fst m hlt

/-! ## The Rosenblatt map as quantile ∘ probability transform; many blocks -/

theorem ZQ_rosenblatt_eq (G F : Fin d → Vec d → Vec d → ℝ → ℝ) (a c v : Vec d) :
    rosenblatt (fun j x => G j a x) (fun j x => F j c x) v =
      ZQ_rq (fun j => F j c) (ZQ_W G (a, v)) d := by
  unfold rosenblatt
  rw [ZQ_rosAux_gtr]
  rfl

/-- **One step of the scheme for many independent blocks.** -/
theorem ZQ_multiblock {ι : Type*} [Fintype ι] (QG QF : ι → Measure (Vec d × Vec d))
    [∀ k, IsProbabilityMeasure (QG k)] [∀ k, IsProbabilityMeasure (QF k)]
    (WG : ι → Vec d × Vec d → Vec d) (hWG : ∀ k, Measurable (WG k))
    (hS : ∀ k, (QG k).map (fun q => (q.1, WG k q)) = (QG k).fst.prod (ZQ_U d))
    (RF : ι → Vec d × Vec d → Vec d) (hRF : ∀ k, Measurable (RF k))
    (hT : ∀ k, ((QF k).fst.prod (ZQ_U d)).map (fun p => (p.1, RF k p)) = QF k)
    (g : (ι → Vec d) → (ι → Vec d)) (hg : Measurable g)
    (hgl : (Measure.pi fun k => (QG k).fst).map g = Measure.pi fun k => (QF k).fst) :
    (Measure.pi QG).map (fun p k => (g (fun l => (p l).1) k,
        RF k (g (fun l => (p l).1) k, WG k (p k)))) = Measure.pi QF := by
  let A := MeasurableEquiv.arrowProdEquivProdArrow (Vec d) (Vec d) ι
  have hA := measurePreserving_arrowProdEquivProdArrow (Vec d) (Vec d) ι (fun k => (QG k).fst)
    (fun _ => ZQ_U d)
  have hA' := measurePreserving_arrowProdEquivProdArrow (Vec d) (Vec d) ι (fun k => (QF k).fst)
    (fun _ => ZQ_U d)
  have h1m : Measurable fun (p : ι → Vec d × Vec d) (k : ι) => ((p k).1, WG k (p k)) :=
    measurable_pi_iff.2 fun k => (measurable_fst.comp (measurable_pi_apply k)).prodMk
      ((hWG k).comp (measurable_pi_apply k))
  have step1 : (Measure.pi QG).map (fun (p : ι → Vec d × Vec d) (k : ι) => ((p k).1, WG k (p k))) =
      Measure.pi fun k => (QG k).fst.prod (ZQ_U d) := by
    rw [Measure.pi_map_pi (fun k => (measurable_fst.prodMk (hWG k)).aemeasurable)]
    congr 1
    funext k
    exact hS k
  have h3m : Measurable fun (x : ι → Vec d × Vec d) (k : ι) => ((x k).1, RF k (x k)) :=
    measurable_pi_iff.2 fun k => (measurable_fst.comp (measurable_pi_apply k)).prodMk
      ((hRF k).comp (measurable_pi_apply k))
  have step3 : (Measure.pi fun k => (QF k).fst.prod (ZQ_U d)).map
      (fun (x : ι → Vec d × Vec d) (k : ι) => ((x k).1, RF k (x k))) = Measure.pi QF := by
    rw [Measure.pi_map_pi (fun k => (measurable_fst.prodMk (hRF k)).aemeasurable)]
    congr 1
    funext k
    exact hT k
  have e : (fun (p : ι → Vec d × Vec d) (k : ι) => (g (fun l => (p l).1) k,
        RF k (g (fun l => (p l).1) k, WG k (p k)))) =
      (fun (x : ι → Vec d × Vec d) (k : ι) => ((x k).1, RF k (x k))) ∘ A.symm ∘
        Prod.map g id ∘ A ∘ (fun (p : ι → Vec d × Vec d) (k : ι) => ((p k).1, WG k (p k))) := by
    funext p; rfl
  rw [e, ← Measure.map_map h3m (A.symm.measurable.comp ((hg.prodMap measurable_id).comp
      (A.measurable.comp h1m))), ← Measure.map_map A.symm.measurable ((hg.prodMap
      measurable_id).comp (A.measurable.comp h1m)), ← Measure.map_map (hg.prodMap measurable_id)
      (A.measurable.comp h1m), ← Measure.map_map A.measurable h1m, step1, hA.map_eq,
      ← Measure.map_prod_map _ _ hg measurable_id, Measure.map_id, hgl, ← hA'.map_eq,
      MeasurableEquiv.map_symm_map, step3]

end Multi

/-! ## Block independence -/

section Blocks

variable {d : ℕ}

instance ZQ_piLaws_prob (N : ℕ) (μ : ℕ → Measure (Vec d)) [∀ k, IsProbabilityMeasure (μ k)] :
    IsProbabilityMeasure (piLaws N μ) := by unfold piLaws; infer_instance

instance ZQ_pairLaw_prob (N : ℕ) (P : Measure (Fin (2 ^ N) → Vec d)) [IsProbabilityMeasure P]
    (n k : ℕ) : IsProbabilityMeasure (pairLaw N P n k) := by unfold pairLaw; infer_instance

instance ZQ_topLaw_prob (N : ℕ) (P : Measure (Fin (2 ^ N) → Vec d)) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (topLaw N P) := by unfold topLaw; infer_instance

/-- `(k, i) ↦ k 2^n + i`. -/
def ZQ_e (t n N : ℕ) (h : t + n = N) : Fin (2 ^ t) × Fin (2 ^ n) ≃ Fin (2 ^ N) :=
  finProdFinEquiv.trans (finCongr (by rw [← h, pow_add]))

theorem ZQ_e_val (t n N : ℕ) (h : t + n = N) (k : Fin (2 ^ t)) (i : Fin (2 ^ n)) :
    (ZQ_e t n N h (k, i) : ℕ) = k * 2 ^ n + i := by
  simp only [ZQ_e, Equiv.trans_apply, finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val]
  ring

/-- **Block independence** for product measures. -/
theorem ZQ_BI {V : Type*} [MeasurableSpace V] {t n N : ℕ} (h : t + n = N)
    (μ : Fin (2 ^ N) → Measure V) [∀ i, IsProbabilityMeasure (μ i)]
    {β : Type*} [MeasurableSpace β] (H : Fin (2 ^ t) → (Fin (2 ^ N) → V) → β)
    (hm : ∀ k, Measurable (H k))
    (hdep : ∀ k y y', (∀ i, y (ZQ_e t n N h (k, i)) = y' (ZQ_e t n N h (k, i))) → H k y = H k y') :
    (Measure.pi μ).map (fun y k => H k y) = Measure.pi (fun k => (Measure.pi μ).map (H k)) := by
  set e := ZQ_e t n N h
  let blk : (Fin (2 ^ N) → V) → (Fin (2 ^ t) → Fin (2 ^ n) → V) := fun y k i => y (e (k, i))
  let unblk : (Fin (2 ^ t) → Fin (2 ^ n) → V) → (Fin (2 ^ N) → V) :=
    fun w j => w (e.symm j).1 (e.symm j).2
  let ν : Fin (2 ^ t) → Measure (Fin (2 ^ n) → V) := fun k => Measure.pi fun i => μ (e (k, i))
  have hblk : Measurable blk :=
    measurable_pi_iff.2 fun k => measurable_pi_iff.2 fun i => measurable_pi_apply _
  have hunblk : Measurable unblk :=
    measurable_pi_iff.2 fun j => (measurable_pi_apply _).comp (measurable_pi_apply _)
  have h1 : (Measure.pi ν).map unblk = Measure.pi μ := by
    refine (Measure.pi_eq fun s hs => ?_).symm
    rw [Measure.map_apply hunblk (MeasurableSet.univ_pi hs)]
    have : unblk ⁻¹' (univ.pi s) = univ.pi (fun k => univ.pi (fun i => s (e (k, i)))) := by
      ext w
      simp only [mem_preimage, mem_univ_pi]
      constructor
      · intro hw k i
        have := hw (e (k, i))
        simpa [unblk] using this
      · intro hw j
        have := hw (e.symm j).1 (e.symm j).2
        simpa [unblk] using this
    rw [this, Measure.pi_pi]
    simp_rw [ν, Measure.pi_pi]
    rw [← Fintype.prod_prod_type' (fun k i => μ (e (k, i)) (s (e (k, i))))]
    exact Fintype.prod_equiv e _ _ (fun _ => rfl)
  have hbu : blk ∘ unblk = id := by
    funext w; ext k i; simp [blk, unblk]
  have h2 : (Measure.pi μ).map blk = Measure.pi ν := by
    rw [← h1, Measure.map_map hblk hunblk, hbu, Measure.map_id]
  let f : Fin (2 ^ t) → (Fin (2 ^ n) → V) → β := fun k b => H k (unblk (fun _ => b))
  have hf : ∀ k, Measurable (f k) := fun k =>
    (hm k).comp (hunblk.comp (measurable_pi_iff.2 fun _ => measurable_id))
  have hHf : ∀ k y, H k y = f k (blk y k) := by
    intro k y
    apply hdep
    intro i
    simp [unblk, blk]
  have e1 : (fun y k => H k y) = (fun (w : Fin (2 ^ t) → Fin (2 ^ n) → V) k => f k (w k)) ∘ blk := by
    funext y k; exact hHf k y
  have hF : Measurable fun (w : Fin (2 ^ t) → Fin (2 ^ n) → V) (k : Fin (2 ^ t)) => f k (w k) :=
    measurable_pi_iff.2 fun k => (hf k).comp (measurable_pi_apply k)
  rw [e1, ← Measure.map_map hF hblk, h2, Measure.pi_map_pi (fun k => (hf k).aemeasurable)]
  congr 1
  funext k
  have e2 : H k = f k ∘ (fun w : Fin (2 ^ t) → Fin (2 ^ n) → V => w k) ∘ blk := by
    funext y; exact hHf k y
  rw [e2, ← Measure.map_map (hf k) ((measurable_pi_apply k).comp hblk),
    ← Measure.map_map (measurable_pi_apply k) hblk, h2, (measurePreserving_eval ν k).map_eq]

theorem ZQ_measurable_ext0 {N : ℕ} (i : ℕ) :
    Measurable fun y : Fin (2 ^ N) → Vec d => ext0 y i := by
  unfold ext0
  by_cases h : i < 2 ^ N
  · simp only [h, dite_true]; exact measurable_pi_apply _
  · simp only [h, dite_false]; exact measurable_const

theorem ZQ_measurable_blockSum {N : ℕ} (m l : ℕ) :
    Measurable fun y : Fin (2 ^ N) → Vec d => blockSum (ext0 y) m l := by
  unfold blockSum
  exact Finset.measurable_sum _ fun i _ => ZQ_measurable_ext0 i

theorem ZQ_measurable_blockDiff {N : ℕ} (m l : ℕ) :
    Measurable fun y : Fin (2 ^ N) → Vec d => blockDiff (ext0 y) m l := by
  unfold blockDiff
  exact (ZQ_measurable_blockSum _ _).sub (ZQ_measurable_blockSum _ _)

theorem ZQ_blockSum_congr {x x' : ℕ → Vec d} {n k : ℕ}
    (h : ∀ i ∈ Finset.Ico (k * 2 ^ n) ((k + 1) * 2 ^ n), x i = x' i) :
    blockSum x n k = blockSum x' n k :=
  Finset.sum_congr rfl h

theorem ZQ_blockDiff_congr {x x' : ℕ → Vec d} {n k : ℕ} (hn : 1 ≤ n)
    (h : ∀ i ∈ Finset.Ico (k * 2 ^ n) ((k + 1) * 2 ^ n), x i = x' i) :
    blockDiff x n k = blockDiff x' n k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold blockDiff
  have hP : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
  simp only [Nat.add_sub_cancel]
  congr 1
  · refine ZQ_blockSum_congr fun i hi => h i ?_
    simp only [Finset.mem_Ico, hP] at hi ⊢
    constructor <;> nlinarith
  · refine ZQ_blockSum_congr fun i hi => h i ?_
    simp only [Finset.mem_Ico, hP] at hi ⊢
    constructor <;> nlinarith

theorem ZQ_ext0_agree {t n N : ℕ} (h : t + n = N) (k : Fin (2 ^ t)) (y y' : Fin (2 ^ N) → Vec d)
    (hy : ∀ i, y (ZQ_e t n N h (k, i)) = y' (ZQ_e t n N h (k, i))) :
    ∀ j ∈ Finset.Ico ((k : ℕ) * 2 ^ n) (((k : ℕ) + 1) * 2 ^ n), ext0 y j = ext0 y' j := by
  intro j hj
  simp only [Finset.mem_Ico] at hj
  have hk : (k : ℕ) + 1 ≤ 2 ^ t := k.2
  have hN : 2 ^ N = 2 ^ t * 2 ^ n := by rw [← h, pow_add]
  have h1 : ((k : ℕ) + 1) * 2 ^ n ≤ 2 ^ N := by rw [hN]; exact Nat.mul_le_mul_right _ hk
  have h2 : ((k : ℕ) + 1) * 2 ^ n = k * 2 ^ n + 2 ^ n := by ring
  have hjN : j < 2 ^ N := by omega
  have hi : j - k * 2 ^ n < 2 ^ n := by omega
  have he : ZQ_e t n N h (k, ⟨j - k * 2 ^ n, hi⟩) = ⟨j, hjN⟩ := by
    apply Fin.ext; rw [ZQ_e_val]; simp only; omega
  unfold ext0
  rw [dif_pos hjN, dif_pos hjN, ← he]
  exact hy _

/-- the joint law of the level-`(N-t)` pairs `(U*_{n,k}, Ũ*_{n,k})` is the product of the
`pairLaw`s. -/
theorem ZQ_pairs_law (μ : ℕ → Measure (Vec d)) [∀ k, IsProbabilityMeasure (μ k)] {t N : ℕ}
    (ht : t + 1 ≤ N) :
    (piLaws N μ).map (fun y (k : Fin (2 ^ t)) =>
        (blockSum (ext0 y) (N - t) k, blockDiff (ext0 y) (N - t) k)) =
      Measure.pi (fun k : Fin (2 ^ t) => pairLaw N (piLaws N μ) (N - t) k) := by
  have h : t + (N - t) = N := by omega
  refine ZQ_BI (μ := fun k : Fin (2 ^ N) => μ k) h
    (fun (k : Fin (2 ^ t)) (y : Fin (2 ^ N) → Vec d) =>
      (blockSum (ext0 y) (N - t) k, blockDiff (ext0 y) (N - t) k))
    (fun k => (ZQ_measurable_blockSum _ _).prodMk (ZQ_measurable_blockDiff _ _)) ?_
  intro k y y' hy
  have := ZQ_ext0_agree h k y y' hy
  simp only [Prod.mk.injEq]
  exact ⟨ZQ_blockSum_congr this, ZQ_blockDiff_congr (by omega) this⟩

theorem ZQ_sums_law (μ : ℕ → Measure (Vec d)) [∀ k, IsProbabilityMeasure (μ k)] {t N : ℕ}
    (ht : t + 1 ≤ N) :
    (piLaws N μ).map (fun y (k : Fin (2 ^ t)) => blockSum (ext0 y) (N - t) k) =
      Measure.pi (fun k : Fin (2 ^ t) => (pairLaw N (piLaws N μ) (N - t) k).fst) := by
  have e : (fun (y : Fin (2 ^ N) → Vec d) (k : Fin (2 ^ t)) => blockSum (ext0 y) (N - t) k) =
      (fun (p : Fin (2 ^ t) → Vec d × Vec d) k => (p k).1) ∘
        (fun (y : Fin (2 ^ N) → Vec d) (k : Fin (2 ^ t)) =>
          (blockSum (ext0 y) (N - t) k, blockDiff (ext0 y) (N - t) k)) :=
    rfl
  have hm1 : Measurable fun (p : Fin (2 ^ t) → Vec d × Vec d) (k : Fin (2 ^ t)) => (p k).1 :=
    measurable_pi_iff.2 fun k => measurable_fst.comp (measurable_pi_apply k)
  have hm2 : Measurable fun (y : Fin (2 ^ N) → Vec d) (k : Fin (2 ^ t)) =>
      (blockSum (ext0 y) (N - t) k, blockDiff (ext0 y) (N - t) k) :=
    measurable_pi_iff.2 fun k => (ZQ_measurable_blockSum _ _).prodMk (ZQ_measurable_blockDiff _ _)
  rw [e, ← Measure.map_map hm1 hm2, ZQ_pairs_law μ ht, Measure.pi_map_pi (fun k => measurable_fst.aemeasurable)]
  rfl

/-! ## Absolute continuity -/

theorem ZQ_indep_sums {M : ℕ} (μ : Fin M → Measure (Vec d)) [∀ i, IsProbabilityMeasure (μ i)]
    (S T : Finset (Fin M)) (h : Disjoint S T) :
    (Measure.pi μ).map (fun y => (∑ i ∈ S, y i, ∑ i ∈ T, y i)) =
      ((Measure.pi μ).map fun y => ∑ i ∈ S, y i).prod ((Measure.pi μ).map fun y => ∑ i ∈ T, y i) := by
  have hind : iIndepFun (fun i (y : Fin M → Vec d) => y i) (Measure.pi μ) :=
    iIndepFun_pi (μ := μ) (X := fun _ => id) (fun _ => aemeasurable_id)
  have h2 := hind.indepFun_finset S T h (fun i => measurable_pi_apply i)
  have h3 := h2.comp (φ := fun w : S → Vec d => ∑ i, w i) (ψ := fun w : T → Vec d => ∑ i, w i)
    (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)
    (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)
  have e1 : ((fun w : S → Vec d => ∑ i, w i) ∘ fun y (i : S) => y i) =
      fun y : Fin M → Vec d => ∑ i ∈ S, y i := by
    funext y; simp only [Function.comp_apply]; exact Finset.sum_coe_sort S y
  have e2 : ((fun w : T → Vec d => ∑ i, w i) ∘ fun y (i : T) => y i) =
      fun y : Fin M → Vec d => ∑ i ∈ T, y i := by
    funext y; simp only [Function.comp_apply]; exact Finset.sum_coe_sort T y
  rw [e1, e2] at h3
  exact (indepFun_iff_map_prod_eq_prod_map_map
    (Finset.measurable_sum _ fun i _ => measurable_pi_apply i).aemeasurable
    (Finset.measurable_sum _ fun i _ => measurable_pi_apply i).aemeasurable).1 h3

theorem ZQ_sum_ac {M : ℕ} (μ : Fin M → Measure (Vec d)) [∀ i, IsProbabilityMeasure (μ i)]
    (hac : ∀ i, μ i ≪ volume) (S : Finset (Fin M)) (hS : S.Nonempty) :
    (Measure.pi μ).map (fun y => ∑ i ∈ S, y i) ≪ volume := by
  classical
  obtain ⟨i0, hi0⟩ := hS
  have hsplit := ZQ_indep_sums μ {i0} (S.erase i0) (by simp)
  have e : (fun y : Fin M → Vec d => ∑ i ∈ S, y i) =
      (fun p : Vec d × Vec d => p.1 + p.2) ∘ fun y => (∑ i ∈ {i0}, y i, ∑ i ∈ S.erase i0, y i) := by
    funext y
    simp only [Function.comp_apply, Finset.sum_singleton]
    rw [Finset.add_sum_erase _ _ hi0]
  have hm1 : Measurable fun y : Fin M → Vec d => (∑ i ∈ ({i0} : Finset (Fin M)), y i,
      ∑ i ∈ S.erase i0, y i) :=
    (Finset.measurable_sum _ fun i _ => measurable_pi_apply i).prodMk
      (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)
  rw [e, ← Measure.map_map measurable_add hm1, hsplit]
  have h0 : (Measure.pi μ).map (fun y => ∑ i ∈ ({i0} : Finset (Fin M)), y i) = μ i0 := by
    simp only [Finset.sum_singleton]
    exact (measurePreserving_eval μ i0).map_eq
  rw [h0]
  refine Measure.AbsolutelyContinuous.mk fun N hN hN0 => ?_
  rw [Measure.map_apply measurable_add hN, Measure.prod_apply_symm (measurable_add hN)]
  have : ∀ r : Vec d, μ i0 ((fun x => (x, r)) ⁻¹' ((fun p : Vec d × Vec d => p.1 + p.2) ⁻¹' N)) = 0 := by
    intro r
    apply hac i0
    have : (fun x => (x, r)) ⁻¹' ((fun p : Vec d × Vec d => p.1 + p.2) ⁻¹' N) =
        (fun h => r + h) ⁻¹' N := by ext x; simp [add_comm]
    rw [this, measure_preimage_add]
    exact hN0
  simp [this]

theorem ZQ_blockSum_fin {N : ℕ} (x : Fin (2 ^ N) → Vec d) (m l : ℕ) :
    blockSum (ext0 x) m l = ∑ i ∈ (Finset.univ : Finset (Fin (2 ^ N))).filter
      (fun i : Fin (2 ^ N) => l * 2 ^ m ≤ (i : ℕ) ∧ (i : ℕ) < (l + 1) * 2 ^ m), x i := by
  classical
  unfold blockSum
  rw [Finset.sum_filter]
  let g : ℕ → Vec d := fun j => if l * 2 ^ m ≤ j ∧ j < (l + 1) * 2 ^ m then ext0 x j else 0
  have h1 : ∀ i : Fin (2 ^ N), (if l * 2 ^ m ≤ (i : ℕ) ∧ (i : ℕ) < (l + 1) * 2 ^ m then x i else 0)
      = g i := by
    intro i; simp only [g, ext0, dif_pos i.2]
  rw [Finset.sum_congr rfl (fun i _ => h1 i), Fin.sum_univ_eq_sum_range g (2 ^ N)]
  rw [← Finset.sum_filter_of_ne (p := fun j => j < 2 ^ N)
    (fun j _ hj => by by_contra hc; exact hj (by simp [ext0, hc]))]
  simp only [g]
  rw [← Finset.sum_filter]
  apply Finset.sum_congr
  · ext j; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range]; tauto
  · intro _ _; rfl

theorem ZQ_blockSum_ac {N : ℕ} (μ : ℕ → Measure (Vec d)) [∀ k, IsProbabilityMeasure (μ k)]
    (hac : ∀ k, μ k ≪ volume) (m l : ℕ) (hl : l * 2 ^ m < 2 ^ N) :
    (piLaws N μ).map (fun y => blockSum (ext0 y) m l) ≪ volume := by
  simp_rw [ZQ_blockSum_fin]
  refine ZQ_sum_ac (fun k : Fin (2 ^ N) => μ k) (fun k => hac k) _ ⟨⟨l * 2 ^ m, hl⟩, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, le_refl]
  have : 0 < 2 ^ m := by positivity
  nlinarith

theorem ZQ_topLaw_ac {N : ℕ} (μ : ℕ → Measure (Vec d)) [∀ k, IsProbabilityMeasure (μ k)]
    (hac : ∀ k, μ k ≪ volume) :
    topLaw N (piLaws N μ) ≪ (Measure.dirac (0 : Vec d)).prod volume := by
  unfold topLaw
  have e : (fun x : Fin (2 ^ N) → Vec d => ((0 : Vec d), blockSum (ext0 x) N 0)) =
      Prod.mk 0 ∘ fun x => blockSum (ext0 x) N 0 := rfl
  rw [e, ← Measure.map_map measurable_prodMk_left (ZQ_measurable_blockSum _ _),
    ← Measure.dirac_prod]
  exact Measure.AbsolutelyContinuous.prod Measure.AbsolutelyContinuous.rfl
    (ZQ_blockSum_ac μ hac N 0 (by simp))

theorem ZQ_lin_ac :
    ((volume : Measure (Vec d)).prod (volume : Measure (Vec d))).map
      (fun z : Vec d × Vec d => (z.1 + z.2, z.1 - z.2)) ≪
      (volume : Measure (Vec d)).prod (volume : Measure (Vec d)) := by
  set μ := (volume : Measure (Vec d)).prod (volume : Measure (Vec d))
  have hL1 : MeasurePreserving (fun z : Vec d × Vec d => (z.1 + z.2, z.2)) μ μ :=
    measurePreserving_add_prod (volume : Measure (Vec d)) (volume : Measure (Vec d))
  have hL3 : MeasurePreserving (fun z : Vec d × Vec d => (z.1, z.1 + z.2)) μ μ :=
    measurePreserving_prod_add (volume : Measure (Vec d)) (volume : Measure (Vec d))
  have hL2m : Measurable (Prod.map id (fun b : Vec d => (-2 : ℝ) • b)) :=
    (measurable_id (α := Vec d)).prodMap (measurable_const_smul (-2 : ℝ))
  have hL2 : μ.map (Prod.map id (fun b : Vec d => (-2 : ℝ) • b)) ≪ μ := by
    rw [← Measure.map_prod_map _ _ measurable_id (measurable_const_smul _), Measure.map_id]
    exact Measure.AbsolutelyContinuous.prod Measure.AbsolutelyContinuous.rfl
      (Measure.quasiMeasurePreserving_smul volume (by norm_num : (-2 : ℝ) ≠ 0)).absolutelyContinuous
  have e : (fun z : Vec d × Vec d => (z.1 + z.2, z.1 - z.2)) =
      (fun z : Vec d × Vec d => (z.1, z.1 + z.2)) ∘ Prod.map id (fun b : Vec d => (-2 : ℝ) • b) ∘
        (fun z : Vec d × Vec d => (z.1 + z.2, z.2)) := by
    funext z
    simp only [Function.comp_apply, Prod.map_apply, id, Prod.mk.injEq, true_and]
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e, ← Measure.map_map hL3.measurable (hL2m.comp hL1.measurable),
    ← Measure.map_map hL2m hL1.measurable, hL1.map_eq]
  calc (μ.map (Prod.map id fun b : Vec d => (-2 : ℝ) • b)).map
        (fun z : Vec d × Vec d => (z.1, z.1 + z.2)) ≪ μ.map (fun z : Vec d × Vec d => (z.1, z.1 + z.2)) :=
        hL2.map hL3.measurable
    _ = μ := hL3.map_eq

theorem ZQ_pairLaw_ac {N : ℕ} (μ : ℕ → Measure (Vec d)) [∀ k, IsProbabilityMeasure (μ k)]
    (hac : ∀ k, μ k ≪ volume) (n k : ℕ) (hn : 1 ≤ n) (hk : k < 2 ^ (N - n)) (hnN : n ≤ N) :
    pairLaw N (piLaws N μ) n k ≪ (volume : Measure (Vec d)).prod volume := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hN : 2 ^ N = 2 ^ (N - (m + 1)) * 2 ^ (m + 1) := by rw [← pow_add]; congr 1; omega
  have hk' : (k + 1) * 2 ^ (m + 1) ≤ 2 ^ N := by rw [hN]; exact Nat.mul_le_mul_right _ hk
  have hP : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
  have hpos : 0 < 2 ^ m := by positivity
  let S : Finset (Fin (2 ^ N)) := Finset.univ.filter
    (fun i : Fin (2 ^ N) => (2 * k) * 2 ^ m ≤ (i : ℕ) ∧ (i : ℕ) < (2 * k + 1) * 2 ^ m)
  let T : Finset (Fin (2 ^ N)) := Finset.univ.filter
    (fun i : Fin (2 ^ N) => (2 * k + 1) * 2 ^ m ≤ (i : ℕ) ∧ (i : ℕ) < (2 * k + 1 + 1) * 2 ^ m)
  have hST : Disjoint S T := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
  have eA : ∀ x : Fin (2 ^ N) → Vec d, blockSum (ext0 x) m (2 * k) = ∑ i ∈ S, x i :=
    fun x => ZQ_blockSum_fin x m (2 * k)
  have eB : ∀ x : Fin (2 ^ N) → Vec d, blockSum (ext0 x) m (2 * k + 1) = ∑ i ∈ T, x i :=
    fun x => ZQ_blockSum_fin x m (2 * k + 1)
  have e : (fun x : Fin (2 ^ N) → Vec d => (blockSum (ext0 x) (m + 1) k, blockDiff (ext0 x) (m + 1) k))
      = (fun z : Vec d × Vec d => (z.1 + z.2, z.1 - z.2)) ∘
        (fun x : Fin (2 ^ N) → Vec d => (∑ i ∈ S, x i, ∑ i ∈ T, x i)) := by
    funext x
    simp only [Function.comp_apply, blockDiff, Nat.add_sub_cancel, ← eA, ← eB]
    rw [show blockSum (ext0 x) (m + 1) k = blockSum (ext0 x) m (2 * k) +
      blockSum (ext0 x) m (2 * k + 1) from ?_]
    unfold blockSum
    have e1 : k * 2 ^ (m + 1) = 2 * k * 2 ^ m := by ring
    have e2 : (k + 1) * 2 ^ (m + 1) = (2 * k + 1 + 1) * 2 ^ m := by ring
    rw [e1, e2, Finset.sum_Ico_consecutive _ (Nat.mul_le_mul_right _ (by omega))
      (Nat.mul_le_mul_right _ (by omega))]
  have hmS : Measurable fun x : Fin (2 ^ N) → Vec d => ∑ i ∈ S, x i :=
    Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  have hmT : Measurable fun x : Fin (2 ^ N) → Vec d => ∑ i ∈ T, x i :=
    Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  have hLm : Measurable fun z : Vec d × Vec d => (z.1 + z.2, z.1 - z.2) := by fun_prop
  unfold pairLaw
  rw [e, ← Measure.map_map hLm (hmS.prodMk hmT)]
  unfold piLaws
  rw [ZQ_indep_sums _ S T hST]
  have hA' : 2 * k * 2 ^ m < 2 ^ N := by
    have := hk'; rw [hP] at this; nlinarith
  have hB' : (2 * k + 1) * 2 ^ m < 2 ^ N := by
    have := hk'; rw [hP] at this; nlinarith
  have hA : (Measure.pi fun k : Fin (2 ^ N) => μ k).map (fun x => ∑ i ∈ S, x i) ≪ volume := by
    have := ZQ_blockSum_ac μ hac m (2 * k) hA'
    simp_rw [eA] at this; exact this
  have hB : (Measure.pi fun k : Fin (2 ^ N) => μ k).map (fun x => ∑ i ∈ T, x i) ≪ volume := by
    have := ZQ_blockSum_ac μ hac m (2 * k + 1) hB'
    simp_rw [eB] at this; exact this
  exact ((hA.prod hB).map hLm).trans ZQ_lin_ac

/-! ## Null sets of fibres -/

theorem ZQ_null_section {n : ℕ} (j : Fin (n + 1)) (S : Set (Fin (n + 1) → ℝ)) (hS : MeasurableSet S)
    (hc : ∀ b, Set.Countable {x | Function.update b j x ∈ S}) : volume S = 0 := by
  have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) j).symm
  rw [← hmp.measure_preimage hS.nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_apply_symm ((MeasurableEquiv.measurable _) hS)]
  have : ∀ r : Fin n → ℝ, (volume : Measure ℝ) ((fun x => (x, r)) ⁻¹'
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) j).symm ⁻¹' S)) = 0 := by
    intro r
    refine Set.Countable.measure_zero ((hc (Fin.insertNth j 0 r)).mono fun x hx => ?_) _
    simp only [mem_preimage, MeasurableEquiv.piFinSuccAbove_symm_apply] at hx
    simp only [mem_ofPred_eq, Fin.update_insertNth]
    exact hx
  exact (lintegral_congr this).trans lintegral_zero

theorem ZQ_Lam_null (Q : Measure (Vec d × Vec d)) (ρ : Measure (Vec d)) [SFinite ρ]
    (hQ : Q ≪ ρ.prod volume) (j : Fin d) (A : Set ((Vec d × Vec d) × ℝ)) (hA : MeasurableSet A)
    (hc : ∀ c, Set.Countable {x | (c, x) ∈ A}) : ZQ_Lam Q j A = 0 := by
  rw [ZQ_Lam, Measure.map_apply (ZQ_measurable_CX j) hA]
  apply hQ
  rw [Measure.prod_apply (ZQ_measurable_CX j hA)]
  have h0 : ∀ a : Vec d, volume (Prod.mk a ⁻¹'
      ((fun q : Vec d × Vec d => ((q.1, truncBelow j q.2), q.2 j)) ⁻¹' A)) = 0 := by
    intro a
    cases d with
    | zero => exact j.elim0
    | succ n =>
      refine ZQ_null_section j _ (measurable_prodMk_left (ZQ_measurable_CX j hA)) fun b => ?_
      refine (hc (a, truncBelow j b)).mono fun x hx => ?_
      simp only [mem_ofPred_eq, mem_preimage, Function.update_self] at hx ⊢
      have : truncBelow j (Function.update b j x) = truncBelow j b := by
        ext i
        simp only [truncBelow]
        split_ifs with h
        · rw [Function.update_of_ne (ne_of_lt h)]
        · rfl
      rw [this] at hx
      exact hx
  exact (lintegral_congr h0).trans lintegral_zero

theorem ZQ_disc_null (Q : Measure (Vec d × Vec d)) (ρ : Measure (Vec d)) [SFinite ρ]
    (hQ : Q ≪ ρ.prod volume) (j : Fin d) (G : Vec d → Vec d → ℝ → ℝ) (hG : IsCondCDF Q j G) :
    ZQ_Lam Q j (ZQ_disc fun c : Vec d × Vec d => G c.1 c.2) = 0 :=
  ZQ_Lam_null Q ρ hQ j _ (ZQ_measurableSet_disc _ (fun c => hG.1 c.1 c.2) hG.2.2.1)
    (ZQ_disc_section_countable _ (fun c => (hG.1 c.1 c.2).1))

end Blocks

/-! ## The dyadic scheme -/

section Scheme

variable {d : ℕ}

/-- d.f. and measurability properties of a d.f. system on its valid range. -/
def ZQ_Good (N : ℕ) (S : CDFSystem d) : Prop :=
  (∀ j, (∀ x, ZQ_IsCDF (S.top j x)) ∧ ∀ t, Measurable fun c : Vec d × Vec d => S.top j c.2 t) ∧
  ∀ n, 1 ≤ n → n ≤ N → ∀ k, k < 2 ^ (N - n) → ∀ j,
    (∀ a x, ZQ_IsCDF (S.diff n k j a x)) ∧
      ∀ t, Measurable fun c : Vec d × Vec d => S.diff n k j c.1 c.2 t

theorem ZQ_good_of {N : ℕ} {P : Measure (Fin (2 ^ N) → Vec d)} {S : CDFSystem d}
    (h : IsCDFSystem N P S) : ZQ_Good N S :=
  ⟨fun j => ⟨fun x => (h.1 j).1 0 x, (h.1 j).2.2.1⟩,
    fun n h1 h2 k hk j => ⟨fun a x => (h.2 n h1 h2 k hk j).1 a x, (h.2 n h1 h2 k hk j).2.2.1⟩⟩

theorem ZQ_measurable_ros (G F : Fin d → Vec d → Vec d → ℝ → ℝ)
    (hG : ∀ j a x, ZQ_IsCDF (G j a x)) (hGm : ∀ j t, Measurable fun c : Vec d × Vec d => G j c.1 c.2 t)
    (hF : ∀ j a x, ZQ_IsCDF (F j a x)) (hFm : ∀ j t, Measurable fun c : Vec d × Vec d => F j c.1 c.2 t) :
    Measurable fun r : Vec d × Vec d × Vec d =>
      rosenblatt (fun j x => G j r.1 x) (fun j x => F j r.2.1 x) r.2.2 := by
  have e : (fun r : Vec d × Vec d × Vec d =>
      rosenblatt (fun j x => G j r.1 x) (fun j x => F j r.2.1 x) r.2.2) =
      (fun p : Vec d × Vec d => ZQ_rq (fun j => F j p.1) p.2 d) ∘
        (fun r : Vec d × Vec d × Vec d => (r.2.1, ZQ_W G (r.1, r.2.2))) := by
    funext r; exact ZQ_rosenblatt_eq G F r.1 r.2.1 r.2.2
  rw [e]
  exact (ZQ_measurable_rq F hF hFm d).comp ((measurable_fst.comp measurable_snd).prodMk
    ((ZQ_measurable_W G hG hGm).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))

theorem ZQ_measurable_schemeU {N : ℕ} {SG SF : CDFSystem d} (hSG : ZQ_Good N SG)
    (hSF : ZQ_Good N SF) {α : Type*} [MeasurableSpace α] (Y : α → ℕ → Vec d)
    (hY : ∀ i, Measurable fun a => Y a i) :
    ∀ s, s ≤ N → ∀ k, k < 2 ^ s → Measurable fun a => schemeU SG SF N (Y a) s k := by
  have hbs : ∀ m l, Measurable fun a => blockSum (Y a) m l := fun m l =>
    Finset.measurable_sum _ fun i _ => hY i
  have hbd : ∀ m l, Measurable fun a => blockDiff (Y a) m l := fun m l => (hbs _ _).sub (hbs _ _)
  intro s
  induction s with
  | zero =>
    intro _ k _
    simp only [schemeU]
    have := ZQ_measurable_ros (fun j _ x => SG.top j x) (fun j _ x => SF.top j x)
      (fun j _ x => (hSG.1 j).1 x) (fun j => (hSG.1 j).2) (fun j _ x => (hSF.1 j).1 x)
      (fun j => (hSF.1 j).2)
    have h0 : Measurable fun a => ((0 : Vec d), (0 : Vec d), blockSum (Y a) N 0) :=
      measurable_const.prodMk (measurable_const.prodMk (hbs N 0))
    exact this.comp h0
  | succ s ih =>
    intro hs k hk
    have hk2 : k / 2 < 2 ^ s := by rw [pow_succ] at hk; omega
    have hU := ih (by omega) (k / 2) hk2
    have hn1 : 1 ≤ N - s := by omega
    have hn2 : N - s ≤ N := by omega
    have hk3 : k / 2 < 2 ^ (N - (N - s)) := by rwa [show N - (N - s) = s by omega]
    have hR := ZQ_measurable_ros (SG.diff (N - s) (k / 2)) (SF.diff (N - s) (k / 2))
      (fun j => (hSG.2 _ hn1 hn2 _ hk3 j).1) (fun j => (hSG.2 _ hn1 hn2 _ hk3 j).2)
      (fun j => (hSF.2 _ hn1 hn2 _ hk3 j).1) (fun j => (hSF.2 _ hn1 hn2 _ hk3 j).2)
    have hR' : Measurable fun a => rosenblatt
        (fun j v => SG.diff (N - s) (k / 2) j (blockSum (Y a) (N - s) (k / 2)) v)
        (fun j x => SF.diff (N - s) (k / 2) j (schemeU SG SF N (Y a) s (k / 2)) x)
        (blockDiff (Y a) (N - s) (k / 2)) :=
      hR.comp ((hbs _ _).prodMk (hU.prodMk (hbd _ _)))
    simp only [schemeU]
    exact (measurable_const (a := (1 / 2 : ℝ))).smul (hU.add
      ((measurable_const (a := (if k % 2 = 0 then (1 : ℝ) else -1))).smul hR'))

/-- a sequence whose level-`(N-t)` block sums are `w`. -/
def ZQ_ins (N t : ℕ) (w : Fin (2 ^ t) → Vec d) : ℕ → Vec d := fun i =>
  if h : i % 2 ^ (N - t) = 0 ∧ i / 2 ^ (N - t) < 2 ^ t then w ⟨i / 2 ^ (N - t), h.2⟩ else 0

theorem ZQ_measurable_ins (N t i : ℕ) :
    Measurable fun w : Fin (2 ^ t) → Vec d => ZQ_ins N t w i := by
  unfold ZQ_ins
  split_ifs
  · exact measurable_pi_apply _
  · exact measurable_const

theorem ZQ_blockSum_ins (N t : ℕ) (w : Fin (2 ^ t) → Vec d) (k : Fin (2 ^ t)) :
    blockSum (ZQ_ins N t w) (N - t) k = w k := by
  unfold blockSum
  have hP0 : 0 < 2 ^ (N - t) := by positivity
  rw [Finset.sum_eq_single ((k : ℕ) * 2 ^ (N - t))]
  · unfold ZQ_ins
    have h1 : (k : ℕ) * 2 ^ (N - t) % 2 ^ (N - t) = 0 := Nat.mul_mod_left _ _
    have h2 : (k : ℕ) * 2 ^ (N - t) / 2 ^ (N - t) = k := Nat.mul_div_cancel _ hP0
    rw [dif_pos ⟨h1, by rw [h2]; exact k.2⟩]
    congr 1
    exact Fin.ext h2
  · intro i hi hne
    unfold ZQ_ins
    rw [dif_neg]
    rintro ⟨h1, -⟩
    simp only [Finset.mem_Ico] at hi
    have hd : i / 2 ^ (N - t) = k := Nat.div_eq_of_lt_le hi.1 hi.2
    have := Nat.div_add_mod i (2 ^ (N - t))
    rw [hd, h1, add_zero, mul_comm] at this
    exact hne this.symm
  · intro h
    exfalso; apply h
    simp only [Finset.mem_Ico, le_refl, true_and]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hP0

theorem ZQ_blockSum_split {x : ℕ → Vec d} (n k : ℕ) :
    blockSum x (n + 1) k = blockSum x n (2 * k) + blockSum x n (2 * k + 1) := by
  unfold blockSum
  have e1 : k * 2 ^ (n + 1) = 2 * k * 2 ^ n := by ring
  have e2 : (k + 1) * 2 ^ (n + 1) = (2 * k + 1 + 1) * 2 ^ n := by ring
  rw [e1, e2, Finset.sum_Ico_consecutive _ (Nat.mul_le_mul_right _ (by omega))
    (Nat.mul_le_mul_right _ (by omega))]

theorem ZQ_blockSum_lift (y : ℕ → Vec d) (n r k : ℕ) :
    blockSum y (n + r) k = ∑ i ∈ Finset.range (2 ^ r), blockSum y n (k * 2 ^ r + i) := by
  induction r generalizing k with
  | zero => simp
  | succ r ih =>
    rw [show n + (r + 1) = (n + r) + 1 by ring, ZQ_blockSum_split, ih, ih,
      show 2 ^ (r + 1) = 2 ^ r + 2 ^ r by ring, Finset.sum_range_add]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      congr 1; ring
    · refine Finset.sum_congr rfl fun i _ => ?_
      congr 1; ring

theorem ZQ_agree_lift {y y' : ℕ → Vec d} {n t : ℕ}
    (h : ∀ k < 2 ^ t, blockSum y n k = blockSum y' n k) {r : ℕ} (hr : r ≤ t) :
    ∀ k < 2 ^ (t - r), blockSum y (n + r) k = blockSum y' (n + r) k := by
  intro k hk
  rw [ZQ_blockSum_lift, ZQ_blockSum_lift]
  refine Finset.sum_congr rfl fun i hi => h _ ?_
  simp only [Finset.mem_range] at hi
  have e : 2 ^ t = 2 ^ (t - r) * 2 ^ r := by rw [← pow_add]; congr 1; omega
  rw [e]
  nlinarith

theorem ZQ_schemeU_dep {N t : ℕ} (SG SF : CDFSystem d) (ht : t ≤ N) {y y' : ℕ → Vec d}
    (h : ∀ k < 2 ^ t, blockSum y (N - t) k = blockSum y' (N - t) k) :
    ∀ s, s ≤ t → ∀ k < 2 ^ s, schemeU SG SF N y s k = schemeU SG SF N y' s k := by
  have L : ∀ r, r ≤ t → ∀ k < 2 ^ (t - r),
      blockSum y (N - t + r) k = blockSum y' (N - t + r) k :=
    fun r hr => ZQ_agree_lift h hr
  intro s
  induction s with
  | zero =>
    intro _ k _
    simp only [schemeU]
    have := L t le_rfl 0 (by simp)
    rw [show N - t + t = N by omega] at this
    rw [this]
  | succ s ih =>
    intro hs k hk
    have hk2 : k / 2 < 2 ^ s := by rw [pow_succ] at hk; omega
    have hU := ih (by omega) (k / 2) hk2
    have h1 := L (t - s) (by omega) (k / 2) (by rwa [show t - (t - s) = s by omega])
    rw [show N - t + (t - s) = N - s by omega] at h1
    have h2 : blockDiff y (N - s) (k / 2) = blockDiff y' (N - s) (k / 2) := by
      unfold blockDiff
      have hA := L (t - s - 1) (by omega) (2 * (k / 2))
        (by rw [show t - (t - s - 1) = s + 1 by omega, pow_succ]; omega)
      have hB := L (t - s - 1) (by omega) (2 * (k / 2) + 1)
        (by rw [show t - (t - s - 1) = s + 1 by omega, pow_succ]; omega)
      rw [show N - t + (t - s - 1) = N - s - 1 by omega] at hA hB
      rw [hA, hB]
    simp only [schemeU]
    rw [hU, h1, h2]

/-- the scheme at depth `t` as a function of the level-`(N-t)` block sums. -/
def ZQ_g (SG SF : CDFSystem d) (N t : ℕ) (w : Fin (2 ^ t) → Vec d) : Fin (2 ^ t) → Vec d :=
  fun k => schemeU SG SF N (ZQ_ins N t w) t k

theorem ZQ_g_spec (SG SF : CDFSystem d) {N t : ℕ} (ht : t ≤ N) (y : ℕ → Vec d) :
    (fun k : Fin (2 ^ t) => schemeU SG SF N y t k) =
      ZQ_g SG SF N t (fun k => blockSum y (N - t) k) := by
  funext k
  refine ZQ_schemeU_dep SG SF ht (fun k' hk' => ?_) t le_rfl k k.2
  exact (ZQ_blockSum_ins N t (fun k => blockSum y (N - t) ↑k) ⟨k', hk'⟩).symm

theorem ZQ_measurable_g {N t : ℕ} {SG SF : CDFSystem d} (hSG : ZQ_Good N SG) (hSF : ZQ_Good N SF)
    (ht : t ≤ N) : Measurable (ZQ_g SG SF N t) :=
  measurable_pi_iff.2 fun k =>
    ZQ_measurable_schemeU hSG hSF (fun w => ZQ_ins N t w) (ZQ_measurable_ins N t) t ht k k.2

/-- index of the parent block. -/
def ZQ_half {t : ℕ} (k : Fin (2 ^ (t + 1))) : Fin (2 ^ t) :=
  ⟨k / 2, Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact k.2)⟩

theorem ZQ_half_val {t : ℕ} (k : Fin (2 ^ (t + 1))) : (ZQ_half k : ℕ) = k / 2 := rfl

/-- (5.10): `U_{n-1,2k} = ½(U_{n,k} + Ũ_{n,k})`, `U_{n-1,2k+1} = ½(U_{n,k} - Ũ_{n,k})`. -/
def ZQ_split (t : ℕ) (p : Fin (2 ^ t) → Vec d × Vec d) : Fin (2 ^ (t + 1)) → Vec d := fun k =>
  (1 / 2 : ℝ) • ((p (ZQ_half k)).1 + (if (k : ℕ) % 2 = 0 then (1 : ℝ) else -1) • (p (ZQ_half k)).2)

theorem ZQ_measurable_split (t : ℕ) : Measurable (ZQ_split (d := d) t) :=
  measurable_pi_iff.2 fun k => by
    unfold ZQ_split
    exact (measurable_const (a := (1 / 2 : ℝ))).smul ((measurable_fst.comp (measurable_pi_apply _)).add
      ((measurable_const (a := (if (k : ℕ) % 2 = 0 then (1 : ℝ) else -1))).smul
        (measurable_snd.comp (measurable_pi_apply _))))

theorem ZQ_schemeU_succ (SG SF : CDFSystem d) (N : ℕ) (y : ℕ → Vec d) (t : ℕ)
    (k : Fin (2 ^ (t + 1))) :
    schemeU SG SF N y (t + 1) k = ZQ_split t (fun l : Fin (2 ^ t) => (schemeU SG SF N y t l,
      rosenblatt (fun j v => SG.diff (N - t) l j (blockSum y (N - t) l) v)
        (fun j x => SF.diff (N - t) l j (schemeU SG SF N y t l) x) (blockDiff y (N - t) l))) k :=
  rfl

theorem ZQ_bs_succ (x : ℕ → Vec d) {N t : ℕ} (ht : t + 1 ≤ N) (k : Fin (2 ^ (t + 1))) :
    blockSum x (N - (t + 1)) k =
      ZQ_split t (fun l : Fin (2 ^ t) => (blockSum x (N - t) l, blockDiff x (N - t) l)) k := by
  simp only [ZQ_split, ZQ_half_val]
  have hm : N - t = (N - (t + 1)) + 1 := by omega
  rw [hm]
  unfold blockDiff
  simp only [Nat.add_sub_cancel]
  rw [ZQ_blockSum_split]
  generalize N - (t + 1) = m
  obtain ⟨q, hq | hq⟩ := Nat.even_or_odd' (k : ℕ)
  · have h1 : (k : ℕ) / 2 = q := by omega
    have h2 : (k : ℕ) % 2 = 0 := by omega
    rw [h1, h2, hq]
    simp only [if_true, one_smul]
    ext i; simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]; ring
  · have h1 : (k : ℕ) / 2 = q := by omega
    have h2 : (k : ℕ) % 2 = 1 := by omega
    rw [h1, h2, hq]
    simp only [one_ne_zero, if_false, neg_smul, one_smul]
    ext i; simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul]; ring

/-- the invariant of the induction over the depth `t`: the scheme at depth `t` has the law of
the level-`(N-t)` block sums of the targets. -/
theorem ZQ_main (N : ℕ) (Fξ GY : ℕ → Measure (Vec d)) [∀ k, IsProbabilityMeasure (Fξ k)]
    [∀ k, IsProbabilityMeasure (GY k)] (hac : ∀ k, GY k ≪ volume) (SF SG : CDFSystem d)
    (hF : IsCDFSystem N (piLaws N Fξ) SF) (hG : IsCDFSystem N (piLaws N GY) SG) :
    ∀ t, t ≤ N → (piLaws N GY).map (fun y (k : Fin (2 ^ t)) => schemeU SG SF N (ext0 y) t k) =
      (piLaws N Fξ).map (fun x (k : Fin (2 ^ t)) => blockSum (ext0 x) (N - t) k) := by
  have hgG := ZQ_good_of hG
  have hgF := ZQ_good_of hF
  intro t
  induction t with
  | zero =>
    intro _
    let G0 : Fin d → Vec d → Vec d → ℝ → ℝ := fun j _ x => SG.top j x
    let F0 : Fin d → Vec d → Vec d → ℝ → ℝ := fun j _ x => SF.top j x
    have hS := ZQ_source (topLaw N (piLaws N GY)) G0 hG.1
      (fun j => ZQ_disc_null (topLaw N (piLaws N GY)) (Measure.dirac 0) (ZQ_topLaw_ac GY hac) j _
        (hG.1 j))
    have hT := ZQ_target (topLaw N (piLaws N Fξ)) F0 hF.1
    have hfst : ∀ (P : Measure (Fin (2 ^ N) → Vec d)) [IsProbabilityMeasure P],
        (topLaw N P).fst = Measure.dirac 0 := by
      intro P _
      unfold topLaw
      rw [Measure.fst_map_prodMk measurable_const (ZQ_measurable_blockSum _ _), Measure.map_const,
        measure_univ, one_smul]
    have hW := ZQ_measurable_W G0 (fun j _ x => (hgG.1 j).1 x) (fun j => (hgG.1 j).2)
    have hR := ZQ_measurable_rq F0 (fun j _ x => (hgF.1 j).1 x) (fun j => (hgF.1 j).2) d
    have hΨ : Measurable fun q : Vec d × Vec d => (q.1, ZQ_rq (fun j => F0 j q.1) (ZQ_W G0 q) d) :=
      measurable_fst.prodMk (hR.comp (measurable_fst.prodMk hW))
    have key : (topLaw N (piLaws N GY)).map
        (fun q => (q.1, ZQ_rq (fun j => F0 j q.1) (ZQ_W G0 q) d)) = topLaw N (piLaws N Fξ) := by
      have e : (fun q : Vec d × Vec d => (q.1, ZQ_rq (fun j => F0 j q.1) (ZQ_W G0 q) d)) =
          (fun p : Vec d × Vec d => (p.1, ZQ_rq (fun j => F0 j p.1) p.2 d)) ∘
            (fun q => (q.1, ZQ_W G0 q)) := rfl
      rw [e, ← Measure.map_map (measurable_fst.prodMk hR) (measurable_fst.prodMk hW), hS,
        hfst (piLaws N GY), ← hfst (piLaws N Fξ), hT]
    have hπ : Measurable fun (p : Vec d × Vec d) (_ : Fin (2 ^ 0)) => p.2 :=
      measurable_pi_iff.2 fun _ => measurable_snd
    have htop : ∀ (μ : ℕ → Measure (Vec d)), Measurable fun x : Fin (2 ^ N) → Vec d =>
        ((0 : Vec d), blockSum (ext0 x) N 0) :=
      fun _ => measurable_const.prodMk (ZQ_measurable_blockSum _ _)
    have e2 : (fun (y : Fin (2 ^ N) → Vec d) (k : Fin (2 ^ 0)) => schemeU SG SF N (ext0 y) 0 k) =
        (fun (p : Vec d × Vec d) (_ : Fin (2 ^ 0)) => p.2) ∘
          (fun q : Vec d × Vec d => (q.1, ZQ_rq (fun j => F0 j q.1) (ZQ_W G0 q) d)) ∘
            (fun y : Fin (2 ^ N) → Vec d => ((0 : Vec d), blockSum (ext0 y) N 0)) := by
      funext y k
      simp only [Function.comp_apply, schemeU]
      exact ZQ_rosenblatt_eq G0 F0 0 0 _
    have e3 : (fun (x : Fin (2 ^ N) → Vec d) (k : Fin (2 ^ 0)) => blockSum (ext0 x) (N - 0) k) =
        (fun (p : Vec d × Vec d) (_ : Fin (2 ^ 0)) => p.2) ∘
          (fun x : Fin (2 ^ N) → Vec d => ((0 : Vec d), blockSum (ext0 x) N 0)) := by
      funext x k
      have : (k : ℕ) = 0 := by have := k.2; simp only [pow_zero] at this; omega
      simp [this]
    rw [e2, e3, ← Measure.map_map hπ (hΨ.comp (htop GY)), ← Measure.map_map hΨ (htop GY),
      ← Measure.map_map hπ (htop Fξ)]
    exact congrArg (fun m => m.map fun (p : Vec d × Vec d) (_ : Fin (2 ^ 0)) => p.2) key
  | succ t ih =>
    intro ht
    have IH := ih (by omega)
    have hn1 : 1 ≤ N - t := by omega
    have hnN : N - t ≤ N := by omega
    have hNn : N - (N - t) = t := by omega
    have htN : t ≤ N := by omega
    have hk : ∀ k : Fin (2 ^ t), (k : ℕ) < 2 ^ (N - (N - t)) := fun k => by rw [hNn]; exact k.2
    have hWG : ∀ k : Fin (2 ^ t), Measurable (ZQ_W (SG.diff (N - t) k)) := fun k =>
      ZQ_measurable_W _ (fun j => (hgG.2 _ hn1 hnN k (hk k) j).1)
        (fun j => (hgG.2 _ hn1 hnN k (hk k) j).2)
    have hRF : ∀ k : Fin (2 ^ t), Measurable
        (fun p : Vec d × Vec d => ZQ_rq (fun j => SF.diff (N - t) k j p.1) p.2 d) := fun k =>
      ZQ_measurable_rq _ (fun j => (hgF.2 _ hn1 hnN k (hk k) j).1)
        (fun j => (hgF.2 _ hn1 hnN k (hk k) j).2) d
    have hS : ∀ k : Fin (2 ^ t), (pairLaw N (piLaws N GY) (N - t) k).map
        (fun q => (q.1, ZQ_W (SG.diff (N - t) k) q)) =
        (pairLaw N (piLaws N GY) (N - t) k).fst.prod (ZQ_U d) := fun k =>
      ZQ_source _ (SG.diff (N - t) k) (hG.2 _ hn1 hnN k (hk k))
        (fun j => ZQ_disc_null _ volume (ZQ_pairLaw_ac GY hac _ k hn1 (hk k) hnN) j _
          (hG.2 _ hn1 hnN k (hk k) j))
    have hT : ∀ k : Fin (2 ^ t), ((pairLaw N (piLaws N Fξ) (N - t) k).fst.prod (ZQ_U d)).map
        (fun p => (p.1, ZQ_rq (fun j => SF.diff (N - t) k j p.1) p.2 d)) =
        pairLaw N (piLaws N Fξ) (N - t) k := fun k =>
      ZQ_target _ (SF.diff (N - t) k) (hF.2 _ hn1 hnN k (hk k))
    have hg := ZQ_measurable_g hgG hgF htN
    have hbs : Measurable fun (y : Fin (2 ^ N) → Vec d) (k : Fin (2 ^ t)) =>
        blockSum (ext0 y) (N - t) k := measurable_pi_iff.2 fun k => ZQ_measurable_blockSum _ _
    have hgl : (Measure.pi fun k : Fin (2 ^ t) => (pairLaw N (piLaws N GY) (N - t) k).fst).map
        (ZQ_g SG SF N t) = Measure.pi fun k : Fin (2 ^ t) => (pairLaw N (piLaws N Fξ) (N - t) k).fst := by
      rw [← ZQ_sums_law GY ht, ← ZQ_sums_law Fξ ht, Measure.map_map hg hbs, ← IH]
      congr 1
      funext y
      exact (ZQ_g_spec SG SF htN (ext0 y)).symm
    have hMB := ZQ_multiblock (fun k : Fin (2 ^ t) => pairLaw N (piLaws N GY) (N - t) k)
      (fun k : Fin (2 ^ t) => pairLaw N (piLaws N Fξ) (N - t) k)
      (fun k : Fin (2 ^ t) => ZQ_W (SG.diff (N - t) k)) hWG hS
      (fun (k : Fin (2 ^ t)) (p : Vec d × Vec d) => ZQ_rq (fun j => SF.diff (N - t) k j p.1) p.2 d)
      hRF hT _ hg hgl
    have hfst : Measurable fun (p : Fin (2 ^ t) → Vec d × Vec d) (l : Fin (2 ^ t)) => (p l).1 :=
      measurable_pi_iff.2 fun l => measurable_fst.comp (measurable_pi_apply l)
    have hΦ : Measurable fun (p : Fin (2 ^ t) → Vec d × Vec d) (k : Fin (2 ^ t)) =>
        (ZQ_g SG SF N t (fun l => (p l).1) k,
          ZQ_rq (fun j => SF.diff (N - t) k j (ZQ_g SG SF N t (fun l => (p l).1) k))
            (ZQ_W (SG.diff (N - t) k) (p k)) d) := by
      refine measurable_pi_iff.2 fun k => ?_
      have h1 : Measurable fun p : Fin (2 ^ t) → Vec d × Vec d => ZQ_g SG SF N t (fun l => (p l).1) k :=
        (measurable_pi_apply k).comp (hg.comp hfst)
      exact h1.prodMk ((hRF k).comp (h1.prodMk ((hWG k).comp (measurable_pi_apply k))))
    have hpr : Measurable fun (y : Fin (2 ^ N) → Vec d) (k : Fin (2 ^ t)) =>
        (blockSum (ext0 y) (N - t) k, blockDiff (ext0 y) (N - t) k) :=
      measurable_pi_iff.2 fun k => (ZQ_measurable_blockSum _ _).prodMk (ZQ_measurable_blockDiff _ _)
    have eL : (fun (y : Fin (2 ^ N) → Vec d) (k : Fin (2 ^ (t + 1))) =>
        schemeU SG SF N (ext0 y) (t + 1) k) =
        ZQ_split t ∘ (fun (p : Fin (2 ^ t) → Vec d × Vec d) (k : Fin (2 ^ t)) =>
          (ZQ_g SG SF N t (fun l => (p l).1) k,
            ZQ_rq (fun j => SF.diff (N - t) k j (ZQ_g SG SF N t (fun l => (p l).1) k))
              (ZQ_W (SG.diff (N - t) k) (p k)) d)) ∘
          (fun (y : Fin (2 ^ N) → Vec d) (k : Fin (2 ^ t)) =>
            (blockSum (ext0 y) (N - t) k, blockDiff (ext0 y) (N - t) k)) := by
      funext y k'
      rw [ZQ_schemeU_succ]
      simp only [Function.comp_apply]
      congr 1
      funext l
      have hgk : ZQ_g SG SF N t (fun l => blockSum (ext0 y) (N - t) l) l =
          schemeU SG SF N (ext0 y) t l := (congrFun (ZQ_g_spec SG SF htN (ext0 y)) l).symm
      rw [hgk, ZQ_rosenblatt_eq]
    have eR : (fun (x : Fin (2 ^ N) → Vec d) (k : Fin (2 ^ (t + 1))) =>
        blockSum (ext0 x) (N - (t + 1)) k) =
        ZQ_split t ∘ (fun (y : Fin (2 ^ N) → Vec d) (k : Fin (2 ^ t)) =>
            (blockSum (ext0 y) (N - t) k, blockDiff (ext0 y) (N - t) k)) := by
      funext x k'
      exact ZQ_bs_succ (ext0 x) ht k'
    rw [eL, eR, ← Measure.map_map (ZQ_measurable_split t) (hΦ.comp hpr),
      ← Measure.map_map hΦ hpr, ZQ_pairs_law GY ht, hMB, ← ZQ_pairs_law Fξ ht,
      Measure.map_map (ZQ_measurable_split t) hpr]

end Scheme

/-! ## Claim 5.0 -/

/-- **Claim 5.0** (p. 68, "one can verify"; only referenced to KMT p.117, Sakhanenko pp.30–33,
Einmahl Thm 6): the dyadic Rosenblatt scheme produces independent `X_k` with `L(X_k) = L(ξ_k)`,
provided the `Y_k` are absolutely continuous and `SF`, `SG` are (any versions of) the
regular conditional d.f.s of the target and source block sums.

FAITHFULNESS NOTE: stated for the `X_k` (the joint law of all `U_{n,k}` then follows from
`eq_5_12`); the paper's standing assumption "laws in `A_d(cτ)`" is dropped (not needed). -/
theorem _root_.Zaitsev.claim_5_0 :
    ∀ (d N : ℕ) (Fξ GY : ℕ → Measure (Vec d)),
      (∀ k, IsProbabilityMeasure (Fξ k)) → (∀ k, IsProbabilityMeasure (GY k)) →
      (∀ k, GY k ≪ volume) →
      ∀ SF SG : CDFSystem d, IsCDFSystem N (piLaws N Fξ) SF → IsCDFSystem N (piLaws N GY) SG →
        (piLaws N GY).map (schemeMap SG SF N) = piLaws N Fξ := by
  intro d N Fξ GY hFp hGp hac SF SG hF hG
  have := ZQ_main N Fξ GY hac SF SG hF hG N le_rfl
  have e1 : schemeMap SG SF N = fun (y : Fin (2 ^ N) → Vec d) (k : Fin (2 ^ N)) =>
      schemeU SG SF N (ext0 y) N k := rfl
  have e2 : (fun (x : Fin (2 ^ N) → Vec d) (k : Fin (2 ^ N)) => blockSum (ext0 x) (N - N) k) =
      id := by
    funext x k
    simp [blockSum, ext0]
  rw [e1, this, e2, Measure.map_id]

end Zaitsev.Proved
