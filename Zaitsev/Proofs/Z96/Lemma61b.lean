import Zaitsev.Proofs.Z96.Lemma61

/-!
# Zaitsev (1996b), Lemma 6.1 = ESAIM Lemma 2.14: the analytic bounds (2.17)–(2.19)

Proves `L61_Analytic` and hence `Zaitsev.Z96.lemma214 : Imported.Lemma214`.
Helper names are prefixed `L61b_`.  See `Lemma61b_notes.md`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open Zaitsev.Proved

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Zaitsev.Z96

variable {d n : ℕ}

/-! ## Small general facts -/

theorem L61b_mono {τ σ : ℝ} {F : Measure (Vec n)} (hF : AF_Astar n τ 4 4 σ F) :
    AF_Astar n τ 2 2 σ F := by
  obtain ⟨hA, hσ, hlow, hb⟩ := hF
  have hτ := hA.1
  refine ⟨hA, hσ, hlow, fun h hh v => ?_⟩
  obtain ⟨b1, b2⟩ := hb h hh v
  have hsub : AF_region n τ 2 ⊆ AF_region n τ 4 := fun t ht => by
    simp only [AF_region, Set.mem_ofPred_eq] at ht ⊢
    have : 0 ≤ enorm2 t * τ * n :=
      mul_nonneg (mul_nonneg (ClassA_enorm2_nonneg t) hτ) (Nat.cast_nonneg n)
    nlinarith
  refine ⟨(lintegral_mono_set hsub).trans b1, (lintegral_mono_set hsub).trans (b2.trans ?_)⟩
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact div_le_div_of_nonneg_left (mul_nonneg (Real.sqrt_nonneg _) (GA_gaNorm_nonneg _))
    (by norm_num) (by norm_num)

theorem L61b_dens_add {μ : Measure (Vec n)} {p : Vec n → ℝ} (hp : IsContDensity μ p)
    (c : Vec n) : IsContDensity (μ.map (· + c)) (fun y => p (y - c)) := by
  refine ⟨hp.1.comp (continuous_sub_right c), fun y => hp.2.1 _, ?_⟩
  rw [hp.2.2]
  ext A hA
  have hmp := measurePreserving_add_right (volume : Measure (Vec n)) c
  have hf : Measurable fun y : Vec n => ENNReal.ofReal (p (y - c)) :=
    ENNReal.measurable_ofReal.comp (hp.1.comp (continuous_sub_right c)).measurable
  rw [Measure.map_apply (measurable_add_const c) hA,
    withDensity_apply _ (measurable_add_const c hA), withDensity_apply _ hA,
    ← hmp.setLIntegral_comp_preimage hA hf]
  simp

theorem L61b_meanV_marg (μ : Measure (Vec (d + 1))) :
    meanV (margInit μ) = Fin.init (meanV μ) := by
  funext i
  unfold margInit meanV
  rw [integral_map FB_init_meas.aemeasurable (continuous_apply i).aestronglyMeasurable]
  rfl

theorem L61b_covQuad_marg (μ : Measure (Vec (d + 1))) (t : Vec d) :
    covQuad (margInit μ) t = covQuad μ (Fin.snoc (α := fun _ => ℝ) t 0) := by
  unfold covQuad margInit
  simp only [FB_dot_snoc]
  rw [integral_map FB_init_meas.aemeasurable (ClassA_dot_cont t).aestronglyMeasurable,
    integral_map (f := fun x : Vec d => (dot t x - ∫ y, dot t (Fin.init y) ∂μ) ^ 2)
      FB_init_meas.aemeasurable
      (((ClassA_dot_cont t).sub continuous_const).pow 2).aestronglyMeasurable]

theorem L61b_qinv_smul {Q : Vec n → ℝ} (hQ : IsPDQuad Q) (c : ℝ) (x : Vec n) :
    gaQInv Q (c • x) = c ^ 2 * gaQInv Q x := by
  obtain ⟨D, hD, hQD⟩ := hQ
  have : Q = gaQF D := funext hQD
  subst this
  rw [GA_qinv_eq hD, GA_qinv_eq hD, GA_qf_hom]

theorem L61b_vol0 : (volume : Measure (Vec 0)) = Measure.dirac 0 := by
  rw [volume_pi]; exact Measure.pi_of_empty _ 0

theorem L61b_gaNorm0 (Q : Vec 0 → ℝ) : gaNorm Q = Real.exp (-Q 0 / 2) := by
  unfold gaNorm
  rw [L61b_vol0, integral_dirac]; simp

theorem L61b_dens0 {μ : Measure (Vec 0)} [IsProbabilityMeasure μ] {p : Vec 0 → ℝ}
    (hp : IsContDensity μ p) (x : Vec 0) : p x = 1 := by
  have h1 := measure_univ (μ := μ)
  rw [hp.2.2, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, L61b_vol0,
    lintegral_dirac] at h1
  have hx : x = 0 := Subsingleton.elim _ _
  subst hx
  have := hp.2.1 0
  rw [ENNReal.ofReal_eq_one] at h1
  exact h1

theorem L61b_phiS {σ : ℝ} (hσ : 0 < σ) (w : ℝ) :
    phiS σ w = (√(2 * Real.pi) * σ)⁻¹ * Real.exp (-(w ^ 2 / (2 * σ ^ 2))) := by
  have e : (((σ ^ 2).toNNReal : NNReal) : ℝ) = σ ^ 2 := Real.coe_toNNReal _ (sq_nonneg σ)
  have e2 : √(2 * Real.pi * σ ^ 2) = √(2 * Real.pi) * σ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
  simp only [phiS, gaussianPDFReal, e, e2, sub_zero]
  congr 2
  ring

/-! ## Lemma 2.1 for a conjugate law at an arbitrary point (sup bound) -/

/-- as `L41_tilt`, but at an arbitrary point `x`: `|p'(x) − G(D(h)) e^{−⟨D(h)⁻¹(x−m),(x−m)⟩/2}|
≤ 56 x₀ G(D(h))`; in particular `p' ≤ (1 + 56 x₀) G(D(h))`. -/
theorem L61b_tiltx {τ σ : ℝ} {F : Measure (Vec n)} (hF : AF_Astar n τ 2 2 σ F) (hd : 0 < n)
    (hτ : 0 < τ) (hsmall : 200 * (τ * n * √n) ≤ σ) (h : Vec n)
    (hh : enorm2 h * τ ≤ 1 / 10) (hdh : n * (enorm2 h * τ) ≤ 1)
    {p' : Vec n → ℝ} (hp' : IsContDensity (conj F h) p') (x : Vec n) :
    0 < gaNorm (covQuad (conj F h)) ∧
    |p' x - gaNorm (covQuad (conj F h)) *
        Real.exp (-gaQInv (covQuad (conj F h)) (x - meanV (conj F h)) / 2)| ≤
      56 * (τ * n * √n / σ) * gaNorm (covQuad (conj F h)) ∧
    p' x ≤ (1 + 56 * (τ * n * √n / σ)) * gaNorm (covQuad (conj F h)) := by
  have hC := AF_conj hF (by norm_num) h (by linarith) hdh
  have e2 : (2 : ℝ) / 2 = 1 := by norm_num
  rw [e2] at hC
  obtain ⟨hA', hσ', hlow', hb'⟩ := hC
  obtain ⟨hA, hσ, hlow, -⟩ := hF
  have hε0 : 0 ≤ enorm2 h * τ := mul_nonneg (ClassA_enorm2_nonneg h) hτ.le
  set F' := conj F h with hF'
  set σ' := √(1 - enorm2 h * τ) * σ with hσ'def
  have : IsProbabilityMeasure F' := hA'.2.1
  have hdpos : (0 : ℝ) < n := Nat.cast_pos.mpr hd
  have hd1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hd
  have hsd : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.mpr hd1
  have hσ'ge : 9 / 10 * σ ≤ σ' := by
    have : 9 / 10 ≤ √(1 - enorm2 h * τ) := Real.le_sqrt_of_sq_le (by nlinarith)
    rw [hσ'def]; nlinarith
  have hreg : AF_region n (2 * τ) 1 = LC_T2 n (2 * τ) 1 := by
    ext t; simp only [AF_region, LC_T2, Set.mem_ofPred_eq, one_mul]
  obtain ⟨b1, b2⟩ := hb' 0 (by simp [enorm2]) x
  rw [ClassA_conj_zero, hreg] at b1 b2
  have hQ'PD : IsPDQuad (covQuad F') := LC_isPDQuad hA' hσ' hlow'
  have hG'pos : 0 < gaNorm (covQuad F') := GA_gaNorm_pos hQ'PD
  set G' := gaNorm (covQuad F') with hG'
  have hmeas : AEStronglyMeasurable (charFunV F') := (L41_charFunV_cont F').aestronglyMeasurable
  have hi : Integrable (charFunV F') :=
    LC_integrable_of_tail (by positivity) hd hmeas (fun t _ => L41_norm_charFunV_le F' t)
      (b1.trans_lt ENNReal.ofReal_lt_top)
  have hx0 : τ * n * √n / σ ≤ 1 / 200 := by rw [div_le_iff₀ hσ]; linarith
  have hx00 : 0 ≤ τ * n * √n / σ := by positivity
  have hy_le : 2 * τ * n * √n / σ' ≤ 20 / 9 * (τ * n * √n / σ) := by
    calc 2 * τ * n * √n / σ' ≤ 2 * τ * n * √n / (9 / 10 * σ) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hσ'ge
      _ = 20 / 9 * (τ * n * √n / σ) := by field_simp; ring
  have hy0 : 0 ≤ 2 * τ * n * √n / σ' := by positivity
  have hy_small : 2 * τ * n * √n / σ' ≤ 1 / 2 := by linarith
  have ht1 := LC_tail_of_lintegral (by positivity) hmeas b1
  have hL := LC_lemma_2_1 hA' hd (by positivity) hσ' one_pos le_rfl hlow' hi ht1 hy_small hp' x
  have hB : (2 * τ) ^ 2 * (n : ℝ) ^ 2 / σ' ^ 2 ≤ 2 * τ * n * √n / σ' := by
    have h1 : (2 * τ) ^ 2 * (n : ℝ) ^ 2 / σ' ^ 2 = (2 * τ * n / σ') ^ 2 := by ring
    have h2 : 2 * τ * n / σ' ≤ 2 * τ * n * √n / σ' :=
      div_le_div_of_nonneg_right (by nlinarith [mul_pos hτ hdpos]) hσ'.le
    have h3 : 0 ≤ 2 * τ * n / σ' := by positivity
    rw [h1]; nlinarith
  have hfin : |p' x - G' * Real.exp (-gaQInv (covQuad F') (x - meanV F') / 2)| ≤
      56 * (τ * n * √n / σ) * G' := by
    refine hL.trans ?_
    have := mul_le_mul_of_nonneg_right hB hG'pos.le
    nlinarith [mul_le_mul_of_nonneg_right hy_le hG'pos.le, mul_nonneg hx00 hG'pos.le]
  refine ⟨hG'pos, hfin, ?_⟩
  have hq0 : 0 ≤ gaQInv (covQuad F') (x - meanV F') :=
    Sd_dualSq_nonneg F' (x - meanV F') hσ' hlow'
  have he : Real.exp (-gaQInv (covQuad F') (x - meanV F') / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  have := (abs_le.mp hfin).2
  nlinarith [mul_le_mul_of_nonneg_left he hG'pos.le]

/-! ## The denominator `p'(x')` (6.17) -/

theorem L61b_den {τ σ : ℝ} {F : Measure (Vec (d + 1))} (hH : Hyp214 d τ σ F) (x' : Vec d)
    (hx : 24 / 5 * τ * enorm2 x' ≤ σ ^ 2) (hsmall : 200 * (τ * d * √d) ≤ σ)
    (hh : enorm2 (hPrime τ F x') * τ ≤ 1 / 10) (hdh : d * (enorm2 (hPrime τ F x') * τ) ≤ 1)
    {q : Vec d → ℝ} (hq : IsContDensity (conj (margInit F) (hPrime τ F x')) q) :
    0 < gaNorm (covQuad (conj (margInit F) (hPrime τ F x'))) ∧
    |q x' - gaNorm (covQuad (conj (margInit F) (hPrime τ F x')))| ≤
      56 * (τ * d * √d / σ) * gaNorm (covQuad (conj (margInit F) (hPrime τ F x'))) := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    obtain ⟨hAF, -⟩ := L61_hyp_astar hH
    obtain ⟨⟨hsp, -⟩, -⟩ := L61_hPrime hH x' hx
    have hP := hAF.1.2.1
    have hmP : IsProbabilityMeasure (margInit F) := (Measure.isProbabilityMeasure_map_iff FB_init_meas.aemeasurable).mpr hP
    have hcP : IsProbabilityMeasure (conj (margInit F) (hPrime τ F x')) := by
      have : enorm2 (hPrime τ F x') = 0 := L61_enorm2_vec0 _
      unfold conj
      refine isProbabilityMeasure_tilted ?_
      have e : (fun x : Vec 0 => Real.exp (dot (hPrime τ F x') x)) = fun _ => 1 := by
        funext x; simp [dot]
      rw [e]; exact integrable_const _
    rw [L61b_dens0 hq x', L61b_gaNorm0, ClassC_covQuad_zero]
    simp
  · obtain ⟨⟨-, hmean⟩, -⟩ := L61_hPrime hH x' hx
    have := L41_tilt (L61b_mono (L61_hyp_marg hH hd).1) hd hH.1 hsmall _ x' hh hdh hmean hq
    exact ⟨this.1, this.2.1⟩

/-! ## The Gaussian normaliser ratio: a Schur-complement identity -/

theorem L61b_qf_snoc (D : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (hT : D.transpose = D)
    (t : Vec d) (s : ℝ) :
    gaQF D (Fin.snoc (α := fun _ => ℝ) t s) =
      gaQF (D.submatrix Fin.castSucc Fin.castSucc) t +
        2 * s * dot (fun i => D (Fin.castSucc i) (Fin.last d)) t +
        D (Fin.last d) (Fin.last d) * s ^ 2 := by
  have hs : ∀ j, D (Fin.last d) (Fin.castSucc j) = D (Fin.castSucc j) (Fin.last d) := fun j => by
    have := congrFun (congrFun hT (Fin.castSucc j)) (Fin.last d)
    simpa [Matrix.transpose_apply] using this
  simp only [gaQF, dot, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
    Fin.snoc_last, Matrix.submatrix_apply, hs]
  simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  have : ∀ i : Fin d, D (Fin.castSucc i) (Fin.last d) * s * t i =
      s * (D (Fin.castSucc i) (Fin.last d) * t i) := fun i => by ring
  simp only [this, ← Finset.mul_sum]
  rw [← Finset.sum_mul]
  ring

theorem L61b_qf_shift {D : Matrix (Fin d) (Fin d) ℝ} (hT : D.transpose = D) (t u : Vec d)
    (s : ℝ) : gaQF D (t + s • u) = gaQF D t + 2 * s * dot (D.mulVec u) t + s ^ 2 * gaQF D u := by
  have h1 := GA_dot_mulVec_symm hT u t
  simp only [gaQF, Matrix.mulVec_add, Matrix.mulVec_smul] at h1 ⊢
  simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_add,
    Finset.sum_add_distrib] at h1 ⊢
  have e1 : ∑ i, D.mulVec t i * (s * u i) = s * ∑ i, D.mulVec t i * u i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, s * D.mulVec u i * t i = s * ∑ i, D.mulVec u i * t i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have e3 : ∑ i, s * D.mulVec u i * (s * u i) = s ^ 2 * ∑ i, D.mulVec u i * u i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∑ i, D.mulVec t i * u i = ∑ i, D.mulVec u i * t i := by
    rw [h1]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1, e2, e3, h2]; ring

/-- **Schur complement for `gaNorm`**: with `Q'(t') = Q(t', 0)` and `κ = ⟨D⁻¹e,e⟩`,
`G_{d+1}(Q) = G_d(Q') · κ^{1/2} / √(2π)`. -/
theorem L61b_schur {Q : Vec (d + 1) → ℝ} (hQ : IsPDQuad Q) (hpos : ∀ x, x ≠ 0 → 0 < Q x) :
    0 < gaQInv Q (Pi.single (Fin.last d) 1) ∧
    gaNorm Q = gaNorm (fun t : Vec d => Q (Fin.snoc (α := fun _ => ℝ) t 0)) *
      (√(gaQInv Q (Pi.single (Fin.last d) 1)) / √(2 * Real.pi)) := by
  obtain ⟨D, hD, hQD⟩ := hQ
  have hT : D.transpose = D := by
    have := hD.isHermitian
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  set D' := D.submatrix (Fin.castSucc : Fin d → Fin (d + 1)) Fin.castSucc with hD'
  have hT' : D'.transpose = D' := by rw [hD', Matrix.transpose_submatrix, hT]
  have hU : IsUnit D'.det :=
    (Matrix.isUnit_iff_isUnit_det D').mp (hD.submatrix (Fin.castSucc_injective d)).isUnit
  set b : Vec d := fun i => D (Fin.castSucc i) (Fin.last d) with hb
  set u : Vec d := D'⁻¹.mulVec b with hu
  have hDu : D'.mulVec u = b := by
    rw [hu, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hU, Matrix.one_mulVec]
  set m : ℝ := D (Fin.last d) (Fin.last d) - dot b u with hm
  set Q' : Vec d → ℝ := fun t => Q (Fin.snoc (α := fun _ => ℝ) t 0) with hQ'
  have hQ'D : ∀ t, Q' t = gaQF D' t := fun t => by
    simp only [hQ', hQD, L61b_qf_snoc D hT]; ring
  have hsymm : dot b u = gaQF D' u := by
    rw [gaQF, hDu, GA_dot_comm]
  have key : ∀ t s, Q (Fin.snoc (α := fun _ => ℝ) t s) = Q' (t + s • u) + m * s ^ 2 := by
    intro t s
    rw [hQD, L61b_qf_snoc D hT, hQ'D, L61b_qf_shift hT', hDu, hm, hsymm]; ring
  have hQ'0 : Q' 0 = 0 := by rw [hQ'D]; simp [gaQF, dot]
  have hmpos : 0 < m := by
    have hne : (Fin.snoc (α := fun _ => ℝ) (-u) 1 : Vec (d + 1)) ≠ 0 := by
      intro h0
      have := congrFun h0 (Fin.last d)
      simp at this
    have := hpos _ hne
    rw [key] at this
    simpa [hQ'0] using this
  have hsplit : ∀ x : Vec (d + 1), Q x = Q' (Fin.init x + x (Fin.last d) • u) +
      m * x (Fin.last d) ^ 2 := fun x => by
    have := key (Fin.init x) (x (Fin.last d))
    rwa [Fin.snoc_init_self] at this
  -- κ = 1/m
  have hkap : gaQInv Q (Pi.single (Fin.last d) 1) = m⁻¹ := by
    have hdot : ∀ v : Vec (d + 1), dot v (Pi.single (Fin.last d) 1) = v (Fin.last d) := by
      intro v; simp [dot, Pi.single_apply]
    have hQ'nn : ∀ t, 0 ≤ Q' t := fun t => by
      by_cases ht : t = 0
      · rw [ht, hQ'0]
      · have hne : (Fin.snoc (α := fun _ => ℝ) t 0 : Vec (d + 1)) ≠ 0 := by
          intro h0; apply ht; funext i
          have := congrFun h0 (Fin.castSucc i); simpa using this
        exact (hpos _ hne).le
    have hup : ∀ v : Vec (d + 1), 2 * dot v (Pi.single (Fin.last d) 1) - Q v ≤ m⁻¹ := by
      intro v
      rw [hdot, hsplit]
      have := hQ'nn (Fin.init v + v (Fin.last d) • u)
      have h2 : 2 * v (Fin.last d) - m * v (Fin.last d) ^ 2 ≤ m⁻¹ := by
        rw [← sub_nonneg]
        have : m⁻¹ - (2 * v (Fin.last d) - m * v (Fin.last d) ^ 2) =
            m * (v (Fin.last d) - m⁻¹) ^ 2 := by field_simp; ring
        rw [this]; positivity
      linarith
    unfold gaQInv
    apply le_antisymm (ciSup_le hup)
    refine le_ciSup_of_le ⟨m⁻¹, by rintro _ ⟨v, rfl⟩; exact hup v⟩
      (Fin.snoc (α := fun _ => ℝ) (-(m⁻¹ • u)) m⁻¹) ?_
    rw [hdot, key]
    simp only [Fin.snoc_last, neg_add_cancel, hQ'0]
    field_simp; ring_nf; rfl
  refine ⟨by rw [hkap]; exact inv_pos.mpr hmpos, ?_⟩
  -- the integral
  have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) (Fin.last d)
  set g : ℝ × Vec d → ℝ := fun p => Real.exp (-(m * p.1 ^ 2) / 2) *
    Real.exp (-Q' (p.2 + p.1 • u) / 2) with hg
  have hge : ∀ x : Vec (d + 1), g (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last d) x) =
      Real.exp (-Q x / 2) := fun x => by
    rw [GA_piFinSuccAbove_last, hg, hsplit]
    beta_reduce
    rw [← Real.exp_add]; congr 1; ring
  have hint : Integrable g (volume.prod volume) := by
    have := (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _) (g := g)).mp
    refine this ?_
    have e : g ∘ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) (Fin.last d)) =
        fun x => Real.exp (-Q x / 2) := funext hge
    rw [e]; exact GA_integrable ⟨D, hD, hQD⟩
  have hI : ∫ x : Vec (d + 1), Real.exp (-Q x / 2) =
      √(2 * Real.pi / m) * ∫ t : Vec d, Real.exp (-Q' t / 2) := by
    have h1 := hmp.integral_comp' (g := g)
    simp only [hge] at h1
    rw [h1]
    erw [integral_prod g hint]
    have h2 : ∀ s : ℝ, ∫ t : Vec d, g (s, t) =
        Real.exp (-(m * s ^ 2) / 2) * ∫ t : Vec d, Real.exp (-Q' t / 2) := by
      intro s
      simp only [hg]
      rw [integral_const_mul]
      exact congrArg _ (integral_add_right_eq_self (fun t => Real.exp (-Q' t / 2)) (s • u))
    simp_rw [h2]
    rw [integral_mul_const, GA_int_1d hmpos]
  unfold gaNorm
  rw [hI, hkap]
  have hr : (0 : ℝ) < √(2 * Real.pi) := by positivity
  have hr2 : √(2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
  have hs : √(2 * Real.pi / m) = √(2 * Real.pi) * √(m⁻¹) := by
    rw [div_eq_mul_inv, Real.sqrt_mul (by positivity)]
  rw [hs, pow_succ, ← hr2]
  field_simp
  rw [Real.sqrt_sq hr.le]

/-! ## G11: the marginal of a continuous density with a uniform tail is continuous -/

theorem L61b_exp_abs_le {l : ℝ} (hl : 0 < l) (y : ℝ) :
    Real.exp (-(l * |y|)) ≤ (1 + 2 / l ^ 2) * (1 + y ^ 2)⁻¹ := by
  have h1 := Real.quadratic_le_exp_of_nonneg (mul_nonneg hl.le (abs_nonneg y))
  have hy : (l * |y|) ^ 2 = l ^ 2 * y ^ 2 := by rw [mul_pow, sq_abs]
  have hE : 0 < Real.exp (l * |y|) := Real.exp_pos _
  rw [Real.exp_neg, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hE (by positivity)]
  have hl2 : 0 < l ^ 2 := by positivity
  have : 1 + y ^ 2 ≤ (1 + 2 / l ^ 2) * (1 + l ^ 2 * y ^ 2 / 2) := by
    have e : (1 + 2 / l ^ 2) * (1 + l ^ 2 * y ^ 2 / 2) = 1 + y ^ 2 + 2 / l ^ 2 + l ^ 2 * y ^ 2 / 2 := by
      field_simp; ring
    rw [e]; have : 0 ≤ 2 / l ^ 2 := by positivity
    nlinarith [sq_nonneg (l * y)]
  have h2 : 1 + l ^ 2 * y ^ 2 / 2 ≤ Real.exp (l * |y|) := by
    nlinarith [mul_nonneg hl.le (abs_nonneg y)]
  nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ 1 + 2 / l ^ 2)]

theorem L61b_marg_dens {μ : Measure (Vec (d + 1))} {q : Vec (d + 1) → ℝ}
    (hq : IsContDensity μ q) {K : ℝ}
    (hK : ∀ x : Vec (d + 1), q x ≤ K * (1 + x (Fin.last d) ^ 2)⁻¹) :
    IsContDensity (margInit μ) (margDens q) := by
  have hbint : Integrable (fun w : ℝ => K * (1 + w ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul K
  have hsc : ∀ x' : Vec d, Continuous fun w : ℝ => q (Fin.snoc (α := fun _ => ℝ) x' w) :=
    fun x' => hq.1.comp (Continuous.finSnoc (A := fun _ => ℝ) continuous_const continuous_id)
  have hdom : ∀ x' : Vec d, ∀ w : ℝ, ‖q (Fin.snoc (α := fun _ => ℝ) x' w)‖ ≤ K * (1 + w ^ 2)⁻¹ := by
    intro x' w
    rw [Real.norm_eq_abs, abs_of_nonneg (hq.2.1 _)]
    have := hK (Fin.snoc (α := fun _ => ℝ) x' w)
    rwa [Fin.snoc_last] at this
  have hint : ∀ x' : Vec d, Integrable fun w : ℝ => q (Fin.snoc (α := fun _ => ℝ) x' w) :=
    fun x' => hbint.mono' (hsc x').aestronglyMeasurable (Eventually.of_forall (hdom x'))
  refine ⟨?_, fun x' => integral_nonneg fun w => hq.2.1 _, ?_⟩
  · exact continuous_of_dominated (fun x' => (hsc x').aestronglyMeasurable)
      (fun x' => Eventually.of_forall (hdom x')) hbint
      (Eventually.of_forall fun w => hq.1.comp (Continuous.finSnoc (A := fun _ => ℝ) continuous_id continuous_const))
  · ext A hA
    have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) (Fin.last d)
    rw [margInit, hq.2.2, Measure.map_apply FB_init_meas hA,
      withDensity_apply _ (FB_init_meas hA), withDensity_apply _ hA,
      ← lintegral_indicator (FB_init_meas hA), ← lintegral_indicator hA]
    set G : ℝ × Vec d → ENNReal := (Prod.snd ⁻¹' A).indicator
      (fun p => ENNReal.ofReal (q (Fin.snoc (α := fun _ => ℝ) p.2 p.1))) with hG
    have hGm : Measurable G :=
      (ENNReal.measurable_ofReal.comp
        (hq.1.comp (Continuous.finSnoc (A := fun _ => ℝ) continuous_snd continuous_fst)).measurable).indicator
        (measurable_snd hA)
    have hGe : ∀ x : Vec (d + 1), G (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last d) x) =
        (Fin.init ⁻¹' A).indicator (fun x => ENNReal.ofReal (q x)) x := by
      intro x
      rw [GA_piFinSuccAbove_last, hG]
      by_cases hx : Fin.init x ∈ A
      · rw [Set.indicator_of_mem (show (x (Fin.last d), Fin.init x) ∈ Prod.snd ⁻¹' A from hx),
          Set.indicator_of_mem (show x ∈ Fin.init ⁻¹' A from hx)]
        simp only [Fin.snoc_init_self]
      · rw [Set.indicator_of_notMem (show (x (Fin.last d), Fin.init x) ∉ Prod.snd ⁻¹' A from hx),
          Set.indicator_of_notMem (show x ∉ Fin.init ⁻¹' A from hx)]
    calc ∫⁻ x, (Fin.init ⁻¹' A).indicator (fun x => ENNReal.ofReal (q x)) x
        = ∫⁻ x, G (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last d) x) :=
          lintegral_congr fun x => (hGe x).symm
      _ = ∫⁻ p, G p := hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _) G
      _ = ∫⁻ t, ∫⁻ s, G (s, t) := by
          rw [Measure.volume_eq_prod]; exact lintegral_prod_symm G hGm.aemeasurable
      _ = ∫⁻ t, A.indicator (fun t => ENNReal.ofReal (margDens q t)) t := by
          refine lintegral_congr fun t => ?_
          by_cases ht : t ∈ A
          · simp only [hG, Set.indicator, Set.mem_preimage, ht, ite_true]
            unfold margDens
            exact (ofReal_integral_eq_lintegral_ofReal (hint t)
              (Eventually.of_forall fun s => hq.2.1 _)).symm
          · simp [hG, Set.indicator, ht]

/-! ## Tilting in the last coordinate -/

/-- `p̄ = e^{⟨h,·⟩}p/Z(h)` is bounded by `M (Z(h₁)/Z(h)) e^{-λ x_last}` where `h₁ = h + λ e`
and `M` bounds the density of `F̄(h₁)`. -/
theorem L61b_tilt_le {F : Measure (Vec (d + 1))} {p : Vec (d + 1) → ℝ} (hp : IsContDensity F p)
    (h : Vec (d + 1)) (l M : ℝ)
    (hM : ∀ x, Real.exp (dot (h + l • Pi.single (Fin.last d) 1) x) * p x /
      (∫ y, Real.exp (dot (h + l • Pi.single (Fin.last d) 1) y) ∂F) ≤ M)
    (hZ : 0 < ∫ y, Real.exp (dot h y) ∂F)
    (hZ1 : 0 < ∫ y, Real.exp (dot (h + l • Pi.single (Fin.last d) 1) y) ∂F) (x : Vec (d + 1)) :
    Real.exp (dot h x) * p x / (∫ y, Real.exp (dot h y) ∂F) ≤
      M * ((∫ y, Real.exp (dot (h + l • Pi.single (Fin.last d) 1) y) ∂F) /
        (∫ y, Real.exp (dot h y) ∂F)) * Real.exp (-(l * x (Fin.last d))) := by
  set Z := ∫ y, Real.exp (dot h y) ∂F
  set Z1 := ∫ y, Real.exp (dot (h + l • Pi.single (Fin.last d) 1) y) ∂F
  have hdot : dot (h + l • Pi.single (Fin.last d) 1) x = dot h x + l * x (Fin.last d) := by
    simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
    congr 1
    simp [Pi.single_apply]
  have e : Real.exp (dot h x) * p x / Z =
      (Real.exp (dot (h + l • Pi.single (Fin.last d) 1) x) * p x / Z1) * (Z1 / Z) *
        Real.exp (-(l * x (Fin.last d))) := by
    rw [hdot, Real.exp_add, Real.exp_neg]
    field_simp
  rw [e]
  have h0 : 0 ≤ (Z1 / Z) * Real.exp (-(l * x (Fin.last d))) := by positivity
  have := mul_le_mul_of_nonneg_right (hM x) h0
  linarith [show Real.exp (dot (h + l • Pi.single (Fin.last d) 1) x) * p x / Z1 * (Z1 / Z) *
      Real.exp (-(l * x (Fin.last d))) =
      Real.exp (dot (h + l • Pi.single (Fin.last d) 1) x) * p x / Z1 *
      ((Z1 / Z) * Real.exp (-(l * x (Fin.last d)))) by ring,
    show M * (Z1 / Z) * Real.exp (-(l * x (Fin.last d))) =
      M * ((Z1 / Z) * Real.exp (-(l * x (Fin.last d)))) by ring]

theorem L61b_enorm2_single (l : ℝ) :
    enorm2 (l • (Pi.single (Fin.last d) 1 : Vec (d + 1))) = |l| := by
  unfold enorm2
  have : ∑ i : Fin (d + 1), (l • (Pi.single (Fin.last d) 1 : Vec (d + 1))) i ^ 2 = l ^ 2 := by
    simp [Pi.single_apply]
  rw [this, Real.sqrt_sq_eq_abs]

theorem L61b_dot_single (h x : Vec (d + 1)) (l : ℝ) :
    dot (h + l • Pi.single (Fin.last d) 1) x = dot h x + l * x (Fin.last d) := by
  simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
  congr 1
  simp [Pi.single_apply]

/-- the normaliser ratio `Z(h + λe)/Z(h) = E e^{λ ξ̄_last}` is at most
`e^{λ E ξ̄_last} e^{(2/3) ⟨D(h) λe, λe⟩}` (by (2.5) for the centred conjugate). -/
theorem L61b_Zratio {τ : ℝ} {F : Measure (Vec (d + 1))} (hF : ClassA (d + 1) τ F)
    (h : Vec (d + 1)) (hh : enorm2 h * τ ≤ 1 / 2) (l : ℝ) (hl : |l| * (2 * τ) ≤ 1 / 2) :
    (∫ y, Real.exp (dot (h + l • Pi.single (Fin.last d) 1) y) ∂F) /
        (∫ y, Real.exp (dot h y) ∂F) ≤
      Real.exp (l * meanV (conj F h) (Fin.last d)) *
        Real.exp (2 / 3 * covQuad (conj F h) (l • Pi.single (Fin.last d) 1)) := by
  have hA2 := ClassA_conj_mem hF h hh
  have hP : IsProbabilityMeasure (conj F h) := hA2.2.1
  set F' := conj F h with hF'
  set m := meanV F' with hm
  set e : Vec (d + 1) := Pi.single (Fin.last d) 1 with he
  have hS := FB_classA_add_const hA2 (-m)
  have hmean := LC_centre_meanZero hA2
  have hsm : enorm2 (l • e) * (2 * τ) < 1 := by rw [L61b_enorm2_single]; linarith
  obtain ⟨-, hlog, -⟩ := Zaitsev.lemma_2_4 (d + 1) (2 * τ) _ (l • e) hS hmean hsm
  rw [LC_covQuad_add_const hA2] at hlog
  set c := covQuad F' (l • e)
  have hc0 : 0 ≤ c := ClassA_covQuad_nonneg _ _
  -- E* in terms of F'
  have hE : ∫ y, Real.exp (dot (l • e) y) ∂(F'.map (· + -m)) =
      Real.exp (-(l * m (Fin.last d))) * ∫ x, Real.exp (l * x (Fin.last d)) ∂F' := by
    rw [integral_map (f := fun y => Real.exp (dot (l • e) y)) (measurable_add_const _).aemeasurable
      (Real.continuous_exp.comp (ClassA_dot_cont _)).aestronglyMeasurable, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have := L61b_dot_single 0 (x + -m) l
    simp only [zero_add, dot, Pi.zero_apply, zero_mul, Finset.sum_const_zero] at this
    simp only [dot] at *
    rw [this, ← Real.exp_add]; congr 1
    simp only [Pi.add_apply, Pi.neg_apply]; ring
  have hint1 : Integrable (fun x => Real.exp (l * x (Fin.last d))) F' := by
    obtain ⟨-, -, φ, hL, -⟩ := hA2
    have := ClassA_int_exp hL (l • e) (by linarith)
    refine this.congr (Eventually.of_forall fun x => ?_)
    have := L61b_dot_single 0 x l
    simp only [zero_add, dot, Pi.zero_apply, zero_mul, Finset.sum_const_zero] at this
    simp only [dot] at *
    rw [this]
  have hpos1 : 0 < ∫ x, Real.exp (l * x (Fin.last d)) ∂F' := integral_exp_pos hint1
  have hR : (∫ y, Real.exp (dot (h + l • e) y) ∂F) / (∫ y, Real.exp (dot h y) ∂F) =
      ∫ x, Real.exp (l * x (Fin.last d)) ∂F' := by
    rw [hF', conj, integral_tilted]
    simp_rw [smul_eq_mul, div_mul_eq_mul_div, ← Real.exp_add, ← L61b_dot_single]
    rw [integral_div]
  have hle : Real.log (∫ x, Real.exp (l * x (Fin.last d)) ∂F') - l * m (Fin.last d) ≤ 2 / 3 * c := by
    have h1 : Real.log (∫ y, Real.exp (dot (l • e) y) ∂(F'.map (· + -m))) =
        Real.log (∫ x, Real.exp (l * x (Fin.last d)) ∂F') - l * m (Fin.last d) := by
      rw [hE, Real.log_mul (Real.exp_pos _).ne' hpos1.ne', Real.log_exp]; ring
    rw [← h1]
    have := (abs_le.mp hlog).2
    have hz : enorm2 (l • e) * (2 * τ) / 3 ≤ 1 / 3 := by
      rw [L61b_enorm2_single]; linarith
    nlinarith
  rw [hR, ← Real.exp_add]
  calc ∫ x, Real.exp (l * x (Fin.last d)) ∂F'
      = Real.exp (Real.log (∫ x, Real.exp (l * x (Fin.last d)) ∂F')) := (Real.exp_log hpos1).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

/-! ## Comparison of `D(h)` with `σ² I` -/

theorem L61b_cmp {τ σ : ℝ} {F : Measure (Vec n)} (hA : ClassA n τ F) (hσ : 0 < σ)
    (hq : ∀ v, covQuad F v = σ ^ 2 * enorm2 v ^ 2) (hPD0 : IsPDQuad (covQuad F)) (h : Vec n)
    (hh : enorm2 h * τ ≤ 1 / 2) (hPD : IsPDQuad (covQuad (conj F h))) :
    (∀ u, (1 - enorm2 h * τ) * (σ ^ 2 * dot u u) ≤ covQuad (conj F h) u) ∧
    (∀ u, covQuad (conj F h) u ≤ (1 + enorm2 h * τ) * (σ ^ 2 * dot u u)) ∧
    Real.exp (-(n * (enorm2 h * τ))) * (√(2 * Real.pi) ^ n * σ ^ n)⁻¹ ≤
      gaNorm (covQuad (conj F h)) ∧
    gaNorm (covQuad (conj F h)) ≤ Real.exp (n * (enorm2 h * τ)) * (√(2 * Real.pi) ^ n * σ ^ n)⁻¹ := by
  have hqd : ∀ v, covQuad F v = σ ^ 2 * dot v v := fun v => by rw [hq, GA_enorm2_sq]
  have h24 := ClassA_eq_2_4 hA h (by linarith)
  have hε0 : 0 ≤ enorm2 h * τ := mul_nonneg (ClassA_enorm2_nonneg h) hA.1
  have hlo : ∀ u, (1 - enorm2 h * τ) * covQuad F u ≤ covQuad (conj F h) u := fun u => by
    have := (abs_le.mp (h24 u)).1; nlinarith
  have hhi : ∀ u, covQuad (conj F h) u ≤ (1 + enorm2 h * τ) * covQuad F u := fun u => by
    have := (abs_le.mp (h24 u)).2; nlinarith
  have hG : gaNorm (covQuad F) = (√(2 * Real.pi) ^ n * σ ^ n)⁻¹ := by
    rw [show covQuad F = fun t => σ ^ 2 * dot t t from funext hqd, GA_gaNorm_scalar hσ]
  obtain ⟨s1, s2⟩ := GA_scaling (GA_isPDQuad_hom hPD0) (GA_integrable hPD0)
    (GA_integrable hPD).aestronglyMeasurable hε0 hh hlo hhi
  rw [hG] at s1 s2
  refine ⟨fun u => ?_, fun u => ?_, s1, s2⟩
  · rw [← hqd]; exact hlo u
  · rw [← hqd]; exact hhi u

/-! ## The tilted density at `h = (h', 0)`: tail bound in the last coordinate -/

theorem L61b_cast (d : ℕ) : ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := by push_cast; ring

/-- `p̄(x) ≤ 3 G_{d+1}(σ²I) (Z(h+λe)/Z(h)) e^{-λ x_last}` for `|λ|τ(d+1) ≤ 1/1000`. -/
theorem L61b_pbar_le {τ σ : ℝ} {F : Measure (Vec (d + 1))} (hH : Hyp214 d τ σ F)
    {p : Vec (d + 1) → ℝ} (hp : IsContDensity F p) (h' : Vec d)
    (hεn : ((d : ℝ) + 1) * (enorm2 h' * τ) ≤ 1 / 1000)
    (hsm : τ * ((d : ℝ) + 1) * √((d : ℝ) + 1) ≤ σ / 1000) (l : ℝ)
    (hl : |l| * τ * ((d : ℝ) + 1) ≤ 1 / 1000) (x : Vec (d + 1)) :
    Real.exp (dot (Fin.snoc (α := fun _ => ℝ) h' 0) x) * p x /
        (∫ y, Real.exp (dot (Fin.snoc (α := fun _ => ℝ) h' 0) y) ∂F) ≤
      3 * (√(2 * Real.pi) ^ (d + 1) * σ ^ (d + 1))⁻¹ *
        ((∫ y, Real.exp (dot (Fin.snoc (α := fun _ => ℝ) h' 0 + l • Pi.single (Fin.last d) 1) y) ∂F) /
          (∫ y, Real.exp (dot (Fin.snoc (α := fun _ => ℝ) h' 0) y) ∂F)) *
        Real.exp (-(l * x (Fin.last d))) := by
  obtain ⟨hAF, hq⟩ := L61_hyp_astar hH
  have hτ := hH.1
  have hσ := hAF.2.1
  set h : Vec (d + 1) := Fin.snoc (α := fun _ => ℝ) h' 0 with hhdef
  set h₁ : Vec (d + 1) := h + l • Pi.single (Fin.last d) 1 with hh₁
  have hn1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have hε0 : 0 ≤ enorm2 h' * τ := mul_nonneg (ClassA_enorm2_nonneg _) hτ.le
  have hnorm : enorm2 h₁ * τ ≤ enorm2 h' * τ + |l| * τ := by
    have := AF_enorm2_add_le h (l • Pi.single (Fin.last d) 1)
    rw [L61b_enorm2_single, hhdef, L61_enorm2_snoc] at this
    nlinarith
  have hn₁ : ((d : ℝ) + 1) * (enorm2 h₁ * τ) ≤ 2 / 1000 := by
    have : ((d : ℝ) + 1) * (|l| * τ) ≤ 1 / 1000 := by linarith
    nlinarith
  have hε₁0 : 0 ≤ enorm2 h₁ * τ := mul_nonneg (ClassA_enorm2_nonneg _) hτ.le
  have hε₁ : enorm2 h₁ * τ ≤ 2 / 1000 := by nlinarith
  have hcast := L61b_cast d
  have hsmall : 200 * (τ * ((d + 1 : ℕ) : ℝ) * √((d + 1 : ℕ) : ℝ)) ≤ σ := by
    rw [hcast]; linarith
  have hT := L61b_tiltx (L61b_mono hAF) (Nat.succ_pos d) hτ hsmall h₁ (by linarith)
    (by rw [hcast]; linarith) (FB_conj_density hp h₁)
  have hPD0 := AF_isPDQuad hAF
  have hPD1 := AF_isPDQuad (AF_conj hAF (by norm_num) h₁ (by linarith) (by rw [hcast]; linarith))
  obtain ⟨-, -, -, hG⟩ := L61b_cmp hAF.1 hσ hq hPD0 h₁ (by linarith) hPD1
  set Gs := (√(2 * Real.pi) ^ (d + 1) * σ ^ (d + 1))⁻¹ with hGs
  have hGs0 : 0 < Gs := by positivity
  have hx0 : τ * ((d + 1 : ℕ) : ℝ) * √((d + 1 : ℕ) : ℝ) / σ ≤ 1 / 1000 := by
    rw [hcast, div_le_iff₀ hσ]; linarith
  have hx00 : 0 ≤ τ * ((d + 1 : ℕ) : ℝ) * √((d + 1 : ℕ) : ℝ) / σ := by positivity
  have he : Real.exp (((d + 1 : ℕ) : ℝ) * (enorm2 h₁ * τ)) ≤ 2.7182818286 :=
    (Real.exp_le_exp.mpr (show ((d + 1 : ℕ) : ℝ) * (enorm2 h₁ * τ) ≤ 1 by
      rw [hcast]; linarith)).trans Real.exp_one_lt_d9.le
  have hM : ∀ y, Real.exp (dot h₁ y) * p y / (∫ z, Real.exp (dot h₁ z) ∂F) ≤ 3 * Gs := by
    intro y
    have h1 := (hT y).2.2
    have hGn : 0 ≤ gaNorm (covQuad (conj F h₁)) := GA_gaNorm_nonneg _
    have h2 : gaNorm (covQuad (conj F h₁)) ≤ 2.7182818286 * Gs :=
      hG.trans (mul_le_mul_of_nonneg_right he hGs0.le)
    nlinarith
  have hPF := hAF.1.2.1
  obtain ⟨-, -, φ, hL, -⟩ := hAF.1
  have hZ := integral_exp_pos (ClassA_int_exp hL h (by
    rw [hhdef, L61_enorm2_snoc]; nlinarith))
  have hZ1 := integral_exp_pos (ClassA_int_exp hL h₁ (by linarith))
  exact L61b_tilt_le hp h l (3 * Gs) hM hZ hZ1 x

/-- `h = (h'(x'), 0)`. -/
def L61b_h (τ : ℝ) (F : Measure (Vec (d + 1))) (x' : Vec d) : Vec (d + 1) :=
  Fin.snoc (α := fun _ => ℝ) (hPrime τ F x') 0

/-- the tilted density `p̄ = e^{⟨h,·⟩} p / Z(h)`. -/
def L61b_pb (F : Measure (Vec n)) (p : Vec n → ℝ) (h : Vec n) : Vec n → ℝ :=
  fun x => Real.exp (dot h x) * p x / ∫ y, Real.exp (dot h y) ∂F

/-- G11: `margDens p̄` is a continuous density of `F̄'(h') = margInit F̄(h)`. -/
theorem L61b_marg_ok {τ σ : ℝ} {F : Measure (Vec (d + 1))} (hH : Hyp214 d τ σ F)
    {p : Vec (d + 1) → ℝ} (hp : IsContDensity F p) (h' : Vec d)
    (hεn : ((d : ℝ) + 1) * (enorm2 h' * τ) ≤ 1 / 1000)
    (hsm : τ * ((d : ℝ) + 1) * √((d : ℝ) + 1) ≤ σ / 1000) :
    IsContDensity (conj (margInit F) h')
      (margDens (L61b_pb F p (Fin.snoc (α := fun _ => ℝ) h' 0))) := by
  have hτ := hH.1
  have hn : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  set l : ℝ := 1 / (1000 * ((d : ℝ) + 1) * τ) with hldef
  have hl0 : 0 < l := by positivity
  have hl : |l| * τ * ((d : ℝ) + 1) ≤ 1 / 1000 := by
    rw [abs_of_pos hl0, hldef]; field_simp; rfl
  have hl' : |-l| * τ * ((d : ℝ) + 1) ≤ 1 / 1000 := by rwa [abs_neg]
  set Gs := (√(2 * Real.pi) ^ (d + 1) * σ ^ (d + 1))⁻¹
  set Z := ∫ y, Real.exp (dot (Fin.snoc (α := fun _ => ℝ) h' 0) y) ∂F
  set Rp := (∫ y, Real.exp (dot (Fin.snoc (α := fun _ => ℝ) h' 0 + l • Pi.single (Fin.last d) 1) y) ∂F) / Z
  set Rm := (∫ y, Real.exp (dot (Fin.snoc (α := fun _ => ℝ) h' 0 + (-l) • Pi.single (Fin.last d) 1) y) ∂F) / Z
  set K₀ := max (3 * Gs * Rp) (3 * Gs * Rm)
  have hK : ∀ x : Vec (d + 1), L61b_pb F p (Fin.snoc (α := fun _ => ℝ) h' 0) x ≤
      (K₀ * (1 + 2 / l ^ 2)) * (1 + x (Fin.last d) ^ 2)⁻¹ := by
    intro x
    have hexp : L61b_pb F p (Fin.snoc (α := fun _ => ℝ) h' 0) x ≤
        K₀ * Real.exp (-(l * |x (Fin.last d)|)) := by
      rcases le_or_gt 0 (x (Fin.last d)) with hx | hx
      · have := L61b_pbar_le hH hp h' hεn hsm l hl x
        rw [abs_of_nonneg hx]
        exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
      · have := L61b_pbar_le hH hp h' hεn hsm (-l) hl' x
        rw [abs_of_neg hx, show -(l * -x (Fin.last d)) = -(-l * x (Fin.last d)) by ring]
        exact this.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
    have hK0 : 0 ≤ K₀ := by
      have : 0 ≤ L61b_pb F p (Fin.snoc (α := fun _ => ℝ) h' 0) x :=
        div_nonneg (mul_nonneg (Real.exp_pos _).le (hp.2.1 x))
          (integral_nonneg fun _ => (Real.exp_pos _).le)
      by_contra hc; push_neg at hc
      have := mul_neg_of_neg_of_pos hc (Real.exp_pos (-(l * |x (Fin.last d)|)))
      linarith
    calc _ ≤ K₀ * Real.exp (-(l * |x (Fin.last d)|)) := hexp
      _ ≤ K₀ * ((1 + 2 / l ^ 2) * (1 + x (Fin.last d) ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left (L61b_exp_abs_le hl0 _) hK0
      _ = _ := by ring
  have hd := L61b_marg_dens (FB_conj_density hp (Fin.snoc (α := fun _ => ℝ) h' 0)) hK
  rwa [FB_marg_conj] at hd

theorem L61b_kappa_e : dot (Pi.single (Fin.last d) (1 : ℝ) : Vec (d + 1))
    (Pi.single (Fin.last d) 1) = 1 := by
  simp [dot, Pi.single_apply]

/-- Gaussian facts at `h = (h',0)`: `κ = ⟨D(h)⁻¹e,e⟩` is within `2ε` of `σ⁻²`, and
`G_{d+1}(D(h)) = G_d(D'(h')) κ^{1/2}/√(2π)`. -/
theorem L61b_gauss {τ σ : ℝ} {F : Measure (Vec (d + 1))} (hH : Hyp214 d τ σ F) (h' : Vec d)
    (hεn : ((d : ℝ) + 1) * (enorm2 h' * τ) ≤ 1 / 1000) :
    0 < gaQInv (covQuad (conj F (Fin.snoc (α := fun _ => ℝ) h' 0))) (Pi.single (Fin.last d) 1) ∧
    |gaQInv (covQuad (conj F (Fin.snoc (α := fun _ => ℝ) h' 0))) (Pi.single (Fin.last d) 1) -
        (σ ^ 2)⁻¹| ≤ 2 * (enorm2 h' * τ) * (σ ^ 2)⁻¹ ∧
    gaQInv (covQuad (conj F (Fin.snoc (α := fun _ => ℝ) h' 0))) (Pi.single (Fin.last d) 1) ≤
        (1000 / 999) * (σ ^ 2)⁻¹ ∧
    gaNorm (covQuad (conj F (Fin.snoc (α := fun _ => ℝ) h' 0))) =
      gaNorm (covQuad (conj (margInit F) h')) *
        (√(gaQInv (covQuad (conj F (Fin.snoc (α := fun _ => ℝ) h' 0))) (Pi.single (Fin.last d) 1)) /
          √(2 * Real.pi)) := by
  obtain ⟨hAF, hq⟩ := L61_hyp_astar hH
  have hτ := hH.1
  have hσ := hAF.2.1
  set h : Vec (d + 1) := Fin.snoc (α := fun _ => ℝ) h' 0 with hhdef
  have hn1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have hε0 : 0 ≤ enorm2 h' * τ := mul_nonneg (ClassA_enorm2_nonneg _) hτ.le
  have hε : enorm2 h * τ = enorm2 h' * τ := by rw [hhdef, L61_enorm2_snoc]
  have hεs : enorm2 h' * τ ≤ 1 / 1000 := by nlinarith
  have hPD0 := AF_isPDQuad hAF
  have hPD := AF_isPDQuad (AF_conj hAF (by norm_num) h (by linarith)
    (by rw [L61b_cast, hε]; linarith))
  obtain ⟨lo, hi, -, -⟩ := L61b_cmp hAF.1 hσ hq hPD0 h (by linarith) hPD
  rw [hε] at lo hi
  have hpos : ∀ x, x ≠ 0 → 0 < covQuad (conj F h) x := fun x hx => by
    have := GA_dot_self_pos hx
    have := lo x
    have : 0 < (1 - enorm2 h' * τ) * (σ ^ 2 * dot x x) := by
      have : 0 < 1 - enorm2 h' * τ := by linarith
      positivity
    linarith
  obtain ⟨hk0, hS⟩ := L61b_schur hPD hpos
  have hab := GA_kappa_abs hσ hε0 (by linarith) lo hi L61b_kappa_e
  have hup := (GA_kappa hσ hε0 (by linarith) lo hi (Pi.single (Fin.last d) 1)).2
  rw [L61b_kappa_e, one_div] at hup
  refine ⟨hk0, hab, hup.trans ?_, ?_⟩
  · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; norm_num; linarith
  · rw [hS]
    congr 2
    funext t
    rw [← L61b_covQuad_marg, FB_marg_conj]

/-! ## The numerator (6.18)–(6.21): Lemma 4.1 for the centred conjugate -/

theorem L61b_mean {τ σ : ℝ} {F : Measure (Vec (d + 1))} (hH : Hyp214 d τ σ F) (x' : Vec d)
    (hx5 : 24 / 5 * τ * enorm2 x' ≤ σ ^ 2) :
    meanV (conj F (L61b_h τ F x')) = Fin.snoc (α := fun _ => ℝ) x' (y0 τ F x') := by
  obtain ⟨⟨-, hmeanx⟩, -⟩ := L61_hPrime hH x' hx5
  have hi : Fin.init (meanV (conj F (L61b_h τ F x'))) = x' := by
    rw [← L61b_meanV_marg, L61b_h, FB_marg_conj]; exact hmeanx
  rw [← Fin.snoc_init_self (meanV (conj F (L61b_h τ F x'))), hi]
  rfl

theorem L61b_num {τ σ : ℝ} {F : Measure (Vec (d + 1))} (hH : Hyp214 d τ σ F)
    {p : Vec (d + 1) → ℝ} (hp : IsContDensity F p) (x' : Vec d)
    (hx5 : 24 / 5 * τ * enorm2 x' ≤ σ ^ 2)
    (hεn : ((d : ℝ) + 1) * (enorm2 (hPrime τ F x') * τ) ≤ 1 / 1000)
    (hsm : τ * ((d : ℝ) + 1) * √((d : ℝ) + 1) ≤ σ / 1000) (w : ℝ)
    (hw : ((d : ℝ) + 1) * τ * |w| ≤ σ ^ 2 / 5000) :
    0 < L61b_pb F p (L61b_h τ F x') (Fin.snoc (α := fun _ => ℝ) x' (w + y0 τ F x')) ∧
    |Real.log (L61b_pb F p (L61b_h τ F x') (Fin.snoc (α := fun _ => ℝ) x' (w + y0 τ F x'))) -
        Real.log (gaNorm (covQuad (conj F (L61b_h τ F x'))) *
          Real.exp (-(w ^ 2 * gaQInv (covQuad (conj F (L61b_h τ F x')))
            (Pi.single (Fin.last d) 1)) / 2))| ≤
      256 * (τ / σ) * (((d : ℝ) + 1) * √((d : ℝ) + 1)) + 342 * (τ / σ) * (|w| ^ 3 / σ ^ 3) := by
  obtain ⟨hAF, hq⟩ := L61_hyp_astar hH
  have hτ := hH.1
  have hσ := hAF.2.1
  set h' := hPrime τ F x' with hh'
  set h : Vec (d + 1) := L61b_h τ F x' with hhdef
  have hn1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have hε : enorm2 h * τ = enorm2 h' * τ := by rw [hhdef, L61b_h, L61_enorm2_snoc]
  have hε0 : 0 ≤ enorm2 h' * τ := mul_nonneg (ClassA_enorm2_nonneg _) hτ.le
  have hεs : enorm2 h' * τ ≤ 1 / 1000 := by nlinarith
  have hcast := L61b_cast d
  have hC := AF_conj_centre_44 hAF h (by linarith) (by rw [hcast, hε]; linarith)
  set Fb := conj F h with hFb
  set a := meanV Fb with ha
  rw [show (fun x : Vec (d + 1) => x - a) = fun x => x + -a from
    funext fun x => sub_eq_add_neg x a] at hC
  have hAb := ClassA_conj_mem hAF.1 h (by linarith)
  have hmean := LC_centre_meanZero hAb
  have hpd := L61b_dens_add (FB_conj_density hp h) (-a)
  have hQ : covQuad (Fb.map (· + -a)) = covQuad Fb := funext (LC_covQuad_add_const hAb (-a))
  have hPD0 := AF_isPDQuad hAF
  have hPD := AF_isPDQuad (AF_conj hAF (by norm_num) h (by linarith)
    (by rw [hcast, hε]; linarith))
  obtain ⟨lo, hi, -, -⟩ := L61b_cmp hAF.1 hσ hq hPD0 h (by linarith) hPD
  rw [hε] at lo hi
  have hup := (GA_kappa hσ hε0 (by linarith) lo hi (Pi.single (Fin.last d) 1)).2
  rw [L61b_kappa_e, one_div] at hup
  set κ := gaQInv (covQuad Fb) (Pi.single (Fin.last d) 1) with hκ
  set σh := √(1 - enorm2 h * τ) * σ with hσhdef
  have hσh9 : 9 / 10 * σ ≤ σh := by
    have : 9 / 10 ≤ √(1 - enorm2 h * τ) := Real.le_sqrt_of_sq_le (by nlinarith)
    rw [hσhdef]; nlinarith
  have hσh0 : 0 < σh := by linarith
  have hlowb : ∀ v, σh ^ 2 * enorm2 v ^ 2 ≤ covQuad Fb v := fun v => by
    rw [← hQ]; exact hC.2.2.1 v
  have hk0 : 0 ≤ κ := Sd_dualSq_nonneg Fb _ hσh0 hlowb
  have hqw : gaQInv (covQuad Fb) (w • Pi.single (Fin.last d) 1) = w ^ 2 * κ :=
    L61b_qinv_smul hPD w _
  have hinv : (1 - enorm2 h' * τ)⁻¹ ≤ 121 / 100 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; norm_num; linarith
  have hsq : √(w ^ 2 * κ) ≤ 11 / 10 * (|w| / σ) := by
    have h1 : w ^ 2 * κ ≤ (11 / 10 * (|w| / σ)) ^ 2 := by
      have : κ ≤ 121 / 100 * (σ ^ 2)⁻¹ :=
        hup.trans (mul_le_mul_of_nonneg_right hinv (by positivity))
      have e : (11 / 10 * (|w| / σ)) ^ 2 = w ^ 2 * (121 / 100 * (σ ^ 2)⁻¹) := by
        rw [mul_pow, div_pow, div_pow, sq_abs]; field_simp; ring
      rw [e]; exact mul_le_mul_of_nonneg_left this (sq_nonneg w)
    calc √(w ^ 2 * κ) ≤ √((11 / 10 * (|w| / σ)) ^ 2) := Real.sqrt_le_sqrt h1
      _ = _ := Real.sqrt_sq (by positivity)
  have hsd : 1 ≤ √((d : ℝ) + 1) := Real.one_le_sqrt.mpr hn1
  have hsmall' : 200 * (2 * τ * ((d + 1 : ℕ) : ℝ) * √((d + 1 : ℕ) : ℝ)) ≤ σh := by
    rw [hcast]; linarith
  have hx' : 25 * ((d + 1 : ℕ) : ℝ) *
      (2 * τ * √(gaQInv (covQuad (Fb.map (· + -a))) (w • Pi.single (Fin.last d) 1))) ≤ σh := by
    rw [hQ, hqw, hcast]
    have h1 : ((d : ℝ) + 1) * τ * (|w| / σ) ≤ σ / 5000 := by
      rw [show ((d : ℝ) + 1) * τ * (|w| / σ) = ((d : ℝ) + 1) * τ * |w| / σ by ring,
        div_le_iff₀ hσ]; nlinarith
    have h2 : 0 ≤ ((d : ℝ) + 1) * τ := by positivity
    have h3 := mul_le_mul_of_nonneg_left hsq h2
    nlinarith
  obtain ⟨hpos, hlog, -⟩ := L41_lemma_4_1 hC hmean (Nat.succ_pos d) (by positivity) hsmall'
    (w • Pi.single (Fin.last d) 1) hx' hpd
  have hpt : w • (Pi.single (Fin.last d) 1 : Vec (d + 1)) - -a =
      Fin.snoc (α := fun _ => ℝ) x' (w + y0 τ F x') := by
    rw [ha, hFb, hhdef, L61b_mean hH x' hx5]
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [Pi.single_apply, add_comm]
    · simp [Pi.single_apply, Fin.castSucc_ne_last]
  simp only [hpt, hQ, hqw, hcast] at hpos hlog
  refine ⟨hpos, hlog.trans ?_⟩
  have k1 : 115 * (2 * τ / σh) ≤ 256 * (τ / σ) := by
    have h4 : 2 * τ / σh ≤ 2 * τ / (9 / 10 * σ) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hσh9
    have e : 2 * τ / (9 / 10 * σ) = 20 / 9 * (τ / σ) := by field_simp; ring
    have : 0 ≤ τ / σ := by positivity
    linarith
  have k2 : √(w ^ 2 * κ) ^ 3 ≤ 1331 / 1000 * (|w| ^ 3 / σ ^ 3) := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq 3
    calc _ ≤ (11 / 10 * (|w| / σ)) ^ 3 := this
      _ = _ := by rw [mul_pow, div_pow]; ring
  have hA : 0 ≤ ((d : ℝ) + 1) * √((d : ℝ) + 1) + √(w ^ 2 * κ) ^ 3 := by positivity
  have hB : 0 ≤ |w| ^ 3 / σ ^ 3 := by positivity
  calc 115 * (2 * τ / σh) * (((d : ℝ) + 1) * √((d : ℝ) + 1) + √(w ^ 2 * κ) ^ 3)
      ≤ 256 * (τ / σ) * (((d : ℝ) + 1) * √((d : ℝ) + 1) + √(w ^ 2 * κ) ^ 3) :=
        mul_le_mul_of_nonneg_right k1 hA
    _ ≤ 256 * (τ / σ) * (((d : ℝ) + 1) * √((d : ℝ) + 1) + 1331 / 1000 * (|w| ^ 3 / σ ^ 3)) := by
        gcongr
    _ ≤ _ := by
        have : 0 ≤ τ / σ := by positivity
        nlinarith

/-! ## Assembly -/

theorem L61b_rpow32 (d : ℕ) : ((d : ℝ) + 1) ^ ((3 : ℝ) / 2) = ((d : ℝ) + 1) * √((d : ℝ) + 1) := by
  rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity), Real.rpow_one,
    Real.sqrt_eq_rpow]

/-- the standing smallness consequences used below. -/
theorem L61b_setup {τ σ : ℝ} {F : Measure (Vec (d + 1))} (hH : Hyp214 d τ σ F)
    (hsm1 : τ * ((d : ℝ) + 1) ^ ((3 : ℝ) / 2) ≤ 1 / 1000 * σ) (x' : Vec d)
    (hx' : ‖x'‖ ≤ 1 / 5000 * σ ^ 2 / (((d : ℝ) + 1) ^ ((3 : ℝ) / 2) * τ)) :
    24 / 5 * τ * enorm2 x' ≤ σ ^ 2 ∧
    τ * ((d : ℝ) + 1) * √((d : ℝ) + 1) ≤ σ / 1000 ∧
    ((d : ℝ) + 1) * (τ * enorm2 x') ≤ σ ^ 2 / 5000 ∧
    enorm2 (hPrime τ F x') * τ ≤ 12 / 5 * (τ * enorm2 x' / σ ^ 2) ∧
    ((d : ℝ) + 1) * (enorm2 (hPrime τ F x') * τ) ≤ 1 / 1000 := by
  have hτ := hH.1
  have hσ := (L61_hyp_astar hH).1.2.1
  have hx5 := L61_small hτ (by norm_num : (1 : ℝ) / 5000 ≤ 1 / 5) x' hx'
  rw [L61b_rpow32] at hsm1 hx'
  have hn1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have hs1 : 1 ≤ √((d : ℝ) + 1) := Real.one_le_sqrt.mpr hn1
  have hR : 0 < ((d : ℝ) + 1) * √((d : ℝ) + 1) := by positivity
  have h2 : enorm2 x' ≤ √((d : ℝ) + 1) * ‖x'‖ :=
    (L61_enorm2_le_sup x').trans (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (by linarith)) (norm_nonneg _))
  have hX : ((d : ℝ) + 1) * (τ * enorm2 x') ≤ σ ^ 2 / 5000 := by
    rw [le_div_iff₀ (by positivity)] at hx'
    have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ ((d : ℝ) + 1) * τ)
    nlinarith
  obtain ⟨-, -, hσh, -⟩ := L61_hPrime hH x' hx5
  have hεb : enorm2 (hPrime τ F x') * τ ≤ 12 / 5 * (τ * enorm2 x' / σ ^ 2) := by
    have : enorm2 (hPrime τ F x') ≤ 12 / 5 * (enorm2 x' / σ) / σ := by
      rw [le_div_iff₀ hσ]; linarith
    calc enorm2 (hPrime τ F x') * τ ≤ 12 / 5 * (enorm2 x' / σ) / σ * τ :=
          mul_le_mul_of_nonneg_right this hτ.le
      _ = _ := by field_simp
  refine ⟨hx5, by linarith, hX, hεb, ?_⟩
  have : ((d : ℝ) + 1) * (τ * enorm2 x' / σ ^ 2) ≤ 1 / 5000 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; linarith
  nlinarith

theorem L61b_dsd {τ : ℝ} (hτ : 0 ≤ τ) (d : ℕ) :
    τ * (d : ℝ) * √(d : ℝ) ≤ τ * ((d : ℝ) + 1) * √((d : ℝ) + 1) := by
  have := Real.sqrt_le_sqrt (by linarith : (d : ℝ) ≤ (d : ℝ) + 1)
  have h0 := Real.sqrt_nonneg (d : ℝ)
  have : (d : ℝ) * √(d : ℝ) ≤ ((d : ℝ) + 1) * √((d : ℝ) + 1) := by
    nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  nlinarith

/-- denominator facts: `0 < G'` and `|p̄'(x') − G'| ≤ 56 x₀ G'`. -/
theorem L61b_denf {τ σ : ℝ} {F : Measure (Vec (d + 1))} (hH : Hyp214 d τ σ F)
    {p : Vec (d + 1) → ℝ} (hp : IsContDensity F p) (x' : Vec d)
    (hx5 : 24 / 5 * τ * enorm2 x' ≤ σ ^ 2)
    (hsm : τ * ((d : ℝ) + 1) * √((d : ℝ) + 1) ≤ σ / 1000)
    (hεn : ((d : ℝ) + 1) * (enorm2 (hPrime τ F x') * τ) ≤ 1 / 1000) :
    0 < gaNorm (covQuad (conj (margInit F) (hPrime τ F x'))) ∧
    |margDens (L61b_pb F p (L61b_h τ F x')) x' -
        gaNorm (covQuad (conj (margInit F) (hPrime τ F x')))| ≤
      56 * (τ * ((d : ℝ) + 1) * √((d : ℝ) + 1) / σ) *
        gaNorm (covQuad (conj (margInit F) (hPrime τ F x'))) := by
  have hτ := hH.1
  have hσ := (L61_hyp_astar hH).1.2.1
  have hε0 : 0 ≤ enorm2 (hPrime τ F x') * τ := mul_nonneg (ClassA_enorm2_nonneg _) hτ.le
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hdsd : τ * (d : ℝ) * √(d : ℝ) ≤ τ * ((d : ℝ) + 1) * √((d : ℝ) + 1) :=
    L61b_dsd hτ.le d
  have hm := L61b_marg_ok hH hp (hPrime τ F x') hεn hsm
  obtain ⟨hG, hb⟩ := L61b_den hH x' hx5 (by linarith) (by nlinarith) (by nlinarith) hm
  refine ⟨hG, hb.trans (mul_le_mul_of_nonneg_right ?_ hG.le)⟩
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hdsd hσ.le) (by norm_num)

theorem L61b_v {τ σ : ℝ} {F : Measure (Vec (d + 1))} (hH : Hyp214 d τ σ F)
    (p : Vec (d + 1) → ℝ) (x' : Vec d) (hx5 : 24 / 5 * τ * enorm2 x' ≤ σ ^ 2) (w : ℝ) :
    condDensShift τ F p x' w =
      L61b_pb F p (L61b_h τ F x') (Fin.snoc (α := fun _ => ℝ) x' (w + y0 τ F x')) /
        margDens (L61b_pb F p (L61b_h τ F x')) x' :=
  L61_condDens_tilt hH p x' hx5 w

/-- (2.17) in raw form. -/
theorem L61b_small {τ σ : ℝ} {F : Measure (Vec (d + 1))} (hH : Hyp214 d τ σ F)
    {p : Vec (d + 1) → ℝ} (hp : IsContDensity F p) (x' : Vec d)
    (hx5 : 24 / 5 * τ * enorm2 x' ≤ σ ^ 2)
    (hsm : τ * ((d : ℝ) + 1) * √((d : ℝ) + 1) ≤ σ / 1000)
    (hεb : enorm2 (hPrime τ F x') * τ ≤ 12 / 5 * (τ * enorm2 x' / σ ^ 2))
    (hεn : ((d : ℝ) + 1) * (enorm2 (hPrime τ F x') * τ) ≤ 1 / 1000) (w : ℝ)
    (hw : ((d : ℝ) + 1) * τ * |w| ≤ σ ^ 2 / 5000) :
    0 < condDensShift τ F p x' w ∧
    |Real.log (condDensShift τ F p x' w / phiS σ w)| ≤
      368 * (τ / σ) * (((d : ℝ) + 1) * √((d : ℝ) + 1)) + 342 * (τ / σ) * (|w| ^ 3 / σ ^ 3) +
        24 / 5 * (τ * enorm2 x' / σ ^ 2) + 12 / 5 * (τ * enorm2 x' / σ ^ 2) * (w ^ 2 / σ ^ 2) := by
  have hτ := hH.1
  have hσ := (L61_hyp_astar hH).1.2.1
  rw [L61b_v hH p x' hx5 w]
  set ε := enorm2 (hPrime τ F x') * τ with hεdef
  have hε0 : 0 ≤ ε := mul_nonneg (ClassA_enorm2_nonneg _) hτ.le
  have hn1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have hεs : ε ≤ 1 / 1000 := by nlinarith
  obtain ⟨hG', hden⟩ := L61b_denf hH hp x' hx5 hsm hεn
  obtain ⟨hk0, hkab, -, hS⟩ := L61b_gauss hH (hPrime τ F x') hεn
  obtain ⟨hN, hNlog⟩ := L61b_num hH hp x' hx5 hεn hsm w hw
  set N := L61b_pb F p (L61b_h τ F x') (Fin.snoc (α := fun _ => ℝ) x' (w + y0 τ F x'))
  set Den := margDens (L61b_pb F p (L61b_h τ F x')) x'
  set G' := gaNorm (covQuad (conj (margInit F) (hPrime τ F x')))
  set κ := gaQInv (covQuad (conj F (Fin.snoc (α := fun _ => ℝ) (hPrime τ F x') 0)))
    (Pi.single (Fin.last d) 1) with hκ
  have hGeq : gaNorm (covQuad (conj F (L61b_h τ F x'))) = G' * (√κ / √(2 * Real.pi)) := hS
  rw [hGeq] at hNlog
  set x0 := τ * ((d : ℝ) + 1) * √((d : ℝ) + 1) / σ with hx0
  have hx00 : 0 ≤ x0 := by positivity
  have hx01 : x0 ≤ 1 / 1000 := by rw [hx0, div_le_iff₀ hσ]; linarith
  have hDen : 0 < Den := by
    have := (abs_le.mp hden).1; nlinarith
  have hv : 0 < N / Den := div_pos hN hDen
  refine ⟨hv, ?_⟩
  -- logarithms
  have hs2 : 0 < √(2 * Real.pi) := by positivity
  have hsk : 0 < √κ := Real.sqrt_pos.mpr hk0
  have hφ : phiS σ w = (√(2 * Real.pi) * σ)⁻¹ * Real.exp (-(w ^ 2 / (2 * σ ^ 2))) := L61b_phiS hσ w
  have hφ0 : 0 < phiS σ w := by rw [hφ]; positivity
  have E1 : Real.log (N / Den / phiS σ w) = Real.log N - Real.log Den - Real.log (phiS σ w) := by
    rw [Real.log_div hv.ne' hφ0.ne', Real.log_div hN.ne' hDen.ne']
  have E2 : Real.log (phiS σ w) =
      -(Real.log (√(2 * Real.pi)) + Real.log σ) - w ^ 2 / (2 * σ ^ 2) := by
    rw [hφ, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_inv,
      Real.log_mul hs2.ne' hσ.ne', Real.log_exp]; ring
  have E3 : Real.log (G' * (√κ / √(2 * Real.pi)) * Real.exp (-(w ^ 2 * κ) / 2)) =
      Real.log G' + Real.log κ / 2 - Real.log (√(2 * Real.pi)) - w ^ 2 * κ / 2 := by
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul hG'.ne' (by positivity),
      Real.log_div hsk.ne' hs2.ne', Real.log_sqrt hk0.le, Real.log_exp]; ring
  have E4 : Real.log (κ * σ ^ 2) = Real.log κ + 2 * Real.log σ := by
    rw [Real.log_mul hk0.ne' (by positivity), Real.log_pow]; push_cast; ring
  rw [show gaQInv (covQuad (conj F (L61b_h τ F x'))) (Pi.single (Fin.last d) 1) = κ from rfl,
    E3] at hNlog
  -- B2
  have hB2 : |Real.log Den - Real.log G'| ≤ 112 * x0 := by
    rw [← Real.log_div hDen.ne' hG'.ne']
    have h1 : |Den / G' - 1| ≤ 56 * x0 := by
      rw [show Den / G' - 1 = (Den - G') / G' by field_simp, abs_div, abs_of_pos hG',
        div_le_iff₀ hG']; exact hden
    have := L41_abs_log_le (h1.trans (by linarith))
    linarith
  -- B3
  have hB3 : |Real.log (κ * σ ^ 2)| ≤ 4 * ε := by
    have h1 : |κ * σ ^ 2 - 1| ≤ 2 * ε := by
      have e : κ * σ ^ 2 - 1 = (κ - (σ ^ 2)⁻¹) * σ ^ 2 := by field_simp
      rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < σ ^ 2)]
      calc |κ - (σ ^ 2)⁻¹| * σ ^ 2 ≤ 2 * ε * (σ ^ 2)⁻¹ * σ ^ 2 :=
            mul_le_mul_of_nonneg_right hkab (by positivity)
        _ = 2 * ε := by field_simp
    have := L41_abs_log_le (h1.trans (by linarith))
    linarith
  -- B4
  have hB4 : |w ^ 2 / (2 * σ ^ 2) - w ^ 2 * κ / 2| ≤ ε * (w ^ 2 / σ ^ 2) := by
    have e : w ^ 2 / (2 * σ ^ 2) - w ^ 2 * κ / 2 = -(w ^ 2 / 2) * (κ - (σ ^ 2)⁻¹) := by
      field_simp; ring
    rw [e, abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ w ^ 2 / 2)]
    calc w ^ 2 / 2 * |κ - (σ ^ 2)⁻¹| ≤ w ^ 2 / 2 * (2 * ε * (σ ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hkab (by positivity)
      _ = ε * (w ^ 2 / σ ^ 2) := by field_simp
  have hx0' : 112 * x0 ≤ 112 * (τ / σ) * (((d : ℝ) + 1) * √((d : ℝ) + 1)) := by
    rw [hx0]; apply le_of_eq; field_simp
  have hε1 : 4 * ε / 2 ≤ 24 / 5 * (τ * enorm2 x' / σ ^ 2) := by linarith
  have hε2 : ε * (w ^ 2 / σ ^ 2) ≤ 12 / 5 * (τ * enorm2 x' / σ ^ 2) * (w ^ 2 / σ ^ 2) :=
    mul_le_mul_of_nonneg_right hεb (by positivity)
  rw [E1, E2]
  have a1 := abs_le.mp hNlog
  have a2 := abs_le.mp hB2
  have a3 := abs_le.mp hB3
  have a4 := abs_le.mp hB4
  rw [E4] at a3
  rw [abs_le]; constructor <;> linarith

theorem L61b_two_le_sqrt : (2 : ℝ) ≤ √(2 * Real.pi) := by
  have h4 : (4 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  calc (2 : ℝ) = √(2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    _ ≤ √(2 * Real.pi) := Real.sqrt_le_sqrt (by linarith)

set_option maxHeartbeats 1000000 in
/-- (2.19) for large `|w|`: tilting by `±λ₀ e`, `λ₀ = 1/(10⁴(d+1)τ)`. -/
theorem L61b_tail {τ σ : ℝ} {F : Measure (Vec (d + 1))} (hH : Hyp214 d τ σ F)
    {p : Vec (d + 1) → ℝ} (hp : IsContDensity F p) (x' : Vec d)
    (hx5 : 24 / 5 * τ * enorm2 x' ≤ σ ^ 2)
    (hsm : τ * ((d : ℝ) + 1) * √((d : ℝ) + 1) ≤ σ / 1000)
    (hεn : ((d : ℝ) + 1) * (enorm2 (hPrime τ F x') * τ) ≤ 1 / 1000) (w : ℝ)
    (hw : σ ^ 2 / 5000 < ((d : ℝ) + 1) * τ * |w|) :
    condDensShift τ F p x' w ≤
      12 / σ * Real.exp (-(1 / 20000 * |w| / (((d : ℝ) + 1) * τ))) := by
  obtain ⟨hAF, hq⟩ := L61_hyp_astar hH
  have hτ := hH.1
  have hσ := hAF.2.1
  rw [L61b_v hH p x' hx5 w]
  set h' := hPrime τ F x' with hh'
  set h : Vec (d + 1) := L61b_h τ F x' with hhdef
  have hn1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have hε : enorm2 h * τ = enorm2 h' * τ := by rw [hhdef, L61b_h, L61_enorm2_snoc]
  have hε0 : 0 ≤ enorm2 h' * τ := mul_nonneg (ClassA_enorm2_nonneg _) hτ.le
  have hεs : enorm2 h' * τ ≤ 1 / 1000 := by nlinarith
  set l0 : ℝ := 1 / (10000 * ((d : ℝ) + 1) * τ) with hl0
  have hl00 : 0 < l0 := by positivity
  set l : ℝ := if 0 ≤ w then l0 else -l0 with hldef
  have hlabs : |l| = l0 := by
    rw [hldef]; split_ifs
    · exact abs_of_pos hl00
    · rw [abs_neg]; exact abs_of_pos hl00
  have hlw : l * w = l0 * |w| := by
    rw [hldef]; split_ifs with hw0
    · rw [abs_of_nonneg hw0]
    · rw [abs_of_neg (not_le.mp hw0)]; ring
  have hl2 : l ^ 2 = l0 ^ 2 := by rw [← sq_abs, hlabs]
  have hlt : |l| * τ * ((d : ℝ) + 1) = 1 / 10000 := by
    rw [hlabs, hl0]; field_simp
  -- numerator
  have hN := L61b_pbar_le hH hp h' hεn hsm l (by linarith)
    (Fin.snoc (α := fun _ => ℝ) x' (w + y0 τ F x'))
  rw [Fin.snoc_last] at hN
  have hZ := L61b_Zratio hAF.1 h (by linarith) l (by nlinarith)
  have hmy : meanV (conj F h) (Fin.last d) = y0 τ F x' := rfl
  rw [hmy] at hZ
  have hPD0 := AF_isPDQuad hAF
  have hPD := AF_isPDQuad (AF_conj hAF (by norm_num) h (by linarith)
    (by rw [L61b_cast, hε]; linarith))
  obtain ⟨-, hi, hGlo, -⟩ := L61b_cmp hAF.1 hσ hq hPD0 h (by linarith) hPD
  rw [hε] at hi hGlo
  have hc : covQuad (conj F h) (l • Pi.single (Fin.last d) 1) ≤
      (1 + enorm2 h' * τ) * (σ ^ 2 * l ^ 2) := by
    have := hi (l • Pi.single (Fin.last d) 1)
    have e : dot (l • (Pi.single (Fin.last d) 1 : Vec (d + 1))) (l • Pi.single (Fin.last d) 1) =
        l ^ 2 := by simp [dot, Pi.single_apply]; ring
    rwa [e] at this
  set Gs := (√(2 * Real.pi) ^ (d + 1) * σ ^ (d + 1))⁻¹ with hGs
  have hGs0 : 0 < Gs := by positivity
  set R := (∫ y, Real.exp (dot (Fin.snoc (α := fun _ => ℝ) h' 0 + l • Pi.single (Fin.last d) 1) y) ∂F) /
      (∫ y, Real.exp (dot (Fin.snoc (α := fun _ => ℝ) h' 0) y) ∂F)
  set N := L61b_pb F p h (Fin.snoc (α := fun _ => ℝ) x' (w + y0 τ F x'))
  set X := Real.exp (-(1 / 20000 * |w| / (((d : ℝ) + 1) * τ)))
  have hNX : N ≤ 3 * Gs * X := by
    have h1 : N ≤ 3 * Gs * R * Real.exp (-(l * (w + y0 τ F x'))) := hN
    have h2 : R * Real.exp (-(l * (w + y0 τ F x'))) ≤ X := by
      calc R * Real.exp (-(l * (w + y0 τ F x'))) ≤
            Real.exp (l * y0 τ F x') * Real.exp (2 / 3 * covQuad (conj F h)
              (l • Pi.single (Fin.last d) 1)) * Real.exp (-(l * (w + y0 τ F x'))) :=
            mul_le_mul_of_nonneg_right hZ (Real.exp_pos _).le
        _ = Real.exp (2 / 3 * covQuad (conj F h) (l • Pi.single (Fin.last d) 1) - l * w) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ ≤ X := by
            refine Real.exp_le_exp.mpr ?_
            rw [hlw]
            have hσl : σ ^ 2 * l0 ≤ |w| / 2 := by
              rw [hl0]
              have : σ ^ 2 * (1 / (10000 * ((d : ℝ) + 1) * τ)) =
                  σ ^ 2 / 5000 / (((d : ℝ) + 1) * τ) / 2 := by field_simp; ring
              rw [this]
              have h3 : σ ^ 2 / 5000 / (((d : ℝ) + 1) * τ) ≤ |w| := by
                rw [div_le_iff₀ (by positivity)]; linarith
              linarith
            have hX : 1 / 20000 * |w| / (((d : ℝ) + 1) * τ) = l0 * |w| / 2 := by
              rw [hl0]; field_simp; ring
            rw [hX]
            have hc2 : 2 / 3 * covQuad (conj F h) (l • Pi.single (Fin.last d) 1) ≤
                σ ^ 2 * l0 * l0 := by
              rw [hl2] at hc
              have : (1 + enorm2 h' * τ) * (σ ^ 2 * l0 ^ 2) ≤ 3 / 2 * (σ ^ 2 * l0 ^ 2) :=
                mul_le_mul_of_nonneg_right (by linarith) (by positivity)
              nlinarith
            have : σ ^ 2 * l0 * l0 ≤ |w| / 2 * l0 := mul_le_mul_of_nonneg_right hσl hl00.le
            linarith
    have h3 : 0 ≤ 3 * Gs := by positivity
    calc N ≤ 3 * Gs * R * Real.exp (-(l * (w + y0 τ F x'))) := h1
      _ = 3 * Gs * (R * Real.exp (-(l * (w + y0 τ F x')))) := by ring
      _ ≤ 3 * Gs * X := mul_le_mul_of_nonneg_left h2 h3
  -- denominator
  obtain ⟨hG', hden⟩ := L61b_denf hH hp x' hx5 hsm hεn
  obtain ⟨hk0, -, hkup, hS⟩ := L61b_gauss hH h' hεn
  set G' := gaNorm (covQuad (conj (margInit F) h'))
  set κ := gaQInv (covQuad (conj F (Fin.snoc (α := fun _ => ℝ) h' 0))) (Pi.single (Fin.last d) 1)
  set G := gaNorm (covQuad (conj F (Fin.snoc (α := fun _ => ℝ) h' 0)))
  set Den := margDens (L61b_pb F p h) x'
  have hx01 : τ * ((d : ℝ) + 1) * √((d : ℝ) + 1) / σ ≤ 1 / 1000 := by
    rw [div_le_iff₀ hσ]; linarith
  have hD1 : 944 / 1000 * G' ≤ Den := by
    have := (abs_le.mp hden).1
    have : 56 * (τ * ((d : ℝ) + 1) * √((d : ℝ) + 1) / σ) * G' ≤ 56 * (1 / 1000) * G' :=
      mul_le_mul_of_nonneg_right (by linarith) hG'.le
    linarith
  have hsk : σ * √κ ≤ 2 := by
    have h1 : κ ≤ (2 / σ) ^ 2 := by
      rw [div_pow]
      calc κ ≤ 1000 / 999 * (σ ^ 2)⁻¹ := hkup
        _ ≤ 2 ^ 2 / σ ^ 2 := by rw [div_eq_mul_inv (2 ^ 2)]; gcongr; norm_num
    have := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_sq (by positivity)] at this
    calc σ * √κ ≤ σ * (2 / σ) := mul_le_mul_of_nonneg_left this hσ.le
      _ = 2 := by field_simp
  have hGσ : G * σ ≤ G' := by
    rw [hS]
    have h2 := L61b_two_le_sqrt
    have h3 : σ * √κ / √(2 * Real.pi) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    calc G' * (√κ / √(2 * Real.pi)) * σ = G' * (σ * √κ / √(2 * Real.pi)) := by ring
      _ ≤ G' * 1 := mul_le_mul_of_nonneg_left h3 hG'.le
      _ = G' := mul_one _
  have hGlow : 1 / 2 * Gs ≤ G := by
    have he : 1 / 2 ≤ Real.exp (-(((d + 1 : ℕ) : ℝ) * (enorm2 h' * τ))) := by
      have := Real.add_one_le_exp (-(((d + 1 : ℕ) : ℝ) * (enorm2 h' * τ)))
      rw [L61b_cast] at this ⊢; linarith
    exact (mul_le_mul_of_nonneg_right he hGs0.le).trans hGlo
  have hDen : 47 / 100 * (Gs * σ) ≤ Den := by
    have : 1 / 2 * Gs * σ ≤ G * σ := mul_le_mul_of_nonneg_right hGlow hσ.le
    nlinarith
  have hDen0 : 0 < Den := lt_of_lt_of_le (by positivity) hDen
  have hX0 : 0 < X := Real.exp_pos _
  rw [div_le_iff₀ hDen0]
  calc N ≤ 3 * Gs * X := hNX
    _ ≤ 12 / σ * X * (47 / 100 * (Gs * σ)) := by
        have : 12 / σ * X * (47 / 100 * (Gs * σ)) = 5.64 * Gs * X := by field_simp; ring
        rw [this]; nlinarith [mul_pos hGs0 hX0]
    _ ≤ 12 / σ * X * Den := mul_le_mul_of_nonneg_left hDen (by positivity)

/-! ## (2.17)–(2.19) and Lemma 2.14 -/

theorem L61b_exp_bounds {A v u T : ℝ} (hA : 0 < A) (hu : 0 ≤ u)
    (hv : v = A * Real.exp (-(u / 2)) * Real.exp T) (hT : |T| ≤ 37 / 100 + 7 / 100 * u) :
    A * (1 / 2) * Real.exp (-u) ≤ v ∧ v ≤ A * 2 * Real.exp (-(u / 4)) := by
  have hA2 := abs_le.mp hT
  have e37 : 63 / 100 ≤ Real.exp (-(37 / 100)) := by
    have := Real.add_one_le_exp (-(37 / 100 : ℝ)); linarith
  have e2 : Real.exp (37 / 100) ≤ 2 := by
    have h0 : 0 < Real.exp (-(37 / 100)) := Real.exp_pos _
    have : Real.exp (37 / 100) * Real.exp (-(37 / 100)) = 1 := by
      rw [← Real.exp_add]; simp
    nlinarith
  rw [hv, mul_assoc A (Real.exp _) (Real.exp _), ← Real.exp_add]
  constructor
  · have h1 : Real.exp (-u) * Real.exp (-(37 / 100)) ≤ Real.exp (-(u / 2) + T) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    have h3 : Real.exp (-u) * (1 / 2) ≤ Real.exp (-u) * Real.exp (-(37 / 100)) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    calc A * (1 / 2) * Real.exp (-u) = A * (Real.exp (-u) * (1 / 2)) := by ring
      _ ≤ A * Real.exp (-(u / 2) + T) := mul_le_mul_of_nonneg_left (h3.trans h1) hA.le
  · have h1 : Real.exp (-(u / 2) + T) ≤ Real.exp (-(u / 4)) * Real.exp (37 / 100) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    have h3 : Real.exp (-(u / 4)) * Real.exp (37 / 100) ≤ Real.exp (-(u / 4)) * 2 :=
      mul_le_mul_of_nonneg_left e2 (Real.exp_pos _).le
    calc A * Real.exp (-(u / 2) + T) ≤ A * (Real.exp (-(u / 4)) * 2) :=
          mul_le_mul_of_nonneg_left (h1.trans h3) hA.le
      _ = A * 2 * Real.exp (-(u / 4)) := by ring

set_option maxHeartbeats 1000000 in
theorem L61b_bounds {τ σ : ℝ} {F : Measure (Vec (d + 1))} (hH : Hyp214 d τ σ F)
    (hsm1 : τ * ((d : ℝ) + 1) ^ ((3 : ℝ) / 2) ≤ 1 / 1000 * σ)
    {p : Vec (d + 1) → ℝ} (hp : IsContDensity F p) (x' : Vec d)
    (hx' : ‖x'‖ ≤ 1 / 5000 * σ ^ 2 / (((d : ℝ) + 1) ^ ((3 : ℝ) / 2) * τ)) :
    L61_Bounds (1 / 5000) 400 12 (1 / 20000) d τ σ F p x' := by
  have hτ := hH.1
  have hσ := (L61_hyp_astar hH).1.2.1
  obtain ⟨hx5, hsm, hX, hεb, hεn⟩ := L61b_setup hH hsm1 x' hx'
  have hn1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have hs1 : 1 ≤ √((d : ℝ) + 1) := Real.one_le_sqrt.mpr hn1
  set c := τ * enorm2 x' / σ ^ 2 with hc
  have hc0 : 0 ≤ c := div_nonneg (mul_nonneg hτ.le (ClassA_enorm2_nonneg _)) (sq_nonneg σ)
  have hcn : ((d : ℝ) + 1) * c ≤ 1 / 5000 := by
    rw [hc, mul_div_assoc', div_le_iff₀ (by positivity)]; linarith
  have hc1 : c ≤ 1 / 5000 := by nlinarith
  have ha : τ / σ * (((d : ℝ) + 1) * √((d : ℝ) + 1)) ≤ 1 / 1000 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hσ]; linarith
  have hts : 0 ≤ τ / σ := by positivity
  have hs2 := L61b_two_le_sqrt
  -- (2.17) raw ⇒ (2.18)
  have h218 : ∀ w : ℝ, ((d : ℝ) + 1) * τ * |w| ≤ σ ^ 2 / 5000 →
      0 < condDensShift τ F p x' w ∧
      |Real.log (condDensShift τ F p x' w / phiS σ w)| ≤
        368 * (τ / σ) * (((d : ℝ) + 1) * √((d : ℝ) + 1)) + 342 * (τ / σ) * (|w| ^ 3 / σ ^ 3) +
          24 / 5 * c + 12 / 5 * c * (w ^ 2 / σ ^ 2) ∧
      1 / (2 * √(2 * Real.pi) * σ) * Real.exp (-(w ^ 2 / σ ^ 2)) ≤ condDensShift τ F p x' w ∧
      condDensShift τ F p x' w ≤ 2 / (√(2 * Real.pi) * σ) * Real.exp (-(w ^ 2 / (4 * σ ^ 2))) := by
    intro w hw
    obtain ⟨hv, hT⟩ := L61b_small hH hp x' hx5 hsm hεb hεn w hw
    refine ⟨hv, hT, ?_⟩
    rw [← hc] at hT
    have hu0 : 0 ≤ w ^ 2 / σ ^ 2 := by positivity
    have hcube : τ / σ * (|w| ^ 3 / σ ^ 3) ≤ 1 / 5000 * (w ^ 2 / σ ^ 2) := by
      have h1 : τ * |w| / σ ^ 2 ≤ 1 / 5000 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      have e : τ / σ * (|w| ^ 3 / σ ^ 3) = τ * |w| / σ ^ 2 * (w ^ 2 / σ ^ 2) := by
        rw [← sq_abs w]; field_simp
      rw [e]; exact mul_le_mul_of_nonneg_right h1 hu0
    have hcu := mul_le_mul_of_nonneg_right hc1 hu0
    have hTb : |Real.log (condDensShift τ F p x' w / phiS σ w)| ≤
        37 / 100 + 7 / 100 * (w ^ 2 / σ ^ 2) := by
      refine hT.trans ?_
      have : 342 * (τ / σ) * (|w| ^ 3 / σ ^ 3) = 342 * (τ / σ * (|w| ^ 3 / σ ^ 3)) := by ring
      linarith
    have hφ := L61b_phiS hσ w
    have hφ0 : 0 < phiS σ w := by rw [hφ]; positivity
    have hvφ : condDensShift τ F p x' w = (√(2 * Real.pi) * σ)⁻¹ *
        Real.exp (-((w ^ 2 / σ ^ 2) / 2)) *
        Real.exp (Real.log (condDensShift τ F p x' w / phiS σ w)) := by
      rw [Real.exp_log (div_pos hv hφ0)]
      have : (√(2 * Real.pi) * σ)⁻¹ * Real.exp (-(w ^ 2 / σ ^ 2 / 2)) = phiS σ w := by
        rw [hφ]; congr 3; ring
      rw [this]; field_simp
    obtain ⟨b1, b2⟩ := L61b_exp_bounds (by positivity) hu0 hvφ hTb
    have e1 : 1 / (2 * √(2 * Real.pi) * σ) = (√(2 * Real.pi) * σ)⁻¹ * (1 / 2) := by field_simp
    have e2 : 2 / (√(2 * Real.pi) * σ) = (√(2 * Real.pi) * σ)⁻¹ * 2 := by field_simp
    have e3 : w ^ 2 / (4 * σ ^ 2) = w ^ 2 / σ ^ 2 / 4 := by ring
    rw [e1, e2, e3]
    exact ⟨b1, b2⟩
  have hwc : ∀ w : ℝ, |w| ≤ 1 / 5000 * σ ^ 2 / (((d : ℝ) + 1) * τ) →
      ((d : ℝ) + 1) * τ * |w| ≤ σ ^ 2 / 5000 := fun w hw => by
    rw [le_div_iff₀ (by positivity)] at hw; linarith
  refine ⟨fun w hw => ?_, fun w => ?_⟩
  · obtain ⟨hv, hT, hlo, hup⟩ := h218 w (hwc w hw)
    refine ⟨⟨hv, hT.trans ?_⟩, hlo, hup⟩
    rw [L61b_rpow32]
    have e : c = τ / σ * (enorm2 x' / σ) := by rw [hc]; field_simp
    have hu0 : 0 ≤ w ^ 2 / σ ^ 2 := by positivity
    have hb0 : 0 ≤ τ / σ * (|w| ^ 3 / σ ^ 3) := by positivity
    have hk : 0 ≤ ((d : ℝ) + 1 - 1) * c * (1 + w ^ 2 / σ ^ 2) := by
      have : 0 ≤ (d : ℝ) + 1 - 1 := by linarith
      positivity
    have hR0 : 0 ≤ τ / σ * (((d : ℝ) + 1) * √((d : ℝ) + 1)) := by positivity
    have e2 : 400 * (τ / σ) * (((d : ℝ) + 1) * √((d : ℝ) + 1) +
        ((d : ℝ) + 1) * (enorm2 x' / σ) * (1 + w ^ 2 / σ ^ 2) + |w| ^ 3 / σ ^ 3) =
        400 * (τ / σ * (((d : ℝ) + 1) * √((d : ℝ) + 1))) +
        400 * (((d : ℝ) + 1) * c * (1 + w ^ 2 / σ ^ 2)) + 400 * (τ / σ * (|w| ^ 3 / σ ^ 3)) := by
      rw [e]; ring
    rw [e2]
    nlinarith [mul_nonneg hc0 hu0]
  · rcases le_or_gt (((d : ℝ) + 1) * τ * |w|) (σ ^ 2 / 5000) with hw | hw
    · obtain ⟨-, -, -, hup⟩ := h218 w hw
      refine hup.trans ?_
      have h1 : 2 / (√(2 * Real.pi) * σ) ≤ 12 / σ := by
        rw [div_le_div_iff₀ (by positivity) hσ]; nlinarith
      have h2 : Real.exp (-(w ^ 2 / (4 * σ ^ 2))) ≤
          Real.exp (-(min (w ^ 2 / (4 * σ ^ 2)) (1 / 20000 * |w| / (((d : ℝ) + 1) * τ)))) :=
        Real.exp_le_exp.mpr (neg_le_neg (min_le_left _ _))
      exact mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
    · refine (L61b_tail hH hp x' hx5 hsm hεn w hw).trans ?_
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (neg_le_neg (min_le_right _ _))) (by positivity)

theorem L61b_analytic : L61_Analytic := by
  refine ⟨1 / 1000, 1 / 5000, 1 / 5000, 400, 12, 1 / 20000, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, ?_⟩
  intro d τ σ F hH hsm p hp x' hx'
  exact L61b_bounds hH hsm hp x' hx'

/-- **Lemma 2.14 of Zaitsev (1998) = Lemma 6.1 of Zaitsev (1996b).** -/
theorem lemma214 : Imported.Lemma214 := L61_lemma214_of_analytic L61b_analytic

end Zaitsev.Z96
