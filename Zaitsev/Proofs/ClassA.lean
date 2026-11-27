import Zaitsev.Imported

/-!
# Zaitsev (1998): the class `A_d(τ)` (WP1)

Proofs of the Section-2 statements about the class `A_d(τ)` (`Zaitsev.classA_mono`, …,
`Zaitsev.remark_2_9`).  Helper lemmas are prefixed `ClassA_`.
-/

open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

namespace Zaitsev.Proved

/-! ## Elementary facts on `enorm2`, `cnorm2`, `dot`, `covQuad` -/

theorem ClassA_cnorm2_nonneg {d : ℕ} (z : Fin d → ℂ) : 0 ≤ cnorm2 z := Real.sqrt_nonneg _

theorem ClassA_enorm2_nonneg {d : ℕ} (x : Vec d) : 0 ≤ enorm2 x := Real.sqrt_nonneg _

theorem ClassA_covQuad_nonneg {d : ℕ} (F : Measure (Vec d)) (v : Vec d) : 0 ≤ covQuad F v := by
  unfold covQuad; exact integral_nonneg fun x => sq_nonneg _

theorem ClassA_cnorm2_ofReal {d : ℕ} (r : Vec d) : cnorm2 (ofReal r) = enorm2 r := by
  simp [cnorm2, enorm2, ofReal, Complex.normSq_ofReal, pow_two]

theorem ClassA_enorm2_smul {d : ℕ} (c : ℝ) (v : Vec d) : enorm2 (c • v) = |c| * enorm2 v := by
  unfold enorm2
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg c), Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Pi.smul_apply, smul_eq_mul]; ring

theorem ClassA_enorm2_neg {d : ℕ} (v : Vec d) : enorm2 (-v) = enorm2 v := by
  simp [enorm2]

theorem ClassA_dot_smul {d : ℕ} (c : ℝ) (v x : Vec d) : dot (c • v) x = c * dot v x := by
  simp [dot, Finset.mul_sum, mul_assoc]

theorem ClassA_dot_neg {d : ℕ} (v x : Vec d) : dot (-v) x = -dot v x := by
  simp [dot]

theorem ClassA_dot_add_right {d : ℕ} (v x y : Vec d) : dot v (x + y) = dot v x + dot v y := by
  simp [dot, mul_add, Finset.sum_add_distrib]

theorem ClassA_dot_cont {d : ℕ} (v : Vec d) : Continuous (fun x : Vec d => dot v x) := by
  unfold dot; fun_prop

theorem ClassA_cexp_cont {d : ℕ} (z : Fin d → ℂ) :
    Continuous (fun x : Vec d => Complex.exp (∑ i, z i * (x i : ℂ))) := by
  fun_prop

/-! ## Integrability consequences of `IsLogLaplace` -/

theorem ClassA_int_exp {d : ℕ} {τ : ℝ} {F : Measure (Vec d)} {φ : (Fin d → ℂ) → ℂ}
    (hL : IsLogLaplace τ F φ) (r : Vec d) (hr : enorm2 r * τ < 1) :
    Integrable (fun x => Real.exp (dot r x)) F := by
  have h := (hL.2.2 (ofReal r) (by rwa [ClassA_cnorm2_ofReal])).1
  refine h.norm.congr (Eventually.of_forall fun x => ?_)
  simp [Complex.norm_exp, Complex.re_sum, dot, ofReal]

theorem ClassA_sq_le_exp (t : ℝ) : t ^ 2 ≤ 2 * (Real.exp t + Real.exp (-t)) := by
  have h1 := Real.quadratic_le_exp_of_nonneg (abs_nonneg t)
  have h2 : Real.exp |t| ≤ Real.exp t + Real.exp (-t) := by
    rcases abs_cases t with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; linarith [Real.exp_pos (-t)]
    · rw [h]; linarith [Real.exp_pos t]
  have h3 : |t| ^ 2 = t ^ 2 := sq_abs t
  nlinarith [abs_nonneg t]

theorem ClassA_exists_eps {d : ℕ} (τ : ℝ) (v : Vec d) :
    ∃ ε : ℝ, 0 < ε ∧ enorm2 (ε • v) * τ < 1 ∧ enorm2 (-(ε • v)) * τ < 1 := by
  set a := enorm2 v * τ
  refine ⟨1 / (|a| + 1), by positivity, ?_, ?_⟩ <;>
  · simp only [ClassA_enorm2_neg, ClassA_enorm2_smul]
    have hpos : (0 : ℝ) < |a| + 1 := by positivity
    rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / (|a| + 1)), mul_assoc]
    change 1 / (|a| + 1) * a < 1
    rw [div_mul_eq_mul_div, one_mul, div_lt_one hpos]
    linarith [le_abs_self a]

theorem ClassA_int_sq {d : ℕ} {τ : ℝ} {F : Measure (Vec d)} {φ : (Fin d → ℂ) → ℂ}
    (hL : IsLogLaplace τ F φ) (v : Vec d) : Integrable (fun x => (dot v x) ^ 2) F := by
  obtain ⟨ε, hε, h1, h2⟩ := ClassA_exists_eps τ v
  have i1 := ClassA_int_exp hL _ h1
  have i2 := ClassA_int_exp hL _ h2
  have hint : Integrable (fun x => 2 / ε ^ 2 * (Real.exp (ε * dot v x) + Real.exp (-(ε * dot v x))))
      F := by
    refine Integrable.const_mul ?_ _
    refine (i1.add i2).congr (Eventually.of_forall fun x => ?_)
    simp [ClassA_dot_smul, ClassA_dot_neg]
  refine hint.mono' ((ClassA_dot_cont v).pow 2).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have := ClassA_sq_le_exp (ε * dot v x)
  calc dot v x ^ 2 = (ε * dot v x) ^ 2 / ε ^ 2 := by field_simp
    _ ≤ 2 * (Real.exp (ε * dot v x) + Real.exp (-(ε * dot v x))) / ε ^ 2 := by gcongr
    _ = _ := by ring

theorem ClassA_int_dot {d : ℕ} {τ : ℝ} {F : Measure (Vec d)} {φ : (Fin d → ℂ) → ℂ}
    [IsFiniteMeasure F] (hL : IsLogLaplace τ F φ) (v : Vec d) :
    Integrable (fun x => dot v x) F := by
  refine ((ClassA_int_sq hL v).add (integrable_const 1)).mono'
    (ClassA_dot_cont v).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, Pi.add_apply]
  nlinarith [abs_nonneg (dot v x), sq_abs (dot v x)]

/-! ## Monotonicity in `τ` -/

/-- **Unnumbered fact (a)** (p. 48): `A_d(τ)` is monotone in `τ`. -/
theorem _root_.Zaitsev.classA_mono :
    ∀ (d : ℕ) (τ τ' : ℝ) (F : Measure (Vec d)), τ ≤ τ' → ClassA d τ F → ClassA d τ' F := by
  intro d τ τ' F hle ⟨hτ, hP, φ, ⟨han, h0, hL⟩, hb⟩
  have hsub : ∀ z : Fin d → ℂ, cnorm2 z * τ' < 1 → cnorm2 z * τ < 1 := fun z hz =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle (ClassA_cnorm2_nonneg z)) hz
  refine ⟨hτ.trans hle, hP, φ, ⟨han.mono (fun z hz => hsub z hz), h0,
    fun z hz => hL z (hsub z hz)⟩, ?_⟩
  intro z hz u v
  refine (hb z (hsub z hz) u v).trans ?_
  have := ClassA_covQuad_nonneg F v
  have := ClassA_enorm2_nonneg u
  gcongr

/-! ## Convolutions -/

theorem ClassA_bind_eq_map_prod {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) [SFinite ν] (f : α → β → γ)
    (hf : Measurable (Function.uncurry f)) :
    μ.bind (fun x => ν.map (f x)) = (μ.prod ν).map (Function.uncurry f) := by
  have hfx : ∀ x, Measurable (f x) := fun x => hf.comp measurable_prodMk_left
  have hmeas : Measurable (fun x => ν.map (f x)) := by
    refine Measure.measurable_of_measurable_coe _ (fun s hs => ?_)
    have : (fun x => ν.map (f x) s) =
        fun x => ν (Prod.mk x ⁻¹' (Function.uncurry f ⁻¹' s)) := by
      funext x
      rw [Measure.map_apply (hfx x) hs]
      rfl
    rw [this]
    exact measurable_measure_prodMk_left (hf hs)
  ext s hs
  rw [Measure.bind_apply hs hmeas.aemeasurable, Measure.map_apply hf hs,
    Measure.prod_apply (hf hs)]
  refine lintegral_congr fun x => ?_
  rw [Measure.map_apply (hfx x) hs]
  rfl

theorem ClassA_convV_eq {d : ℕ} (F G : Measure (Vec d)) [SFinite G] :
    convV F G = (F.prod G).map (fun p => p.1 + p.2) :=
  ClassA_bind_eq_map_prod F G (fun x y => x + y) (measurable_fst.add measurable_snd)

theorem ClassA_meas_add {d : ℕ} : Measurable (fun p : Vec d × Vec d => p.1 + p.2) :=
  measurable_fst.add measurable_snd

theorem ClassA_integral_convV {d : ℕ} (F G : Measure (Vec d)) [SFinite G] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Vec d → E) (hf : Continuous f) :
    ∫ x, f x ∂(convV F G) = ∫ p, f (p.1 + p.2) ∂(F.prod G) := by
  rw [ClassA_convV_eq, integral_map ClassA_meas_add.aemeasurable hf.aestronglyMeasurable]

theorem ClassA_covQuad_convV {d : ℕ} {τ τ' : ℝ} (F G : Measure (Vec d))
    [IsProbabilityMeasure F] [IsProbabilityMeasure G] {φ ψ : (Fin d → ℂ) → ℂ}
    (hF : IsLogLaplace τ F φ) (hG : IsLogLaplace τ' G ψ) (v : Vec d) :
    covQuad (convV F G) v = covQuad F v + covQuad G v := by
  have iF := ClassA_int_dot hF v
  have iG := ClassA_int_dot hG v
  have sF := ClassA_int_sq hF v
  have sG := ClassA_int_sq hG v
  set mF := ∫ x, dot v x ∂F
  set mG := ∫ x, dot v x ∂G
  have hmean : ∫ x, dot v x ∂(convV F G) = mF + mG := by
    rw [ClassA_integral_convV _ _ _ (ClassA_dot_cont v)]
    simp_rw [ClassA_dot_add_right]
    rw [integral_add (iF.comp_fst G) (iG.comp_snd F), integral_fun_fst, integral_fun_snd]
    simp [mF, mG]
  unfold covQuad
  rw [hmean, ClassA_integral_convV _ _ (fun x => (dot v x - (mF + mG)) ^ 2)
    (((ClassA_dot_cont v).sub continuous_const).pow 2)]
  have e : ∀ p : Vec d × Vec d, (dot v (p.1 + p.2) - (mF + mG)) ^ 2 =
      ((dot v p.1 - mF) ^ 2 + 2 * ((dot v p.1 - mF) * (dot v p.2 - mG))) +
        (dot v p.2 - mG) ^ 2 := by
    intro p; rw [ClassA_dot_add_right]; ring
  simp_rw [e]
  have a1 : Integrable (fun x => (dot v x - mF) ^ 2) F := by
    have : (fun x => (dot v x - mF) ^ 2) = fun x => dot v x ^ 2 - 2 * mF * dot v x + mF ^ 2 := by
      funext x; ring
    rw [this]; exact (sF.sub (iF.const_mul _)).add (integrable_const _)
  have a2 : Integrable (fun x => (dot v x - mG) ^ 2) G := by
    have : (fun x => (dot v x - mG) ^ 2) = fun x => dot v x ^ 2 - 2 * mG * dot v x + mG ^ 2 := by
      funext x; ring
    rw [this]; exact (sG.sub (iG.const_mul _)).add (integrable_const _)
  have b1 : Integrable (fun x => dot v x - mF) F := iF.sub (integrable_const _)
  have b2 : Integrable (fun x => dot v x - mG) G := iG.sub (integrable_const _)
  rw [integral_add _ (a2.comp_snd F), integral_add (a1.comp_fst G) _,
    integral_fun_fst (fun x => (dot v x - mF) ^ 2),
    integral_fun_snd (fun x => (dot v x - mG) ^ 2), integral_const_mul, integral_prod_mul (fun x => dot v x - mF)
      (fun y => dot v y - mG)]
  have : ∫ x, (dot v x - mF) ∂F = 0 := by
    rw [integral_sub iF (integrable_const _)]; simp [mF]
  · rw [this]; simp; rfl
  · exact (b1.mul_prod b2).const_mul 2
  · exact (a1.comp_fst G).add ((b1.mul_prod b2).const_mul 2)

theorem ClassA_isProb_convV {d : ℕ} (F G : Measure (Vec d)) [IsProbabilityMeasure F]
    [IsProbabilityMeasure G] : IsProbabilityMeasure (convV F G) := by
  rw [ClassA_convV_eq]; infer_instance

theorem ClassA_isLogLaplace_convV {d : ℕ} {τ : ℝ} (F G : Measure (Vec d)) [SFinite F]
    [SFinite G]
    {φ ψ : (Fin d → ℂ) → ℂ} (hF : IsLogLaplace τ F φ) (hG : IsLogLaplace τ G ψ) :
    IsLogLaplace τ (convV F G) (φ + ψ) := by
  refine ⟨hF.1.add hG.1, by simp [hF.2.1, hG.2.1], fun z hz => ?_⟩
  obtain ⟨iF, eF⟩ := hF.2.2 z hz
  obtain ⟨iG, eG⟩ := hG.2.2 z hz
  have hsplit : ∀ p : Vec d × Vec d, Complex.exp (∑ i, z i * ((p.1 + p.2) i : ℂ)) =
      Complex.exp (∑ i, z i * (p.1 i : ℂ)) * Complex.exp (∑ i, z i * (p.2 i : ℂ)) := by
    intro p
    rw [← Complex.exp_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_add]
  constructor
  · rw [ClassA_convV_eq, integrable_map_measure (ClassA_cexp_cont z).aestronglyMeasurable
      ClassA_meas_add.aemeasurable]
    have := iF.mul_prod iG
    refine this.congr (Eventually.of_forall fun p => ?_)
    simp only [Function.comp_apply]
    rw [hsplit]
  · rw [cLaplace, ClassA_integral_convV _ _ _ (ClassA_cexp_cont z)]
    simp_rw [hsplit]
    rw [integral_prod_mul (fun x : Vec d => Complex.exp (∑ i, z i * (x i : ℂ)))
      (fun y : Vec d => Complex.exp (∑ i, z i * (y i : ℂ))), Pi.add_apply, Complex.exp_add, eF, eG]
    rfl

/-- **Unnumbered fact (b)** (p. 48): `A_d(τ)` is closed under convolution. -/
theorem _root_.Zaitsev.classA_conv :
    ∀ (d : ℕ) (τ : ℝ) (F G : Measure (Vec d)), ClassA d τ F → ClassA d τ G →
      ClassA d τ (convV F G) := by
  intro d τ F G ⟨hτ, hPF, φ, hφ, hbφ⟩ ⟨_, hPG, ψ, hψ, hbψ⟩
  have := hPF; have := hPG
  refine ⟨hτ, ClassA_isProb_convV F G, φ + ψ, ClassA_isLogLaplace_convV F G hφ hψ, ?_⟩
  intro z hz u v
  have hzU : z ∈ {z | cnorm2 z * τ < 1} := hz
  rw [iteratedFDeriv_add_apply (hφ.1 z hzU).contDiffAt (hψ.1 z hzU).contDiffAt,
    ContinuousMultilinearMap.add_apply, ClassA_covQuad_convV F G hφ hψ v]
  refine (norm_add_le _ _).trans ?_
  have := hbφ z hz u v
  have := hbψ z hz u v
  nlinarith

/-! ## `PairR` with `ε = 0`, monotonicity -/

theorem ClassA_isLogLaplace_mono {d : ℕ} {τ τ' : ℝ} {F : Measure (Vec d)}
    {φ : (Fin d → ℂ) → ℂ} (hle : τ ≤ τ') (hL : IsLogLaplace τ F φ) : IsLogLaplace τ' F φ := by
  have hsub : ∀ z : Fin d → ℂ, cnorm2 z * τ' < 1 → cnorm2 z * τ < 1 := fun z hz =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle (ClassA_cnorm2_nonneg z)) hz
  exact ⟨hL.1.mono (fun z hz => hsub z hz), hL.2.1, fun z hz => hL.2.2 z (hsub z hz)⟩

theorem ClassA_pairR0_iff {d : ℕ} {τ : ℝ} {F₁ F₂ : Measure (Vec d)} :
    PairR d τ 0 F₁ F₂ ↔ ClassA d τ F₁ ∧ ClassA d τ F₂ ∧
      ∃ φ₁ φ₂ : (Fin d → ℂ) → ℂ, IsLogLaplace τ F₁ φ₁ ∧ IsLogLaplace τ F₂ φ₂ ∧
        ∀ u v : Vec d,
          iteratedFDeriv ℂ 3 φ₁ 0 ![ofReal u, ofReal v, ofReal v] =
            iteratedFDeriv ℂ 3 φ₂ 0 ![ofReal u, ofReal v, ofReal v] ∧
          iteratedFDeriv ℂ 2 φ₁ 0 ![ofReal v, ofReal v] =
            iteratedFDeriv ℂ 2 φ₂ 0 ![ofReal v, ofReal v] := by
  constructor
  · rintro ⟨h1, h2, φ₁, φ₂, l1, l2, h⟩
    refine ⟨h1, h2, φ₁, φ₂, l1, l2, fun u v => ?_⟩
    obtain ⟨a, b⟩ := h u v
    simp only [zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      norm_le_zero_iff, sub_eq_zero] at a b
    exact ⟨a, b⟩
  · rintro ⟨h1, h2, φ₁, φ₂, l1, l2, h⟩
    refine ⟨h1, h2, φ₁, φ₂, l1, l2, fun u v => ⟨?_, ?_⟩⟩
    · rw [(h u v).1]; simp
    · rw [(h u v).2]; simp

theorem ClassA_pairR_mono {d : ℕ} {τ τ' : ℝ} {F₁ F₂ : Measure (Vec d)} (hle : τ ≤ τ')
    (h : PairR d τ 0 F₁ F₂) : PairR d τ' 0 F₁ F₂ := by
  rw [ClassA_pairR0_iff] at h ⊢
  obtain ⟨h1, h2, φ₁, φ₂, l1, l2, he⟩ := h
  exact ⟨classA_mono d τ τ' F₁ hle h1, classA_mono d τ τ' F₂ hle h2, φ₁, φ₂,
    ClassA_isLogLaplace_mono hle l1, ClassA_isLogLaplace_mono hle l2, he⟩

theorem ClassA_ball_open {d : ℕ} (τ : ℝ) : IsOpen {z : Fin d → ℂ | cnorm2 z * τ < 1} := by
  have : Continuous (fun z : Fin d → ℂ => cnorm2 z) := by
    unfold cnorm2
    exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ =>
      Complex.continuous_normSq.comp (continuous_apply i))
  exact isOpen_lt (this.mul continuous_const) continuous_const

theorem ClassA_zero_mem {d : ℕ} (τ : ℝ) : cnorm2 (0 : Fin d → ℂ) * τ < 1 := by
  simp [cnorm2]

/-- `A_d(τ)` and `PairR` are closed under convolution (pair version). -/
theorem ClassA_pairR_conv {d : ℕ} {τ : ℝ} {F₁ G₁ F₂ G₂ : Measure (Vec d)}
    (h : PairR d τ 0 F₁ G₁) (h' : PairR d τ 0 F₂ G₂) :
    PairR d τ 0 (convV F₁ F₂) (convV G₁ G₂) := by
  rw [ClassA_pairR0_iff] at h h' ⊢
  obtain ⟨a1, b1, φ₁, ψ₁, l1, m1, e1⟩ := h
  obtain ⟨a2, b2, φ₂, ψ₂, l2, m2, e2⟩ := h'
  have := a1.2.1; have := a2.2.1; have := b1.2.1; have := b2.2.1
  refine ⟨classA_conv d τ F₁ F₂ a1 a2, classA_conv d τ G₁ G₂ b1 b2, φ₁ + φ₂, ψ₁ + ψ₂,
    ClassA_isLogLaplace_convV F₁ F₂ l1 l2, ClassA_isLogLaplace_convV G₁ G₂ m1 m2,
    fun u v => ?_⟩
  have z0 : (0 : Fin d → ℂ) ∈ {z | cnorm2 z * τ < 1} := ClassA_zero_mem τ
  rw [iteratedFDeriv_add_apply (l1.1 0 z0).contDiffAt (l2.1 0 z0).contDiffAt,
    iteratedFDeriv_add_apply (m1.1 0 z0).contDiffAt (m2.1 0 z0).contDiffAt,
    iteratedFDeriv_add_apply (l1.1 0 z0).contDiffAt (l2.1 0 z0).contDiffAt,
    iteratedFDeriv_add_apply (m1.1 0 z0).contDiffAt (m2.1 0 z0).contDiffAt]
  simp only [ContinuousMultilinearMap.add_apply]
  exact ⟨by rw [(e1 u v).1, (e2 u v).1], by rw [(e1 u v).2, (e2 u v).2]⟩

/-! ## Linear images (Lemma 2.5, Corollary 2.6) -/

/-- real transpose action `v ↦ Aᵀ v`. -/
def ClassA_AT {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (v : Vec m) : Vec d :=
  fun j => ∑ i, A i j * v i

/-- complex transpose action `z ↦ Aᵀ z` as a continuous linear map. -/
def ClassA_Lc {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) : (Fin m → ℂ) →L[ℂ] (Fin d → ℂ) :=
  LinearMap.toContinuousLinearMap (Matrix.mulVecLin ((A.map (fun a : ℝ => (a : ℂ))).transpose))

theorem ClassA_Lc_apply {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (z : Fin m → ℂ) (j : Fin d) :
    ClassA_Lc A z j = ∑ i, (A i j : ℂ) * z i := by
  simp [ClassA_Lc, Matrix.vecMul, dotProduct, mul_comm]

theorem ClassA_Lc_ofReal {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (u : Vec m) :
    ClassA_Lc A (ofReal u) = ofReal (ClassA_AT A u) := by
  funext j; simp [ClassA_Lc_apply, ClassA_AT, ofReal]

theorem ClassA_Lc_sum {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (z : Fin m → ℂ) (x : Vec d) :
    ∑ j, ClassA_Lc A z j * (x j : ℂ) = ∑ i, z i * ((A.mulVec x) i : ℂ) := by
  simp only [ClassA_Lc_apply, Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem ClassA_dot_affine {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (y v : Vec m) (x : Vec d) :
    dot v (A.mulVec x + y) = dot (ClassA_AT A v) x + dot v y := by
  simp only [dot, ClassA_AT, Pi.add_apply, Matrix.mulVec, dotProduct, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem ClassA_cs {d : ℕ} (w t : Vec d) : ∑ i, w i * t i ≤ enorm2 w * enorm2 t := by
  unfold enorm2
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun i _ => sq_nonneg (w i))]
  exact (le_abs_self _).trans (Real.abs_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq _ _ _))

theorem ClassA_sumsq_le_one {d : ℕ} {x : Vec d} (hx : enorm2 x ≤ 1) : ∑ j, x j ^ 2 ≤ 1 := by
  have h0 : 0 ≤ ∑ j, x j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have := Real.sq_sqrt h0
  have h1 : 0 ≤ Real.sqrt (∑ j, x j ^ 2) := Real.sqrt_nonneg _
  unfold enorm2 at hx
  nlinarith

theorem ClassA_opNorm2_bdd {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) :
    BddAbove ((fun x => enorm2 (A.mulVec x)) '' {x | enorm2 x ≤ 1}) := by
  refine ⟨Real.sqrt (∑ i, ∑ j, A i j ^ 2), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  unfold enorm2
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun i _ => ?_
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => A i j) x
  have hx' := ClassA_sumsq_le_one hx
  calc (A.mulVec x i) ^ 2 = (∑ j, A i j * x j) ^ 2 := rfl
    _ ≤ (∑ j, A i j ^ 2) * ∑ j, x j ^ 2 := h
    _ ≤ (∑ j, A i j ^ 2) * 1 :=
        mul_le_mul_of_nonneg_left hx' (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ = _ := mul_one _

theorem ClassA_opNorm2_nonneg {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) : 0 ≤ opNorm2 A :=
  le_csSup_of_le (ClassA_opNorm2_bdd A) ⟨0, by simp [enorm2], rfl⟩ (ClassA_enorm2_nonneg _)

theorem ClassA_eq_zero_of_enorm2 {d : ℕ} {x : Vec d} (hx : enorm2 x = 0) : x = 0 := by
  funext i
  have hs : ∑ j, x j ^ 2 = 0 := by
    unfold enorm2 at hx
    rwa [Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hx
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (x j))).1 hs i
    (Finset.mem_univ _)
  simpa using this

theorem ClassA_opNorm2_le {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (x : Vec d) :
    enorm2 (A.mulVec x) ≤ opNorm2 A * enorm2 x := by
  by_cases hx : enorm2 x = 0
  · rw [ClassA_eq_zero_of_enorm2 hx]; simp [enorm2]
  · have hpos : 0 < enorm2 x := lt_of_le_of_ne (ClassA_enorm2_nonneg x) (Ne.symm hx)
    have hmem : enorm2 (A.mulVec ((enorm2 x)⁻¹ • x)) ∈
        (fun x => enorm2 (A.mulVec x)) '' {x | enorm2 x ≤ 1} := by
      refine ⟨_, ?_, rfl⟩
      show enorm2 ((enorm2 x)⁻¹ • x) ≤ 1
      rw [ClassA_enorm2_smul, abs_of_pos (inv_pos.2 hpos), inv_mul_cancel₀ hpos.ne']
    have := le_csSup (ClassA_opNorm2_bdd A) hmem
    rw [Matrix.mulVec_smul, ClassA_enorm2_smul, abs_of_pos (inv_pos.2 hpos),
      inv_mul_le_iff₀ hpos] at this
    change enorm2 (A.mulVec x) ≤ enorm2 x * opNorm2 A at this
    linarith

theorem ClassA_AT_le {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (w : Vec m) :
    enorm2 (ClassA_AT A w) ≤ opNorm2 A * enorm2 w := by
  set s := ClassA_AT A w with hs
  have e1 : enorm2 s ^ 2 = ∑ i, w i * (A.mulVec s) i := by
    rw [enorm2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    calc ∑ j, s j ^ 2 = ∑ j, (∑ i, A i j * w i) * s j :=
          Finset.sum_congr rfl fun j _ => by rw [pow_two]; rfl
      _ = ∑ i, w i * (A.mulVec s) i := by
          simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have key : enorm2 s ^ 2 ≤ enorm2 w * (opNorm2 A * enorm2 s) := by
    rw [e1]
    exact (ClassA_cs w _).trans
      (mul_le_mul_of_nonneg_left (ClassA_opNorm2_le A s) (ClassA_enorm2_nonneg w))
  rcases (ClassA_enorm2_nonneg s).eq_or_lt with h | h
  · rw [← h]; exact mul_nonneg (ClassA_opNorm2_nonneg A) (ClassA_enorm2_nonneg w)
  · have : enorm2 s * enorm2 s ≤ (opNorm2 A * enorm2 w) * enorm2 s := by nlinarith
    exact le_of_mul_le_mul_right this h

theorem ClassA_cnorm2_eq {k : ℕ} (w : Fin k → ℂ) :
    cnorm2 w = Real.sqrt (enorm2 (fun i => (w i).re) ^ 2 + enorm2 (fun i => (w i).im) ^ 2) := by
  unfold cnorm2 enorm2
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), ← Finset.sum_add_distrib]
  simp [Complex.normSq_apply, pow_two]

theorem ClassA_Lc_cnorm2 {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (z : Fin m → ℂ) :
    cnorm2 (ClassA_Lc A z) ≤ opNorm2 A * cnorm2 z := by
  have hre : (fun j => (ClassA_Lc A z j).re) = ClassA_AT A (fun i => (z i).re) := by
    funext j; simp [ClassA_Lc_apply, ClassA_AT, Complex.re_sum]
  have him : (fun j => (ClassA_Lc A z j).im) = ClassA_AT A (fun i => (z i).im) := by
    funext j; simp [ClassA_Lc_apply, ClassA_AT, Complex.im_sum]
  rw [ClassA_cnorm2_eq, ClassA_cnorm2_eq z, hre, him]
  have hK := ClassA_opNorm2_nonneg A
  rw [← Real.sqrt_sq hK, ← Real.sqrt_mul (sq_nonneg _)]
  apply Real.sqrt_le_sqrt
  have h1 := ClassA_AT_le A (fun i => (z i).re)
  have h2 := ClassA_AT_le A (fun i => (z i).im)
  have n1 := ClassA_enorm2_nonneg (ClassA_AT A (fun i => (z i).re))
  have n2 := ClassA_enorm2_nonneg (ClassA_AT A (fun i => (z i).im))
  have q1 : enorm2 (ClassA_AT A (fun i => (z i).re)) ^ 2 ≤
      (opNorm2 A * enorm2 (fun i => (z i).re)) ^ 2 := pow_le_pow_left₀ n1 h1 2
  have q2 : enorm2 (ClassA_AT A (fun i => (z i).im)) ^ 2 ≤
      (opNorm2 A * enorm2 (fun i => (z i).im)) ^ 2 := pow_le_pow_left₀ n2 h2 2
  nlinarith

/-- iterated derivative of `φ ∘ g` for an analytic `φ` on an open set and a CLM `g`. -/
theorem ClassA_iter_comp_clm {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup G] [NormedSpace ℂ G] {U : Set E} (hU : IsOpen U) {φ : E → ℂ}
    (han : AnalyticOnNhd ℂ φ U) (g : G →L[ℂ] E) {w : G} (hw : g w ∈ U) (n : ℕ) :
    iteratedFDeriv ℂ n (φ ∘ g) w =
      (iteratedFDeriv ℂ n φ (g w)).compContinuousLinearMap fun _ => g := by
  have hU' : IsOpen (g ⁻¹' U) := hU.preimage g.continuous
  rw [← iteratedFDerivWithin_of_isOpen n hU' hw,
    g.iteratedFDerivWithin_comp_right (han.contDiffOn_of_completeSpace (n := n))
      hU.uniqueDiffOn hU'.uniqueDiffOn hw le_rfl,
    iteratedFDerivWithin_of_isOpen n hU hw]

theorem ClassA_iter_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (ℓ : E →L[ℂ] F) (k : ℕ) (x : E) :
    iteratedFDeriv ℂ (k + 2) ℓ x = 0 := by
  rw [iteratedFDeriv_succ_eq_comp_right]
  have : (fun y => fderiv ℂ ℓ y) = fun _ => ℓ := funext fun y => ℓ.fderiv
  rw [this, Function.comp_apply, iteratedFDeriv_succ_const]
  exact (continuousMultilinearCurryRightEquiv' ℂ (k + 1) E F).symm.map_zero

/-- the linear functional `z ↦ ⟨z, y⟩`. -/
def ClassA_ell {m : ℕ} (y : Vec m) : (Fin m → ℂ) →L[ℂ] ℂ :=
  ∑ i, (y i : ℂ) • ContinuousLinearMap.proj i

theorem ClassA_ell_apply {m : ℕ} (y : Vec m) (z : Fin m → ℂ) :
    ClassA_ell y z = ∑ i, z i * (y i : ℂ) := by
  simp [ClassA_ell, mul_comm]

/-- log-Laplace transform of `L(Aξ + y)`. -/
def ClassA_rho {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (y : Vec m)
    (φ : (Fin d → ℂ) → ℂ) : (Fin m → ℂ) → ℂ :=
  (φ ∘ ClassA_Lc A) + ⇑(ClassA_ell y)

theorem ClassA_rho_iter {m d : ℕ} {τ : ℝ} (A : Matrix (Fin m) (Fin d) ℝ) (y : Vec m)
    {φ : (Fin d → ℂ) → ℂ} (han : AnalyticOnNhd ℂ φ {z | cnorm2 z * τ < 1}) {z : Fin m → ℂ}
    (hz : cnorm2 (ClassA_Lc A z) * τ < 1) (n : ℕ) (hn : 2 ≤ n) (ms : Fin n → (Fin m → ℂ)) :
    iteratedFDeriv ℂ n (ClassA_rho A y φ) z ms =
      iteratedFDeriv ℂ n φ (ClassA_Lc A z) (fun i => ClassA_Lc A (ms i)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have h1 : ContDiffAt ℂ (k + 2) (φ ∘ ClassA_Lc A) z :=
    ((han _ hz).comp ((ClassA_Lc A).analyticAt z)).contDiffAt
  have h2 : ContDiffAt ℂ (k + 2) (ClassA_ell y) z := (ClassA_ell y).contDiff.contDiffAt
  rw [ClassA_rho, iteratedFDeriv_add_apply h1 h2, ClassA_iter_clm,
    ClassA_iter_comp_clm (ClassA_ball_open τ) han _ hz]
  simp [ContinuousMultilinearMap.compContinuousLinearMap_apply]

theorem ClassA_lc_mapsto {m d : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) (A : Matrix (Fin m) (Fin d) ℝ)
    (z : Fin m → ℂ) (hz : cnorm2 z * (opNorm2 A * τ) < 1) : cnorm2 (ClassA_Lc A z) * τ < 1 := by
  refine lt_of_le_of_lt ?_ hz
  calc cnorm2 (ClassA_Lc A z) * τ ≤ (opNorm2 A * cnorm2 z) * τ :=
        mul_le_mul_of_nonneg_right (ClassA_Lc_cnorm2 A z) hτ
    _ = cnorm2 z * (opNorm2 A * τ) := by ring

theorem ClassA_affine_cont {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (y : Vec m) :
    Continuous (fun x : Vec d => A.mulVec x + y) :=
  (LinearMap.continuous_of_finiteDimensional (Matrix.mulVecLin A)).add continuous_const

theorem ClassA_isLogLaplace_map {m d : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) {F : Measure (Vec d)}
    {φ : (Fin d → ℂ) → ℂ} (hL : IsLogLaplace τ F φ) (A : Matrix (Fin m) (Fin d) ℝ)
    (y : Vec m) :
    IsLogLaplace (opNorm2 A * τ) (F.map fun x => A.mulVec x + y) (ClassA_rho A y φ) := by
  have hf : Measurable (fun x : Vec d => A.mulVec x + y) := (ClassA_affine_cont A y).measurable
  refine ⟨fun z hz => ?_, ?_, fun z hz => ?_⟩
  · exact ((hL.1 _ (ClassA_lc_mapsto hτ A z hz)).comp ((ClassA_Lc A).analyticAt z)).add
      ((ClassA_ell y).analyticAt z)
  · simp [ClassA_rho, hL.2.1]
  · obtain ⟨hi, he⟩ := hL.2.2 _ (ClassA_lc_mapsto hτ A z hz)
    have key : ∀ x : Vec d, Complex.exp (∑ i, z i * ((A.mulVec x + y) i : ℂ)) =
        Complex.exp (∑ j, ClassA_Lc A z j * (x j : ℂ)) * Complex.exp (ClassA_ell y z) := by
      intro x
      rw [← Complex.exp_add, ClassA_Lc_sum, ClassA_ell_apply, ← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by simp [mul_add]
    constructor
    · rw [integrable_map_measure (ClassA_cexp_cont z).aestronglyMeasurable hf.aemeasurable]
      exact (hi.mul_const (Complex.exp (ClassA_ell y z))).congr (Eventually.of_forall fun x => by
        simp only [Function.comp_apply, key])
    · rw [cLaplace, integral_map hf.aemeasurable (ClassA_cexp_cont z).aestronglyMeasurable]
      simp_rw [key]
      rw [integral_mul_const, ClassA_rho, Pi.add_apply, Function.comp_apply, Complex.exp_add,
        he]
      rfl

theorem ClassA_covQuad_map {m d : ℕ} {τ : ℝ} {F : Measure (Vec d)} [IsProbabilityMeasure F]
    {φ : (Fin d → ℂ) → ℂ} (hL : IsLogLaplace τ F φ) (A : Matrix (Fin m) (Fin d) ℝ)
    (y v : Vec m) :
    covQuad (F.map fun x => A.mulVec x + y) v = covQuad F (ClassA_AT A v) := by
  have hf : Measurable (fun x : Vec d => A.mulVec x + y) := (ClassA_affine_cont A y).measurable
  have hmean : ∫ x, dot v x ∂(F.map fun x => A.mulVec x + y) =
      ∫ x, dot (ClassA_AT A v) x ∂F + dot v y := by
    rw [integral_map hf.aemeasurable (ClassA_dot_cont v).aestronglyMeasurable]
    simp_rw [ClassA_dot_affine]
    rw [integral_add (ClassA_int_dot hL _) (integrable_const _)]
    simp
  unfold covQuad
  rw [hmean, integral_map (f := fun x : Vec m =>
      (dot v x - (∫ x, dot (ClassA_AT A v) x ∂F + dot v y)) ^ 2) hf.aemeasurable
    (((ClassA_dot_cont v).sub continuous_const).pow 2).aestronglyMeasurable]
  simp_rw [ClassA_dot_affine]
  congr 1; funext x; ring

theorem ClassA_Lc_vec3 {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (a b c : Vec m) :
    (fun i => ClassA_Lc A (![ofReal a, ofReal b, ofReal c] i)) =
      ![ofReal (ClassA_AT A a), ofReal (ClassA_AT A b), ofReal (ClassA_AT A c)] := by
  funext i; fin_cases i <;> simp [ClassA_Lc_ofReal]

theorem ClassA_Lc_vec2 {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (a b : Vec m) :
    (fun i => ClassA_Lc A (![ofReal a, ofReal b] i)) =
      ![ofReal (ClassA_AT A a), ofReal (ClassA_AT A b)] := by
  funext i; fin_cases i <;> simp [ClassA_Lc_ofReal]

/-- Lemma 2.5, affine part. -/
theorem ClassA_map_affine {m d : ℕ} {τ : ℝ} {F : Measure (Vec d)} (hF : ClassA d τ F)
    (A : Matrix (Fin m) (Fin d) ℝ) (y : Vec m) :
    ClassA m (opNorm2 A * τ) (F.map fun x => A.mulVec x + y) := by
  obtain ⟨hτ, hP, φ, hL, hb⟩ := hF
  have := hP
  refine ⟨mul_nonneg (ClassA_opNorm2_nonneg A) hτ, inferInstance, ClassA_rho A y φ,
    ClassA_isLogLaplace_map hτ hL A y, fun z hz u v => ?_⟩
  have hz' := ClassA_lc_mapsto hτ A z hz
  rw [ClassA_rho_iter A y hL.1 hz' 3 (by norm_num), ClassA_Lc_vec3]
  refine (hb _ hz' _ _).trans ?_
  rw [ClassA_covQuad_map hL A y v]
  have h1 := ClassA_AT_le A u
  have := ClassA_covQuad_nonneg F (ClassA_AT A v)
  calc enorm2 (ClassA_AT A u) * τ * covQuad F (ClassA_AT A v)
      ≤ (opNorm2 A * enorm2 u) * τ * covQuad F (ClassA_AT A v) := by gcongr
    _ = _ := by ring

theorem ClassA_pairR_map {m d : ℕ} {τ : ℝ} {F₁ F₂ : Measure (Vec d)} (h : PairR d τ 0 F₁ F₂)
    (A : Matrix (Fin m) (Fin d) ℝ) (y : Vec m) :
    PairR m (opNorm2 A * τ) 0 (F₁.map fun x => A.mulVec x + y)
      (F₂.map fun x => A.mulVec x + y) := by
  rw [ClassA_pairR0_iff] at h ⊢
  obtain ⟨h1, h2, φ₁, φ₂, l1, l2, he⟩ := h
  have hτ := h1.1
  refine ⟨ClassA_map_affine h1 A y, ClassA_map_affine h2 A y, ClassA_rho A y φ₁,
    ClassA_rho A y φ₂, ClassA_isLogLaplace_map hτ l1 A y, ClassA_isLogLaplace_map hτ l2 A y,
    fun u v => ?_⟩
  have h0 : cnorm2 (ClassA_Lc A 0) * τ < 1 := by rw [map_zero]; exact ClassA_zero_mem τ
  rw [ClassA_rho_iter A y l1.1 h0 3 (by norm_num), ClassA_rho_iter A y l2.1 h0 3 (by norm_num),
    ClassA_rho_iter A y l1.1 h0 2 le_rfl, ClassA_rho_iter A y l2.1 h0 2 le_rfl,
    ClassA_Lc_vec3, ClassA_Lc_vec2, map_zero]
  exact he _ _

/-- a linear map with Euclidean Lipschitz constant `c` has `opNorm2 ≤ c`. -/
theorem ClassA_opNorm2_le_of {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ x, enorm2 (A.mulVec x) ≤ c * enorm2 x) : opNorm2 A ≤ c := by
  refine csSup_le ⟨_, ⟨0, by simp [enorm2], rfl⟩⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  calc enorm2 (A.mulVec x) ≤ c * enorm2 x := hc x
    _ ≤ c * 1 := mul_le_mul_of_nonneg_left hx hc0
    _ = c := mul_one c

theorem ClassA_map_lin {m d : ℕ} {τ : ℝ} {F : Measure (Vec d)} (hF : ClassA d τ F)
    (A : Matrix (Fin m) (Fin d) ℝ) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ x, enorm2 (A.mulVec x) ≤ c * enorm2 x) (f : Vec d → Vec m)
    (hf : ∀ x, f x = A.mulVec x) : ClassA m (c * τ) (F.map f) := by
  have e : f = fun x => A.mulVec x + 0 := funext fun x => by rw [hf, add_zero]
  rw [e]
  exact classA_mono m _ _ _ (mul_le_mul_of_nonneg_right (ClassA_opNorm2_le_of A hc0 hc) hF.1)
    (ClassA_map_affine hF A 0)

theorem ClassA_pairR_lin {m d : ℕ} {τ : ℝ} {F₁ F₂ : Measure (Vec d)} (h : PairR d τ 0 F₁ F₂)
    (A : Matrix (Fin m) (Fin d) ℝ) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ x, enorm2 (A.mulVec x) ≤ c * enorm2 x) (f : Vec d → Vec m)
    (hf : ∀ x, f x = A.mulVec x) : PairR m (c * τ) 0 (F₁.map f) (F₂.map f) := by
  have e : f = fun x => A.mulVec x + 0 := funext fun x => by rw [hf, add_zero]
  rw [e]
  exact ClassA_pairR_mono (mul_le_mul_of_nonneg_right (ClassA_opNorm2_le_of A hc0 hc) h.1.1)
    (ClassA_pairR_map h A 0)

theorem ClassA_smul_mat {d : ℕ} (a : ℝ) (x : Vec d) :
    (a • (1 : Matrix (Fin d) (Fin d) ℝ)).mulVec x = a • x := by
  rw [Matrix.smul_mulVec, Matrix.one_mulVec]

/-- the coordinate-selection matrix of `ι`. -/
def ClassA_selMat {k d : ℕ} (ι : Fin k → Fin d) : Matrix (Fin k) (Fin d) ℝ :=
  fun i j => if ι i = j then 1 else 0

theorem ClassA_selMat_mulVec {k d : ℕ} (ι : Fin k → Fin d) (x : Vec d) :
    (ClassA_selMat ι).mulVec x = x ∘ ι := by
  funext i; simp [ClassA_selMat, Matrix.mulVec, dotProduct]

theorem ClassA_enorm2_comp_le {k d : ℕ} (ι : Fin k → Fin d) (hι : Function.Injective ι)
    (x : Vec d) : enorm2 (x ∘ ι) ≤ 1 * enorm2 x := by
  rw [one_mul]
  unfold enorm2
  apply Real.sqrt_le_sqrt
  calc ∑ i, (x ∘ ι) i ^ 2 = ∑ j ∈ Finset.univ.map ⟨ι, hι⟩, x j ^ 2 := by
        rw [Finset.sum_map]; rfl
    _ ≤ ∑ j, x j ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => sq_nonneg _)

/-- **Lemma 2.5** (p. 48): linear images, scalar multiples, coordinate sub-vectors.

FAITHFULNESS NOTE: `A : ℂ^d → ℂ^m` with `A(ℝ^d) ⊂ ℝ^m` is a real `m × d` matrix; `‖A‖` is the
Euclidean operator norm `opNorm2`; sub-vectors are given by an injective `ι : Fin k → Fin d`. -/
theorem _root_.Zaitsev.lemma_2_5 :
    ∀ (d : ℕ) (τ : ℝ) (F : Measure (Vec d)), ClassA d τ F →
      (∀ (m : ℕ) (A : Matrix (Fin m) (Fin d) ℝ) (y : Vec m),
        ClassA m (opNorm2 A * τ) (F.map fun x => A.mulVec x + y)) ∧
      (∀ a : ℝ, ClassA d (|a| * τ) (F.map fun x => a • x)) ∧
      (∀ (k : ℕ) (ι : Fin k → Fin d), Function.Injective ι →
        ClassA k τ (F.map fun x => x ∘ ι)) := by
  intro d τ F hF
  refine ⟨fun m A y => ClassA_map_affine hF A y, fun a => ?_, fun k ι hι => ?_⟩
  · exact ClassA_map_lin hF (a • (1 : Matrix (Fin d) (Fin d) ℝ)) (abs_nonneg a)
      (fun x => by rw [ClassA_smul_mat, ClassA_enorm2_smul]) _
      (fun x => (ClassA_smul_mat a x).symm)
  · have := ClassA_map_lin hF (ClassA_selMat ι) zero_le_one
      (fun x => by rw [ClassA_selMat_mulVec]; exact ClassA_enorm2_comp_le ι hι x)
      (fun x => x ∘ ι) (fun x => (ClassA_selMat_mulVec ι x).symm)
    rwa [one_mul] at this

/-- **Corollary 2.6** (p. 49): Lemma 2.5 for pairs in `R_d(τ, 0)`. -/
theorem _root_.Zaitsev.cor_2_6 :
    ∀ (d : ℕ) (τ : ℝ) (F₁ F₂ : Measure (Vec d)), PairR d τ 0 F₁ F₂ →
      (∀ (m : ℕ) (A : Matrix (Fin m) (Fin d) ℝ) (y : Vec m),
        PairR m (opNorm2 A * τ) 0 (F₁.map fun x => A.mulVec x + y)
          (F₂.map fun x => A.mulVec x + y)) ∧
      (∀ a : ℝ, PairR d (|a| * τ) 0 (F₁.map fun x => a • x) (F₂.map fun x => a • x)) ∧
      (∀ (k : ℕ) (ι : Fin k → Fin d), Function.Injective ι →
        PairR k τ 0 (F₁.map fun x => x ∘ ι) (F₂.map fun x => x ∘ ι)) := by
  intro d τ F₁ F₂ h
  refine ⟨fun m A y => ClassA_pairR_map h A y, fun a => ?_, fun k ι hι => ?_⟩
  · exact ClassA_pairR_lin h (a • (1 : Matrix (Fin d) (Fin d) ℝ)) (abs_nonneg a)
      (fun x => by rw [ClassA_smul_mat, ClassA_enorm2_smul]) _
      (fun x => (ClassA_smul_mat a x).symm)
  · have := ClassA_pairR_lin h (ClassA_selMat ι) zero_le_one
      (fun x => by rw [ClassA_selMat_mulVec]; exact ClassA_enorm2_comp_le ι hι x)
      (fun x => x ∘ ι) (fun x => (ClassA_selMat_mulVec ι x).symm)
    rwa [one_mul] at this

/-! ## Products (Lemmas 2.7, 2.8, Remark 2.9) via embeddings and convolution -/

/-- `A(τ)` is preserved by Euclidean contractions given by linear maps. -/
theorem ClassA_map_linmap {m d : ℕ} {τ : ℝ} {F : Measure (Vec d)} (hF : ClassA d τ F)
    (L : Vec d →ₗ[ℝ] Vec m) (hL : ∀ x, enorm2 (L x) ≤ enorm2 x) : ClassA m τ (F.map L) := by
  have := ClassA_map_lin hF (LinearMap.toMatrix' L) zero_le_one
    (fun x => by rw [LinearMap.toMatrix'_mulVec, one_mul]; exact hL x) L
    (fun x => (LinearMap.toMatrix'_mulVec L x).symm)
  rwa [one_mul] at this

theorem ClassA_pairR_linmap {m d : ℕ} {τ : ℝ} {F₁ F₂ : Measure (Vec d)}
    (h : PairR d τ 0 F₁ F₂) (L : Vec d →ₗ[ℝ] Vec m) (hL : ∀ x, enorm2 (L x) ≤ enorm2 x) :
    PairR m τ 0 (F₁.map L) (F₂.map L) := by
  have := ClassA_pairR_lin h (LinearMap.toMatrix' L) zero_le_one
    (fun x => by rw [LinearMap.toMatrix'_mulVec, one_mul]; exact hL x) L
    (fun x => (LinearMap.toMatrix'_mulVec L x).symm)
  rwa [one_mul] at this

/-- `x ↦ (x, 0)`. -/
def ClassA_inl (d₁ d₂ : ℕ) : Vec d₁ →ₗ[ℝ] Vec (d₁ + d₂) where
  toFun x := Fin.append x 0
  map_add' x y := by
    funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  map_smul' c x := by
    funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

/-- `y ↦ (0, y)`. -/
def ClassA_inr (d₁ d₂ : ℕ) : Vec d₂ →ₗ[ℝ] Vec (d₁ + d₂) where
  toFun y := Fin.append 0 y
  map_add' x y := by
    funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  map_smul' c x := by
    funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

theorem ClassA_enorm2_inl (d₁ d₂ : ℕ) (x : Vec d₁) : enorm2 (ClassA_inl d₁ d₂ x) ≤ enorm2 x := by
  unfold enorm2; apply le_of_eq; congr 1
  rw [Fin.sum_univ_add]; simp [ClassA_inl]

theorem ClassA_enorm2_inr (d₁ d₂ : ℕ) (x : Vec d₂) : enorm2 (ClassA_inr d₁ d₂ x) ≤ enorm2 x := by
  unfold enorm2; apply le_of_eq; congr 1
  rw [Fin.sum_univ_add]; simp [ClassA_inr]

theorem ClassA_meas_append (d₁ d₂ : ℕ) :
    Measurable (fun p : Vec d₁ × Vec d₂ => (Fin.append p.1 p.2 : Vec (d₁ + d₂))) := by
  refine measurable_pi_iff.2 fun i => ?_
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.append_left]; exact (measurable_pi_apply j).comp measurable_fst
  · simp only [Fin.append_right]; exact (measurable_pi_apply j).comp measurable_snd

theorem ClassA_linmap_meas {m d : ℕ} (L : Vec d →ₗ[ℝ] Vec m) : Measurable L :=
  (LinearMap.continuous_of_finiteDimensional L).measurable

theorem ClassA_prodLaw_eq {d₁ d₂ : ℕ} (F₁ : Measure (Vec d₁)) (F₂ : Measure (Vec d₂))
    [SFinite F₁] [SFinite F₂] :
    prodLaw F₁ F₂ = convV (F₁.map (ClassA_inl d₁ d₂)) (F₂.map (ClassA_inr d₁ d₂)) := by
  rw [prodLaw, ClassA_bind_eq_map_prod F₁ F₂ (fun x y => Fin.append x y)
    (ClassA_meas_append d₁ d₂), ClassA_convV_eq, Measure.map_prod_map _ _
    (ClassA_linmap_meas _) (ClassA_linmap_meas _), Measure.map_map ClassA_meas_add
    ((ClassA_linmap_meas _).prodMap (ClassA_linmap_meas _))]
  congr 1
  funext p
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp [ClassA_inl, ClassA_inr, Function.uncurry]

/-- **Lemma 2.7** (p. 49): independent concatenation stays in `A(τ)`. -/
theorem _root_.Zaitsev.lemma_2_7 :
    ∀ (d₁ d₂ : ℕ) (τ : ℝ) (F₁ : Measure (Vec d₁)) (F₂ : Measure (Vec d₂)),
      ClassA d₁ τ F₁ → ClassA d₂ τ F₂ → ClassA (d₁ + d₂) τ (prodLaw F₁ F₂) := by
  intro d₁ d₂ τ F₁ F₂ h1 h2
  have := h1.2.1; have := h2.2.1
  rw [ClassA_prodLaw_eq]
  exact classA_conv _ _ _ _ (ClassA_map_linmap h1 _ (ClassA_enorm2_inl d₁ d₂))
    (ClassA_map_linmap h2 _ (ClassA_enorm2_inr d₁ d₂))

/-- **Lemma 2.8** (p. 49): Lemma 2.7 for pairs in `R(τ, 0)`. -/
theorem _root_.Zaitsev.lemma_2_8 :
    ∀ (d₁ d₂ : ℕ) (τ : ℝ) (F₁ G₁ : Measure (Vec d₁)) (F₂ G₂ : Measure (Vec d₂)),
      PairR d₁ τ 0 F₁ G₁ → PairR d₂ τ 0 F₂ G₂ →
      PairR (d₁ + d₂) τ 0 (prodLaw F₁ F₂) (prodLaw G₁ G₂) := by
  intro d₁ d₂ τ F₁ G₁ F₂ G₂ h1 h2
  have := h1.1.2.1; have := h1.2.1.2.1; have := h2.1.2.1; have := h2.2.1.2.1
  rw [ClassA_prodLaw_eq F₁ F₂, ClassA_prodLaw_eq G₁ G₂]
  exact ClassA_pairR_conv (ClassA_pairR_linmap h1 _ (ClassA_enorm2_inl d₁ d₂))
    (ClassA_pairR_linmap h2 _ (ClassA_enorm2_inr d₁ d₂))

/-! ### Finite sums of independent vectors -/

theorem ClassA_dirac {d : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) : ClassA d τ (Measure.dirac 0) := by
  refine ⟨hτ, inferInstance, fun _ => 0, ⟨analyticOnNhd_const, rfl, fun z _ => ⟨?_, ?_⟩⟩,
    fun z _ u v => ?_⟩
  · exact (integrable_const _).congr (ae_eq_dirac _).symm
  · rw [cLaplace, integral_dirac]; simp
  · rw [iteratedFDeriv_const_of_ne (by norm_num)]
    have := ClassA_covQuad_nonneg (Measure.dirac (0 : Vec d)) v
    have := ClassA_enorm2_nonneg u
    simp only [Pi.zero_apply, ContinuousMultilinearMap.zero_apply, norm_zero]
    positivity

theorem ClassA_pairR_dirac {d : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) :
    PairR d τ 0 (Measure.dirac 0) (Measure.dirac 0) := by
  rw [ClassA_pairR0_iff]
  obtain ⟨-, -, φ, hφ, -⟩ := ClassA_dirac (d := d) hτ
  exact ⟨ClassA_dirac hτ, ClassA_dirac hτ, φ, φ, hφ, hφ, fun u v => ⟨rfl, rfl⟩⟩

theorem ClassA_sumLaw_zero {d : ℕ} (G : Fin 0 → Measure (Vec d)) :
    sumLaw G = Measure.dirac 0 := by
  haveI : ∀ i, IsProbabilityMeasure (G i) := fun i => i.elim0
  simp [sumLaw, Measure.map_const]

theorem ClassA_meas_sum {d n : ℕ} : Measurable (fun x : Fin n → Vec d => ∑ i, x i) :=
  Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)

theorem ClassA_sumLaw_succ {d n : ℕ} (G : Fin (n + 1) → Measure (Vec d))
    [∀ i, IsProbabilityMeasure (G i)] :
    sumLaw G = convV (G 0) (sumLaw (fun j => G j.succ)) := by
  have hmp := measurePreserving_piFinSuccAbove G 0
  simp only [Fin.succAbove_zero] at hmp
  have h1 : (G 0).prod ((Measure.pi fun j : Fin n => G j.succ).map (fun x => ∑ i, x i)) =
      ((G 0).prod (Measure.pi fun j : Fin n => G j.succ)).map
        (Prod.map id (fun x => ∑ i, x i)) := by
    rw [← Measure.map_prod_map _ _ measurable_id ClassA_meas_sum, Measure.map_id]
  haveI : IsProbabilityMeasure (sumLaw fun j : Fin n => G j.succ) := by
    unfold sumLaw; infer_instance
  rw [ClassA_convV_eq, sumLaw, sumLaw, h1, Measure.map_map ClassA_meas_add
    (measurable_id.prodMap ClassA_meas_sum), ← hmp.map_eq,
    Measure.map_map (ClassA_meas_add.comp (measurable_id.prodMap ClassA_meas_sum))
      hmp.measurable]
  congr 1
  funext x
  simp [MeasurableEquiv.piFinSuccAbove, Fin.sum_univ_succ, Fin.tail]

theorem ClassA_sumLaw {d : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) :
    ∀ (n : ℕ) (G : Fin n → Measure (Vec d)), (∀ i, ClassA d τ (G i)) → ClassA d τ (sumLaw G)
  | 0, G, _ => by rw [ClassA_sumLaw_zero]; exact ClassA_dirac hτ
  | n + 1, G, h => by
    haveI : ∀ i, IsProbabilityMeasure (G i) := fun i => (h i).2.1
    rw [ClassA_sumLaw_succ]
    exact classA_conv _ _ _ _ (h 0) (ClassA_sumLaw hτ n _ (fun j : Fin n => h j.succ))

theorem ClassA_pairR_sumLaw {d : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) :
    ∀ (n : ℕ) (F G : Fin n → Measure (Vec d)), (∀ i, PairR d τ 0 (F i) (G i)) →
      PairR d τ 0 (sumLaw F) (sumLaw G)
  | 0, F, G, _ => by rw [ClassA_sumLaw_zero, ClassA_sumLaw_zero]; exact ClassA_pairR_dirac hτ
  | n + 1, F, G, h => by
    haveI : ∀ i, IsProbabilityMeasure (F i) := fun i => (h i).1.2.1
    haveI : ∀ i, IsProbabilityMeasure (G i) := fun i => (h i).2.1.2.1
    rw [ClassA_sumLaw_succ F, ClassA_sumLaw_succ G]
    exact ClassA_pairR_conv (h 0) (ClassA_pairR_sumLaw hτ n _ _ (fun j : Fin n => h j.succ))

/-- embedding of the `i`-th block `Vec d → Vec (m * d)`. -/
def ClassA_blk (m d : ℕ) (i : Fin m) : Vec d →ₗ[ℝ] Vec (m * d) where
  toFun x k := if (finProdFinEquiv.symm k).1 = i then x (finProdFinEquiv.symm k).2 else 0
  map_add' x y := by
    funext k; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c x := by
    funext k; simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]; split_ifs <;> simp

theorem ClassA_enorm2_blk (m d : ℕ) (i : Fin m) (x : Vec d) :
    enorm2 (ClassA_blk m d i x) ≤ enorm2 x := by
  unfold enorm2; apply le_of_eq; congr 1
  rw [← finProdFinEquiv.sum_comp]
  simp only [ClassA_blk, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply,
    Fintype.sum_prod_type]
  have : ∀ a b, (if a = i then x b else 0) ^ 2 = if a = i then x b ^ 2 else 0 := by
    intros; split_ifs <;> simp
  simp_rw [this]
  rw [Finset.sum_comm]
  simp

theorem ClassA_piLaw_eq {m d : ℕ} (F : Fin m → Measure (Vec d)) [∀ i, IsProbabilityMeasure (F i)] :
    piLaw F = sumLaw (fun i => (F i).map (ClassA_blk m d i)) := by
  have hm : Measurable (fun (x : Fin m → Vec d) (i : Fin m) => ClassA_blk m d i (x i)) :=
    measurable_pi_iff.2 fun i => (ClassA_linmap_meas _).comp (measurable_pi_apply i)
  rw [sumLaw, ← Measure.pi_map_pi (fun i => (ClassA_linmap_meas _).aemeasurable),
    Measure.map_map ClassA_meas_sum hm, piLaw]
  congr 1
  funext x
  funext k
  simp [ClassA_blk, Finset.sum_apply]

/-- **Remark 2.9**, corrected form: the extra hypothesis `0 ≤ τ ∨ 0 < m` is needed (for `m = 0`
and `τ < 0` the uncorrected statement is false, see `Counterexamples.lean`). -/
theorem ClassA_remark_2_9 :
    ∀ (m d : ℕ) (τ : ℝ) (F G : Fin m → Measure (Vec d)), (0 ≤ τ ∨ 0 < m) →
      ((∀ i, ClassA d τ (F i)) → ClassA (m * d) τ (piLaw F)) ∧
      ((∀ i, PairR d τ 0 (F i) (G i)) → PairR (m * d) τ 0 (piLaw F) (piLaw G)) := by
  intro m d τ F G hτm
  constructor
  · intro h
    have hτ : 0 ≤ τ := hτm.elim id fun hm => (h ⟨0, hm⟩).1
    haveI : ∀ i, IsProbabilityMeasure (F i) := fun i => (h i).2.1
    rw [ClassA_piLaw_eq]
    exact ClassA_sumLaw hτ m _ fun i => ClassA_map_linmap (h i) _ (ClassA_enorm2_blk m d i)
  · intro h
    have hτ : 0 ≤ τ := hτm.elim id fun hm => (h ⟨0, hm⟩).1.1
    haveI : ∀ i, IsProbabilityMeasure (F i) := fun i => (h i).1.2.1
    haveI : ∀ i, IsProbabilityMeasure (G i) := fun i => (h i).2.1.2.1
    rw [ClassA_piLaw_eq F, ClassA_piLaw_eq G]
    exact ClassA_pairR_sumLaw hτ m _ _ fun i =>
      ClassA_pairR_linmap (h i) _ (ClassA_enorm2_blk m d i)

/-! ## (2.2): conjugate of a convolution -/

theorem ClassA_exp_dot_cont {d : ℕ} (h : Vec d) : Continuous (fun x : Vec d => Real.exp (dot h x)) :=
  Real.continuous_exp.comp (ClassA_dot_cont h)

theorem ClassA_meas_dens {d : ℕ} (h : Vec d) (c : ℝ) :
    Measurable (fun x : Vec d => ENNReal.ofReal (Real.exp (dot h x) / c)) :=
  ENNReal.measurable_ofReal.comp ((ClassA_exp_dot_cont h).measurable.div_const c)

/-- **(2.2)** (p. 47): the conjugate of a convolution is the convolution of the conjugates. -/
theorem _root_.Zaitsev.eq_2_2 :
    ∀ (d : ℕ) (τ : ℝ) (F G : Measure (Vec d)) (h : Vec d), ClassA d τ F → ClassA d τ G →
      enorm2 h * τ < 1 → conj (convV F G) h = convV (conj F h) (conj G h) := by
  intro d τ F G h hF hG hh
  have := hF.2.1; have := hG.2.1
  obtain ⟨φ, hφ, -⟩ := hF.2.2
  obtain ⟨ψ, hψ, -⟩ := hG.2.2
  have iF := ClassA_int_exp hφ h hh
  have iG := ClassA_int_exp hψ h hh
  have : IsProbabilityMeasure (conj F h) := isProbabilityMeasure_tilted iF
  have : IsProbabilityMeasure (conj G h) := isProbabilityMeasure_tilted iG
  have hZ : ∫ x, Real.exp (dot h x) ∂(convV F G) =
      (∫ x, Real.exp (dot h x) ∂F) * ∫ x, Real.exp (dot h x) ∂G := by
    rw [ClassA_integral_convV _ _ _ (ClassA_exp_dot_cont h)]
    simp_rw [ClassA_dot_add_right, Real.exp_add]
    exact integral_prod_mul (fun x : Vec d => Real.exp (dot h x))
      (fun y : Vec d => Real.exp (dot h y))
  ext s hs
  rw [conj, tilted_apply' _ _ hs, hZ, ClassA_convV_eq F G,
    setLIntegral_map hs (ClassA_meas_dens h _) ClassA_meas_add,
    ClassA_convV_eq (conj F h) (conj G h), Measure.map_apply ClassA_meas_add hs, conj, conj,
    Measure.tilted, Measure.tilted, prod_withDensity (ClassA_meas_dens h _)
      (ClassA_meas_dens h _), withDensity_apply _ (ClassA_meas_add hs)]
  refine setLIntegral_congr_fun (ClassA_meas_add hs) (fun p _ => ?_)
  simp only [ClassA_dot_add_right, Real.exp_add]
  rw [← ENNReal.ofReal_mul (by positivity), mul_div_mul_comm]

/-! ## Calculus along real lines; derivatives of the log-Laplace transform -/

theorem ClassA_line_deriv {d : ℕ} {U : Set (Fin d → ℂ)} {φ : (Fin d → ℂ) → ℂ}
    (han : AnalyticOnNhd ℂ φ U) (z₀ w : Fin d → ℂ) (n : ℕ) (ms : Fin n → (Fin d → ℂ)) {s : ℝ}
    (hs : z₀ + (s : ℂ) • w ∈ U) :
    HasDerivAt (fun t : ℝ => iteratedFDeriv ℂ n φ (z₀ + (t : ℂ) • w) ms)
      (iteratedFDeriv ℂ (n + 1) φ (z₀ + (s : ℂ) • w) (Fin.cons w ms)) s := by
  have hD : DifferentiableAt ℂ (iteratedFDeriv ℂ n φ) (z₀ + (s : ℂ) • w) :=
    ((han.iteratedFDeriv n) _ hs).differentiableAt
  have hγ : HasDerivAt (fun t : ℝ => z₀ + (t : ℂ) • w) w s := by
    have := ((Complex.ofRealCLM.hasDerivAt (x := s)).smul_const w).const_add z₀
    simpa using this
  have h1 := (hD.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s hγ
  have h2 := ((ContinuousMultilinearMap.apply ℂ (fun _ : Fin n => Fin d → ℂ) ℂ ms).restrictScalars
    ℝ).hasFDerivAt.comp_hasDerivAt s h1
  rw [iteratedFDeriv_succ_apply_left]
  simp only [Fin.cons_zero, Fin.tail_cons]
  exact h2

theorem ClassA_taylor {f f1 f2 : ℝ → ℂ} {K : ℝ}
    (hf : ∀ s ∈ Set.Icc (0:ℝ) 1, HasDerivAt f (f1 s) s)
    (hf1 : ∀ s ∈ Set.Icc (0:ℝ) 1, HasDerivAt f1 (f2 s) s)
    (h0 : f 0 = 0) (h1 : f1 0 = 0) (hb : ∀ s ∈ Set.Icc (0:ℝ) 1, ‖f2 s‖ ≤ K * s) :
    ‖f 1‖ ≤ K / 6 := by
  have A : ∀ s ∈ Set.Icc (0:ℝ) 1, ‖f1 s‖ ≤ K * s ^ 2 / 2 := by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := 1) (f' := f2)
      (B := fun s => K * s ^ 2 / 2) (B' := fun s => K * s) ?_ ?_ ?_ ?_ ?_
    · exact fun s hs => (hf1 s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hf1 s (Set.Ico_subset_Icc_self hs)).hasDerivWithinAt
    · simp [h1]
    · intro s
      convert ((hasDerivAt_pow 2 s).const_mul K).div_const 2 using 1
      norm_num; ring
    · exact fun s hs => hb s (Set.Ico_subset_Icc_self hs)
  have B : ∀ s ∈ Set.Icc (0:ℝ) 1, ‖f s‖ ≤ K * s ^ 3 / 6 := by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := 1) (f' := f1)
      (B := fun s => K * s ^ 3 / 6) (B' := fun s => K * s ^ 2 / 2) ?_ ?_ ?_ ?_ ?_
    · exact fun s hs => (hf s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hf s (Set.Ico_subset_Icc_self hs)).hasDerivWithinAt
    · simp [h0]
    · intro s
      convert ((hasDerivAt_pow 3 s).const_mul K).div_const 6 using 1
      norm_num; ring
    · exact fun s hs => A s (Set.Ico_subset_Icc_self hs)
  have := B 1 ⟨zero_le_one, le_rfl⟩
  simpa using this

theorem ClassA_enorm2_cont {d : ℕ} : Continuous (fun x : Vec d => enorm2 x) := by
  unfold enorm2
  exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2)

theorem ClassA_ofReal_add_smul {d : ℕ} (h u : Vec d) (s : ℝ) :
    ofReal h + (s : ℂ) • ofReal u = ofReal (h + s • u) := by
  funext i; simp [ofReal]

theorem ClassA_ofReal_zero {d : ℕ} : ofReal (0 : Vec d) = 0 := by
  funext i; simp [ofReal]

theorem ClassA_cLaplace_real {d : ℕ} (F : Measure (Vec d)) (r : Vec d) :
    cLaplace F (ofReal r) = ((∫ x, Real.exp (dot r x) ∂F : ℝ) : ℂ) := by
  rw [cLaplace, ← integral_complex_ofReal]
  congr 1; funext x; simp [ofReal, dot]

theorem ClassA_dot_add_left {d : ℕ} (a b x : Vec d) : dot (a + b) x = dot a x + dot b x := by
  simp [dot, add_mul, Finset.sum_add_distrib]

/-- `∇φ(h')·u = E⟨u, ξ̄(h')⟩` and `∇²φ(h')[u,u] = ⟨D(h')u, u⟩` for real `h'` in the ball. -/
theorem ClassA_d12 {d : ℕ} {τ : ℝ} {F : Measure (Vec d)} [IsProbabilityMeasure F]
    {φ : (Fin d → ℂ) → ℂ} (hL : IsLogLaplace τ F φ) (h' u : Vec d) (hh : enorm2 h' * τ < 1) :
    iteratedFDeriv ℂ 1 φ (ofReal h') ![ofReal u] = ((∫ x, dot u x ∂(conj F h') : ℝ) : ℂ) ∧
    iteratedFDeriv ℂ 2 φ (ofReal h') ![ofReal u, ofReal u] =
      ((covQuad (conj F h') u : ℝ) : ℂ) := by
  set μ' := conj F h' with hμ'
  set X : Vec d → ℝ := fun x => dot u x with hX
  have iF := ClassA_int_exp hL h' hh
  set Z := ∫ x, Real.exp (dot h' x) ∂F with hZdef
  have hZ : 0 < Z := integral_exp_pos iF
  have hZc : (Z : ℂ) ≠ 0 := by exact_mod_cast hZ.ne'
  haveI : IsProbabilityMeasure μ' := isProbabilityMeasure_tilted iF
  set V : Set ℝ := {s | enorm2 (h' + s • u) * τ < 1} with hVdef
  have hVo : IsOpen V := isOpen_lt ((ClassA_enorm2_cont.comp
    (continuous_const.add (continuous_id.smul continuous_const))).mul continuous_const)
    continuous_const
  have h0V : (0:ℝ) ∈ V := by simp [hVdef, hh]
  have hint : ∀ s ∈ V, Integrable (fun x => Real.exp (s * X x)) μ' := by
    intro s hs
    rw [hμ', conj, integrable_tilted_iff iF]
    refine (ClassA_int_exp hL _ hs).congr (Eventually.of_forall fun x => ?_)
    simp only [hX, smul_eq_mul, ClassA_dot_add_left, ClassA_dot_smul, Real.exp_add]
  have hmgf : ∀ s, Z * mgf X μ' s = ∫ x, Real.exp (dot (h' + s • u) x) ∂F := by
    intro s
    rw [mgf, hμ', conj, integral_tilted, ← hZdef, ← integral_const_mul]
    congr 1; funext x
    simp only [hX, smul_eq_mul, ClassA_dot_add_left, ClassA_dot_smul, Real.exp_add]
    field_simp
  have hVint : ∀ s ∈ V, s ∈ interior (integrableExpSet X μ') := fun s hs =>
    interior_mono (fun t ht => hint t ht) (hVo.interior_eq.symm ▸ hs)
  set γ : ℝ → (Fin d → ℂ) := fun s => ofReal h' + (s : ℂ) • ofReal u with hγdef
  have hγ : ∀ s ∈ V, γ s ∈ {z : Fin d → ℂ | cnorm2 z * τ < 1} := by
    intro s hs
    show cnorm2 (ofReal h' + (s : ℂ) • ofReal u) * τ < 1
    rw [ClassA_ofReal_add_smul, ClassA_cnorm2_ofReal]; exact hs
  have hk : ∀ s ∈ V, Complex.exp (φ (γ s)) = ((Z * mgf X μ' s : ℝ) : ℂ) := by
    intro s hs
    rw [(hL.2.2 _ (hγ s hs)).2]
    show cLaplace F (ofReal h' + (s : ℂ) • ofReal u) = _
    rw [ClassA_ofReal_add_smul, ClassA_cLaplace_real, hmgf s]
  set D1 : ℝ → ℂ := fun s => iteratedFDeriv ℂ 1 φ (γ s) ![ofReal u] with hD1
  have hD0 : ∀ s ∈ V, HasDerivAt (fun t => φ (γ t)) (D1 s) s := by
    intro s hs
    have := ClassA_line_deriv hL.1 (ofReal h') (ofReal u) 0 ![] (hγ s hs)
    have e : (fun t : ℝ => iteratedFDeriv ℂ 0 φ (ofReal h' + (t : ℂ) • ofReal u) ![]) =
        fun t => φ (γ t) := funext fun t => iteratedFDeriv_zero_apply _
    rw [e] at this
    exact this
  have hD1d : HasDerivAt D1 (iteratedFDeriv ℂ 2 φ (γ 0) ![ofReal u, ofReal u]) 0 :=
    ClassA_line_deriv hL.1 (ofReal h') (ofReal u) 1 ![ofReal u] (hγ 0 h0V)
  set M1 : ℝ → ℝ := iteratedDeriv 1 (mgf X μ') with hM1
  have E1 : ∀ s ∈ V, Complex.exp (φ (γ s)) * D1 s = ((Z * M1 s : ℝ) : ℂ) := by
    intro s hs
    have hA := (hD0 s hs).cexp
    have hB0 := hasDerivAt_iteratedDeriv_mgf (hVint s hs) 0
    rw [iteratedDeriv_zero] at hB0
    have hB : HasDerivAt (fun t => ((Z * mgf X μ' t : ℝ) : ℂ)) ((Z * M1 s : ℝ) : ℂ) s := by
      rw [hM1, iteratedDeriv_mgf (hVint s hs) 1]
      exact (hB0.const_mul Z).ofReal_comp
    have hB' := hB.congr_of_eventuallyEq (Filter.eventually_of_mem (hVo.mem_nhds hs)
      (fun t ht => hk t ht))
    exact hA.unique hB'
  have E2 : Complex.exp (φ (γ 0)) * D1 0 * D1 0 +
      Complex.exp (φ (γ 0)) * iteratedFDeriv ℂ 2 φ (γ 0) ![ofReal u, ofReal u] =
      ((Z * ∫ x, X x ^ 2 ∂μ' : ℝ) : ℂ) := by
    have hA := ((hD0 0 h0V).cexp).mul hD1d
    have hB0 := hasDerivAt_iteratedDeriv_mgf (hVint 0 h0V) 1
    have hB : HasDerivAt (fun t => ((Z * M1 t : ℝ) : ℂ))
        ((Z * ∫ x, X x ^ 2 ∂μ' : ℝ) : ℂ) 0 := by
      refine ((hB0.const_mul Z).ofReal_comp).congr_deriv ?_
      simp
    have hB' := hB.congr_of_eventuallyEq (Filter.eventually_of_mem (hVo.mem_nhds h0V)
      (fun t ht => E1 t ht))
    exact hA.unique hB'
  have hγ0 : γ 0 = ofReal h' := by simp [hγdef]
  have hexp0 : Complex.exp (φ (γ 0)) = (Z : ℂ) := by
    rw [hk 0 h0V, mgf_zero, mul_one]
  have hM10 : M1 0 = ∫ x, X x ∂μ' := by
    rw [hM1, iteratedDeriv_mgf (hVint 0 h0V) 1]; simp
  have e1 := E1 0 h0V
  rw [hexp0, hM10] at e1
  have hd1 : D1 0 = ((∫ x, X x ∂μ' : ℝ) : ℂ) := by
    apply mul_left_cancel₀ hZc; rw [e1]; push_cast; ring
  rw [hexp0, hd1] at E2
  have hd2 : iteratedFDeriv ℂ 2 φ (γ 0) ![ofReal u, ofReal u] =
      (((∫ x, X x ^ 2 ∂μ') - (∫ x, X x ∂μ') ^ 2 : ℝ) : ℂ) := by
    apply mul_left_cancel₀ hZc
    have : (Z : ℂ) * iteratedFDeriv ℂ 2 φ (γ 0) ![ofReal u, ofReal u] =
        ((Z * ∫ x, X x ^ 2 ∂μ' : ℝ) : ℂ) - Z * (∫ x, X x ∂μ' : ℝ) * (∫ x, X x ∂μ' : ℝ) := by
      rw [← E2]; ring
    rw [this]; push_cast; ring
  have h0i : (0:ℝ) ∈ interior (integrableExpSet X μ') := hVint 0 h0V
  have iX : Integrable X μ' := by
    simpa using integrable_pow_of_mem_interior_integrableExpSet h0i 1
  have iX2 : Integrable (fun x => X x ^ 2) μ' := integrable_pow_of_mem_interior_integrableExpSet h0i 2
  have hcov : covQuad μ' u = (∫ x, X x ^ 2 ∂μ') - (∫ x, X x ∂μ') ^ 2 := by
    unfold covQuad
    have : (fun x => (dot u x - ∫ y, dot u y ∂μ') ^ 2) =
        fun x => X x ^ 2 - 2 * (∫ y, X y ∂μ') * X x + (∫ y, X y ∂μ') ^ 2 := by
      funext x; simp only [hX]; ring
    rw [this, integral_add _ (integrable_const _), integral_sub iX2 (iX.const_mul _),
      integral_const_mul]
    · simp; ring
    · exact iX2.sub (iX.const_mul _)
  refine ⟨?_, ?_⟩
  · rw [← hγ0]; exact hd1
  · rw [← hγ0, hd2, hcov]

/-! ## Lemma 2.4 -/

theorem ClassA_line_deriv0 {d : ℕ} {U : Set (Fin d → ℂ)} {φ : (Fin d → ℂ) → ℂ}
    (han : AnalyticOnNhd ℂ φ U) (w : Fin d → ℂ) (n : ℕ) (ms : Fin n → (Fin d → ℂ)) {s : ℝ}
    (hs : (s : ℂ) • w ∈ U) :
    HasDerivAt (fun t : ℝ => iteratedFDeriv ℂ n φ ((t : ℂ) • w) ms)
      (iteratedFDeriv ℂ (n + 1) φ ((s : ℂ) • w) (Fin.cons w ms)) s := by
  have := ClassA_line_deriv han 0 w n ms (s := s) (by simpa using hs)
  simpa using this

theorem ClassA_cnorm2_smul {d : ℕ} (c : ℂ) (z : Fin d → ℂ) : cnorm2 (c • z) = ‖c‖ * cnorm2 z := by
  unfold cnorm2
  simp only [Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, ← Finset.mul_sum]
  rw [Real.sqrt_mul (Complex.normSq_nonneg c), ← Complex.sq_norm, Real.sqrt_sq (norm_nonneg _)]

theorem ClassA_cnorm2_cont {d : ℕ} : Continuous (fun z : Fin d → ℂ => cnorm2 z) := by
  unfold cnorm2
  exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ =>
    Complex.continuous_normSq.comp (continuous_apply i))

theorem ClassA_seg_mem {d : ℕ} {τ : ℝ} {z : Fin d → ℂ} (hz : cnorm2 z * τ < 1) {s : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) : cnorm2 ((s : ℂ) • z) * τ < 1 := by
  rw [ClassA_cnorm2_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1, mul_assoc]
  rcases le_or_gt 0 (cnorm2 z * τ) with h | h
  · nlinarith [hs.2]
  · nlinarith [hs.1]

/-- uniqueness of the analytic logarithm of the Laplace transform on the ball. -/
theorem ClassA_logL_unique {d : ℕ} {τ : ℝ} {F : Measure (Vec d)} {φ φ' : (Fin d → ℂ) → ℂ}
    (hφ : IsLogLaplace τ F φ) (hφ' : IsLogLaplace τ F φ') {z : Fin d → ℂ}
    (hz : cnorm2 z * τ < 1) : φ z = φ' z := by
  set k : ℝ → ℂ := fun s => φ ((s : ℂ) • z) - φ' ((s : ℂ) • z) with hk
  set W : Set ℝ := {s | cnorm2 ((s : ℂ) • z) * τ < 1} with hW
  have hWo : IsOpen W := isOpen_lt ((ClassA_cnorm2_cont.comp
    (Complex.continuous_ofReal.smul continuous_const)).mul continuous_const) continuous_const
  have hexp : ∀ s ∈ W, Complex.exp (k s) = 1 := by
    intro s hs
    have e1 := (hφ.2.2 _ hs).2
    have e2 := (hφ'.2.2 _ hs).2
    rw [hk, Complex.exp_sub, e1, ← e2, div_self (Complex.exp_ne_zero _)]
  have hder : ∀ s ∈ W, HasDerivAt k (iteratedFDeriv ℂ 1 φ ((s : ℂ) • z) ![z] -
      iteratedFDeriv ℂ 1 φ' ((s : ℂ) • z) ![z]) s := by
    intro s hs
    have a1 := ClassA_line_deriv0 hφ.1 z 0 ![] (s := s) hs
    have a2 := ClassA_line_deriv0 hφ'.1 z 0 ![] (s := s) hs
    simp only [iteratedFDeriv_zero_apply] at a1 a2
    exact a1.sub a2
  have hzero : ∀ s ∈ W, iteratedFDeriv ℂ 1 φ ((s : ℂ) • z) ![z] -
      iteratedFDeriv ℂ 1 φ' ((s : ℂ) • z) ![z] = 0 := by
    intro s hs
    have hA := (hder s hs).cexp
    have hB := (hasDerivAt_const s (1 : ℂ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hWo.mem_nhds hs) (fun t ht => hexp t ht))
    have := hA.unique hB
    rw [hexp s hs, one_mul] at this
    exact this
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' (f := k) (a := 0) (b := 1) (C := 0)
    (fun s hs => (hder s (ClassA_seg_mem hz hs)).hasDerivWithinAt)
    (fun s hs => by rw [hzero s (ClassA_seg_mem hz (Set.Ico_subset_Icc_self hs)), norm_zero])
    1 ⟨zero_le_one, le_rfl⟩
  have h0 : k 0 = 0 := by simp [hk, hφ.2.1, hφ'.2.1]
  rw [h0, sub_zero, zero_mul, norm_le_zero_iff] at hmvt
  have : φ ((1 : ℝ) • z) - φ' ((1 : ℝ) • z) = 0 := by simpa [hk] using hmvt
  simpa [sub_eq_zero] using this

theorem ClassA_D2_line_bound {d : ℕ} {τ : ℝ} {φ : (Fin d → ℂ) → ℂ}
    (han : AnalyticOnNhd ℂ φ {z | cnorm2 z * τ < 1}) (w a b : Fin d → ℂ)
    (hw : cnorm2 w * τ < 1) (C : ℝ)
    (hC : ∀ s ∈ Set.Icc (0:ℝ) 1, ‖iteratedFDeriv ℂ 3 φ ((s : ℂ) • w) ![w, a, b]‖ ≤ C) :
    ∀ s ∈ Set.Icc (0:ℝ) 1, ‖iteratedFDeriv ℂ 2 φ ((s : ℂ) • w) ![a, b] -
      iteratedFDeriv ℂ 2 φ 0 ![a, b]‖ ≤ C * s := by
  intro s hs
  have := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun t : ℝ => iteratedFDeriv ℂ 2 φ ((t : ℂ) • w) ![a, b]) (a := 0) (b := 1) (C := C)
    (fun t ht => (ClassA_line_deriv0 han w 2 ![a, b] (ClassA_seg_mem hw ht)).hasDerivWithinAt)
    (fun t ht => hC t (Set.Ico_subset_Icc_self ht)) s hs
  simpa using this

theorem ClassA_smul_vec {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : ContinuousMultilinearMap ℂ (fun _ : Fin n => E) ℂ) (c : ℂ) (m : Fin n → E) :
    T (fun i => c • m i) = c ^ n * T m := by
  rw [T.map_smul_univ]; simp [Finset.prod_const]

theorem ClassA_line_taylor {d : ℕ} {τ : ℝ} {φ : (Fin d → ℂ) → ℂ}
    (han : AnalyticOnNhd ℂ φ {z | cnorm2 z * τ < 1}) (w : Fin d → ℂ) (hw : cnorm2 w * τ < 1)
    (c : ℂ) (K : ℝ) (h0 : φ 0 = 0) (h1 : iteratedFDeriv ℂ 1 φ 0 ![w] = 0)
    (h2 : iteratedFDeriv ℂ 2 φ 0 ![w, w] = c)
    (hK : ∀ s ∈ Set.Icc (0:ℝ) 1, ‖iteratedFDeriv ℂ 3 φ ((s : ℂ) • w) ![w, w, w]‖ ≤ K) :
    ‖φ w - c / 2‖ ≤ K / 6 := by
  have hq : ∀ s : ℝ, HasDerivAt (fun t : ℝ => c * ((t ^ 2 / 2 : ℝ) : ℂ)) (c * (s : ℂ)) s := by
    intro s
    refine (((hasDerivAt_pow 2 s).div_const 2).ofReal_comp.const_mul c).congr_deriv ?_
    push_cast; ring
  have hl : ∀ s : ℝ, HasDerivAt (fun t : ℝ => c * (t : ℂ)) c s := by
    intro s
    refine ((hasDerivAt_id s).ofReal_comp.const_mul c).congr_deriv ?_
    simp
  have := ClassA_taylor (K := K)
    (f := fun s => φ ((s : ℂ) • w) - c * ((s ^ 2 / 2 : ℝ) : ℂ))
    (f1 := fun s => iteratedFDeriv ℂ 1 φ ((s : ℂ) • w) ![w] - c * (s : ℂ))
    (f2 := fun s => iteratedFDeriv ℂ 2 φ ((s : ℂ) • w) ![w, w] - c)
    (fun s hs => by
      have a := ClassA_line_deriv0 han w 0 ![] (ClassA_seg_mem hw hs)
      simp only [iteratedFDeriv_zero_apply] at a
      exact a.sub (hq s))
    (fun s hs => (ClassA_line_deriv0 han w 1 ![w] (ClassA_seg_mem hw hs)).sub (hl s))
    (by simp [h0]) (by simp [h1])
    (fun s hs => by
      have := ClassA_D2_line_bound han w w w hw K hK s hs
      rwa [h2] at this)
  simpa [div_eq_mul_inv] using this

theorem ClassA_conj_zero {d : ℕ} (F : Measure (Vec d)) [IsProbabilityMeasure F] :
    conj F 0 = F := by
  have : (fun x : Vec d => dot 0 x) = fun _ => 0 := funext fun x => by simp [dot]
  rw [conj, this, tilted_const]

theorem ClassA_mean_dot_zero {d : ℕ} {τ : ℝ} {F : Measure (Vec d)} [IsProbabilityMeasure F]
    {φ : (Fin d → ℂ) → ℂ} (hL : IsLogLaplace τ F φ) (hm : HasMeanZero F) (h : Vec d) :
    ∫ x, dot h x ∂F = 0 := by
  unfold dot
  rw [integral_finsetSum]
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_const_mul, hm i, mul_zero]
  · intro i _
    have := (ClassA_int_dot hL (Pi.single i 1)).const_mul (h i)
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp [dot, Pi.single_apply]

theorem ClassA_d1_zero {d : ℕ} {τ : ℝ} {F : Measure (Vec d)} [IsProbabilityMeasure F]
    {φ : (Fin d → ℂ) → ℂ} (hL : IsLogLaplace τ F φ) (hm : HasMeanZero F) (u : Vec d) :
    iteratedFDeriv ℂ 1 φ 0 ![ofReal u] = 0 := by
  have := (ClassA_d12 hL 0 u (by simp [enorm2])).1
  rw [ClassA_ofReal_zero, ClassA_conj_zero, ClassA_mean_dot_zero hL hm] at this
  simpa using this

theorem ClassA_d2_zero {d : ℕ} {τ : ℝ} {F : Measure (Vec d)} [IsProbabilityMeasure F]
    {φ : (Fin d → ℂ) → ℂ} (hL : IsLogLaplace τ F φ) (u : Vec d) :
    iteratedFDeriv ℂ 2 φ 0 ![ofReal u, ofReal u] = ((covQuad F u : ℝ) : ℂ) := by
  have := (ClassA_d12 hL 0 u (by simp [enorm2])).2
  rwa [ClassA_ofReal_zero, ClassA_conj_zero] at this

theorem ClassA_cnorm2_add_le {d : ℕ} (z w : Fin d → ℂ) : cnorm2 (z + w) ≤ cnorm2 z + cnorm2 w := by
  have e : ∀ v : Fin d → ℂ, cnorm2 v = ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin d))‖ := by
    intro v
    rw [EuclideanSpace.norm_eq]
    simp [cnorm2, Complex.sq_norm]
  rw [e, e, e, WithLp.toLp_add]
  exact norm_add_le _ _

/-- (2.4): `⟨D(h)u,u⟩ = ⟨Du,u⟩(1 + θ‖h‖τ)`. -/
theorem ClassA_eq_2_4 {d : ℕ} {τ : ℝ} {F : Measure (Vec d)} (hF : ClassA d τ F) (h : Vec d)
    (hh : enorm2 h * τ < 1) (u : Vec d) :
    |covQuad (conj F h) u - covQuad F u| ≤ covQuad F u * (enorm2 h * τ) := by
  obtain ⟨hτ, hP, φ, hL, hb⟩ := hF
  have hw : cnorm2 (ofReal h) * τ < 1 := by rwa [ClassA_cnorm2_ofReal]
  have := ClassA_D2_line_bound hL.1 (ofReal h) (ofReal u) (ofReal u) hw
    (enorm2 h * τ * covQuad F u)
    (fun s hs => hb _ (ClassA_seg_mem hw hs) h u) 1 ⟨zero_le_one, le_rfl⟩
  rw [Complex.ofReal_one, one_smul, (ClassA_d12 hL h u hh).2, ClassA_d2_zero hL u,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at this
  linarith

/-- Lemma 2.4 b). -/
theorem ClassA_conj_mem {d : ℕ} {τ : ℝ} {F : Measure (Vec d)} (hF : ClassA d τ F) (h : Vec d)
    (hh : enorm2 h * τ ≤ 1 / 2) : ClassA d (2 * τ) (conj F h) := by
  have hh1 : enorm2 h * τ < 1 := by linarith
  have h24 := ClassA_eq_2_4 hF h hh1
  obtain ⟨hτ, hP, φ, hL, hb⟩ := hF
  have iF := ClassA_int_exp hL h hh1
  set Z := ∫ x, Real.exp (dot h x) ∂F with hZdef
  have hZ : 0 < Z := integral_exp_pos iF
  have hZc : (Z : ℂ) ≠ 0 := by exact_mod_cast hZ.ne'
  have hexpZ : Complex.exp (φ (ofReal h)) = (Z : ℂ) := by
    rw [(hL.2.2 _ (by rwa [ClassA_cnorm2_ofReal])).2, ClassA_cLaplace_real]
  have hmap : ∀ z : Fin d → ℂ, cnorm2 z * (2 * τ) < 1 → cnorm2 (z + ofReal h) * τ < 1 := by
    intro z hz
    have := ClassA_cnorm2_add_le z (ofReal h)
    rw [ClassA_cnorm2_ofReal] at this
    calc cnorm2 (z + ofReal h) * τ ≤ (cnorm2 z + enorm2 h) * τ :=
          mul_le_mul_of_nonneg_right this hτ
      _ < 1 := by nlinarith
  set ψ : (Fin d → ℂ) → ℂ := (fun z => φ (z + ofReal h)) + (fun _ => -φ (ofReal h)) with hψ
  have hanz : ∀ z : Fin d → ℂ, cnorm2 z * (2 * τ) < 1 →
      AnalyticAt ℂ (fun z => φ (z + ofReal h)) z := fun z hz =>
    AnalyticAt.comp (g := φ) (f := fun w => w + ofReal h) (hL.1 _ (hmap z hz))
      (analyticAt_id.add analyticAt_const)
  have : IsProbabilityMeasure (conj F h) := isProbabilityMeasure_tilted iF
  refine ⟨by linarith, this, ψ, ⟨fun z hz => (hanz z hz).add analyticAt_const, ?_,
    fun z hz => ?_⟩, fun z hz u v => ?_⟩
  · simp [hψ]
  · have hz' := hmap z hz
    obtain ⟨hi, he⟩ := hL.2.2 _ hz'
    have key : ∀ x : Vec d, Real.exp (dot h x) • Complex.exp (∑ i, z i * (x i : ℂ)) =
        Complex.exp (∑ i, (z + ofReal h) i * (x i : ℂ)) := by
      intro x
      rw [Complex.real_smul, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      simp [dot, ofReal, add_mul, Finset.sum_add_distrib, add_comm]
    constructor
    · rw [conj, integrable_tilted_iff iF]
      exact hi.congr (Eventually.of_forall fun x => (key x).symm)
    · rw [cLaplace, conj, integral_tilted, ← hZdef]
      simp_rw [div_eq_mul_inv, mul_comm _ Z⁻¹, mul_smul, key]
      rw [integral_smul, ← cLaplace, ← he, hψ, Pi.add_apply, Complex.exp_add, Complex.exp_neg,
        hexpZ, Complex.real_smul, Complex.ofReal_inv, mul_comm]
  · have hz' := hmap z hz
    have hc1 : ContDiffAt ℂ 3 (fun z => φ (z + ofReal h)) z := (hanz z hz).contDiffAt
    have hc2 : ContDiffAt ℂ 3 (fun _ : Fin d → ℂ => -φ (ofReal h)) z := contDiffAt_const
    rw [hψ, iteratedFDeriv_add_apply hc1 hc2, iteratedFDeriv_const_of_ne (by norm_num),
      Pi.zero_apply, add_zero, iteratedFDeriv_comp_add_right]
    refine (hb _ hz' u v).trans ?_
    have h1 := h24 v
    have hq := ClassA_covQuad_nonneg F v
    have hq' := ClassA_covQuad_nonneg (conj F h) v
    have hu := ClassA_enorm2_nonneg u
    have hqle : covQuad F v ≤ 2 * covQuad (conj F h) v := by
      have := neg_abs_le (covQuad (conj F h) v - covQuad F v)
      nlinarith
    calc enorm2 u * τ * covQuad F v ≤ enorm2 u * τ * (2 * covQuad (conj F h) v) := by gcongr
      _ = enorm2 u * (2 * τ) * covQuad (conj F h) v := by ring

/-- **Lemma 2.4** (p. 48; Zaitsev 1986, Lemma 2.1): (2.4), (2.5), (2.6) and b).

FAITHFULNESS NOTE: `θ` (`|θ| ≤ 1`) is eliminated: `a = b(1 + θ c)` is `|a - b| ≤ |b| c`
(here `b ≥ 0`).  (2.6) is stated for the analytic logarithm `φ` (the paper's
`log E e^{i⟨h,ξ⟩}` means `φ(ih)`). -/
theorem _root_.Zaitsev.lemma_2_4 :
    ∀ (d : ℕ) (τ : ℝ) (F : Measure (Vec d)) (h : Vec d), ClassA d τ F → HasMeanZero F →
      enorm2 h * τ < 1 →
      (∀ u, |covQuad (conj F h) u - covQuad F u| ≤ covQuad F u * (enorm2 h * τ)) ∧
      |Real.log (∫ x, Real.exp (dot h x) ∂F) - covQuad F h / 2| ≤
        covQuad F h / 2 * (enorm2 h * τ / 3) ∧
      (∀ φ, IsLogLaplace τ F φ →
        ‖φ (fun i => Complex.I * (h i : ℂ)) + ((covQuad F h / 2 : ℝ) : ℂ)‖ ≤
          covQuad F h / 2 * (enorm2 h * τ / 3)) ∧
      (enorm2 h * τ ≤ 1 / 2 → ClassA d (2 * τ) (conj F h)) := by
  intro d τ F h hF hm hh
  refine ⟨ClassA_eq_2_4 hF h hh, ?_, ?_, ClassA_conj_mem hF h⟩
  all_goals obtain ⟨hτ, hP, φ, hL, hb⟩ := hF
  · -- (2.5)
    have hw : cnorm2 (ofReal h) * τ < 1 := by rwa [ClassA_cnorm2_ofReal]
    have ht := ClassA_line_taylor hL.1 (ofReal h) hw ((covQuad F h : ℝ) : ℂ)
      (enorm2 h * τ * covQuad F h) hL.2.1 (ClassA_d1_zero hL hm h) (ClassA_d2_zero hL h)
      (fun s hs => hb _ (ClassA_seg_mem hw hs) h h)
    have hexp : Complex.exp (φ (ofReal h)) = ((∫ x, Real.exp (dot h x) ∂F : ℝ) : ℂ) := by
      rw [(hL.2.2 _ hw).2, ClassA_cLaplace_real]
    have hZp : 0 < ∫ x, Real.exp (dot h x) ∂F := integral_exp_pos (ClassA_int_exp hL h hh)
    have hre : (φ (ofReal h)).re = Real.log (∫ x, Real.exp (dot h x) ∂F) := by
      have := congrArg (fun w : ℂ => ‖w‖) hexp
      simp only [Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs] at this
      rw [abs_of_pos hZp] at this
      rw [← this, Real.log_exp]
    have : |Real.log (∫ x, Real.exp (dot h x) ∂F) - covQuad F h / 2| ≤
        ‖φ (ofReal h) - ((covQuad F h : ℝ) : ℂ) / 2‖ := by
      refine le_trans (le_of_eq ?_) (Complex.abs_re_le_norm _)
      rw [Complex.sub_re, hre]
      simp
    refine this.trans (ht.trans (le_of_eq ?_))
    ring
  · -- (2.6)
    intro φ' hφ'
    set w : Fin d → ℂ := fun i => Complex.I * (h i : ℂ) with hwdef
    have hwI : w = Complex.I • ofReal h := by funext i; simp [hwdef, ofReal]
    have hcw : cnorm2 w = enorm2 h := by
      rw [hwI, ClassA_cnorm2_smul, Complex.norm_I, one_mul, ClassA_cnorm2_ofReal]
    have hw : cnorm2 w * τ < 1 := by rwa [hcw]
    rw [← ClassA_logL_unique hL hφ' hw]
    have v1 : (![w] : Fin 1 → (Fin d → ℂ)) = fun i => Complex.I • ![ofReal h] i := by
      funext i; fin_cases i; simp [hwI]
    have v2 : (![w, w] : Fin 2 → (Fin d → ℂ)) = fun i => Complex.I • ![ofReal h, ofReal h] i := by
      funext i; fin_cases i <;> simp [hwI]
    have v3 : (![w, w, w] : Fin 3 → (Fin d → ℂ)) =
        fun i => Complex.I • ![ofReal h, ofReal h, ofReal h] i := by
      funext i; fin_cases i <;> simp [hwI]
    have ht := ClassA_line_taylor hL.1 w hw (-((covQuad F h : ℝ) : ℂ))
      (enorm2 h * τ * covQuad F h) hL.2.1
      (by rw [v1, ClassA_smul_vec, ClassA_d1_zero hL hm h, mul_zero])
      (by rw [v2, ClassA_smul_vec, ClassA_d2_zero hL h, Complex.I_sq]; ring)
      (fun s hs => by
        rw [v3, ClassA_smul_vec, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
        exact hb _ (ClassA_seg_mem hw hs) h h)
    refine le_trans (le_of_eq ?_) (ht.trans (le_of_eq ?_))
    · congr 1; push_cast; ring
    · ring

/-! ## Remark 2.3: equal moments of orders 1–3 give a pair in `R(τ, 0)` -/

/-- the first three derivatives of `φ` at `0` along a real direction are the cumulants. -/
theorem ClassA_d123 {d : ℕ} {τ : ℝ} {F : Measure (Vec d)} [IsProbabilityMeasure F]
    {φ : (Fin d → ℂ) → ℂ} (hL : IsLogLaplace τ F φ) (u : Vec d) :
    iteratedFDeriv ℂ 1 φ 0 ![ofReal u] = ((∫ x, dot u x ∂F : ℝ) : ℂ) ∧
    iteratedFDeriv ℂ 2 φ 0 ![ofReal u, ofReal u] =
      (((∫ x, dot u x ^ 2 ∂F) - (∫ x, dot u x ∂F) ^ 2 : ℝ) : ℂ) ∧
    iteratedFDeriv ℂ 3 φ 0 ![ofReal u, ofReal u, ofReal u] =
      (((∫ x, dot u x ^ 3 ∂F) - 3 * (∫ x, dot u x ∂F) * (∫ x, dot u x ^ 2 ∂F) +
        2 * (∫ x, dot u x ∂F) ^ 3 : ℝ) : ℂ) := by
  set X : Vec d → ℝ := fun x => dot u x with hX
  set V : Set ℝ := {s | enorm2 (s • u) * τ < 1} with hVdef
  have hVo : IsOpen V := isOpen_lt ((ClassA_enorm2_cont.comp
    (continuous_id.smul continuous_const)).mul continuous_const) continuous_const
  have h0V : (0:ℝ) ∈ V := by simp [hVdef, enorm2]
  have hint : ∀ s ∈ V, Integrable (fun x => Real.exp (s * X x)) F := by
    intro s hs
    refine (ClassA_int_exp hL _ hs).congr (Eventually.of_forall fun x => ?_)
    simp only [hX, ClassA_dot_smul]
  have hVint : ∀ s ∈ V, s ∈ interior (integrableExpSet X F) := fun s hs =>
    interior_mono (fun t ht => hint t ht) (hVo.interior_eq.symm ▸ hs)
  set γ : ℝ → (Fin d → ℂ) := fun s => (s : ℂ) • ofReal u with hγdef
  have hγe : ∀ s : ℝ, γ s = ofReal (s • u) := fun s => by
    funext i; simp [hγdef, ofReal]
  have hγ : ∀ s ∈ V, γ s ∈ {z : Fin d → ℂ | cnorm2 z * τ < 1} := by
    intro s hs
    show cnorm2 (γ s) * τ < 1
    rw [hγe, ClassA_cnorm2_ofReal]; exact hs
  have hk : ∀ s ∈ V, Complex.exp (φ (γ s)) = ((mgf X F s : ℝ) : ℂ) := by
    intro s hs
    rw [(hL.2.2 _ (hγ s hs)).2, hγe, ClassA_cLaplace_real]
    congr 1
    simp only [mgf, hX, ClassA_dot_smul]
  set D1 : ℝ → ℂ := fun s => iteratedFDeriv ℂ 1 φ (γ s) ![ofReal u] with hD1
  set D2 : ℝ → ℂ := fun s => iteratedFDeriv ℂ 2 φ (γ s) ![ofReal u, ofReal u] with hD2
  have hD0 : ∀ s ∈ V, HasDerivAt (fun t => φ (γ t)) (D1 s) s := by
    intro s hs
    have := ClassA_line_deriv0 hL.1 (ofReal u) 0 ![] (hγ s hs)
    simp only [iteratedFDeriv_zero_apply] at this
    exact this
  have hD1d : ∀ s ∈ V, HasDerivAt D1 (D2 s) s := fun s hs =>
    ClassA_line_deriv0 hL.1 (ofReal u) 1 ![ofReal u] (hγ s hs)
  have hD2d : HasDerivAt D2 (iteratedFDeriv ℂ 3 φ (γ 0) ![ofReal u, ofReal u, ofReal u]) 0 :=
    ClassA_line_deriv0 hL.1 (ofReal u) 2 ![ofReal u, ofReal u] (hγ 0 h0V)
  set M1 : ℝ → ℝ := iteratedDeriv 1 (mgf X F) with hM1
  set M2 : ℝ → ℝ := iteratedDeriv 2 (mgf X F) with hM2
  have E1 : ∀ s ∈ V, Complex.exp (φ (γ s)) * D1 s = ((M1 s : ℝ) : ℂ) := by
    intro s hs
    have hA := (hD0 s hs).cexp
    have hB0 := hasDerivAt_iteratedDeriv_mgf (hVint s hs) 0
    rw [iteratedDeriv_zero] at hB0
    have hB : HasDerivAt (fun t => ((mgf X F t : ℝ) : ℂ)) ((M1 s : ℝ) : ℂ) s := by
      refine hB0.ofReal_comp.congr_deriv ?_
      rw [hM1, iteratedDeriv_mgf (hVint s hs) 1]
    have hB' := hB.congr_of_eventuallyEq (Filter.eventually_of_mem (hVo.mem_nhds hs)
      (fun t ht => hk t ht))
    exact hA.unique hB'
  have E2 : ∀ s ∈ V, Complex.exp (φ (γ s)) * D1 s * D1 s + Complex.exp (φ (γ s)) * D2 s =
      ((M2 s : ℝ) : ℂ) := by
    intro s hs
    have hA := ((hD0 s hs).cexp).mul (hD1d s hs)
    have hB0 := hasDerivAt_iteratedDeriv_mgf (hVint s hs) 1
    have hB : HasDerivAt (fun t => ((M1 t : ℝ) : ℂ)) ((M2 s : ℝ) : ℂ) s := by
      refine hB0.ofReal_comp.congr_deriv ?_
      rw [hM2, iteratedDeriv_mgf (hVint s hs) 2]
    have hB' := hB.congr_of_eventuallyEq (Filter.eventually_of_mem (hVo.mem_nhds hs)
      (fun t ht => E1 t ht))
    exact hA.unique hB'
  have E3 : (Complex.exp (φ (γ 0)) * D1 0 * D1 0 + Complex.exp (φ (γ 0)) * D2 0) * D1 0 +
      Complex.exp (φ (γ 0)) * D1 0 * D2 0 +
      (Complex.exp (φ (γ 0)) * D1 0 * D2 0 + Complex.exp (φ (γ 0)) *
        iteratedFDeriv ℂ 3 φ (γ 0) ![ofReal u, ofReal u, ofReal u]) =
      ((∫ x, X x ^ 3 ∂F : ℝ) : ℂ) := by
    have hA := ((((hD0 0 h0V).cexp).mul (hD1d 0 h0V)).mul (hD1d 0 h0V)).add
      (((hD0 0 h0V).cexp).mul hD2d)
    have hB0 := hasDerivAt_iteratedDeriv_mgf (hVint 0 h0V) 2
    have hB : HasDerivAt (fun t => ((M2 t : ℝ) : ℂ)) ((∫ x, X x ^ 3 ∂F : ℝ) : ℂ) 0 := by
      refine hB0.ofReal_comp.congr_deriv ?_
      simp
    have hB' := hB.congr_of_eventuallyEq (Filter.eventually_of_mem (hVo.mem_nhds h0V)
      (fun t ht => E2 t ht))
    have := hA.unique hB'
    simp only [Pi.mul_apply] at this
    rw [← this]
  have hγ0 : γ 0 = 0 := by simp [hγdef]
  have hexp0 : Complex.exp (φ (γ 0)) = 1 := by
    rw [hk 0 h0V, mgf_zero, Complex.ofReal_one]
  have hM10 : M1 0 = ∫ x, X x ∂F := by
    rw [hM1, iteratedDeriv_mgf (hVint 0 h0V) 1]; simp
  have hM20 : M2 0 = ∫ x, X x ^ 2 ∂F := by
    rw [hM2, iteratedDeriv_mgf (hVint 0 h0V) 2]; simp
  have e1 := E1 0 h0V
  have e2 := E2 0 h0V
  rw [hexp0, hM10, one_mul] at e1
  rw [hexp0, hM20, e1] at e2
  rw [hexp0, e1] at E3
  have hd2 : D2 0 = (((∫ x, X x ^ 2 ∂F) - (∫ x, X x ∂F) ^ 2 : ℝ) : ℂ) := by
    push_cast; linear_combination e2
  rw [hd2] at E3
  refine ⟨?_, ?_, ?_⟩
  · rw [← hγ0]; exact e1
  · rw [← hγ0]; exact hd2
  · rw [← hγ0]; push_cast at E3 ⊢; linear_combination E3

theorem ClassA_poly_le {t : ℝ} (h0 : 0 ≤ t) : t ≤ 1 + t ^ 3 ∧ t ^ 2 ≤ 1 + t ^ 3 := by
  rcases le_total t 1 with h | h
  · constructor <;> nlinarith [pow_nonneg h0 3]
  · constructor
    · nlinarith [mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h)) (by linarith : (0:ℝ) ≤ t + 1)]
    · nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.2 h)]

theorem ClassA_int_mono {d : ℕ} {F : Measure (Vec d)} [IsProbabilityMeasure F]
    (hF : Mom3Finite F) (i j k : Fin d) :
    Integrable (fun x : Vec d => x i) F ∧ Integrable (fun x : Vec d => x i * x j) F ∧
      Integrable (fun x : Vec d => x i * x j * x k) F := by
  have hb : Integrable (fun x : Vec d => 1 + ‖x‖ ^ 3) F := (integrable_const 1).add hF
  have ni := fun x : Vec d => norm_le_pi_norm x i
  have nj := fun x : Vec d => norm_le_pi_norm x j
  have nk := fun x : Vec d => norm_le_pi_norm x k
  refine ⟨hb.mono' (continuous_apply i).aestronglyMeasurable (Eventually.of_forall fun x => ?_),
    hb.mono' ((continuous_apply i).mul (continuous_apply j)).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_),
    hF.mono' (((continuous_apply i).mul (continuous_apply j)).mul
      (continuous_apply k)).aestronglyMeasurable (Eventually.of_forall fun x => ?_)⟩
  · have h0 := norm_nonneg x
    have := ni x
    have := (ClassA_poly_le h0).1
    linarith
  · rw [norm_mul]
    have h0 := norm_nonneg x
    have := mul_le_mul (ni x) (nj x) (norm_nonneg _) h0
    have := (ClassA_poly_le h0).2
    nlinarith
  · rw [norm_mul, norm_mul]
    have h0 := norm_nonneg x
    have := mul_le_mul (mul_le_mul (ni x) (nj x) (norm_nonneg _) h0) (nk x) (norm_nonneg _)
      (by positivity)
    calc _ ≤ ‖x‖ * ‖x‖ * ‖x‖ := this
      _ = ‖x‖ ^ 3 := by ring

theorem ClassA_mom_expand {d : ℕ} {F : Measure (Vec d)} [IsProbabilityMeasure F]
    (hF : Mom3Finite F) (w : Vec d) :
    ∫ x, dot w x ∂F = ∑ i, w i * ∫ x, x i ∂F ∧
    ∫ x, dot w x ^ 2 ∂F = ∑ i, ∑ j, w i * w j * ∫ x, x i * x j ∂F ∧
    ∫ x, dot w x ^ 3 ∂F = ∑ i, ∑ j, ∑ k, w i * w j * w k * ∫ x, x i * x j * x k ∂F := by
  have I1 := fun i => (ClassA_int_mono hF i i i).1
  have I2 := fun i j => (ClassA_int_mono hF i j i).2.1
  have I3 := fun i j k => (ClassA_int_mono hF i j k).2.2
  refine ⟨?_, ?_, ?_⟩
  · unfold dot
    rw [integral_finsetSum _ fun i _ => (I1 i).const_mul _]
    simp_rw [integral_const_mul]
  · have e : ∀ x : Vec d, dot w x ^ 2 = ∑ i, ∑ j, w i * w j * (x i * x j) := by
      intro x; rw [pow_two]; simp only [dot, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp_rw [e]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (I2 i j).const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (I2 i j).const_mul _]
    simp_rw [integral_const_mul]
  · have e : ∀ x : Vec d, dot w x ^ 3 =
        ∑ i, ∑ j, ∑ k, w i * w j * w k * (x i * x j * x k) := by
      intro x; rw [pow_three]; simp only [dot, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => by ring
    simp_rw [e]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun k _ => (I3 i j k).const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
      (I3 i j k).const_mul _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun k _ => (I3 i j k).const_mul _]
    simp_rw [integral_const_mul]

theorem ClassA_polar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : ContinuousMultilinearMap ℂ (fun _ : Fin 3 => E) ℂ)
    (hs : ∀ (m : Fin 3 → E) (σ : Equiv.Perm (Fin 3)), T (m ∘ σ) = T m) (u v : E) :
    6 * T ![u, v, v] = 4 * (T ![v + u, v + u, v + u] - T ![v, v, v] - T ![u, u, u]) -
      (T ![v + u + u, v + u + u, v + u + u] - T ![v, v, v] - 8 * T ![u, u, u]) := by
  have L0 : ∀ a a' b c : E, T ![a + a', b, c] = T ![a, b, c] + T ![a', b, c] := by
    intro a a' b c
    have := T.map_update_add ![a, b, c] 0 a a'
    have e : ∀ y : E, Function.update ![a, b, c] 0 y = ![y, b, c] := by
      intro y; funext j; fin_cases j <;> simp
    rwa [e, e, e] at this
  have L1 : ∀ a b b' c : E, T ![a, b + b', c] = T ![a, b, c] + T ![a, b', c] := by
    intro a b b' c
    have := T.map_update_add ![a, b, c] 1 b b'
    have e : ∀ y : E, Function.update ![a, b, c] 1 y = ![a, y, c] := by
      intro y; funext j; fin_cases j <;> simp
    rwa [e, e, e] at this
  have L2 : ∀ a b c c' : E, T ![a, b, c + c'] = T ![a, b, c] + T ![a, b, c'] := by
    intro a b c c'
    have := T.map_update_add ![a, b, c] 2 c c'
    have e : ∀ y : E, Function.update ![a, b, c] 2 y = ![a, b, y] := by
      intro y; funext j; fin_cases j <;> simp
    rwa [e, e, e] at this
  have S1 : T ![v, u, v] = T ![u, v, v] := by
    rw [← hs ![u, v, v] (Equiv.swap 0 1)]; congr 1; funext j; fin_cases j <;> rfl
  have S2 : T ![v, v, u] = T ![u, v, v] := by
    rw [← hs ![u, v, v] (Equiv.swap 0 2)]; congr 1; funext j; fin_cases j <;> rfl
  have S3 : T ![u, v, u] = T ![u, u, v] := by
    rw [← hs ![u, u, v] (Equiv.swap 1 2)]; congr 1; funext j; fin_cases j <;> rfl
  have S4 : T ![v, u, u] = T ![u, u, v] := by
    rw [← hs ![u, u, v] (Equiv.swap 0 2)]; congr 1; funext j; fin_cases j <;> rfl
  simp only [L0, L1, L2, S1, S2, S3, S4]
  ring

theorem ClassA_ofReal_add {d : ℕ} (a b : Vec d) : ofReal (a + b) = ofReal a + ofReal b := by
  funext i; simp [ofReal]

/-- **Remark 2.3** (p. 48): coinciding moments of orders 1–3 give a pair in `R_d(τ, 0)`
(the only way `R_d(τ, 0)` is used, cf. (7.4)). -/
theorem _root_.Zaitsev.remark_2_3 :
    ∀ (d : ℕ) (τ : ℝ) (F₁ F₂ : Measure (Vec d)), ClassA d τ F₁ → ClassA d τ F₂ →
      SameMom123 F₁ F₂ → PairR d τ 0 F₁ F₂ := by
  intro d τ F₁ F₂ h1 h2 hm
  obtain ⟨hm1, hm2, e1, e2, e3⟩ := hm
  rw [ClassA_pairR0_iff]
  have := h1.2.1; have := h2.2.1
  obtain ⟨φ₁, l1, -⟩ := h1.2.2
  obtain ⟨φ₂, l2, -⟩ := h2.2.2
  refine ⟨h1, h2, φ₁, φ₂, l1, l2, fun u v => ?_⟩
  -- moments of `⟨w, ξ⟩` agree
  have M : ∀ w : Vec d, (∫ x, dot w x ∂F₁ = ∫ x, dot w x ∂F₂) ∧
      (∫ x, dot w x ^ 2 ∂F₁ = ∫ x, dot w x ^ 2 ∂F₂) ∧
      (∫ x, dot w x ^ 3 ∂F₁ = ∫ x, dot w x ^ 3 ∂F₂) := by
    intro w
    obtain ⟨a1, a2, a3⟩ := ClassA_mom_expand hm1 w
    obtain ⟨b1, b2, b3⟩ := ClassA_mom_expand hm2 w
    refine ⟨?_, ?_, ?_⟩
    · rw [a1, b1]; simp_rw [e1]
    · rw [a2, b2]; simp_rw [e2]
    · rw [a3, b3]; simp_rw [e3]
  have C : ∀ w : Vec d, iteratedFDeriv ℂ 3 φ₁ 0 ![ofReal w, ofReal w, ofReal w] =
      iteratedFDeriv ℂ 3 φ₂ 0 ![ofReal w, ofReal w, ofReal w] := by
    intro w
    rw [(ClassA_d123 l1 w).2.2, (ClassA_d123 l2 w).2.2, (M w).1, (M w).2.1, (M w).2.2]
  have z0 : (0 : Fin d → ℂ) ∈ {z | cnorm2 z * τ < 1} := ClassA_zero_mem τ
  have sym : ∀ (φ : (Fin d → ℂ) → ℂ), IsLogLaplace τ (F₁) φ ∨ IsLogLaplace τ F₂ φ →
      ∀ (m : Fin 3 → (Fin d → ℂ)) (σ : Equiv.Perm (Fin 3)),
        iteratedFDeriv ℂ 3 φ 0 (m ∘ σ) = iteratedFDeriv ℂ 3 φ 0 m := by
    intro φ hφ m σ
    have han : AnalyticAt ℂ φ 0 := hφ.elim (fun h => h.1 0 z0) (fun h => h.1 0 z0)
    exact han.contDiffAt.iteratedFDeriv_comp_perm m σ
  refine ⟨?_, ?_⟩
  · have p1 := ClassA_polar (iteratedFDeriv ℂ 3 φ₁ 0) (sym φ₁ (Or.inl l1)) (ofReal u) (ofReal v)
    have p2 := ClassA_polar (iteratedFDeriv ℂ 3 φ₂ 0) (sym φ₂ (Or.inr l2)) (ofReal u) (ofReal v)
    simp only [← ClassA_ofReal_add, C] at p1
    simp only [← ClassA_ofReal_add] at p2
    rw [← p2] at p1
    exact mul_left_cancel₀ (by norm_num) p1
  · rw [(ClassA_d123 l1 v).2.1, (ClassA_d123 l2 v).2.1, (M v).1, (M v).2.1]

/-! ## `A_d(0)` consists of Gaussian laws (the direction `⊆` of fact (c)) -/

theorem ClassA_line_taylor' {d : ℕ} {τ : ℝ} {φ : (Fin d → ℂ) → ℂ}
    (han : AnalyticOnNhd ℂ φ {z | cnorm2 z * τ < 1}) (w : Fin d → ℂ) (hw : cnorm2 w * τ < 1)
    (b c : ℂ) (K : ℝ) (h0 : φ 0 = 0) (h1 : iteratedFDeriv ℂ 1 φ 0 ![w] = b)
    (h2 : iteratedFDeriv ℂ 2 φ 0 ![w, w] = c)
    (hK : ∀ s ∈ Set.Icc (0:ℝ) 1, ‖iteratedFDeriv ℂ 3 φ ((s : ℂ) • w) ![w, w, w]‖ ≤ K) :
    ‖φ w - b - c / 2‖ ≤ K / 6 := by
  have hq : ∀ s : ℝ, HasDerivAt (fun t : ℝ => c * ((t ^ 2 / 2 : ℝ) : ℂ)) (c * (s : ℂ)) s := by
    intro s
    refine (((hasDerivAt_pow 2 s).div_const 2).ofReal_comp.const_mul c).congr_deriv ?_
    push_cast; ring
  have hl : ∀ s : ℝ, HasDerivAt (fun t : ℝ => b * (t : ℂ)) b s := by
    intro s
    refine ((hasDerivAt_id s).ofReal_comp.const_mul b).congr_deriv ?_
    simp
  have hl' : ∀ s : ℝ, HasDerivAt (fun t : ℝ => c * (t : ℂ)) c s := by
    intro s
    refine ((hasDerivAt_id s).ofReal_comp.const_mul c).congr_deriv ?_
    simp
  have := ClassA_taylor (K := K)
    (f := fun s => φ ((s : ℂ) • w) - b * (s : ℂ) - c * ((s ^ 2 / 2 : ℝ) : ℂ))
    (f1 := fun s => iteratedFDeriv ℂ 1 φ ((s : ℂ) • w) ![w] - b - c * (s : ℂ))
    (f2 := fun s => iteratedFDeriv ℂ 2 φ ((s : ℂ) • w) ![w, w] - c)
    (fun s hs => by
      have a := ClassA_line_deriv0 han w 0 ![] (ClassA_seg_mem hw hs)
      simp only [iteratedFDeriv_zero_apply] at a
      exact (a.sub (hl s)).sub (hq s))
    (fun s hs => by
      exact ((ClassA_line_deriv0 han w 1 ![w] (ClassA_seg_mem hw hs)).sub_const b).sub (hl' s))
    (by simp [h0]) (by simp [h1])
    (fun s hs => by
      have := ClassA_D2_line_bound han w w w hw K hK s hs
      rwa [h2] at this)
  simpa [div_eq_mul_inv] using this

theorem ClassA_int_dot_eq {d : ℕ} {τ : ℝ} {F : Measure (Vec d)} [IsProbabilityMeasure F]
    {φ : (Fin d → ℂ) → ℂ} (hL : IsLogLaplace τ F φ) (t : Vec d) :
    ∫ x, dot t x ∂F = dot t (meanV F) := by
  unfold dot
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul]; rfl
  · intro i _
    have := (ClassA_int_dot hL (Pi.single i 1)).const_mul (t i)
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp [dot, Pi.single_apply]

/-- `A_d(0) ⊆ G_d`: a law in `A_d(0)` is Gaussian with its own mean and covariance. -/
theorem ClassA_zero_isGaussian {d : ℕ} {F : Measure (Vec d)} (hF : ClassA d 0 F) :
    IsGaussianLaw F (meanV F) (covQuad F) := by
  obtain ⟨-, hP, φ, hL, hb⟩ := hF
  refine ⟨hP, fun t => ?_⟩
  set w : Fin d → ℂ := fun i => Complex.I * (t i : ℂ) with hwdef
  have hwI : w = Complex.I • ofReal t := by funext i; simp [hwdef, ofReal]
  have hw : cnorm2 w * 0 < 1 := by simp
  have v1 : (![w] : Fin 1 → (Fin d → ℂ)) = fun i => Complex.I • ![ofReal t] i := by
    funext i; fin_cases i; simp [hwI]
  have v2 : (![w, w] : Fin 2 → (Fin d → ℂ)) = fun i => Complex.I • ![ofReal t, ofReal t] i := by
    funext i; fin_cases i <;> simp [hwI]
  have v3 : (![w, w, w] : Fin 3 → (Fin d → ℂ)) =
      fun i => Complex.I • ![ofReal t, ofReal t, ofReal t] i := by
    funext i; fin_cases i <;> simp [hwI]
  have ht := ClassA_line_taylor' hL.1 w hw (Complex.I * ((dot t (meanV F) : ℝ) : ℂ))
    (-((covQuad F t : ℝ) : ℂ)) 0 hL.2.1
    (by rw [v1, ClassA_smul_vec, (ClassA_d123 hL t).1, ClassA_int_dot_eq hL, pow_one])
    (by rw [v2, ClassA_smul_vec, ClassA_d2_zero hL t, Complex.I_sq]; ring)
    (fun s hs => by
      rw [v3, ClassA_smul_vec, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
      have := hb _ (ClassA_seg_mem hw hs) t t
      simpa using this)
  have e : φ w = Complex.I * ((dot t (meanV F) : ℝ) : ℂ) - ((covQuad F t / 2 : ℝ) : ℂ) := by
    have h0 : ‖φ w - Complex.I * ((dot t (meanV F) : ℝ) : ℂ) - -((covQuad F t : ℝ) : ℂ) / 2‖
        = 0 := le_antisymm (by simpa using ht) (norm_nonneg _)
    rw [norm_eq_zero, sub_eq_zero, sub_eq_iff_eq_add] at h0
    rw [h0]; push_cast; ring
  rw [charFunV, ← (hL.2.2 w hw).2]
  show Complex.exp (φ w) = _
  rw [e]

/-! ## Counterexample: `IsGaussianLaw` with an arbitrary `Q` admits non-Gaussian laws -/

/-! ## Gaussian laws belong to `A_d(τ)` (fact (c), corrected statements) -/

open scoped MatrixOrder in
theorem ClassA_psd_factor {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosSemidef) :
    ∃ X : Matrix (Fin d) (Fin d) ℝ, X.transpose = X ∧ X * X = S := by
  classical
  obtain ⟨X, hX, -, hXX⟩ := CFC.exists_sqrt_of_isSelfAdjoint_of_quasispectrumRestricts
    hS.isHermitian (QuasispectrumRestricts.nnreal_of_nonneg hS.nonneg)
  refine ⟨X, ?_, hXX⟩
  have := hX.star_eq
  rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at this

/-- log-Laplace transform of the standard Gaussian. -/
def ClassA_phi0 (d : ℕ) (z : Fin d → ℂ) : ℂ := ∑ i, z i * z i / 2

/-- its derivative, as a continuous linear map. -/
def ClassA_P (d : ℕ) (i : Fin d) : (Fin d → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i

def ClassA_Lam (d : ℕ) : (Fin d → ℂ) →L[ℂ] ((Fin d → ℂ) →L[ℂ] ℂ) :=
  ∑ i, (ClassA_P d i).smulRight (ClassA_P d i)

theorem ClassA_phi0_fderiv (d : ℕ) : fderiv ℂ (ClassA_phi0 d) = ⇑(ClassA_Lam d) := by
  funext z
  refine HasFDerivAt.fderiv ?_
  have h : ∀ i, HasFDerivAt (fun y : Fin d → ℂ => y i * y i / 2)
      ((z i / 2) • ClassA_P d i + (z i / 2) • ClassA_P d i) z := by
    intro i
    have h1 : HasFDerivAt (fun y : Fin d → ℂ => y i) (ClassA_P d i) z := hasFDerivAt_apply i z
    have := (h1.mul h1).mul_const (1 / 2 : ℂ)
    convert this using 1
    · funext y; simp only [Pi.mul_apply]; ring
    · ext w; simp [ClassA_P]; ring
  have hs := HasFDerivAt.sum (u := Finset.univ) (fun i _ => h i)
  convert hs using 1
  · funext y; simp [ClassA_phi0]
  · ext w; simp [ClassA_Lam, ClassA_P]; refine Finset.sum_congr rfl fun i _ => ?_; ring

theorem ClassA_phi0_iter3 (d : ℕ) (z : Fin d → ℂ) : iteratedFDeriv ℂ 3 (ClassA_phi0 d) z = 0 := by
  rw [iteratedFDeriv_succ_eq_comp_right]
  have : (fun y => fderiv ℂ (ClassA_phi0 d) y) = ⇑(ClassA_Lam d) := ClassA_phi0_fderiv d
  rw [this, Function.comp_apply, ClassA_iter_clm (ClassA_Lam d) 0 z]
  exact LinearIsometryEquiv.map_zero _

theorem ClassA_stdGauss_cLaplace (d : ℕ) (z : Fin d → ℂ) :
    Integrable (fun x : Vec d => Complex.exp (∑ i, z i * (x i : ℂ))) (stdGauss d) ∧
    cLaplace (stdGauss d) z = Complex.exp (ClassA_phi0 d z) := by
  set f : Fin d → ℝ → ℂ := fun i y => Complex.exp (z i * (y : ℂ)) with hf
  have e : (fun x : Vec d => Complex.exp (∑ i, z i * (x i : ℂ))) =
      fun x => ∏ i, f i (x i) := funext fun x => by rw [Complex.exp_sum]
  have hi : ∀ i, Integrable (f i) (gaussianReal 0 1) := by
    intro i
    have := integrable_cexp_mul_of_re_mem_integrableExpSet (X := id) (μ := gaussianReal 0 1)
      (z := z i) aemeasurable_id (by rw [integrableExpSet_id_gaussianReal]; trivial)
    simpa [hf] using this
  constructor
  · rw [e, stdGauss]
    exact Integrable.fintype_prod (f := f) hi
  · rw [cLaplace, e, stdGauss, integral_fintype_prod_eq_prod f, ClassA_phi0, Complex.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    have := complexMGF_id_gaussianReal (μ := 0) (v := 1) (z i)
    simp only [complexMGF, id] at this
    rw [hf]
    simp only
    rw [this]
    congr 1; push_cast; ring

theorem ClassA_stdGauss_logL (d : ℕ) : IsLogLaplace 0 (stdGauss d) (ClassA_phi0 d) := by
  refine ⟨fun z _ => ?_, by simp [ClassA_phi0],
    fun z _ => ⟨(ClassA_stdGauss_cLaplace d z).1, (ClassA_stdGauss_cLaplace d z).2.symm⟩⟩
  unfold ClassA_phi0
  have h : ∀ i, AnalyticAt ℂ (fun y : Fin d → ℂ => y i * y i / 2) z := fun i =>
    (((ClassA_P d i).analyticAt z).mul ((ClassA_P d i).analyticAt z)).div_const
  have := Finset.analyticAt_sum Finset.univ fun i _ => h i
  convert this using 1
  funext y; simp

theorem ClassA_stdGauss (d : ℕ) : ClassA d 0 (stdGauss d) := by
  refine ⟨le_rfl, by unfold stdGauss; infer_instance, ClassA_phi0 d, ClassA_stdGauss_logL d,
    fun z _ u v => ?_⟩
  rw [ClassA_phi0_iter3]; simp

/-- characteristic function of the affine image of the standard Gaussian. -/
theorem ClassA_affGauss_charFun {d : ℕ} (X : Matrix (Fin d) (Fin d) ℝ) (hX : X.transpose = X)
    (m t : Vec d) :
    charFunV ((stdGauss d).map fun x => X.mulVec x + m) t =
      Complex.exp (Complex.I * ((dot t m : ℝ) : ℂ) -
        ((dot t ((X * X).mulVec t) / 2 : ℝ) : ℂ)) := by
  have hL' := ClassA_isLogLaplace_map le_rfl (ClassA_stdGauss_logL d) X m
  set w : Fin d → ℂ := fun i => Complex.I * (t i : ℂ) with hwdef
  have hw : cnorm2 w * (opNorm2 X * 0) < 1 := by simp
  have hsym : ∀ a b, X a b = X b a := fun a b => by
    have := congrFun (congrFun hX a) b
    simp only [Matrix.transpose_apply] at this
    exact this.symm
  have hLc : ∀ j, ClassA_Lc X w j = Complex.I * ((ClassA_AT X t j : ℝ) : ℂ) := by
    intro j
    simp only [ClassA_Lc_apply, ClassA_AT, hwdef]
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hq : ∑ j, ClassA_AT X t j * ClassA_AT X t j = dot t ((X * X).mulVec t) := by
    rw [← Matrix.mulVec_mulVec]
    have ha : ∀ j, ClassA_AT X t j = ∑ k, X j k * t k := fun j =>
      Finset.sum_congr rfl fun k _ => by rw [hsym]
    calc ∑ j, ClassA_AT X t j * ClassA_AT X t j
        = ∑ j, (∑ i, X i j * t i) * ∑ k, X j k * t k := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← ha j]; rfl
      _ = _ := by
          simp only [dot, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun k _ => by rw [hsym k j, hsym j i]; ring
  rw [charFunV, ← (hL'.2.2 w hw).2, ClassA_rho, Pi.add_apply, Function.comp_apply,
    ClassA_ell_apply]
  congr 1
  unfold ClassA_phi0
  simp_rw [hLc]
  have h1 : ∀ x : ℂ, Complex.I * x * (Complex.I * x) / 2 = -(x * x) / 2 := fun x => by
    linear_combination (x * x / 2) * Complex.I_sq
  simp_rw [h1]
  have h2 : ∑ i, w i * (m i : ℂ) = Complex.I * ((dot t m : ℝ) : ℂ) := by
    simp only [hwdef, dot]; push_cast; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h2, ← hq]
  push_cast
  rw [← Finset.sum_div, Finset.sum_neg_distrib]
  ring

theorem ClassA_ext_charFunV {d : ℕ} (G N : Measure (Vec d)) [IsProbabilityMeasure G]
    [IsProbabilityMeasure N] (h : ∀ t, charFunV G t = charFunV N t) : G = N := by
  set e := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  have key : ∀ (μ : Measure (Vec d)) (t : EuclideanSpace ℝ (Fin d)),
      charFun (μ.map e) t = charFunV μ (WithLp.ofLp t) := by
    intro μ t
    rw [charFun_apply, integral_map e.measurable.aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop))]
    unfold charFunV cLaplace
    congr 1; funext x
    congr 1
    simp only [e, MeasurableEquiv.coe_toLp, PiLp.inner_apply]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp; ring
  have h' : G.map e = N.map e := Measure.ext_of_charFun (funext fun t => by rw [key, key, h])
  have := congrArg (fun μ => μ.map e.symm) h'
  simpa only [MeasurableEquiv.map_symm_map] using this

/-- a Gaussian law (PSD quadratic `Q`) is an affine image of the standard Gaussian. -/
theorem ClassA_gauss_eq {d : ℕ} {G : Measure (Vec d)} {m : Vec d} {Q : Vec d → ℝ}
    (hQ : ∃ S : Matrix (Fin d) (Fin d) ℝ, S.PosSemidef ∧ ∀ t, Q t = dot t (S.mulVec t))
    (hG : IsGaussianLaw G m Q) : ClassA d 0 G := by
  obtain ⟨S, hS, hQS⟩ := hQ
  obtain ⟨X, hX, hXX⟩ := ClassA_psd_factor S hS
  have hN := ClassA_map_affine (ClassA_stdGauss d) X m
  rw [mul_zero] at hN
  have := hG.1
  have := hN.2.1
  have : G = (stdGauss d).map fun x => X.mulVec x + m := by
    refine ClassA_ext_charFunV _ _ fun t => ?_
    rw [hG.2, ClassA_affGauss_charFun X hX, hXX, hQS]
  rw [this]; exact hN

theorem ClassA_covMat_spec {d : ℕ} {τ : ℝ} {F : Measure (Vec d)} [IsProbabilityMeasure F]
    {φ : (Fin d → ℂ) → ℂ} (hL : IsLogLaplace τ F φ) :
    (Matrix.of fun i j => covEntry F i j).PosSemidef ∧
      ∀ t, covQuad F t = dot t ((Matrix.of fun i j => covEntry F i j).mulVec t) := by
  have hc : ∀ i, Integrable (fun x : Vec d => x i) F := fun i =>
    (ClassA_int_dot hL (Pi.single i 1)).congr (Eventually.of_forall fun x => by
      simp [dot, Pi.single_apply])
  have hs : ∀ i, Integrable (fun x : Vec d => x i ^ 2) F := fun i =>
    (ClassA_int_sq hL (Pi.single i 1)).congr (Eventually.of_forall fun x => by
      simp [dot, Pi.single_apply])
  have hp : ∀ i j, Integrable (fun x : Vec d => (x i - meanV F i) * (x j - meanV F j)) F := by
    intro i j
    have hb : Integrable (fun x : Vec d => (x i - meanV F i) ^ 2 + (x j - meanV F j) ^ 2) F := by
      have e : ∀ k, (fun x : Vec d => (x k - meanV F k) ^ 2) =
          fun x => x k ^ 2 - 2 * meanV F k * x k + meanV F k ^ 2 := fun k => by
        funext x; ring
      exact (by rw [e i]; exact ((hs i).sub ((hc i).const_mul _)).add (integrable_const _) :
        Integrable (fun x : Vec d => (x i - meanV F i) ^ 2) F).add
        (by rw [e j]; exact ((hs j).sub ((hc j).const_mul _)).add (integrable_const _))
    refine hb.mono' (((continuous_apply i).sub continuous_const).mul
      ((continuous_apply j).sub continuous_const)).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [sq_abs (x i - meanV F i), sq_abs (x j - meanV F j),
      abs_nonneg (x i - meanV F i), abs_nonneg (x j - meanV F j),
      sq_nonneg (|x i - meanV F i| - |x j - meanV F j|)]
  have hq : ∀ t, covQuad F t = dot t ((Matrix.of fun i j => covEntry F i j).mulVec t) := by
    intro t
    unfold covQuad
    rw [ClassA_int_dot_eq hL]
    have e : ∀ x : Vec d, (dot t x - dot t (meanV F)) ^ 2 =
        ∑ i, ∑ j, t i * t j * ((x i - meanV F i) * (x j - meanV F j)) := by
      intro x
      have : dot t x - dot t (meanV F) = ∑ i, t i * (x i - meanV F i) := by
        simp only [dot, ← Finset.sum_sub_distrib, mul_sub]
      rw [this, pow_two, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp_rw [e]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hp i j).const_mul _]
    simp only [dot, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (hp i j).const_mul _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, covEntry]; ring
  refine ⟨Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_, hq⟩
  · refine Matrix.IsHermitian.ext fun i j => ?_
    simp [covEntry, mul_comm]
  · have := hq x
    simp only [star_trivial]
    change 0 ≤ dot x _
    rw [← this]; exact ClassA_covQuad_nonneg F x

/-- **Unnumbered fact (c), inclusion `⊇`** (p. 48): Gaussian laws belong to every `A_d(τ)`. -/
theorem _root_.Zaitsev.gaussian_mem_classA :
    ∀ (d : ℕ) (G : Measure (Vec d)) (m : Vec d) (Q : Vec d → ℝ),
      (∃ S : Matrix (Fin d) (Fin d) ℝ, S.PosSemidef ∧ ∀ t, Q t = dot t (S.mulVec t)) →
      IsGaussianLaw G m Q →
      ∀ τ : ℝ, 0 ≤ τ → ClassA d τ G :=
  fun d G m Q hQ hG τ hτ => classA_mono d 0 τ G hτ (ClassA_gauss_eq hQ hG)

/-- **Unnumbered fact (c)** (p. 48): `A_d(0) = G_d`. -/
theorem _root_.Zaitsev.classA_zero_iff :
    ∀ (d : ℕ) (F : Measure (Vec d)), ClassA d 0 F ↔
      ∃ m Q, (∃ S : Matrix (Fin d) (Fin d) ℝ, S.PosSemidef ∧ ∀ t, Q t = dot t (S.mulVec t)) ∧
        IsGaussianLaw F m Q := by
  intro d F
  constructor
  · intro hF
    have := hF.2.1
    obtain ⟨φ, hL, -⟩ := hF.2.2
    exact ⟨meanV F, covQuad F, ⟨_, ClassA_covMat_spec hL⟩, ClassA_zero_isGaussian hF⟩
  · rintro ⟨m, Q, hQ, hG⟩
    exact ClassA_gauss_eq hQ hG

/-- **Remark 2.9** (p. 49): finite products, for `A` and for `R(τ, 0)`.

FAITHFULNESS NOTE: stated for equal block dimensions `d` (the case used). The extra hypothesis
`0 ≤ τ ∨ 0 < m` is needed: for `m = 0`, `τ < 0` the statement is false (`ClassA` requires `0 ≤ τ`;
disproved in `Proofs/ClassA.lean`). -/
theorem _root_.Zaitsev.remark_2_9 :
    ∀ (m d : ℕ) (τ : ℝ), (0 ≤ τ ∨ 0 < m) → ∀ (F G : Fin m → Measure (Vec d)),
      ((∀ i, ClassA d τ (F i)) → ClassA (m * d) τ (piLaw F)) ∧
      ((∀ i, PairR d τ 0 (F i) (G i)) → PairR (m * d) τ 0 (piLaw F) (piLaw G)) :=
  fun m d τ h F G => ClassA_remark_2_9 m d τ F G h

end Zaitsev.Proved
