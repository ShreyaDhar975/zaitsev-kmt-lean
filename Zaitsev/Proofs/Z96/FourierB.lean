import Zaitsev.Proofs.ClassA

/-!
# Zaitsev (1996b), WP-B: Fourier inversion for measures (I1) and tilting calculus (I4)

Helper names are prefixed `FB_`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Complex
open scoped FourierTransform RealInnerProductSpace
open Zaitsev.Proved

noncomputable section

set_option linter.unusedSectionVars false

namespace Zaitsev.Z96

/-! ## I1, core: an inner-product space version -/

section Core

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- `g(w) = μ̂(2π w)`; then `𝓕 g` is the density of `μ`. -/
def FB_g (μ : Measure V) (w : V) : ℂ := charFun μ ((2 * Real.pi) • w)

/-- candidate density (real part of `𝓕 g`). -/
def FB_p (μ : Measure V) (x : V) : ℝ := (𝓕 (FB_g μ) x).re

/-- real Gaussian kernel `(π c)^{n/2} e^{-π² c ‖u‖²}`. -/
def FB_K (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (c : ℝ) (u : V) : ℝ :=
  (Real.pi * c) ^ ((Module.finrank ℝ V : ℝ) / 2) * Real.exp (-Real.pi ^ 2 * c * ‖u‖ ^ 2)

theorem FB_K_nonneg {c : ℝ} (hc : 0 ≤ c) (u : V) : 0 ≤ FB_K V c u := by
  unfold FB_K; have := Real.pi_pos; positivity

theorem FB_K_eq {c : ℝ} (hc : 0 < c) (u : V) :
    (Real.pi / ((c⁻¹ : ℝ) : ℂ)) ^ (Module.finrank ℝ V / 2 : ℂ) *
        cexp (-Real.pi ^ 2 * ‖u‖ ^ 2 / ((c⁻¹ : ℝ) : ℂ)) = (FB_K V c u : ℂ) := by
  unfold FB_K
  have hπc : 0 ≤ Real.pi * c := by have := Real.pi_pos; positivity
  rw [Complex.ofReal_mul, Complex.ofReal_cpow hπc, Complex.ofReal_exp, Complex.ofReal_inv]
  congr 1
  · congr 1
    · rw [div_inv_eq_mul]; push_cast; ring
    · push_cast; ring
  · congr 1; rw [div_inv_eq_mul]; push_cast; ring

theorem FB_K_eq' (c : ℝ) (hc : 0 < c) (u : V) :
    (Real.pi * c : ℂ) ^ (Module.finrank ℝ V / 2 : ℂ) * cexp (-Real.pi ^ 2 * c * ‖u‖ ^ 2) =
      (FB_K V c u : ℂ) := by
  have := FB_K_eq (V := V) hc u
  rw [← this, Complex.ofReal_inv, div_inv_eq_mul]
  congr 2
  rw [div_inv_eq_mul]; ring

theorem FB_g_cont (μ : Measure V) [IsFiniteMeasure μ] : Continuous (FB_g μ) :=
  (continuous_charFun (μ := μ)).comp (continuous_const.smul continuous_id)

theorem FB_g_int {μ : Measure V} (hi : Integrable (charFun μ)) : Integrable (FB_g μ) :=
  hi.comp_smul (by positivity : (2 * Real.pi : ℝ) ≠ 0)

theorem FB_g_zero (μ : Measure V) : FB_g μ 0 = (μ.real Set.univ : ℂ) := by
  simp [FB_g, charFun_zero]

theorem FB_norm_gauss (c : ℝ) (y w : V) :
    ‖cexp (-((c⁻¹ : ℝ) : ℂ) * ‖w‖ ^ 2 + 2 * Real.pi * I * ⟪y, w⟫)‖ =
      Real.exp (-c⁻¹ * ‖w‖ ^ 2) := by
  have : -((c⁻¹ : ℝ) : ℂ) * (‖w‖ : ℂ) ^ 2 + 2 * Real.pi * I * ⟪y, w⟫ =
      ((-c⁻¹ * ‖w‖ ^ 2 : ℝ) : ℂ) + ((2 * Real.pi * ⟪y, w⟫ : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [this, Complex.norm_exp, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
    Complex.ofReal_im, neg_zero, add_zero]

/-- the Gaussian-damped inversion integral is a Gaussian smoothing of `μ`. -/
theorem FB_damped_eq (μ : Measure V) [IsFiniteMeasure μ] (x : V) {c : ℝ} (hc : 0 < c) :
    ∫ w, cexp (-c⁻¹ * ‖w‖ ^ 2) • (𝐞 (-⟪w, x⟫) • FB_g μ w) =
      ∫ y, (FB_K V c (y - x) : ℂ) ∂μ := by
  have hb : 0 < ((c⁻¹ : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]; exact inv_pos.2 hc
  set G : V → V → ℂ := fun y w =>
    𝐞 (-⟪w, x⟫) • cexp (-((c⁻¹ : ℝ) : ℂ) * ‖w‖ ^ 2 + 2 * Real.pi * I * ⟪y, w⟫) with hG
  have h1 : ∀ w, cexp (-c⁻¹ * ‖w‖ ^ 2) • (𝐞 (-⟪w, x⟫) • FB_g μ w) = ∫ y, G y w ∂μ := by
    intro w
    rw [FB_g, charFun_apply, Circle.smul_def, smul_eq_mul, smul_eq_mul, ← integral_const_mul,
      ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    beta_reduce
    simp only [hG, Circle.smul_def, smul_eq_mul, inner_smul_right]
    rw [Complex.exp_add]
    have e1 : (((2 * Real.pi * ⟪y, w⟫ : ℝ) : ℂ) * I) = 2 * Real.pi * I * ⟪y, w⟫ := by
      push_cast; ring
    rw [e1]; ring
  simp_rw [h1]
  have hint : Integrable (Function.uncurry fun w y => G y w) (volume.prod μ) := by
    have hJ : Integrable (fun w : V => Real.exp (-c⁻¹ * ‖w‖ ^ 2)) := by
      have := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hb 0 (0 : V)
      refine this.norm.congr (Eventually.of_forall fun w => ?_)
      simpa using FB_norm_gauss c 0 w
    refine (hJ.mul_prod (integrable_const (1 : ℝ))).mono' ?_ (Eventually.of_forall fun p => ?_)
    · refine Continuous.aestronglyMeasurable ?_
      simp only [hG, Function.uncurry, Circle.smul_def, Real.fourierChar_apply]
      fun_prop
    · simp only [Function.uncurry, hG, Circle.norm_smul, FB_norm_gauss, mul_one]
      exact le_rfl
  rw [integral_integral_swap hint]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  beta_reduce
  have := fourier_gaussian_innerProductSpace' hb y x
  rw [Real.fourier_eq] at this
  simp only [hG]
  rw [this, FB_K_eq hc]

/-- the closed set of nonnegative reals inside `ℂ`. -/
def FB_S : Set ℂ := {z | 0 ≤ z.re ∧ z.im = 0}

theorem FB_S_closed : IsClosed FB_S :=
  (isClosed_le continuous_const Complex.continuous_re).inter
    (isClosed_eq Complex.continuous_im continuous_const)

theorem FB_pC_mem (μ : Measure V) [IsFiniteMeasure μ] (hi : Integrable (charFun μ)) (x : V) :
    𝓕 (FB_g μ) x ∈ FB_S := by
  have hf : Integrable (fun w => 𝐞 (-⟪w, x⟫) • FB_g μ w) :=
    (Real.fourierIntegral_convergent_iff x).2 (FB_g_int hi)
  have hT := Real.tendsto_integral_cexp_sq_smul hf
  refine FB_S_closed.mem_of_tendsto hT ((eventually_gt_atTop 0).mono fun c hc => ?_)
  rw [FB_damped_eq μ x hc, integral_complex_ofReal]
  refine ⟨?_, ?_⟩
  · rw [Complex.ofReal_re]; exact integral_nonneg fun y => FB_K_nonneg hc.le _
  · exact Complex.ofReal_im _

theorem FB_pC_eq (μ : Measure V) [IsFiniteMeasure μ] (hi : Integrable (charFun μ)) (x : V) :
    𝓕 (FB_g μ) x = (FB_p μ x : ℂ) := by
  have h := FB_pC_mem μ hi x
  apply Complex.ext
  · simp [FB_p]
  · simp [FB_p, h.2]

theorem FB_p_nonneg (μ : Measure V) [IsFiniteMeasure μ] (hi : Integrable (charFun μ)) (x : V) :
    0 ≤ FB_p μ x := (FB_pC_mem μ hi x).1

theorem FB_pC_cont {μ : Measure V} (hi : Integrable (charFun μ)) : Continuous (𝓕 (FB_g μ)) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ (FB_g_int hi)

theorem FB_p_cont {μ : Measure V} (hi : Integrable (charFun μ)) : Continuous (FB_p μ) :=
  Complex.continuous_re.comp (FB_pC_cont hi)

theorem FB_p_le {μ : Measure V} (x : V) : |FB_p μ x| ≤ ∫ w, ‖FB_g μ w‖ :=
  (Complex.abs_re_le_norm _).trans (Real.norm_fourier_le_integral_norm _ _)

theorem FB_K_neg (c : ℝ) (u : V) : FB_K V c (-u) = FB_K V c u := by simp [FB_K]

theorem FB_gauss_int {c : ℝ} (hc : 0 < c) : Integrable (fun x : V => cexp (-c⁻¹ * ‖x‖ ^ 2)) := by
  have hb : 0 < ((c⁻¹ : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]; exact inv_pos.2 hc
  simpa using GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hb 0 (0 : V)

theorem FB_rgauss_int {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : V => Real.exp (-c⁻¹ * ‖x‖ ^ 2)) := by
  refine (FB_gauss_int (V := V) hc).norm.congr (Eventually.of_forall fun w => ?_)
  simpa using FB_norm_gauss c 0 w

theorem FB_flip : (innerₗ V).flip = innerₗ V :=
  LinearMap.ext₂ fun x y => by simp [real_inner_comm]

theorem FB_mass_tendsto (μ : Measure V) [IsFiniteMeasure μ] (hi : Integrable (charFun μ)) :
    Tendsto (fun c : ℝ => ∫ x, Real.exp (-c⁻¹ * ‖x‖ ^ 2) * FB_p μ x) atTop
      (𝓝 (μ.real Set.univ)) := by
  have hT := Real.tendsto_integral_gaussian_smul' (FB_g_int hi) (v := (0 : V))
    (FB_g_cont μ).continuousAt
  rw [FB_g_zero] at hT
  have hT' : Tendsto (fun c : ℝ => ((∫ x, Real.exp (-c⁻¹ * ‖x‖ ^ 2) * FB_p μ x : ℝ) : ℂ))
      atTop (𝓝 (μ.real Set.univ : ℂ)) := by
    refine hT.congr' ((eventually_gt_atTop 0).mono fun c hc => ?_)
    have hb : 0 < ((c⁻¹ : ℝ) : ℂ).re := by
      rw [Complex.ofReal_re]; exact inv_pos.2 hc
    beta_reduce
    rw [← integral_complex_ofReal]
    have key := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ V)
      (μ := volume) (ν := volume) Real.continuous_fourierChar continuous_inner
      (FB_gauss_int (V := V) hc) (FB_g_int hi)
    rw [FB_flip] at key
    change ∫ ξ, 𝓕 (fun x : V => cexp (-c⁻¹ * ‖x‖ ^ 2)) ξ • FB_g μ ξ =
      ∫ x, cexp (-c⁻¹ * ‖x‖ ^ 2) • 𝓕 (FB_g μ) x at key
    calc _ = ∫ ξ, 𝓕 (fun x : V => cexp (-c⁻¹ * ‖x‖ ^ 2)) ξ • FB_g μ ξ := by
          refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
          beta_reduce
          rw [fourier_gaussian_innerProductSpace hb, FB_K_eq hc, FB_K_eq' c hc, zero_sub,
            FB_K_neg]
      _ = _ := by
          rw [key]; refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          beta_reduce
          rw [FB_pC_eq μ hi, smul_eq_mul]; push_cast; ring
  have := (Complex.continuous_re.tendsto _).comp hT'
  simp only [Function.comp_def, Complex.ofReal_re] at this
  exact this

theorem FB_p_int (μ : Measure V) [IsFiniteMeasure μ] (hi : Integrable (charFun μ)) :
    Integrable (FB_p μ) := by
  have hp0 := FB_p_nonneg μ hi
  have hpc := FB_p_cont hi
  refine ⟨hpc.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hp0)).2 ?_⟩
  set f : ℝ → V → ENNReal := fun c x =>
    ENNReal.ofReal (Real.exp (-c⁻¹ * ‖x‖ ^ 2) * FB_p μ x) with hf
  have hlim : ∀ x, liminf (fun c => f c x) atTop = ENNReal.ofReal (FB_p μ x) := by
    intro x
    refine Tendsto.liminf_eq ?_
    refine ENNReal.tendsto_ofReal ?_
    have h0 : Tendsto (fun c : ℝ => -c⁻¹ * ‖x‖ ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.neg.mul_const (‖x‖ ^ 2))
    have h1 : Tendsto (fun c : ℝ => Real.exp (-c⁻¹ * ‖x‖ ^ 2)) atTop (𝓝 1) := by
      have := (Real.continuous_exp.tendsto 0).comp h0
      simpa [Function.comp_def] using this
    simpa using h1.mul_const (FB_p μ x)
  have hle := lintegral_liminf_le' (μ := volume) (f := f) (u := atTop) (fun c =>
    (Continuous.measurable (by fun_prop : Continuous fun x : V =>
      Real.exp (-c⁻¹ * ‖x‖ ^ 2) * FB_p μ x)).ennreal_ofReal.aemeasurable)
  simp_rw [hlim] at hle
  have hB := FB_g_int hi
  have hint : ∀ c, 0 < c → ∫⁻ x, f c x =
      ENNReal.ofReal (∫ x, Real.exp (-c⁻¹ * ‖x‖ ^ 2) * FB_p μ x) := by
    intro c hc
    rw [ofReal_integral_eq_lintegral_ofReal]
    · refine ((FB_rgauss_int (V := V) hc).const_mul (∫ w, ‖FB_g μ w‖)).mono'
        (by fun_prop : Continuous fun x : V => Real.exp (-c⁻¹ * ‖x‖ ^ 2) * FB_p μ x).aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (FB_p_le x) (Real.exp_pos _).le
    · exact Eventually.of_forall fun x => mul_nonneg (Real.exp_pos _).le (hp0 x)
  have hL : liminf (fun c => ∫⁻ x, f c x) atTop = ENNReal.ofReal (μ.real Set.univ) := by
    refine Tendsto.liminf_eq ?_
    refine (ENNReal.tendsto_ofReal (FB_mass_tendsto μ hi)).congr' ?_
    exact (eventually_gt_atTop 0).mono fun c hc => (hint c hc).symm
  rw [hL] at hle
  exact hle.trans_lt ENNReal.ofReal_lt_top

theorem FB_charFun_withDensity (μ : Measure V) [IsFiniteMeasure μ] (hi : Integrable (charFun μ))
    (t : V) :
    charFun (volume.withDensity fun x => ENNReal.ofReal (FB_p μ x)) t =
      ∫ x, 𝐞 ⟪x, (2 * Real.pi)⁻¹ • t⟫ • 𝓕 (FB_g μ) x := by
  rw [charFun_apply]
  have : (fun x => ENNReal.ofReal (FB_p μ x)) = fun x => ((FB_p μ x).toNNReal : ENNReal) := rfl
  rw [this, integral_withDensity_eq_integral_smul ((FB_p_cont hi).measurable.real_toNNReal)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  beta_reduce
  rw [FB_pC_eq μ hi, NNReal.smul_def, Real.coe_toNNReal _ (FB_p_nonneg μ hi x), Circle.smul_def,
    Real.fourierChar_apply, inner_smul_right, Complex.real_smul, smul_eq_mul]
  have : 2 * Real.pi * ((2 * Real.pi)⁻¹ * ⟪x, t⟫) = ⟪x, t⟫ := by
    field_simp
  rw [this]; ring

/-- **I1 (core).** A finite measure with integrable characteristic function has the
continuous density `FB_p μ = 𝓕 (μ̂(2π ·))`. -/
theorem FB_eq_withDensity (μ : Measure V) [IsFiniteMeasure μ] (hi : Integrable (charFun μ)) :
    μ = volume.withDensity fun x => ENNReal.ofReal (FB_p μ x) := by
  have hpi := FB_p_int μ hi
  haveI : IsFiniteMeasure (volume.withDensity fun x => ENNReal.ofReal (FB_p μ x)) :=
    isFiniteMeasure_withDensity_ofReal hpi.2
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have hI : Integrable (𝓕 (FB_g μ)) := by
    rw [funext (FB_pC_eq μ hi)]; exact hpi.ofReal
  have hinv := (FB_g_int hi).fourierInv_fourier_eq hI
    ((FB_g_cont μ).continuousAt (x := (2 * Real.pi)⁻¹ • t))
  rw [Real.fourierInv_eq] at hinv
  rw [FB_charFun_withDensity μ hi, hinv, FB_g, smul_smul,
    mul_inv_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0), one_smul]

end Core

/-- a continuous density is unique everywhere. -/
theorem FB_dens_unique {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (ν : Measure X) [ν.IsOpenPosMeasure] [SigmaFinite ν]
    {p q : X → ℝ} (hp : Continuous p) (hq : Continuous q) (hp0 : ∀ x, 0 ≤ p x)
    (hq0 : ∀ x, 0 ≤ q x)
    (h : ν.withDensity (fun x => ENNReal.ofReal (p x)) =
      ν.withDensity (fun x => ENNReal.ofReal (q x))) : p = q := by
  rw [withDensity_eq_iff_of_sigmaFinite hp.measurable.ennreal_ofReal.aemeasurable
    hq.measurable.ennreal_ofReal.aemeasurable] at h
  have h' : p =ᵐ[ν] q := h.mono fun x hx => by
    rwa [ENNReal.ofReal_eq_ofReal_iff (hp0 x) (hq0 x)] at hx
  exact (hp.ae_eq_iff_eq ν hq).1 h'

/-! ## I1 on `Vec d`: the bridge to `EuclideanSpace ℝ (Fin d)` -/

section Transfer

variable {d : ℕ}

/-- the identification `Vec d ≃ᵐ EuclideanSpace ℝ (Fin d)`. -/
abbrev FB_e (d : ℕ) : Vec d ≃ᵐ EuclideanSpace ℝ (Fin d) := MeasurableEquiv.toLp 2 (Fin d → ℝ)

theorem FB_e_apply (x : Vec d) : FB_e d x = WithLp.toLp 2 x := rfl

theorem FB_e_mp : MeasurePreserving (FB_e d) volume volume := PiLp.volume_preserving_toLp _

theorem FB_e_symm_mp : MeasurePreserving (FB_e d).symm volume volume :=
  PiLp.volume_preserving_ofLp _

theorem FB_e_cont : Continuous (FB_e d) := PiLp.continuous_toLp 2 _

theorem FB_inner_e (x y : Vec d) : ⟪FB_e d x, FB_e d y⟫ = dot x y := by
  rw [FB_e_apply, FB_e_apply, PiLp.inner_apply]
  unfold dot
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_comm]

theorem FB_charFun_map (μ : Measure (Vec d)) (s : Vec d) :
    charFun (μ.map (FB_e d)) (FB_e d s) = charFunV μ s := by
  rw [charFun_apply, integral_map (FB_e d).measurable.aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop))]
  unfold charFunV cLaplace
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  beta_reduce
  congr 1
  rw [FB_inner_e]
  unfold dot
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem FB_charFun_map' (μ : Measure (Vec d)) :
    charFun (μ.map (FB_e d)) = charFunV μ ∘ (FB_e d).symm := by
  funext t
  rw [Function.comp_apply, ← FB_charFun_map μ ((FB_e d).symm t), MeasurableEquiv.apply_symm_apply]

theorem FB_int_transfer {μ : Measure (Vec d)} (hi : Integrable (charFunV μ)) :
    Integrable (charFun (μ.map (FB_e d))) := by
  rw [FB_charFun_map']
  exact (FB_e_symm_mp.integrable_comp_emb (FB_e d).symm.measurableEmbedding).2 hi

/-- the continuous density of `μ` (defined through the Euclidean bridge). -/
def FB_densV (μ : Measure (Vec d)) (x : Vec d) : ℝ := FB_p (μ.map (FB_e d)) (FB_e d x)

theorem FB_dot_smul_left (c : ℝ) (t x : Vec d) : dot (c • t) x = c * dot t x := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **Fourier inversion formula** on `Vec d`:
`p(x) = (2π)^{-d} ∫ e^{-i⟨t,x⟩} μ̂(t) dt`. -/
theorem FB_densV_formula (μ : Measure (Vec d)) [IsFiniteMeasure μ]
    (hi : Integrable (charFunV μ)) (x : Vec d) :
    ((FB_densV μ x : ℝ) : ℂ) =
      ((2 * Real.pi) ^ d)⁻¹ * ∫ t, cexp (-(I * dot t x)) * charFunV μ t := by
  rw [FB_densV, ← FB_pC_eq _ (FB_int_transfer hi), Real.fourier_eq]
  simp only [FB_g]
  rw [← FB_e_mp.integral_comp' (g := fun w => 𝐞 (-⟪w, FB_e d x⟫) •
    charFun (μ.map (FB_e d)) ((2 * Real.pi) • w))]
  have hpt : ∀ w' : Vec d, 𝐞 (-⟪FB_e d w', FB_e d x⟫) •
      charFun (μ.map (FB_e d)) ((2 * Real.pi) • FB_e d w') =
      (fun t => cexp (-(I * dot t x)) * charFunV μ t) ((2 * Real.pi) • w') := by
    intro w'
    have h1 : (2 * Real.pi) • FB_e d w' = FB_e d ((2 * Real.pi) • w') := by
      simp [FB_e_apply]
    beta_reduce
    rw [h1, FB_charFun_map, FB_inner_e, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul,
      FB_dot_smul_left]
    congr 2
    push_cast; ring
  simp_rw [hpt]
  rw [Measure.integral_comp_smul volume (fun t => cexp (-(I * dot t x)) * charFunV μ t),
    Module.finrank_fin_fun, abs_of_pos (by positivity), Complex.real_smul]

theorem FB_densV_cont {μ : Measure (Vec d)} (hi : Integrable (charFunV μ)) :
    Continuous (FB_densV μ) :=
  (FB_p_cont (FB_int_transfer hi)).comp FB_e_cont

theorem FB_densV_nonneg (μ : Measure (Vec d)) [IsFiniteMeasure μ]
    (hi : Integrable (charFunV μ)) (x : Vec d) : 0 ≤ FB_densV μ x :=
  FB_p_nonneg _ (FB_int_transfer hi) _

theorem FB_densV_withDensity (μ : Measure (Vec d)) [IsFiniteMeasure μ]
    (hi : Integrable (charFunV μ)) :
    μ = volume.withDensity fun x => ENNReal.ofReal (FB_densV μ x) := by
  set μE := μ.map (FB_e d) with hμE
  have h1 := FB_eq_withDensity μE (FB_int_transfer hi)
  have h3 : μ = (volume.withDensity fun y => ENNReal.ofReal (FB_p μE y)).map (FB_e d).symm := by
    rw [← h1]; exact (MeasurableEquiv.map_symm_map (FB_e d)).symm
  show μ = volume.withDensity fun x => ENNReal.ofReal (FB_p μE (FB_e d x))
  rw [h3]
  ext s hs
  rw [Measure.map_apply (FB_e d).symm.measurable hs, withDensity_apply _ hs,
    withDensity_apply _ ((FB_e d).symm.measurable hs)]
  rw [FB_e_mp.setLIntegral_comp_emb (FB_e d).measurableEmbedding
    (fun y => ENNReal.ofReal (FB_p μE y)) s, MeasurableEquiv.image_eq_preimage_symm]

/-- **I1 (existence).** A finite measure on `Vec d` with integrable characteristic
function has the continuous density `FB_densV μ` (given by the inversion formula
`FB_densV_formula`). -/
theorem FB_isContDensity (μ : Measure (Vec d)) [IsFiniteMeasure μ]
    (hi : Integrable (charFunV μ)) : IsContDensity μ (FB_densV μ) :=
  ⟨FB_densV_cont hi, FB_densV_nonneg μ hi, FB_densV_withDensity μ hi⟩

/-- **I1 (uniqueness).** Continuous densities are unique everywhere. -/
theorem FB_isContDensity_unique {μ : Measure (Vec d)} {p q : Vec d → ℝ}
    (hp : IsContDensity μ p) (hq : IsContDensity μ q) : p = q :=
  FB_dens_unique volume hp.1 hq.1 hp.2.1 hq.2.1 (hp.2.2.symm.trans hq.2.2)

theorem FB_norm_cexp_I (r : ℝ) : ‖cexp (-(I * r))‖ = 1 := by
  rw [show -(I * r) = ((-r : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

end Transfer

/-! ## I1: directional derivative of the density (C¹ under the moment condition) -/

section Deriv

variable {d : ℕ}

theorem FB_dot_cont_left (y : Vec d) : Continuous (fun t : Vec d => dot t y) := by
  unfold dot; fun_prop

/-- the derivative formula `d_v p(x) = (2π)^{-d} ∫ (-i⟨t,v⟩) e^{-i⟨t,x⟩} μ̂(t) dt`. -/
def FB_dDensC (μ : Measure (Vec d)) (v x : Vec d) : ℂ :=
  ((2 * Real.pi) ^ d)⁻¹ * ∫ t, (-(I * dot t v)) * cexp (-(I * dot t x)) * charFunV μ t

theorem FB_dot_add_smul (t x v : Vec d) (s : ℝ) :
    dot t (x + s • v) = dot t x + s * dot t v := by
  simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

theorem FB_densV_hasDerivAt (μ : Measure (Vec d)) [IsFiniteMeasure μ]
    (hi : Integrable (charFunV μ)) (v : Vec d)
    (hv : Integrable (fun t => (dot t v : ℂ) * charFunV μ t)) (x : Vec d) :
    HasDerivAt (fun s : ℝ => (FB_densV μ (x + s • v) : ℂ)) (FB_dDensC μ v x) 0 := by
  set F : ℝ → Vec d → ℂ := fun s t =>
    cexp (-(I * ((dot t x + s * dot t v : ℝ) : ℂ))) * charFunV μ t with hF
  set F' : ℝ → Vec d → ℂ := fun s t =>
    (-(I * dot t v)) * cexp (-(I * ((dot t x + s * dot t v : ℝ) : ℂ))) * charFunV μ t with hF'
  have hc1 : ∀ s : ℝ, Continuous fun t : Vec d =>
      cexp (-(I * ((dot t x + s * dot t v : ℝ) : ℂ))) := by
    intro s
    have := FB_dot_cont_left (d := d) x
    have := FB_dot_cont_left (d := d) v
    fun_prop
  have hmeas : ∀ s, AEStronglyMeasurable (F s) volume := fun s =>
    (hc1 s).aestronglyMeasurable.mul hi.1
  have hmeas' : ∀ s, AEStronglyMeasurable (F' s) volume := fun s => by
    have := FB_dot_cont_left (d := d) v
    exact ((Continuous.aestronglyMeasurable (by fun_prop)).mul
      (hc1 s).aestronglyMeasurable).mul hi.1
  have hint0 : Integrable (F 0) := by
    refine hi.norm.mono' (hmeas 0) (Eventually.of_forall fun t => ?_)
    simp only [hF]
    rw [norm_mul, FB_norm_cexp_I, one_mul]
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (F := F)
    (F' := F') (x₀ := 0) (bound := fun t => ‖(dot t v : ℂ) * charFunV μ t‖)
    Filter.univ_mem (Eventually.of_forall hmeas) hint0 (hmeas' 0)
    (ae_of_all _ fun t s _ => le_of_eq (by
      simp only [hF', norm_mul, norm_neg, Complex.norm_I, FB_norm_cexp_I, one_mul, mul_one]))
    hv.norm
    (ae_of_all _ fun t s _ => by
      have h1 : HasDerivAt (fun s : ℝ => dot t x + s * dot t v) (dot t v) s := by
        simpa using ((hasDerivAt_id s).mul_const (dot t v)).const_add (dot t x)
      have h2 := ((h1.ofReal_comp.const_mul I).neg.cexp).mul_const (charFunV μ t)
      convert h2 using 1 <;> simp only [hF', Pi.neg_apply] <;> ring)
  have hf : (fun s : ℝ => (FB_densV μ (x + s • v) : ℂ)) =
      fun s => ((2 * Real.pi) ^ d)⁻¹ * ∫ t, F s t := by
    funext s
    rw [FB_densV_formula μ hi]
    simp only [hF, FB_dot_add_smul]
  rw [hf]
  have hD : FB_dDensC μ v x = ((2 * Real.pi) ^ d)⁻¹ * ∫ t, F' 0 t := by
    simp only [FB_dDensC, hF', zero_mul, add_zero]
  rw [hD]
  exact key.2.const_mul _

/-- the derivative of the (real) density along `v`. -/
def FB_dDens (μ : Measure (Vec d)) (v x : Vec d) : ℝ := (FB_dDensC μ v x).re

/-- **I1 (C¹).** If `⟨t,v⟩ μ̂(t)` is integrable, the density is differentiable along `v`,
with continuous derivative `FB_dDens μ v` given by the formula `FB_dDensC`. -/
theorem FB_densV_hasDerivAt_real (μ : Measure (Vec d)) [IsFiniteMeasure μ]
    (hi : Integrable (charFunV μ)) (v : Vec d)
    (hv : Integrable (fun t => (dot t v : ℂ) * charFunV μ t)) (x : Vec d) :
    HasDerivAt (fun s : ℝ => FB_densV μ (x + s • v)) (FB_dDens μ v x) 0 := by
  have := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (FB_densV_hasDerivAt μ hi v hv x)
  simpa [FB_dDens, Function.comp_def] using this

theorem FB_dDensC_eq (μ : Measure (Vec d)) [IsFiniteMeasure μ]
    (hi : Integrable (charFunV μ)) (v : Vec d)
    (hv : Integrable (fun t => (dot t v : ℂ) * charFunV μ t)) (x : Vec d) :
    FB_dDensC μ v x = (FB_dDens μ v x : ℂ) :=
  (FB_densV_hasDerivAt μ hi v hv x).unique (FB_densV_hasDerivAt_real μ hi v hv x).ofReal_comp

/-- derivative at every point of the line (not only at `s = 0`). -/
theorem FB_densV_hasDerivAt_line (μ : Measure (Vec d)) [IsFiniteMeasure μ]
    (hi : Integrable (charFunV μ)) (v : Vec d)
    (hv : Integrable (fun t => (dot t v : ℂ) * charFunV μ t)) (x : Vec d) (s₀ : ℝ) :
    HasDerivAt (fun s : ℝ => FB_densV μ (x + s • v)) (FB_dDens μ v (x + s₀ • v)) s₀ := by
  have h := FB_densV_hasDerivAt_real μ hi v hv (x + s₀ • v)
  have h2 : HasDerivAt (fun s : ℝ => FB_densV μ ((x + s₀ • v) + (s - s₀) • v))
      (FB_dDens μ v (x + s₀ • v)) s₀ :=
    HasDerivAt.comp_sub_const (f := fun s => FB_densV μ ((x + s₀ • v) + s • v)) s₀ s₀
      (by rw [sub_self]; exact h)
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  show FB_densV μ (x + s • v) = FB_densV μ (x + s₀ • v + (s - s₀) • v)
  congr 1
  rw [add_assoc, ← add_smul]
  simp

end Deriv

/-! ## I4: tilting calculus -/

section Tilt

variable {d : ℕ}

theorem FB_tilted_add_const {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ)
    (c : ℝ) : μ.tilted (fun x => f x + c) = μ.tilted f := by
  unfold Measure.tilted
  congr 1; funext x
  simp_rw [Real.exp_add]
  rw [integral_mul_const, mul_div_mul_right _ _ (Real.exp_pos c).ne']

theorem FB_tilted_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    {T : α → β} (hT : Measurable T) {f : β → ℝ} (hf : Measurable f) :
    (μ.map T).tilted f = (μ.tilted (f ∘ T)).map T := by
  ext s hs
  rw [Measure.map_apply hT hs, tilted_apply' _ _ hs, tilted_apply' _ _ (hT hs),
    setLIntegral_map (f := fun y => ENNReal.ofReal (Real.exp (f y) / ∫ x, Real.exp (f x) ∂μ.map T))
      hs ((Real.measurable_exp.comp hf).div_const _).ennreal_ofReal hT,
    integral_map (f := fun y => Real.exp (f y)) hT.aemeasurable
      (Real.measurable_exp.comp hf).aestronglyMeasurable]
  rfl

theorem FB_withDensity_ofReal_mul {X : Type*} [MeasurableSpace X] (ν : Measure X)
    {p g : X → ℝ} (hp : Measurable p) (hg : Measurable g) (hp0 : ∀ x, 0 ≤ p x) :
    (ν.withDensity fun x => ENNReal.ofReal (p x)).withDensity (fun x => ENNReal.ofReal (g x)) =
      ν.withDensity fun x => ENNReal.ofReal (p x * g x) := by
  rw [← withDensity_mul ν hp.ennreal_ofReal hg.ennreal_ofReal]
  congr 1; funext x
  simp only [Pi.mul_apply]
  rw [ENNReal.ofReal_mul (hp0 x)]

/-- **(1.3)** density of the conjugate law: `e^{⟨h,x⟩} p(x) / E e^{⟨h,ξ⟩}`. -/
theorem FB_conj_density {F : Measure (Vec d)} {p : Vec d → ℝ} (hp : IsContDensity F p)
    (h : Vec d) :
    IsContDensity (conj F h)
      (fun x => Real.exp (dot h x) * p x / ∫ y, Real.exp (dot h y) ∂F) := by
  obtain ⟨hc, h0, hF⟩ := hp
  refine ⟨((Real.continuous_exp.comp (ClassA_dot_cont h)).mul hc).div_const _,
    fun x => div_nonneg (mul_nonneg (Real.exp_pos _).le (h0 x))
      (integral_nonneg fun _ => (Real.exp_pos _).le), ?_⟩
  have e : conj F h = (volume.withDensity fun x => ENNReal.ofReal (p x)).withDensity
      (fun x => ENNReal.ofReal (Real.exp (dot h x) / ∫ y, Real.exp (dot h y) ∂F)) := by
    unfold conj Measure.tilted
    rw [← hF]
  rw [e, FB_withDensity_ofReal_mul (g := fun x => Real.exp (dot h x) / ∫ y, Real.exp (dot h y) ∂F)
    _ hc.measurable ((Real.continuous_exp.comp (ClassA_dot_cont h)).measurable.div_const _) h0]
  congr 1; funext x
  congr 1
  beta_reduce
  ring

theorem FB_dot_snoc (h' : Vec d) (x : Vec (d + 1)) :
    dot (Fin.snoc (α := fun _ => ℝ) h' 0) x = dot h' (Fin.init x) := by
  simp [dot, Fin.sum_univ_castSucc, Fin.init]

theorem FB_init_meas : Measurable (Fin.init : Vec (d + 1) → Vec d) :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply (Fin.castSucc i)

/-- **(6.12)**: for `h = (h', 0)`, `L(ξ̄(h)') = L(ξ̄'(h'))`. -/
theorem FB_marg_conj (F : Measure (Vec (d + 1))) (h' : Vec d) :
    margInit (conj F (Fin.snoc (α := fun _ => ℝ) h' 0)) = conj (margInit F) h' := by
  unfold margInit conj
  rw [FB_tilted_map F FB_init_meas (ClassA_dot_cont h').measurable]
  congr 2
  funext x
  exact FB_dot_snoc h' x

/-! ### translation invariance -/

theorem FB_charFunV_map_add (F : Measure (Vec d)) (a t : Vec d) :
    charFunV (F.map (· + a)) t = cexp (I * dot t a) * charFunV F t := by
  simp only [charFunV, cLaplace]
  rw [integral_map (measurable_add_const a).aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop)), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  beta_reduce
  rw [← Complex.exp_add]; congr 1
  simp only [Pi.add_apply, dot]; push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem FB_conj_map_add (F : Measure (Vec d)) (a h : Vec d) :
    conj (F.map (· + a)) h = (conj F h).map (· + a) := by
  unfold conj
  rw [FB_tilted_map F (measurable_add_const a) (ClassA_dot_cont h).measurable]
  have : ((fun x => dot h x) ∘ fun x => x + a) = fun x => dot h x + dot h a :=
    funext fun x => ClassA_dot_add_right h x a
  rw [this, FB_tilted_add_const]

theorem FB_norm_charFun_conj_map_add (F : Measure (Vec d)) (a h t : Vec d) :
    ‖charFunV (conj (F.map (· + a)) h) t‖ = ‖charFunV (conj F h) t‖ := by
  rw [FB_conj_map_add, FB_charFunV_map_add, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]

theorem FB_isLogLaplace_mono {τ τ' : ℝ} (hττ : τ ≤ τ') {F : Measure (Vec d)}
    {φ : (Fin d → ℂ) → ℂ} (hL : IsLogLaplace τ F φ) : IsLogLaplace τ' F φ := by
  have key : ∀ z : Fin d → ℂ, cnorm2 z * τ' < 1 → cnorm2 z * τ < 1 := fun z hz =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hττ (ClassA_cnorm2_nonneg z)) hz
  exact ⟨fun z hz => hL.1 z (key z hz), hL.2.1, fun z hz => hL.2.2 z (key z hz)⟩

theorem FB_classA_mono {τ τ' : ℝ} (hττ : τ ≤ τ') {F : Measure (Vec d)} (hF : ClassA d τ F) :
    ClassA d τ' F := by
  obtain ⟨hτ, hP, φ, hL, hb⟩ := hF
  refine ⟨hτ.trans hττ, hP, φ, FB_isLogLaplace_mono hττ hL, fun z hz u v => ?_⟩
  have hz' : cnorm2 z * τ < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hττ (ClassA_cnorm2_nonneg z)) hz
  refine (hb z hz' u v).trans ?_
  have := ClassA_covQuad_nonneg F v
  have := ClassA_enorm2_nonneg u
  gcongr

theorem FB_opNorm2_one_le : opNorm2 (1 : Matrix (Fin d) (Fin d) ℝ) ≤ 1 := by
  unfold opNorm2
  refine csSup_le (Set.Nonempty.image _ ⟨0, by simp [enorm2]⟩) ?_
  rintro _ ⟨x, hx, rfl⟩
  simpa using hx

theorem FB_classA_add_const {τ : ℝ} {F : Measure (Vec d)} (hF : ClassA d τ F) (a : Vec d) :
    ClassA d τ (F.map (· + a)) := by
  have h := ClassA_map_affine hF 1 a
  simp only [Matrix.one_mulVec] at h
  exact FB_classA_mono (mul_le_of_le_one_left hF.1 FB_opNorm2_one_le) h

theorem FB_enorm_charFun_conj_map_add (F : Measure (Vec d)) (a h t : Vec d) :
    ‖charFunV (conj (F.map (· + a)) h) t‖ₑ = ‖charFunV (conj F h) t‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, FB_norm_charFun_conj_map_add]

end Tilt

end Zaitsev.Z96
