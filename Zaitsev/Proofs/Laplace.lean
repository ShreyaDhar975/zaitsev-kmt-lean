import Zaitsev.Imported

/-!
# Zaitsev (1998): Claim 1.2a — bounded laws are in `A_d(cτ)`

Helpers are prefixed `ZL_`.

Analyticity of the Laplace transform of a law with bounded support (`|x_i| ≤ τ`) is obtained
without any Hartogs/Osgood theorem: in the commutative Banach algebra `B = Vec d →ᵇ ℂ`,
`L(z) = Λ (exp (ι z))` where `ι z = (x ↦ Σ z_i clamp(x)_i)` is a continuous ℂ-linear map
`ℂ^d → B`, `exp` is the Banach-algebra exponential (analytic), and `Λ f = ∫ f dF` is a continuous
linear functional.  Derivatives along lines are obtained from `hasFDerivAt_exp`.
-/

open MeasureTheory ProbabilityTheory Filter Topology BoundedContinuousFunction

noncomputable section

namespace Zaitsev.Proved

/-! ## Clamping and the Banach-algebra representation -/

/-- coordinatewise clamp to `[-|τ|, |τ|]`. -/
def ZL_clamp {d : ℕ} (τ : ℝ) (x : Vec d) : Vec d := fun i => max (-|τ|) (min |τ| (x i))

theorem ZL_clamp_cont {d : ℕ} (τ : ℝ) : Continuous (ZL_clamp (d := d) τ) :=
  continuous_pi fun i => continuous_const.max (continuous_const.min (continuous_apply i))

theorem ZL_clamp_abs {d : ℕ} (τ : ℝ) (x : Vec d) (i : Fin d) : |ZL_clamp τ x i| ≤ |τ| := by
  simp only [ZL_clamp]
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith [abs_nonneg τ]) (min_le_left _ _)⟩

theorem ZL_abs_le_enorm2 {d : ℕ} (x : Vec d) (i : Fin d) : |x i| ≤ enorm2 x := by
  unfold enorm2
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j => x j ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i))

theorem ZL_clamp_eq {d : ℕ} {τ : ℝ} {x : Vec d} (hx : enorm2 x ≤ τ) : ZL_clamp τ x = x := by
  funext i
  have h1 := (ZL_abs_le_enorm2 x i).trans hx
  have hτ : |τ| = τ := abs_of_nonneg ((abs_nonneg _).trans h1)
  rw [abs_le] at h1
  simp [ZL_clamp, hτ, min_eq_right h1.2, max_eq_right h1.1]

/-- the bounded continuous coordinate function `x ↦ clamp(x)_i`. -/
def ZL_g {d : ℕ} (τ : ℝ) (i : Fin d) : Vec d →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => ((ZL_clamp τ x i : ℝ) : ℂ))
    (Complex.continuous_ofReal.comp ((continuous_apply i).comp (ZL_clamp_cont τ))) |τ|
    (fun x => by simpa [Complex.norm_real] using ZL_clamp_abs τ x i)

theorem ZL_g_apply {d : ℕ} (τ : ℝ) (i : Fin d) (x : Vec d) :
    ZL_g τ i x = ((ZL_clamp τ x i : ℝ) : ℂ) := rfl

/-- `ι z = Σ z_i • g_i`. -/
def ZL_iota {d : ℕ} (τ : ℝ) : (Fin d → ℂ) →L[ℂ] (Vec d →ᵇ ℂ) :=
  ∑ i, (ContinuousLinearMap.proj i).smulRight (ZL_g τ i)

theorem ZL_iota_apply {d : ℕ} (τ : ℝ) (z : Fin d → ℂ) (x : Vec d) :
    ZL_iota τ z x = ∑ i, z i * ((ZL_clamp τ x i : ℝ) : ℂ) := by
  simp [ZL_iota, ZL_g_apply]

/-- integration against `F` as a continuous linear functional on `B`. -/
def ZL_Lam {d : ℕ} (F : Measure (Vec d)) [IsFiniteMeasure F] : (Vec d →ᵇ ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ x, f x ∂F
      map_add' := fun f g => integral_add (f.integrable F) (g.integrable F)
      map_smul' := fun c f => integral_smul c (fun x => f x) }
    (F.real Set.univ) (fun f => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      have := norm_integral_le_of_norm_le_const (μ := F) (f := fun x => f x) (C := ‖f‖)
        (Eventually.of_forall fun x => f.norm_coe_le_norm x)
      linarith [mul_comm ‖f‖ (F.real Set.univ)])

theorem ZL_Lam_apply {d : ℕ} (F : Measure (Vec d)) [IsFiniteMeasure F] (f : Vec d →ᵇ ℂ) :
    ZL_Lam F f = ∫ x, f x ∂F := rfl

/-- evaluation at a point as a ring homomorphism. -/
def ZL_ev {d : ℕ} (x : Vec d) : (Vec d →ᵇ ℂ) →+* ℂ where
  toFun f := f x
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem ZL_exp_apply {d : ℕ} (f : Vec d →ᵇ ℂ) (x : Vec d) :
    (NormedSpace.exp f) x = Complex.exp (f x) := by
  have := NormedSpace.map_exp (ZL_ev x) (continuous_eval_const x) f
  rw [Complex.exp_eq_exp_ℂ]
  exact this

/-- `E z = exp (ι z)` in `B`. -/
def ZL_E {d : ℕ} (τ : ℝ) (z : Fin d → ℂ) : Vec d →ᵇ ℂ := NormedSpace.exp (ZL_iota τ z)

theorem ZL_E_apply {d : ℕ} (τ : ℝ) (z : Fin d → ℂ) (x : Vec d) :
    ZL_E τ z x = Complex.exp (∑ i, z i * ((ZL_clamp τ x i : ℝ) : ℂ)) := by
  rw [ZL_E, ZL_exp_apply, ZL_iota_apply]

theorem ZL_E_analytic {d : ℕ} (τ : ℝ) (z : Fin d → ℂ) : AnalyticAt ℂ (ZL_E (d := d) τ) z :=
  (NormedSpace.exp_analytic (𝕂 := ℂ) _).comp ((ZL_iota τ).analyticAt z)

/-- `A_G(z) = Λ (G · E z) = ∫ G(x) e^{⟨z, clamp x⟩} dF`. -/
def ZL_A {d : ℕ} (F : Measure (Vec d)) [IsFiniteMeasure F] (τ : ℝ) (G : Vec d →ᵇ ℂ)
    (z : Fin d → ℂ) : ℂ := ZL_Lam F (G * ZL_E τ z)

theorem ZL_line {d : ℕ} (z w : Fin d → ℂ) (s : ℝ) :
    HasDerivAt (fun t : ℝ => z + (t : ℂ) • w) w s := by
  have := ((Complex.ofRealCLM.hasDerivAt (x := s)).smul_const w).const_add z
  simpa using this

theorem ZL_A_deriv {d : ℕ} (F : Measure (Vec d)) [IsFiniteMeasure F] (τ : ℝ)
    (G : Vec d →ᵇ ℂ) (z w : Fin d → ℂ) (s : ℝ) :
    HasDerivAt (fun t : ℝ => ZL_A F τ G (z + (t : ℂ) • w))
      (ZL_A F τ (G * ZL_iota τ w) (z + (s : ℂ) • w)) s := by
  have h1 : HasDerivAt (fun t : ℝ => ZL_iota τ (z + (t : ℂ) • w)) (ZL_iota τ w) s :=
    ((ZL_iota τ).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s (ZL_line z w s)
  have h2 := ((hasFDerivAt_exp (𝕂 := ℂ) (x := ZL_iota τ (z + (s : ℂ) • w))).restrictScalars
    ℝ).comp_hasDerivAt s h1
  have h3 := h2.const_mul G
  have h4 := ((ZL_Lam F).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s h3
  unfold ZL_A ZL_E
  refine h4.congr_deriv ?_
  change ZL_Lam F _ = ZL_Lam F _
  congr 1
  change G * ((NormedSpace.exp ((ZL_iota τ) (z + (s : ℂ) • w)) • (1 : (Vec d →ᵇ ℂ) →L[ℂ] _))
    (ZL_iota τ w)) = _
  change G * (NormedSpace.exp ((ZL_iota τ) (z + (s : ℂ) • w)) • ZL_iota τ w) = _
  rw [smul_eq_mul]
  ring

/-- complex Cauchy–Schwarz. -/
theorem ZL_dot_le {d : ℕ} (z : Fin d → ℂ) (x : Vec d) :
    ‖∑ i, z i * (x i : ℂ)‖ ≤ cnorm2 z * enorm2 x := by
  refine (norm_sum_le _ _).trans ?_
  have := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖z i‖) (fun i => |x i|)
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  convert this using 2
  · unfold cnorm2; congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.normSq_eq_norm_sq]
  · unfold enorm2; congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    rw [sq_abs]

/-- integrability of continuous functions bounded on the support. -/
theorem ZL_intg {d : ℕ} {F : Measure (Vec d)} [IsFiniteMeasure F] {τ : ℝ}
    (hb : ∀ᵐ x ∂F, enorm2 x ≤ τ) {E : Type*} [NormedAddCommGroup E] {f : Vec d → E}
    (hf : Continuous f) (C : ℝ) (hC : ∀ x, enorm2 x ≤ τ → ‖f x‖ ≤ C) : Integrable f F :=
  Integrable.of_bound hf.aestronglyMeasurable C (hb.mono fun x hx => hC x hx)

theorem ZL_lap_eq {d : ℕ} {F : Measure (Vec d)} [IsFiniteMeasure F] {τ : ℝ}
    (hb : ∀ᵐ x ∂F, enorm2 x ≤ τ) (z : Fin d → ℂ) : cLaplace F z = ZL_Lam F (ZL_E τ z) := by
  rw [ZL_Lam_apply, cLaplace]
  refine integral_congr_ae (hb.mono fun x hx => ?_)
  simp only [ZL_E_apply, ZL_clamp_eq hx]

/-! ## The scalar estimate behind (1.3) -/

/-- `(∫ |f|)² ≤ ∫ f²` on a probability space. -/
theorem ZL_cs {d : ℕ} {F : Measure (Vec d)} [IsProbabilityMeasure F] {τ : ℝ}
    (hb : ∀ᵐ x ∂F, enorm2 x ≤ τ) {f : Vec d → ℝ} (hf : Continuous f) (C : ℝ)
    (hC : ∀ x, enorm2 x ≤ τ → |f x| ≤ C) :
    (∫ x, |f x| ∂F) ^ 2 ≤ ∫ x, f x ^ 2 ∂F := by
  set c := ∫ x, |f x| ∂F
  have i1 : Integrable (fun x => |f x|) F :=
    ZL_intg hb hf.abs C (fun x hx => by simpa using hC x hx)
  have i2 : Integrable (fun x => f x ^ 2) F := ZL_intg hb (hf.pow 2) (C ^ 2) (fun x hx => by
    rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hC x hx) 2)
  have h0 : 0 ≤ ∫ x, (|f x| - c) ^ 2 ∂F := integral_nonneg fun x => sq_nonneg _
  have : ∫ x, (|f x| - c) ^ 2 ∂F = ∫ x, f x ^ 2 ∂F - c ^ 2 := by
    have e : (fun x => (|f x| - c) ^ 2) = fun x => (f x ^ 2 - 2 * c * |f x|) + c ^ 2 := by
      funext x; rw [sub_sq, sq_abs]; ring
    rw [e, integral_add (show Integrable (fun x => f x ^ 2 - 2 * c * |f x|) F from
      i2.sub (i1.const_mul _)) (integrable_const _),
      integral_sub i2 (i1.const_mul _), integral_const_mul]
    simp; ring
  linarith

theorem ZL_key {d : ℕ} {F : Measure (Vec d)} [IsProbabilityMeasure F] {τ : ℝ}
    (hb : ∀ᵐ x ∂F, enorm2 x ≤ τ) {e : Vec d → ℂ} (he : Continuous e)
    (he1 : ∀ x, enorm2 x ≤ τ → ‖e x - 1‖ ≤ 1 / 64)
    {U V : Vec d → ℝ} (hU : Continuous U) (hV : Continuous V) {β γ : ℝ}
    (hUb : ∀ x, enorm2 x ≤ τ → |U x| ≤ β) (hVb : ∀ x, enorm2 x ≤ τ → |V x| ≤ γ)
    (A0 a b : ℂ) (hA0 : A0 = ∫ x, e x ∂F) (ha : a = (∫ x, (V x : ℂ) * e x ∂F) / A0)
    (hbb : b = (∫ x, (U x : ℂ) * e x ∂F) / A0) :
    ‖(∫ x, ((U x : ℂ) - b) * ((V x : ℂ) - a) ^ 2 * e x ∂F) / A0‖ ≤
      80 * β * ∫ x, (V x - ∫ y, V y ∂F) ^ 2 ∂F := by
  have he2 : ∀ x, enorm2 x ≤ τ → ‖e x‖ ≤ 2 := by
    intro x hx
    have := norm_le_norm_add_norm_sub' (e x) 1
    have h1 := he1 x hx
    rw [norm_one] at this
    linarith
  obtain ⟨x0, hx0⟩ := hb.exists
  have hβ : 0 ≤ β := (abs_nonneg _).trans (hUb x0 hx0)
  have hγ : 0 ≤ γ := (abs_nonneg _).trans (hVb x0 hx0)
  have ie : Integrable e F := ZL_intg hb he 2 he2
  have iUe : Integrable (fun x => (U x : ℂ) * e x) F :=
    ZL_intg hb ((Complex.continuous_ofReal.comp hU).mul he) (β * 2) (fun x hx => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (hUb x hx) (he2 x hx) (norm_nonneg _) hβ)
  have iVe : Integrable (fun x => (V x : ℂ) * e x) F :=
    ZL_intg hb ((Complex.continuous_ofReal.comp hV).mul he) (γ * 2) (fun x hx => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (hVb x hx) (he2 x hx) (norm_nonneg _) hγ)
  have iV : Integrable V F := ZL_intg hb hV γ (fun x hx => by simpa using hVb x hx)
  have iVc : Integrable (fun x => (V x : ℂ)) F := iV.ofReal
  set m := ∫ y, V y ∂F with hm
  set Var := ∫ x, (V x - m) ^ 2 ∂F with hVar
  have hVm : ∀ x, enorm2 x ≤ τ → |V x - m| ≤ γ + |m| := fun x hx =>
    (abs_sub _ _).trans (by linarith [hVb x hx])
  have iVm1 : Integrable (fun x => |V x - m|) F :=
    ZL_intg hb (hV.sub continuous_const).abs (γ + |m|) (fun x hx => by simpa using hVm x hx)
  have iVm2 : Integrable (fun x => (V x - m) ^ 2) F :=
    ZL_intg hb ((hV.sub continuous_const).pow 2) ((γ + |m|) ^ 2) (fun x hx => by
      rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hVm x hx) 2)
  have hVar0 : 0 ≤ Var := integral_nonneg fun x => sq_nonneg _
  -- `A0` is close to `1`
  have hA1 : ‖A0 - 1‖ ≤ 1 / 64 := by
    have : A0 - 1 = ∫ x, (e x - 1) ∂F := by
      rw [integral_sub ie (integrable_const _), hA0]; simp
    rw [this]
    have := norm_integral_le_of_norm_le_const (μ := F) (f := fun x => e x - 1) (C := 1 / 64)
      (hb.mono fun x hx => he1 x hx)
    simpa using this
  have hA2 : 1 / 2 ≤ ‖A0‖ := by
    have := norm_sub_norm_le (1 : ℂ) A0
    rw [norm_sub_rev, norm_one] at this
    linarith
  have hA0ne : A0 ≠ 0 := by
    intro h; rw [h, norm_zero] at hA2; norm_num at hA2
  have hApos : 0 < ‖A0‖ := by linarith
  -- bound on `b`
  have hbB : ‖b‖ ≤ 4 * β := by
    have h1 : ‖∫ x, (U x : ℂ) * e x ∂F‖ ≤ β * 2 := by
      have := norm_integral_le_of_norm_le_const (μ := F) (f := fun x => (U x : ℂ) * e x)
        (C := β * 2) (hb.mono fun x hx => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul (hUb x hx) (he2 x hx) (norm_nonneg _) hβ)
      simpa using this
    rw [hbb, norm_div, div_le_iff₀ hApos]
    nlinarith
  -- bound on `a - m`
  have hJ : (a - m) * A0 = ∫ x, ((V x : ℂ) - m) * (e x - 1) ∂F := by
    have e1 : (fun x => ((V x : ℂ) - m) * (e x - 1)) =
        fun x => ((V x : ℂ) * e x - (m : ℂ) * e x) - ((V x : ℂ) - m) := by
      funext x; ring
    rw [e1, integral_sub (show Integrable (fun x => (V x : ℂ) * e x - (m : ℂ) * e x) F from
        iVe.sub (ie.const_mul _))
        (show Integrable (fun x => (V x : ℂ) - (m : ℂ)) F from iVc.sub (integrable_const _)),
      integral_sub iVe (ie.const_mul _), integral_sub iVc (integrable_const _),
      integral_const_mul, integral_complex_ofReal, ← hA0, ha]
    simp only [integral_const, probReal_univ, one_smul]
    field_simp
    ring
  have hJb : ‖∫ x, ((V x : ℂ) - m) * (e x - 1) ∂F‖ ≤ (1 / 64) * ∫ x, |V x - m| ∂F := by
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _)
      (iVm1.const_mul _) (hb.mono fun x hx => ?_)
    show ‖((V x : ℂ) - m) * (e x - 1)‖ ≤ 1 / 64 * |V x - m|
    rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (he1 x hx) (abs_nonneg _)
  have ham : ‖a - m‖ ≤ (1 / 32) * ∫ x, |V x - m| ∂F := by
    have h1 : ‖a - m‖ * ‖A0‖ ≤ (1 / 64) * ∫ x, |V x - m| ∂F := by
      rw [← norm_mul, hJ]; exact hJb
    have h2 : 0 ≤ ∫ x, |V x - m| ∂F := integral_nonneg fun x => abs_nonneg _
    nlinarith [norm_nonneg (a - m)]
  have hcs := ZL_cs hb (f := fun x => V x - m) (hV.sub continuous_const) (γ + |m|) hVm
  have ham2 : ‖a - m‖ ^ 2 ≤ Var := by
    have h2 : 0 ≤ ∫ x, |V x - m| ∂F := integral_nonneg fun x => abs_nonneg _
    have : ‖a - m‖ ^ 2 ≤ ((1 / 32) * ∫ x, |V x - m| ∂F) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ham 2
    nlinarith
  -- main bound
  have hmain : ‖∫ x, ((U x : ℂ) - b) * ((V x : ℂ) - a) ^ 2 * e x ∂F‖ ≤ 40 * β * Var := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have iR : Integrable (fun x => 10 * β * (2 * (V x - m) ^ 2 + 2 * ‖a - m‖ ^ 2)) F :=
      (show Integrable (fun x => 2 * (V x - m) ^ 2 + 2 * ‖a - m‖ ^ 2) F from
        (iVm2.const_mul 2).add (integrable_const _)).const_mul _
    refine (integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _) iR
      (hb.mono fun x hx => ?_)).trans ?_
    · show ‖((U x : ℂ) - b) * ((V x : ℂ) - a) ^ 2 * e x‖ ≤
        10 * β * (2 * (V x - m) ^ 2 + 2 * ‖a - m‖ ^ 2)
      have hUb' : ‖(U x : ℂ) - b‖ ≤ 5 * β := by
        refine (norm_sub_le _ _).trans ?_
        rw [Complex.norm_real, Real.norm_eq_abs]; linarith [hUb x hx]
      have hVa : ‖(V x : ℂ) - a‖ ^ 2 ≤ 2 * (V x - m) ^ 2 + 2 * ‖a - m‖ ^ 2 := by
        have : ‖(V x : ℂ) - a‖ ≤ |V x - m| + ‖a - m‖ := by
          have e2 : (V x : ℂ) - a = ((V x - m : ℝ) : ℂ) - (a - m) := by push_cast; ring
          rw [e2]
          refine (norm_sub_le _ _).trans ?_
          rw [Complex.norm_real, Real.norm_eq_abs]
        have h3 : (|V x - m| + ‖a - m‖) ^ 2 ≤ 2 * (V x - m) ^ 2 + 2 * ‖a - m‖ ^ 2 := by
          nlinarith [sq_nonneg (|V x - m| - ‖a - m‖), sq_abs (V x - m)]
        exact (pow_le_pow_left₀ (norm_nonneg _) this 2).trans h3
      rw [norm_mul, norm_mul, norm_pow]
      have := he2 x hx
      have h4 : 0 ≤ 2 * (V x - m) ^ 2 + 2 * ‖a - m‖ ^ 2 := by positivity
      calc ‖(U x : ℂ) - b‖ * ‖(V x : ℂ) - a‖ ^ 2 * ‖e x‖
          ≤ (5 * β) * (2 * (V x - m) ^ 2 + 2 * ‖a - m‖ ^ 2) * 2 := by
            gcongr
        _ = 10 * β * (2 * (V x - m) ^ 2 + 2 * ‖a - m‖ ^ 2) := by ring
    · rw [integral_const_mul, integral_add (iVm2.const_mul 2) (integrable_const _),
        integral_const_mul]
      simp only [integral_const, probReal_univ, smul_eq_mul]
      rw [← hVar]
      nlinarith [mul_le_mul_of_nonneg_left ham2 hβ]
  rw [norm_div, div_le_iff₀ hApos]
  have : 0 ≤ β * Var := mul_nonneg hβ hVar0
  nlinarith

/-! ## The log-Laplace transform and its derivatives along lines -/

theorem ZL_ball_open {d : ℕ} (τ : ℝ) : IsOpen {z : Fin d → ℂ | cnorm2 z * τ < 1} := by
  have : Continuous (fun z : Fin d → ℂ => cnorm2 z) := by
    unfold cnorm2
    exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ =>
      Complex.continuous_normSq.comp (continuous_apply i))
  exact isOpen_lt (this.mul continuous_const) continuous_const

theorem ZL_line_deriv {d : ℕ} {U : Set (Fin d → ℂ)} {φ : (Fin d → ℂ) → ℂ}
    (han : AnalyticOnNhd ℂ φ U) (z₀ w : Fin d → ℂ) (n : ℕ) (ms : Fin n → (Fin d → ℂ)) {s : ℝ}
    (hs : z₀ + (s : ℂ) • w ∈ U) :
    HasDerivAt (fun t : ℝ => iteratedFDeriv ℂ n φ (z₀ + (t : ℂ) • w) ms)
      (iteratedFDeriv ℂ (n + 1) φ (z₀ + (s : ℂ) • w) (Fin.cons w ms)) s := by
  have hD : DifferentiableAt ℂ (iteratedFDeriv ℂ n φ) (z₀ + (s : ℂ) • w) :=
    ((han.iteratedFDeriv n) _ hs).differentiableAt
  have h1 := (hD.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s (ZL_line z₀ w s)
  have h2 := ((ContinuousMultilinearMap.apply ℂ (fun _ : Fin n => Fin d → ℂ) ℂ ms).restrictScalars
    ℝ).hasFDerivAt.comp_hasDerivAt s h1
  rw [iteratedFDeriv_succ_apply_left]
  simp only [Fin.cons_zero, Fin.tail_cons]
  exact h2

/-- on the support, `‖e^{⟨z,x⟩} - 1‖ ≤ 1/64` for `z` in the ball of radius `1/(128τ)`. -/
theorem ZL_E_close {d : ℕ} {τ : ℝ} {z : Fin d → ℂ} (hz : cnorm2 z * (128 * τ) < 1)
    {x : Vec d} (hx : enorm2 x ≤ τ) : ‖ZL_E τ z x - 1‖ ≤ 1 / 64 := by
  rw [ZL_E_apply, ZL_clamp_eq hx]
  have h1 := ZL_dot_le z x
  have h2 : cnorm2 z * enorm2 x ≤ cnorm2 z * τ :=
    mul_le_mul_of_nonneg_left hx (Real.sqrt_nonneg _)
  have h3 : ‖∑ i, z i * (x i : ℂ)‖ ≤ 1 / 128 := by nlinarith
  refine (Complex.norm_exp_sub_one_le (by linarith)).trans ?_
  linarith

theorem ZL_A_one {d : ℕ} (F : Measure (Vec d)) [IsFiniteMeasure F] (τ : ℝ) (z : Fin d → ℂ) :
    ZL_A F τ 1 z = ∫ x, ZL_E τ z x ∂F := by
  rw [ZL_A, one_mul, ZL_Lam_apply]

theorem ZL_A0_close {d : ℕ} {F : Measure (Vec d)} [IsProbabilityMeasure F] {τ : ℝ}
    (hb : ∀ᵐ x ∂F, enorm2 x ≤ τ) {z : Fin d → ℂ} (hz : cnorm2 z * (128 * τ) < 1) :
    ‖ZL_A F τ 1 z - 1‖ ≤ 1 / 64 := by
  have : ZL_A F τ 1 z - 1 = ∫ x, (ZL_E τ z x - 1) ∂F := by
    rw [integral_sub ((ZL_E τ z).integrable F) (integrable_const _), ZL_A_one]; simp
  rw [this]
  have := norm_integral_le_of_norm_le_const (μ := F) (f := fun x => ZL_E τ z x - 1)
    (C := 1 / 64) (hb.mono fun x hx => ZL_E_close hz hx)
  simpa using this

theorem ZL_A0_slit {d : ℕ} {F : Measure (Vec d)} [IsProbabilityMeasure F] {τ : ℝ}
    (hb : ∀ᵐ x ∂F, enorm2 x ≤ τ) {z : Fin d → ℂ} (hz : cnorm2 z * (128 * τ) < 1) :
    ZL_A F τ 1 z ∈ Complex.slitPlane := by
  have h := ZL_A0_close hb hz
  have h2 := (Complex.abs_re_le_norm (ZL_A F τ 1 z - 1)).trans h
  rw [Complex.sub_re, Complex.one_re, abs_le] at h2
  exact Complex.mem_slitPlane_iff.2 (Or.inl (by linarith))

theorem ZL_A0_ne {d : ℕ} {F : Measure (Vec d)} [IsProbabilityMeasure F] {τ : ℝ}
    (hb : ∀ᵐ x ∂F, enorm2 x ≤ τ) {z : Fin d → ℂ} (hz : cnorm2 z * (128 * τ) < 1) :
    ZL_A F τ 1 z ≠ 0 := Complex.slitPlane_ne_zero (ZL_A0_slit hb hz)

/-- the log-Laplace transform. -/
def ZL_phi {d : ℕ} (F : Measure (Vec d)) [IsFiniteMeasure F] (τ : ℝ) (z : Fin d → ℂ) : ℂ :=
  Complex.log (ZL_A F τ 1 z)

theorem ZL_A0_analytic {d : ℕ} (F : Measure (Vec d)) [IsFiniteMeasure F] (τ : ℝ)
    (z : Fin d → ℂ) : AnalyticAt ℂ (ZL_A F τ 1) z := by
  have : ZL_A F τ 1 = fun z => ZL_Lam F (ZL_E τ z) := by
    funext z; rw [ZL_A, one_mul]
  rw [this]
  exact (ZL_Lam F).analyticAt _ |>.comp (ZL_E_analytic τ z)

theorem ZL_phi_analytic {d : ℕ} {F : Measure (Vec d)} [IsProbabilityMeasure F] {τ : ℝ}
    (hb : ∀ᵐ x ∂F, enorm2 x ≤ τ) :
    AnalyticOnNhd ℂ (ZL_phi F τ) {z | cnorm2 z * (128 * τ) < 1} := fun z hz =>
  (ZL_A0_analytic F τ z).clog (ZL_A0_slit hb hz)

theorem ZL_P1 {d : ℕ} {F : Measure (Vec d)} [IsProbabilityMeasure F] {τ : ℝ}
    (hb : ∀ᵐ x ∂F, enorm2 x ≤ τ) {z : Fin d → ℂ} (hz : cnorm2 z * (128 * τ) < 1)
    (w : Fin d → ℂ) :
    iteratedFDeriv ℂ 1 (ZL_phi F τ) z ![w] = ZL_A F τ (ZL_iota τ w) z / ZL_A F τ 1 z := by
  have hz' : z + ((0 : ℝ) : ℂ) • w ∈ {z : Fin d → ℂ | cnorm2 z * (128 * τ) < 1} := by
    simpa using hz
  have h1 := ZL_line_deriv (ZL_phi_analytic hb) z w 0 ![] hz'
  have h2 := (ZL_A_deriv F τ 1 z w 0).clog_real (by simpa using ZL_A0_slit hb hz)
  have e : (fun t : ℝ => iteratedFDeriv ℂ 0 (ZL_phi F τ) (z + (t : ℂ) • w) ![]) =
      fun t : ℝ => Complex.log (ZL_A F τ 1 (z + (t : ℂ) • w)) :=
    funext fun t => iteratedFDeriv_zero_apply _
  rw [e] at h1
  have := h1.unique h2
  simp only [Complex.ofReal_zero, zero_smul, add_zero, one_mul] at this
  exact this

theorem ZL_near {d : ℕ} {τ : ℝ} {z : Fin d → ℂ} (hz : cnorm2 z * (128 * τ) < 1)
    (w : Fin d → ℂ) : ∀ᶠ t : ℝ in 𝓝 0, cnorm2 (z + (t : ℂ) • w) * (128 * τ) < 1 := by
  have hc := (ZL_line z w 0).continuousAt
  have hm : z + ((0 : ℝ) : ℂ) • w ∈ {z : Fin d → ℂ | cnorm2 z * (128 * τ) < 1} := by
    simpa using hz
  exact hc.preimage_mem_nhds ((ZL_ball_open _).mem_nhds hm)

theorem ZL_P2 {d : ℕ} {F : Measure (Vec d)} [IsProbabilityMeasure F] {τ : ℝ}
    (hb : ∀ᵐ x ∂F, enorm2 x ≤ τ) {z : Fin d → ℂ} (hz : cnorm2 z * (128 * τ) < 1)
    (w : Fin d → ℂ) :
    iteratedFDeriv ℂ 2 (ZL_phi F τ) z ![w, w] =
      (ZL_A F τ (ZL_iota τ w * ZL_iota τ w) z * ZL_A F τ 1 z -
        ZL_A F τ (ZL_iota τ w) z * ZL_A F τ (ZL_iota τ w) z) / ZL_A F τ 1 z ^ 2 := by
  have hz' : z + ((0 : ℝ) : ℂ) • w ∈ {z : Fin d → ℂ | cnorm2 z * (128 * τ) < 1} := by
    simpa using hz
  have h1 := ZL_line_deriv (ZL_phi_analytic hb) z w 1 ![w] hz'
  have h2 := (ZL_A_deriv F τ (ZL_iota τ w) z w 0).div (ZL_A_deriv F τ 1 z w 0)
    (by simpa using ZL_A0_ne hb hz)
  have heq : (fun t : ℝ => ZL_A F τ (ZL_iota τ w) (z + (t : ℂ) • w) /
      ZL_A F τ 1 (z + (t : ℂ) • w)) =ᶠ[𝓝 0]
      (fun t : ℝ => iteratedFDeriv ℂ 1 (ZL_phi F τ) (z + (t : ℂ) • w) ![w]) :=
    (ZL_near hz w).mono fun t ht => (ZL_P1 hb ht w).symm
  have := h1.unique (h2.congr_of_eventuallyEq heq.symm)
  simp only [Complex.ofReal_zero, zero_smul, add_zero, one_mul] at this
  exact this

theorem ZL_P3raw {d : ℕ} {F : Measure (Vec d)} [IsProbabilityMeasure F] {τ : ℝ}
    (hb : ∀ᵐ x ∂F, enorm2 x ≤ τ) {z : Fin d → ℂ} (hz : cnorm2 z * (128 * τ) < 1)
    (u v : Fin d → ℂ) :
    let A : (Vec d →ᵇ ℂ) → ℂ := fun G => ZL_A F τ G z
    let U := ZL_iota τ u
    let V := ZL_iota τ v
    iteratedFDeriv ℂ 3 (ZL_phi F τ) z ![u, v, v] =
      (((A (V * V * U) * A 1 + A (V * V) * A U) - (A (V * U) * A V + A V * A (V * U))) *
          A 1 ^ 2 - (A (V * V) * A 1 - A V * A V) * (2 * A 1 * A U)) / (A 1 ^ 2) ^ 2 := by
  intro A U V
  have hz' : z + ((0 : ℝ) : ℂ) • u ∈ {z : Fin d → ℂ | cnorm2 z * (128 * τ) < 1} := by
    simpa using hz
  have h1 := ZL_line_deriv (ZL_phi_analytic hb) z u 2 ![v, v] hz'
  have dVV := ZL_A_deriv F τ (V * V) z u 0
  have d1 := ZL_A_deriv F τ 1 z u 0
  have dV := ZL_A_deriv F τ V z u 0
  have h2 := ((dVV.mul d1).sub (dV.mul dV)).div (d1.pow 2)
    (pow_ne_zero 2 (by simpa using ZL_A0_ne hb hz))
  have heq : (fun t : ℝ => (ZL_A F τ (V * V) (z + (t : ℂ) • u) * ZL_A F τ 1 (z + (t : ℂ) • u) -
      ZL_A F τ V (z + (t : ℂ) • u) * ZL_A F τ V (z + (t : ℂ) • u)) /
      ZL_A F τ 1 (z + (t : ℂ) • u) ^ 2) =ᶠ[𝓝 0]
      (fun t : ℝ => iteratedFDeriv ℂ 2 (ZL_phi F τ) (z + (t : ℂ) • u) ![v, v]) :=
    (ZL_near hz u).mono fun t ht => (ZL_P2 hb ht v).symm
  have := h1.unique (h2.congr_of_eventuallyEq heq.symm)
  simp only [Complex.ofReal_zero, zero_smul, add_zero, one_mul, Pi.mul_apply, Pi.sub_apply,
    Pi.pow_apply, Nat.cast_ofNat, show (2:ℕ) - 1 = 1 from rfl, pow_one] at this
  rw [show (![u, v, v] : Fin 3 → (Fin d → ℂ)) = Fin.cons u ![v, v] from rfl, this]

theorem ZL_lin {d : ℕ} (F : Measure (Vec d)) [IsFiniteMeasure F] (τ : ℝ) (z : Fin d → ℂ)
    (U V : Vec d →ᵇ ℂ) (a b : ℂ) :
    ZL_Lam F ((U - algebraMap ℂ _ b) * (V - algebraMap ℂ _ a) ^ 2 * ZL_E τ z) =
      ZL_A F τ (V * V * U) z - 2 * a * ZL_A F τ (V * U) z + a ^ 2 * ZL_A F τ U z
      - b * ZL_A F τ (V * V) z + 2 * a * b * ZL_A F τ V z - a ^ 2 * b * ZL_A F τ 1 z := by
  have key : (U - algebraMap ℂ _ b) * (V - algebraMap ℂ _ a) ^ 2 * ZL_E τ z =
      V * V * U * ZL_E τ z - (2 * a) • (V * U * ZL_E τ z) + (a ^ 2) • (U * ZL_E τ z)
      - b • (V * V * ZL_E τ z) + (2 * a * b) • (V * ZL_E τ z)
      - (a ^ 2 * b) • (1 * ZL_E τ z) := by
    simp only [Algebra.smul_def, map_mul, map_pow, map_ofNat]
    ring
  rw [key]
  simp only [map_add, map_sub, map_smul, smul_eq_mul, ZL_A]

theorem ZL_iota_ofReal {d : ℕ} {τ : ℝ} (u : Vec d) {x : Vec d} (hx : enorm2 x ≤ τ) :
    ZL_iota τ (ofReal u) x = ((dot u x : ℝ) : ℂ) := by
  rw [ZL_iota_apply, ZL_clamp_eq hx]
  simp [ofReal, dot]

theorem ZL_dot_abs {d : ℕ} (u x : Vec d) : |dot u x| ≤ enorm2 u * enorm2 x := by
  have h := ZL_dot_le (ofReal u) x
  have e1 : cnorm2 (ofReal u) = enorm2 u := by
    simp [cnorm2, enorm2, ofReal, Complex.normSq_ofReal, pow_two]
  have e2 : (∑ i, ofReal u i * (x i : ℂ)) = ((dot u x : ℝ) : ℂ) := by
    simp [ofReal, dot]
  rw [e1, e2, Complex.norm_real, Real.norm_eq_abs] at h
  exact h

theorem ZL_dot_cont {d : ℕ} (v : Vec d) : Continuous (fun x : Vec d => dot v x) := by
  unfold dot; fun_prop

theorem ZL_A_int {d : ℕ} {F : Measure (Vec d)} [IsFiniteMeasure F] {τ : ℝ}
    (hb : ∀ᵐ x ∂F, enorm2 x ≤ τ) (u : Vec d) (z : Fin d → ℂ) :
    ZL_A F τ (ZL_iota τ (ofReal u)) z = ∫ x, ((dot u x : ℝ) : ℂ) * ZL_E τ z x ∂F := by
  rw [ZL_A, ZL_Lam_apply]
  refine integral_congr_ae (hb.mono fun x hx => ?_)
  exact congrArg (· * ZL_E τ z x) (ZL_iota_ofReal u hx)

theorem ZL_D3_bound {d : ℕ} {F : Measure (Vec d)} [IsProbabilityMeasure F] {τ : ℝ}
    (hb : ∀ᵐ x ∂F, enorm2 x ≤ τ) (hτ : 0 ≤ τ) {z : Fin d → ℂ}
    (hz : cnorm2 z * (128 * τ) < 1) (u v : Vec d) :
    ‖iteratedFDeriv ℂ 3 (ZL_phi F τ) z ![ofReal u, ofReal v, ofReal v]‖ ≤
      enorm2 u * (128 * τ) * covQuad F v := by
  set U := ZL_iota τ (ofReal u) with hU
  set V := ZL_iota τ (ofReal v) with hV
  set A0 := ZL_A F τ 1 z with hA0
  set a := ZL_A F τ V z / A0 with ha
  set b := ZL_A F τ U z / A0 with hbdef
  have hne : A0 ≠ 0 := ZL_A0_ne hb hz
  have hD : iteratedFDeriv ℂ 3 (ZL_phi F τ) z ![ofReal u, ofReal v, ofReal v] =
      ZL_Lam F ((U - algebraMap ℂ _ b) * (V - algebraMap ℂ _ a) ^ 2 * ZL_E τ z) / A0 := by
    rw [ZL_P3raw hb hz, ZL_lin]
    simp only []
    rw [← hU, ← hV, ← hA0, ha, hbdef]
    field_simp
    ring
  have hW : ZL_Lam F ((U - algebraMap ℂ _ b) * (V - algebraMap ℂ _ a) ^ 2 * ZL_E τ z) =
      ∫ x, (((dot u x : ℝ) : ℂ) - b) * (((dot v x : ℝ) : ℂ) - a) ^ 2 * ZL_E τ z x ∂F := by
    rw [ZL_Lam_apply]
    refine integral_congr_ae (hb.mono fun x hx => ?_)
    simp [hU, hV, ZL_iota_ofReal u hx, ZL_iota_ofReal v hx]
  have key := ZL_key hb (ZL_E τ z).continuous (fun x hx => ZL_E_close hz hx)
    (ZL_dot_cont u) (ZL_dot_cont v) (β := enorm2 u * τ) (γ := enorm2 v * τ)
    (fun x hx => (ZL_dot_abs u x).trans (mul_le_mul_of_nonneg_left hx (Real.sqrt_nonneg _)))
    (fun x hx => (ZL_dot_abs v x).trans (mul_le_mul_of_nonneg_left hx (Real.sqrt_nonneg _)))
    A0 a b (ZL_A_one F τ z) (by rw [ha, hV, ZL_A_int hb]) (by rw [hbdef, hU, ZL_A_int hb])
  rw [hD, hW]
  refine key.trans ?_
  have h0 : 0 ≤ enorm2 u * τ * covQuad F v :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hτ) (integral_nonneg fun x => sq_nonneg _)
  have : (∫ x, (dot v x - ∫ y, dot v y ∂F) ^ 2 ∂F) = covQuad F v := rfl
  rw [this]
  nlinarith

/-! ## Claim 1.2a -/

/-- **Claim 1.2a** (pp. 42–43, Zaitsev 1986 pp. 205–207): laws concentrated on the Euclidean
ball `B_τ` belong to `A_d(cτ)`.

FAITHFULNESS NOTE: only the bounded case is stated; the Bernstein-type and infinitely
divisible examples are not (they would need further definitions and are not used). -/
theorem _root_.Zaitsev.claim_1_2a :
    ∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ) (τ : ℝ) (F : Measure (Vec d)), 0 ≤ τ →
      IsProbabilityMeasure F → (∀ᵐ x ∂F, enorm2 x ≤ τ) → ClassA d (c * τ) F := by
  refine ⟨128, by norm_num, fun d τ F hτ hP hb => ?_⟩
  have := hP
  refine ⟨by positivity, hP, ZL_phi F τ, ⟨ZL_phi_analytic hb, ?_, fun z hz => ⟨?_, ?_⟩⟩,
    fun z hz u v => ZL_D3_bound hb hτ hz u v⟩
  · rw [ZL_phi, ZL_A_one]
    simp [ZL_E_apply]
  · refine ZL_intg hb (by fun_prop) 2 (fun x hx => ?_)
    have h1 := ZL_E_close hz hx
    rw [ZL_E_apply, ZL_clamp_eq hx] at h1
    have := norm_le_norm_add_norm_sub' (Complex.exp (∑ i, z i * (x i : ℂ))) 1
    rw [norm_one] at this
    linarith
  · rw [ZL_phi, Complex.exp_log (ZL_A0_ne hb hz), ZL_lap_eq hb, ZL_A, one_mul]

end Zaitsev.Proved
