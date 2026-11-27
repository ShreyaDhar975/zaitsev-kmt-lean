import Zaitsev.Proofs.Sec6b
import Zaitsev.Proofs.Easy

/-!
# Zaitsev (1998), Lemma 9.2

`Zaitsev.lemma_9_2`: a bounded replacement `η` (max norm `≤ c₆₉ (1 + log d)`) with the
same moments of orders 1–3 as `ξ` and `L(η) ∈ A_d(c₇₀)`, with absolute constants.

Construction (a simplification of the paper's, see `Sec9b_notes.md`):
* `w(x) = 1` on the box `‖x‖ ≤ R = 40(1 + log d)`, `w(x) = d‖x‖/R` outside;
* `ν = (w³/s) F` with `s = ∫ w³ dF`, `Y(x) = (s^{1/3}/w(x)) x` (so `∫ Y⊗³ dν = ∫ x⊗³ dF`);
* `G = law of μ Y + σ √d X e_U`, with `μ` Yurinskii's two-point law (Lemma 9.3, parameter `γ`),
  `σ = ±1` a fair sign, `U` uniform on `Fin d`, `X = (I - (γ/s^{1/3}) ∫ w x xᵀ dF)^{1/2}`.
  Everything is a finite mixture of images of `ν`, so all moments reduce to pointwise algebra.
* `L(G) ∈ A_d(c)` is proved by a general criterion (`Z9b_crit`): a law with bounded support,
  mean `0`, covariance `I`, and uniformly bounded exponential moments `E e^{a|⟨t,η⟩|}`
  (`‖t‖ ≤ 1`), is in `A_d(c(a, K))`; via `|L - 1| ≤ 1/4` on a ball and Cauchy estimates.

Helper lemmas are prefixed `Z9b_`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Matrix

noncomputable section

namespace Zaitsev.Proved

/-! ## Part 1: an exponential-moment criterion for membership in `A_d` -/

section Crit

variable {d : ℕ}

theorem Z9b_dot_cplx (y : Fin d → ℂ) (x : Vec d) :
    ∑ i, y i * (x i : ℂ) =
      ((dot (Z6b_re y) x : ℝ) : ℂ) + ((dot (Z6b_im y) x : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [dot, Z6b_re, Z6b_im, Complex.re_sum, Complex.im_sum]

theorem Z9b_norm_w (y : Fin d → ℂ) (x : Vec d) :
    ‖∑ i, y i * (x i : ℂ)‖ ≤ |dot (Z6b_re y) x| + |dot (Z6b_im y) x| := by
  rw [Z9b_dot_cplx]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]

theorem Z9b_exp_sub_one (w : ℂ) : ‖Complex.exp w - 1‖ ≤ Real.exp ‖w‖ - 1 := by
  have := Complex.norm_exp_sub_sum_le_exp_norm_sub_sum w 1
  simpa using this

theorem Z9b_exp_sub_one_le {u : ℝ} (_hu : 0 ≤ u) : Real.exp u - 1 ≤ u * Real.exp u := by
  have h := Real.add_one_le_exp (-u)
  have h2 : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add]; simp
  have h3 := mul_le_mul_of_nonneg_right h (Real.exp_pos u).le
  nlinarith

theorem Z9b_pt {a ρ p q : ℝ} (ha : 0 < a) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ a / 16) (hp : 0 ≤ p)
    (hq : 0 ≤ q) :
    Real.exp (ρ * (p + q)) - 1 ≤ ρ * (2 / a) * (Real.exp (a * p) + Real.exp (a * q)) := by
  set Z := p + q with hZ
  have hZ0 : 0 ≤ Z := by positivity
  have h1 := Z9b_exp_sub_one_le (mul_nonneg hρ0 hZ0)
  have h2 : Real.exp (ρ * Z) ≤ Real.exp (a * Z / 4) := Real.exp_le_exp.2 (by nlinarith)
  have h3 : Z ≤ 4 / a * Real.exp (a * Z / 4) := by
    have := Real.add_one_le_exp (a * Z / 4)
    rw [div_mul_eq_mul_div, le_div_iff₀ ha]
    nlinarith
  have h4 : Real.exp (a * Z / 4) * Real.exp (a * Z / 4) ≤
      (Real.exp (a * p) + Real.exp (a * q)) / 2 := by
    have e1 : Real.exp (a * Z / 4) * Real.exp (a * Z / 4) =
        Real.exp (a * p / 2) * Real.exp (a * q / 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; rw [hZ]; ring
    have e2 : Real.exp (a * p) = Real.exp (a * p / 2) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have e3 : Real.exp (a * q) = Real.exp (a * q / 2) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [e1, e2, e3]
    nlinarith [sq_nonneg (Real.exp (a * p / 2) - Real.exp (a * q / 2))]
  have hE := Real.exp_pos (a * Z / 4)
  have hE' := Real.exp_pos (ρ * Z)
  calc Real.exp (ρ * Z) - 1 ≤ ρ * Z * Real.exp (ρ * Z) := h1
    _ ≤ ρ * (4 / a * Real.exp (a * Z / 4)) * Real.exp (a * Z / 4) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left h3 hρ0) h2 hE'.le
        exact mul_nonneg hρ0 (by positivity)
    _ = ρ * (4 / a) * (Real.exp (a * Z / 4) * Real.exp (a * Z / 4)) := by ring
    _ ≤ ρ * (4 / a) * ((Real.exp (a * p) + Real.exp (a * q)) / 2) := by
        apply mul_le_mul_of_nonneg_left h4
        exact mul_nonneg hρ0 (by positivity)
    _ = _ := by ring

theorem Z9b_cexp_int {G : Measure (Vec d)} [IsFiniteMeasure G] {Cb : ℝ}
    (hb : ∀ᵐ x ∂G, enorm2 x ≤ Cb) (y : Fin d → ℂ) :
    Integrable (fun x : Vec d => Complex.exp (∑ i, y i * (x i : ℂ))) G :=
  ZL_intg hb (ClassA_cexp_cont y) (Real.exp (cnorm2 y * Cb)) (fun x hx => by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.2 ((Complex.re_le_norm _).trans ((ZL_dot_le y x).trans ?_))
    exact mul_le_mul_of_nonneg_left hx (ClassA_cnorm2_nonneg y))

theorem Z9b_expabs_int {G : Measure (Vec d)} [IsFiniteMeasure G] {Cb : ℝ}
    (hb : ∀ᵐ x ∂G, enorm2 x ≤ Cb) {a : ℝ} (ha : 0 ≤ a) (t : Vec d) :
    Integrable (fun x : Vec d => Real.exp (a * |dot t x|)) G :=
  ZL_intg hb (Real.continuous_exp.comp (continuous_const.mul (ClassA_dot_cont t).abs))
    (Real.exp (a * (enorm2 t * Cb))) (fun x hx => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ((ZL_dot_abs t x).trans ?_) ha)
      exact mul_le_mul_of_nonneg_left hx (ClassA_enorm2_nonneg t))

theorem Z9b_lap_close {G : Measure (Vec d)} [IsProbabilityMeasure G] {Cb : ℝ}
    (hb : ∀ᵐ x ∂G, enorm2 x ≤ Cb) {a K : ℝ} (ha : 0 < a) (hK1 : 1 ≤ K)
    (hK : ∀ t : Vec d, enorm2 t ≤ 1 → ∫ x, Real.exp (a * |dot t x|) ∂G ≤ K)
    {y : Fin d → ℂ} (hy : cnorm2 y ≤ a / (16 * K)) :
    ‖cLaplace G y - 1‖ ≤ 1 / 4 := by
  set ρ := a / (16 * K) with hρ
  have hK0 : 0 < K := by linarith
  have hρ0 : 0 < ρ := by positivity
  have hρa : ρ ≤ a / 16 := by
    rw [hρ]; exact div_le_div_of_nonneg_left ha.le (by norm_num) (by linarith)
  set t1 : Vec d := ρ⁻¹ • Z6b_re y with ht1d
  set t2 : Vec d := ρ⁻¹ • Z6b_im y with ht2d
  have hpl := Z6b_parts_le y
  have ht1 : enorm2 t1 ≤ 1 := by
    rw [ht1d, ClassA_enorm2_smul, abs_inv, abs_of_pos hρ0, inv_mul_le_iff₀ hρ0, mul_one]
    linarith [hpl.1]
  have ht2 : enorm2 t2 ≤ 1 := by
    rw [ht2d, ClassA_enorm2_smul, abs_inv, abs_of_pos hρ0, inv_mul_le_iff₀ hρ0, mul_one]
    linarith [hpl.2.1]
  have e1 : ∀ x, |dot (Z6b_re y) x| = ρ * |dot t1 x| := by
    intro x
    rw [ht1d, ClassA_dot_smul, abs_mul, abs_inv, abs_of_pos hρ0, ← mul_assoc,
      mul_inv_cancel₀ hρ0.ne', one_mul]
  have e2 : ∀ x, |dot (Z6b_im y) x| = ρ * |dot t2 x| := by
    intro x
    rw [ht2d, ClassA_dot_smul, abs_mul, abs_inv, abs_of_pos hρ0, ← mul_assoc,
      mul_inv_cancel₀ hρ0.ne', one_mul]
  have hint : ∀ t : Vec d, Integrable (fun x : Vec d => Real.exp (a * |dot t x|)) G :=
    fun t => Z9b_expabs_int hb ha.le t
  have hsub : cLaplace G y - 1 = ∫ x, (Complex.exp (∑ i, y i * (x i : ℂ)) - 1) ∂G := by
    rw [integral_sub (Z9b_cexp_int hb y) (integrable_const _), cLaplace]; simp
  rw [hsub]
  have hg : Integrable (fun x : Vec d =>
      ρ * (2 / a) * (Real.exp (a * |dot t1 x|) + Real.exp (a * |dot t2 x|))) G :=
    ((hint t1).add (hint t2)).const_mul _
  refine (norm_integral_le_of_norm_le hg (Eventually.of_forall fun x => ?_)).trans ?_
  · refine (Z9b_exp_sub_one _).trans ?_
    have hw := Z9b_norm_w y x
    rw [e1, e2, ← mul_add] at hw
    refine (sub_le_sub_right (Real.exp_le_exp.2 hw) 1).trans ?_
    exact Z9b_pt ha hρ0.le hρa (abs_nonneg _) (abs_nonneg _)
  · rw [integral_const_mul, integral_add (hint t1) (hint t2)]
    have i1 := hK t1 ht1
    have i2 := hK t2 ht2
    have hc0 : 0 ≤ ρ * (2 / a) := by positivity
    calc ρ * (2 / a) * (∫ x, Real.exp (a * |dot t1 x|) ∂G + ∫ x, Real.exp (a * |dot t2 x|) ∂G)
        ≤ ρ * (2 / a) * (K + K) := mul_le_mul_of_nonneg_left (by linarith) hc0
      _ = 1 / 4 := by rw [hρ]; field_simp; ring

/-- Cauchy estimate for the third derivative from a sup bound on a ball. -/
theorem Z9b_cauchy3 {f : (Fin d → ℂ) → ℂ} {ρ B : ℝ} (hρ : 0 < ρ)
    (han : AnalyticOnNhd ℂ f {y | cnorm2 y < 4 * ρ})
    (hB : ∀ y, cnorm2 y < 4 * ρ → ‖f y‖ ≤ B)
    (z : Fin d → ℂ) (hz : cnorm2 z ≤ ρ / 2) (u v : Vec d) :
    ‖iteratedFDeriv ℂ 3 f z ![ofReal u, ofReal v, ofReal v]‖ ≤
      B / ρ ^ 3 * (enorm2 u * enorm2 v ^ 2) := by
  have hA0 := ClassA_enorm2_nonneg u
  have hB0 := ClassA_enorm2_nonneg v
  rcases hA0.eq_or_lt with hu | hA
  · have hu0 : u = 0 := ClassA_eq_zero_of_enorm2 hu.symm
    rw [← hu, hu0, ClassA_ofReal_zero,
      ContinuousMultilinearMap.map_coord_zero _ (0 : Fin 3) rfl, norm_zero]
    simp
  rcases hB0.eq_or_lt with hv | hBv
  · have hv0 : v = 0 := ClassA_eq_zero_of_enorm2 hv.symm
    rw [← hv, hv0, ClassA_ofReal_zero,
      ContinuousMultilinearMap.map_coord_zero _ (1 : Fin 3) rfl, norm_zero]
    simp
  set A := enorm2 u with hAdef
  set Bv := enorm2 v with hBdef
  have hR2 : 0 < ρ / Bv := div_pos hρ hBv
  have hR1 : 0 < ρ / A := div_pos hρ hA
  have hmv : ∀ (y : Fin d → ℂ) (t : ℂ) (c : ℝ), cnorm2 y ≤ c → ‖t‖ ≤ ρ / Bv →
      cnorm2 (y + t • ofReal v) ≤ c + ρ := by
    intro y t c hy ht
    refine (Z6b_step y t v).trans ?_
    have : ‖t‖ * Bv ≤ ρ := by rwa [le_div_iff₀ hBv] at ht
    linarith
  have P1 : ∀ y : Fin d → ℂ, cnorm2 y ≤ 5 * ρ / 2 →
      ‖iteratedFDeriv ℂ 1 f y ![ofReal v]‖ ≤ B / (ρ / Bv) := by
    intro y hy
    exact Z6b_cauchy_dir han y (ofReal v) 0 ![] hR2
      (fun t ht => by
        show cnorm2 (y + t • ofReal v) < 4 * ρ
        have := hmv y t _ hy ht; linarith)
      (fun t ht => by
        rw [iteratedFDeriv_zero_apply]
        exact hB _ (by have := hmv y t _ hy ht.le; linarith))
  have P2 : ∀ y : Fin d → ℂ, cnorm2 y ≤ 3 * ρ / 2 →
      ‖iteratedFDeriv ℂ 2 f y ![ofReal v, ofReal v]‖ ≤ B / (ρ / Bv) / (ρ / Bv) := by
    intro y hy
    exact Z6b_cauchy_dir han y (ofReal v) 1 ![ofReal v] hR2
      (fun t ht => by
        show cnorm2 (y + t • ofReal v) < 4 * ρ
        have := hmv y t _ hy ht; linarith)
      (fun t ht => P1 _ (by have := hmv y t _ hy ht.le; linarith))
  have hmu : ∀ t : ℂ, ‖t‖ ≤ ρ / A → cnorm2 (z + t • ofReal u) ≤ ρ / 2 + ρ := by
    intro t ht
    refine (Z6b_step z t u).trans ?_
    have : ‖t‖ * A ≤ ρ := by rwa [le_div_iff₀ hA] at ht
    linarith
  have P3 := Z6b_cauchy_dir han z (ofReal u) 2 ![ofReal v, ofReal v] hR1
      (fun t ht => by
        show cnorm2 (z + t • ofReal u) < 4 * ρ
        have := hmu t ht; linarith)
      (fun t ht => P2 _ (by have := hmu t ht.le; linarith))
  refine P3.trans (le_of_eq ?_)
  have := hρ.ne'
  have := hA.ne'
  have := hBv.ne'
  field_simp

/-- **Criterion.** Bounded support, mean `0`, covariance `I` and uniform exponential moments
`E e^{a |⟨t, η⟩|} ≤ K` (`‖t‖ ≤ 1`) give `A_d(c(a,K))`. -/
theorem Z9b_crit {G : Measure (Vec d)} [hG : IsProbabilityMeasure G] {Cb : ℝ}
    (hb : ∀ᵐ x ∂G, enorm2 x ≤ Cb) (hm : HasMeanZero G) (hc : HasCovId G)
    {a K : ℝ} (ha : 0 < a) (hK1 : 1 ≤ K)
    (hK : ∀ t : Vec d, enorm2 t ≤ 1 → ∫ x, Real.exp (a * |dot t x|) ∂G ≤ K) :
    ClassA d (max (16 * (16 * K / a)) (48 * (16 * K / a) ^ 3)) G := by
  set κ := 16 * K / a with hκ
  have hK0 : 0 < K := by linarith
  have hκ0 : 0 < κ := by positivity
  set τ := max (16 * κ) (48 * κ ^ 3) with hτ
  have hτ1 : 16 * κ ≤ τ := le_max_left _ _
  have hτ2 : 48 * κ ^ 3 ≤ τ := le_max_right _ _
  set ρ := 1 / (4 * κ) with hρ
  have hρ0 : 0 < ρ := by positivity
  have h4ρ : a / (16 * K) = 4 * ρ := by rw [hρ, hκ]; field_simp
  set L := cLaplace G with hLdef
  have hLA : L = ZL_A G Cb 1 := by
    funext z; rw [hLdef, ZL_lap_eq hb z, ZL_A, one_mul]
  have hclose : ∀ y, cnorm2 y < 4 * ρ → ‖L y - 1‖ ≤ 1 / 4 := fun y hy =>
    Z9b_lap_close hb ha hK1 hK (by rw [h4ρ]; exact hy.le)
  have hslit : ∀ y, cnorm2 y < 4 * ρ → L y ∈ Complex.slitPlane := by
    intro y hy
    have := Complex.mem_slitPlane_of_norm_lt_one (z := L y - 1) (by linarith [hclose y hy])
    simpa using this
  set φ : (Fin d → ℂ) → ℂ := fun y => Complex.log (L y) with hφ
  have han : AnalyticOnNhd ℂ φ {y | cnorm2 y < 4 * ρ} := by
    intro y hy
    have hA := ZL_A0_analytic G Cb y
    rw [← hLA] at hA
    exact hA.clog (hslit y hy)
  have hB : ∀ y, cnorm2 y < 4 * ρ → ‖φ y‖ ≤ 1 / 2 := by
    intro y hy
    have h1 := hclose y hy
    have h2 := Complex.norm_log_one_add_half_le_self (z := L y - 1) (by linarith)
    rw [add_sub_cancel] at h2
    show ‖Complex.log (L y)‖ ≤ 1 / 2
    linarith
  have hsmall : ∀ z : Fin d → ℂ, cnorm2 z * τ < 1 → cnorm2 z ≤ ρ / 2 := by
    intro z hz
    have h0 := ClassA_cnorm2_nonneg z
    have h1 : cnorm2 z * (16 * κ) < 1 := lt_of_le_of_lt (by nlinarith) hz
    rw [hρ, div_div, le_div_iff₀ (by positivity)]
    nlinarith
  have hsub : ∀ z : Fin d → ℂ, cnorm2 z * τ < 1 → cnorm2 z < 4 * ρ := by
    intro z hz
    have := hsmall z hz
    linarith
  have hL : IsLogLaplace τ G φ := by
    refine ⟨han.mono (fun z hz => hsub z hz), ?_, fun z hz => ⟨Z9b_cexp_int hb z, ?_⟩⟩
    · simp [hφ, hLdef, cLaplace]
    · show Complex.exp (Complex.log (L z)) = cLaplace G z
      rw [Complex.exp_log (Complex.slitPlane_ne_zero (hslit z (hsub z hz)))]
  refine ⟨by positivity, hG, φ, hL, fun z hz u v => ?_⟩
  rw [Z6b_covQuad_id hL hm hc v]
  have h3 := Z9b_cauchy3 hρ0 han hB z (hsmall z hz) u v
  have e : (1 / 2 : ℝ) / ρ ^ 3 = 32 * κ ^ 3 := by rw [hρ]; field_simp; ring
  rw [e] at h3
  have hnn : 0 ≤ enorm2 u * enorm2 v ^ 2 :=
    mul_nonneg (ClassA_enorm2_nonneg u) (sq_nonneg _)
  calc _ ≤ 32 * κ ^ 3 * (enorm2 u * enorm2 v ^ 2) := h3
    _ ≤ τ * (enorm2 u * enorm2 v ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ hnn
        have : 0 ≤ κ ^ 3 := by positivity
        linarith
    _ = enorm2 u * τ * enorm2 v ^ 2 := by ring

end Crit

/-! ## Part 2: finite mixtures of images of a measure -/

section Mix

variable {d : ℕ} {ι : Type*} [Fintype ι]

/-- `Σᵢ cᵢ · ν ∘ Tᵢ⁻¹`. -/
def Z9b_mix (ν : Measure (Vec d)) (c : ι → ℝ) (T : ι → Vec d → Vec d) : Measure (Vec d) :=
  ∑ i, ENNReal.ofReal (c i) • ν.map (T i)

theorem Z9b_mix_apply (ν : Measure (Vec d)) (c : ι → ℝ) {T : ι → Vec d → Vec d}
    (hT : ∀ i, Measurable (T i)) {A : Set (Vec d)} (hA : MeasurableSet A) :
    Z9b_mix ν c T A = ∑ i, ENNReal.ofReal (c i) * ν (T i ⁻¹' A) := by
  simp only [Z9b_mix, FunLike.coe_sum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply (hT _) hA]

theorem Z9b_mix_ae (ν : Measure (Vec d)) (c : ι → ℝ) {T : ι → Vec d → Vec d}
    (hT : ∀ i, Measurable (T i)) {p : Vec d → Prop} (hp : MeasurableSet {y | p y})
    (hP : ∀ i x, p (T i x)) : ∀ᵐ y ∂(Z9b_mix ν c T), p y := by
  rw [ae_iff, show {a | ¬p a} = {y | p y}ᶜ from rfl, Z9b_mix_apply ν c hT hp.compl]
  refine Finset.sum_eq_zero fun i _ => ?_
  have : T i ⁻¹' {y | p y}ᶜ = ∅ := by
    ext x; simp [hP i x]
  rw [this, measure_empty, mul_zero]

theorem Z9b_mix_prob (ν : Measure (Vec d)) [IsProbabilityMeasure ν] (c : ι → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hc1 : ∑ i, c i = 1) {T : ι → Vec d → Vec d}
    (hT : ∀ i, Measurable (T i)) : IsProbabilityMeasure (Z9b_mix ν c T) := by
  constructor
  rw [Z9b_mix_apply ν c hT MeasurableSet.univ]
  simp only [Set.preimage_univ, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hc i), hc1, ENNReal.ofReal_one]

theorem Z9b_mix_int (ν : Measure (Vec d)) [IsFiniteMeasure ν] (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i)
    {T : ι → Vec d → Vec d} (hT : ∀ i, Measurable (T i)) {C : ℝ} (hC : ∀ i x, ‖T i x‖ ≤ C)
    {f : Vec d → ℝ} (hf : Continuous f) :
    ∫ y, f y ∂(Z9b_mix ν c T) = ∫ x, ∑ i, c i * f (T i x) ∂ν := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Vec d) C).exists_bound_of_continuousOn
    hf.continuousOn
  have hfT : ∀ i, Integrable (fun x => f (T i x)) ν := fun i =>
    Integrable.of_bound (hf.comp_aestronglyMeasurable (hT i).aestronglyMeasurable) M
      (Eventually.of_forall fun x => hM _ (mem_closedBall_zero_iff.2 (hC i x)))
  have hmap : ∀ i, Integrable f (ν.map (T i)) := fun i =>
    (integrable_map_measure hf.aestronglyMeasurable (hT i).aemeasurable).2 (hfT i)
  unfold Z9b_mix
  rw [integral_finsetSum_measure (fun i _ => (hmap i).smul_measure ENNReal.ofReal_ne_top),
    integral_finsetSum _ (fun i _ => (hfT i).const_mul (c i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_smul_measure, integral_map (hT i).aemeasurable hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal (hc i), integral_const_mul, smul_eq_mul]

/-- integrals against `F.withDensity ρ`. -/
theorem Z9b_wd_int (F : Measure (Vec d)) {ρ : Vec d → ℝ} (hρm : Measurable ρ)
    (hρ0 : ∀ x, 0 ≤ ρ x) (g : Vec d → ℝ) :
    ∫ x, g x ∂(F.withDensity fun x => ENNReal.ofReal (ρ x)) = ∫ x, ρ x * g x ∂F := by
  have := integral_withDensity_eq_integral_smul (μ := F) (f := fun x => (ρ x).toNNReal)
    hρm.real_toNNReal g
  refine this.trans (integral_congr_ae (Eventually.of_forall fun x => ?_))
  simp only [NNReal.smul_def, Real.coe_toNNReal _ (hρ0 x), smul_eq_mul]

end Mix

/-! ## Part 3: the weight `w` and the tails of `F` -/

section Weight

variable (d : ℕ)

/-- the box radius `R = 40 (1 + log d)`. -/
def Z9b_R : ℝ := 40 * (1 + Real.log d)

/-- `w = 1` on the box, `w = d‖x‖/R` outside. -/
def Z9b_w (x : Vec d) : ℝ := if ‖x‖ ≤ Z9b_R d then 1 else d * ‖x‖ / Z9b_R d

/-- `‖x‖³` outside the box. -/
def Z9b_tail (x : Vec d) : ℝ := if ‖x‖ ≤ Z9b_R d then 0 else ‖x‖ ^ 3

variable {d}

theorem Z9b_d_pos (hd : 1 ≤ d) : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)

theorem Z9b_d_one (hd : 1 ≤ d) : (1 : ℝ) ≤ d := by exact_mod_cast hd

theorem Z9b_R_ge (hd : 1 ≤ d) : 40 ≤ Z9b_R d := by
  have : 0 ≤ Real.log d := Real.log_nonneg (Z9b_d_one hd)
  unfold Z9b_R; linarith

theorem Z9b_R_le (hd : 1 ≤ d) : Z9b_R d ≤ 80 * Real.sqrt d := by
  have hd0 := Z9b_d_pos hd
  have hs := Real.sqrt_pos.2 hd0
  have h1 := Real.log_le_sub_one_of_pos hs
  rw [Real.log_sqrt hd0.le] at h1
  unfold Z9b_R; linarith

theorem Z9b_w_meas : Measurable (Z9b_w d) :=
  Measurable.ite (measurableSet_le continuous_norm.measurable measurable_const) measurable_const
    ((measurable_const.mul continuous_norm.measurable).div_const _)

theorem Z9b_tail_meas : Measurable (Z9b_tail d) :=
  Measurable.ite (measurableSet_le continuous_norm.measurable measurable_const) measurable_const
    (continuous_norm.measurable.pow_const 3)

theorem Z9b_w_ge (hd : 1 ≤ d) (x : Vec d) : 1 ≤ Z9b_w d x := by
  unfold Z9b_w
  split_ifs with h
  · exact le_rfl
  · push_neg at h
    have hR := Z9b_R_ge hd
    have hd1 := Z9b_d_one hd
    rw [le_div_iff₀ (by linarith)]
    nlinarith [norm_nonneg x]

theorem Z9b_tail_nonneg (x : Vec d) : 0 ≤ Z9b_tail d x := by
  unfold Z9b_tail; split_ifs <;> positivity

theorem Z9b_tail_le (x : Vec d) : Z9b_tail d x ≤ ‖x‖ ^ 3 := by
  unfold Z9b_tail; split_ifs <;> [positivity; exact le_rfl]

theorem Z9b_abs_le (x : Vec d) (i : Fin d) : |x i| ≤ ‖x‖ := by
  have := norm_le_pi_norm x i; rwa [Real.norm_eq_abs] at this

theorem Z9b_enorm2_sq_le (x : Vec d) : enorm2 x ^ 2 ≤ d * ‖x‖ ^ 2 := by
  rw [Z6b_enorm2_sq]
  calc ∑ i, x i ^ 2 ≤ ∑ _i : Fin d, ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ => by
        have := Z9b_abs_le x i
        nlinarith [abs_nonneg (x i), sq_abs (x i)]
    _ = d * ‖x‖ ^ 2 := by simp

theorem Z9b_enorm2_le (x : Vec d) : enorm2 x ≤ Real.sqrt d * ‖x‖ := by
  have h := Real.sqrt_le_sqrt (Z9b_enorm2_sq_le x)
  rwa [Real.sqrt_sq (ClassA_enorm2_nonneg x), Real.sqrt_mul (Nat.cast_nonneg d),
    Real.sqrt_sq (norm_nonneg x)] at h

theorem Z9b_norm_le_enorm2 (x : Vec d) : ‖x‖ ≤ enorm2 x :=
  (pi_norm_le_iff_of_nonneg (ClassA_enorm2_nonneg x)).2 fun i => by
    rw [Real.norm_eq_abs]; exact ZL_abs_le_enorm2 x i

theorem Z9b_w_out_le (hd : 1 ≤ d) {x : Vec d} (h : ¬ ‖x‖ ≤ Z9b_R d) :
    Z9b_w d x ≤ d * ‖x‖ := by
  rw [Z9b_w, if_neg h]
  exact div_le_self (by have := Z9b_d_pos hd; positivity) (by linarith [Z9b_R_ge hd])

theorem Z9b_w3_le (hd : 1 ≤ d) (x : Vec d) : Z9b_w d x ^ 3 ≤ 1 + (d : ℝ) ^ 3 * Z9b_tail d x := by
  by_cases h : ‖x‖ ≤ Z9b_R d
  · rw [Z9b_w, Z9b_tail, if_pos h, if_pos h]; norm_num
  · have h1 := Z9b_w_out_le hd h
    have h0 : 0 ≤ Z9b_w d x := by linarith [Z9b_w_ge hd x]
    rw [Z9b_tail, if_neg h]
    have := pow_le_pow_left₀ h0 h1 3
    rw [mul_pow] at this
    linarith

theorem Z9b_we_le (hd : 1 ≤ d) (x : Vec d) :
    (Z9b_w d x - 1) * enorm2 x ^ 2 ≤ (d : ℝ) ^ 2 * Z9b_tail d x := by
  by_cases h : ‖x‖ ≤ Z9b_R d
  · rw [Z9b_w, Z9b_tail, if_pos h, if_pos h]; simp
  · have h1 := Z9b_w_out_le hd h
    have hw := Z9b_w_ge hd x
    have h2 := Z9b_enorm2_sq_le x
    rw [Z9b_tail, if_neg h]
    have hd0 := Z9b_d_pos hd
    have e0 : 0 ≤ enorm2 x ^ 2 := sq_nonneg _
    calc (Z9b_w d x - 1) * enorm2 x ^ 2 ≤ (d * ‖x‖) * (d * ‖x‖ ^ 2) :=
          mul_le_mul (by linarith) h2 e0 (by positivity)
      _ = (d : ℝ) ^ 2 * ‖x‖ ^ 3 := by ring

theorem Z9b_wxx_le (hd : 1 ≤ d) (x : Vec d) (i j : Fin d) :
    |Z9b_w d x * (x i * x j)| ≤ |x i * x j| + d * Z9b_tail d x := by
  by_cases h : ‖x‖ ≤ Z9b_R d
  · rw [Z9b_w, Z9b_tail, if_pos h, if_pos h]; simp
  · have h1 := Z9b_w_out_le hd h
    have hw := Z9b_w_ge hd x
    rw [Z9b_tail, if_neg h, abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ Z9b_w d x)]
    have hij : |x i * x j| ≤ ‖x‖ ^ 2 := by
      rw [abs_mul, sq]
      exact mul_le_mul (Z9b_abs_le x i) (Z9b_abs_le x j) (abs_nonneg _) (norm_nonneg _)
    have hd0 := Z9b_d_pos hd
    calc Z9b_w d x * |x i * x j| ≤ (d * ‖x‖) * ‖x‖ ^ 2 :=
          mul_le_mul h1 hij (abs_nonneg _) (by positivity)
      _ = d * ‖x‖ ^ 3 := by ring
      _ ≤ |x i * x j| + d * ‖x‖ ^ 3 := by linarith [abs_nonneg (x i * x j)]

end Weight

section FFacts

variable {d : ℕ} {F : Measure (Vec d)}

theorem Z9b_F_exp (hF : StdSummand d 1 F) (h : Vec d) (hh : enorm2 h ≤ 1 / 2) :
    Integrable (fun x => Real.exp (dot h x)) F ∧ ∫ x, Real.exp (dot h x) ∂F ≤ 3 := by
  obtain ⟨hA, hm, hc⟩ := hF
  obtain ⟨-, hP, φ, hL, -⟩ := id hA
  have h1 := ZEasy_mgf_bound hA hm h (by rw [mul_one]; linarith)
  refine ⟨h1.1, h1.2.trans ?_⟩
  rw [Z6b_covQuad_id hL hm hc h, mul_one]
  have h0 := ClassA_enorm2_nonneg h
  have : enorm2 h ^ 2 / 2 * (1 + enorm2 h / 3) ≤ 1 := by nlinarith
  calc Real.exp _ ≤ Real.exp 1 := Real.exp_le_exp.2 this
    _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith

theorem Z9b_F_expabs (hF : StdSummand d 1 F) (t : Vec d) (ht : enorm2 t ≤ 1) {b : ℝ}
    (hb0 : 0 ≤ b) (hb : b ≤ 1 / 2) :
    Integrable (fun x => Real.exp (b * |dot t x|)) F ∧
      ∫ x, Real.exp (b * |dot t x|) ∂F ≤ 6 := by
  have hn : ∀ c : ℝ, |c| ≤ b → enorm2 (c • t) ≤ 1 / 2 := by
    intro c hc
    rw [ClassA_enorm2_smul]
    have := ClassA_enorm2_nonneg t
    nlinarith [abs_nonneg c]
  obtain ⟨i1, b1⟩ := Z9b_F_exp hF (b • t) (hn b (by rw [abs_of_nonneg hb0]))
  obtain ⟨i2, b2⟩ := Z9b_F_exp hF ((-b) • t) (hn (-b) (by rw [abs_neg, abs_of_nonneg hb0]))
  have hpt : ∀ x, Real.exp (b * |dot t x|) ≤
      Real.exp (dot (b • t) x) + Real.exp (dot ((-b) • t) x) := by
    intro x
    rw [ClassA_dot_smul, ClassA_dot_smul]
    rcases abs_cases (dot t x) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; linarith [Real.exp_pos (-b * dot t x)]
    · rw [h, show b * -dot t x = -b * dot t x by ring]; linarith [Real.exp_pos (b * dot t x)]
  have hint : Integrable (fun x => Real.exp (b * |dot t x|)) F :=
    (i1.add i2).mono'
      (Real.continuous_exp.comp (continuous_const.mul (ClassA_dot_cont t).abs)).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hpt x)
  refine ⟨hint, ?_⟩
  calc ∫ x, Real.exp (b * |dot t x|) ∂F ≤
        ∫ x, (Real.exp (dot (b • t) x) + Real.exp (dot ((-b) • t) x)) ∂F :=
        integral_mono hint (i1.add i2) hpt
    _ = ∫ x, Real.exp (dot (b • t) x) ∂F + ∫ x, Real.exp (dot ((-b) • t) x) ∂F :=
        integral_add i1 i2
    _ ≤ 6 := by linarith

theorem Z9b_F_expnorm (hd : 1 ≤ d) (hF : StdSummand d 1 F) :
    Integrable (fun x : Vec d => Real.exp (‖x‖ / 2)) F ∧
      ∫ x, Real.exp (‖x‖ / 2) ∂F ≤ 6 * d := by
  have hi : ∀ i : Fin d, Integrable (fun x : Vec d => Real.exp (1 / 2 * |x i|)) F ∧
      ∫ x, Real.exp (1 / 2 * |x i|) ∂F ≤ 6 := by
    intro i
    have ht : enorm2 (Pi.single i 1 : Vec d) ≤ 1 := by
      have := ZEasy_enorm2_single (d := d) 1 i
      rw [one_smul] at this; rw [this]; simp
    have := Z9b_F_expabs hF (Pi.single i 1) ht (b := 1 / 2) (by norm_num) (by norm_num)
    simpa only [ZEasy_dot_single] using this
  have hpt : ∀ x : Vec d, Real.exp (‖x‖ / 2) ≤ ∑ i, Real.exp (1 / 2 * |x i|) := by
    intro x
    obtain ⟨j, hj⟩ := ZEasy_exists_norm_eq hd x
    rw [hj, show |x j| / 2 = 1 / 2 * |x j| by ring]
    exact Finset.single_le_sum (f := fun i => Real.exp (1 / 2 * |x i|))
      (fun i _ => (Real.exp_pos _).le) (Finset.mem_univ j)
  have hsum : Integrable (fun x : Vec d => ∑ i, Real.exp (1 / 2 * |x i|)) F :=
    integrable_finsetSum _ fun i _ => (hi i).1
  have hint : Integrable (fun x : Vec d => Real.exp (‖x‖ / 2)) F :=
    hsum.mono' (Real.continuous_exp.comp (continuous_norm.div_const 2)).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hpt x)
  refine ⟨hint, (integral_mono hint hsum hpt).trans ?_⟩
  rw [integral_finsetSum _ fun i _ => (hi i).1]
  calc ∑ i, ∫ x, Real.exp (1 / 2 * |x i|) ∂F ≤ ∑ _i : Fin d, (6 : ℝ) :=
        Finset.sum_le_sum fun i _ => (hi i).2
    _ = 6 * d := by simp; ring

theorem Z9b_F_pow3 (hd : 1 ≤ d) (hF : StdSummand d 1 F) :
    Integrable (fun x : Vec d => ‖x‖ ^ 3) F := by
  refine ((Z9b_F_expnorm hd hF).1.const_mul 48).mono'
    (continuous_norm.pow 3).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h := Real.pow_div_factorial_le_exp (‖x‖ / 2) (by positivity) 3
  have e : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [e, show (‖x‖ / 2) ^ 3 / 6 = ‖x‖ ^ 3 / 48 by ring] at h
  linarith

theorem Z9b_tail_pt (x : Vec d) :
    Z9b_tail d x ≤ 384 * Real.exp (-(Z9b_R d / 4)) * Real.exp (‖x‖ / 2) := by
  unfold Z9b_tail
  split_ifs with h
  · positivity
  · push_neg at h
    have h1 := Real.pow_div_factorial_le_exp (‖x‖ / 4) (by positivity) 3
    have e : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [e, show (‖x‖ / 4) ^ 3 / 6 = ‖x‖ ^ 3 / 384 by ring] at h1
    have h2 : Real.exp (‖x‖ / 4) ≤ Real.exp (-(Z9b_R d / 4)) * Real.exp (‖x‖ / 2) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    have : 384 * Real.exp (-(Z9b_R d / 4)) * Real.exp (‖x‖ / 2) =
        384 * (Real.exp (-(Z9b_R d / 4)) * Real.exp (‖x‖ / 2)) := by ring
    rw [this]
    linarith

theorem Z9b_F_tail (hd : 1 ≤ d) (hF : StdSummand d 1 F) :
    Integrable (Z9b_tail d) F ∧ ∫ x, Z9b_tail d x ∂F ≤ 1 / (d : ℝ) ^ 4 := by
  obtain ⟨hi, hb⟩ := Z9b_F_expnorm hd hF
  have hint : Integrable (Z9b_tail d) F :=
    (Z9b_F_pow3 hd hF).mono' Z9b_tail_meas.aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Z9b_tail_nonneg x)]; exact Z9b_tail_le x)
  refine ⟨hint, ?_⟩
  have h1 : ∫ x, Z9b_tail d x ∂F ≤
      ∫ x, 384 * Real.exp (-(Z9b_R d / 4)) * Real.exp (‖x‖ / 2) ∂F :=
    integral_mono hint (hi.const_mul _) Z9b_tail_pt
  rw [integral_const_mul] at h1
  have hd1 := Z9b_d_one hd
  have hd0 := Z9b_d_pos hd
  have hexpR : Real.exp (Z9b_R d / 4) = Real.exp 10 * (d : ℝ) ^ 10 := by
    have : Z9b_R d / 4 = 10 + ((10 : ℕ) : ℝ) * Real.log d := by unfold Z9b_R; push_cast; ring
    rw [this, Real.exp_add, Real.exp_nat_mul, Real.exp_log hd0]
  have h10 : (2304 : ℝ) ≤ Real.exp 10 := by
    have : Real.exp 10 = Real.exp 1 ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    have h := Real.exp_one_gt_d9
    calc (2304 : ℝ) ≤ 2.7 ^ 10 := by norm_num
      _ ≤ Real.exp 1 ^ 10 := pow_le_pow_left₀ (by norm_num) (by linarith) 10
  have hneg : Real.exp (-(Z9b_R d / 4)) = 1 / (Real.exp 10 * (d : ℝ) ^ 10) := by
    rw [Real.exp_neg, hexpR, one_div]
  rw [hneg] at h1
  have hd5 : (d : ℝ) ^ 5 ≤ (d : ℝ) ^ 10 := pow_le_pow_right₀ hd1 (by norm_num)
  have hE0 : 0 < Real.exp 10 * (d : ℝ) ^ 10 := by positivity
  calc ∫ x, Z9b_tail d x ∂F ≤
        384 * (1 / (Real.exp 10 * (d : ℝ) ^ 10)) * ∫ x, Real.exp (‖x‖ / 2) ∂F := h1
    _ ≤ 384 * (1 / (Real.exp 10 * (d : ℝ) ^ 10)) * (6 * d) := by gcongr
    _ = 2304 * d / (Real.exp 10 * (d : ℝ) ^ 10) := by ring
    _ ≤ 1 / (d : ℝ) ^ 4 := by
        rw [div_le_div_iff₀ hE0 (by positivity), one_mul]
        have := mul_le_mul h10 hd5 (by positivity) (by positivity)
        calc (2304 : ℝ) * d * d ^ 4 = 2304 * d ^ 5 := by ring
          _ ≤ _ := this

end FFacts

/-! ## Part 4: the constants `s`, `c = s^{1/3}`, `e`, `γ`, the matrices `M`, `S` -/

section Constr

variable (d : ℕ) (F : Measure (Vec d))

def Z9b_s : ℝ := ∫ x, Z9b_w d x ^ 3 ∂F

def Z9b_c : ℝ := Z9b_s d F ^ ((3 : ℕ) : ℝ)⁻¹

def Z9b_ρ (x : Vec d) : ℝ := Z9b_w d x ^ 3 / Z9b_s d F

def Z9b_Y (x : Vec d) : Vec d := (Z9b_c d F / Z9b_w d x) • x

def Z9b_e : ℝ := ∫ x, (Z9b_w d x - 1) * enorm2 x ^ 2 ∂F

def Z9b_γ : ℝ := 1 / (1 + Z9b_e d F + 1 / d)

def Z9b_M : Matrix (Fin d) (Fin d) ℝ := fun i j => ∫ x, Z9b_w d x * (x i * x j) ∂F

def Z9b_S : Matrix (Fin d) (Fin d) ℝ := 1 - (Z9b_γ d F / Z9b_c d F) • Z9b_M d F

variable {d F}

theorem Z9b_w3_int (hd : 1 ≤ d) (hF : StdSummand d 1 F) :
    Integrable (fun x => Z9b_w d x ^ 3) F := by
  haveI := hF.1.2.1
  refine ((integrable_const 1).add ((Z9b_F_tail hd hF).1.const_mul ((d : ℝ) ^ 3))).mono'
    (Z9b_w_meas.pow_const 3).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [one_le_pow₀ (n := 3) (Z9b_w_ge hd x)])]
  exact Z9b_w3_le hd x

theorem Z9b_we_int (hd : 1 ≤ d) (hF : StdSummand d 1 F) :
    Integrable (fun x => (Z9b_w d x - 1) * enorm2 x ^ 2) F := by
  refine ((Z9b_F_tail hd hF).1.const_mul ((d : ℝ) ^ 2)).mono'
    ((Z9b_w_meas.sub measurable_const).mul (ClassA_enorm2_cont.measurable.pow_const 2)).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith [Z9b_w_ge hd x]) (sq_nonneg _))]
  exact Z9b_we_le hd x

theorem Z9b_xx_int (hF : StdSummand d 1 F) (i j : Fin d) :
    Integrable (fun x : Vec d => x i * x j) F := by
  obtain ⟨-, -, φ, hL, -⟩ := hF.1
  exact Z6b_int_xx hL i j

theorem Z9b_wxx_int (hd : 1 ≤ d) (hF : StdSummand d 1 F) (i j : Fin d) :
    Integrable (fun x => Z9b_w d x * (x i * x j)) F := by
  refine ((Z9b_xx_int hF i j).abs.add ((Z9b_F_tail hd hF).1.const_mul (d : ℝ))).mono'
    (Z9b_w_meas.mul ((measurable_pi_apply i).mul (measurable_pi_apply j))).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  exact Z9b_wxx_le hd x i j

theorem Z9b_s_ge (hd : 1 ≤ d) (hF : StdSummand d 1 F) : 1 ≤ Z9b_s d F := by
  haveI := hF.1.2.1
  have := integral_mono (integrable_const (1 : ℝ)) (Z9b_w3_int hd hF)
    (fun x => one_le_pow₀ (n := 3) (Z9b_w_ge hd x))
  simpa [Z9b_s] using this

theorem Z9b_s_le (hd : 1 ≤ d) (hF : StdSummand d 1 F) : Z9b_s d F ≤ 1 + 1 / d := by
  haveI := hF.1.2.1
  obtain ⟨ht, htb⟩ := Z9b_F_tail hd hF
  have h : ∫ x, Z9b_w d x ^ 3 ∂F ≤ ∫ x, (1 + (d : ℝ) ^ 3 * Z9b_tail d x) ∂F :=
    integral_mono (Z9b_w3_int hd hF) ((integrable_const 1).add (ht.const_mul ((d : ℝ) ^ 3)))
      (fun x => Z9b_w3_le hd x)
  rw [integral_add (integrable_const 1) (ht.const_mul _), integral_const_mul] at h
  have hd0 := Z9b_d_pos hd
  have : (d : ℝ) ^ 3 * ∫ x, Z9b_tail d x ∂F ≤ 1 / d := by
    calc (d : ℝ) ^ 3 * ∫ x, Z9b_tail d x ∂F ≤ (d : ℝ) ^ 3 * (1 / (d : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_left htb (by positivity)
      _ = 1 / d := by field_simp
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h
  unfold Z9b_s; linarith

theorem Z9b_e_nonneg (hd : 1 ≤ d) : 0 ≤ Z9b_e d F :=
  integral_nonneg fun x => mul_nonneg (by linarith [Z9b_w_ge hd x]) (sq_nonneg _)

theorem Z9b_e_le (hd : 1 ≤ d) (hF : StdSummand d 1 F) : Z9b_e d F ≤ 1 / d := by
  obtain ⟨ht, htb⟩ := Z9b_F_tail hd hF
  have h := integral_mono (Z9b_we_int hd hF) (ht.const_mul ((d : ℝ) ^ 2)) (fun x => Z9b_we_le hd x)
  rw [integral_const_mul] at h
  have hd0 := Z9b_d_pos hd
  have hd1 := Z9b_d_one hd
  calc Z9b_e d F ≤ (d : ℝ) ^ 2 * ∫ x, Z9b_tail d x ∂F := h
    _ ≤ (d : ℝ) ^ 2 * (1 / (d : ℝ) ^ 4) := mul_le_mul_of_nonneg_left htb (by positivity)
    _ ≤ 1 / d := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) hd0, one_mul]
        have := pow_le_pow_right₀ hd1 (show 3 ≤ 4 by norm_num)
        calc (d : ℝ) ^ 2 * d = (d : ℝ) ^ 3 := by ring
          _ ≤ (d : ℝ) ^ 4 := this

theorem Z9b_c_cube (hd : 1 ≤ d) (hF : StdSummand d 1 F) : Z9b_c d F ^ 3 = Z9b_s d F :=
  Real.rpow_inv_natCast_pow (by linarith [Z9b_s_ge hd hF]) (by norm_num)

theorem Z9b_c_ge (hd : 1 ≤ d) (hF : StdSummand d 1 F) : 1 ≤ Z9b_c d F :=
  Real.one_le_rpow (Z9b_s_ge hd hF) (by positivity)

theorem Z9b_c_le_s (hd : 1 ≤ d) (hF : StdSummand d 1 F) : Z9b_c d F ≤ Z9b_s d F := by
  have := Real.rpow_le_rpow_of_exponent_le (Z9b_s_ge hd hF)
    (show ((3 : ℕ) : ℝ)⁻¹ ≤ 1 by norm_num)
  rwa [Real.rpow_one] at this

theorem Z9b_c_le (hd : 1 ≤ d) (hF : StdSummand d 1 F) : Z9b_c d F ≤ 2 := by
  have h1 := Z9b_c_le_s hd hF
  have h2 := Z9b_s_le hd hF
  have : 1 / (d : ℝ) ≤ 1 := by rw [div_le_one (Z9b_d_pos hd)]; exact Z9b_d_one hd
  linarith

theorem Z9b_γ_pos (hd : 1 ≤ d) : 0 < Z9b_γ d F := by
  have := Z9b_e_nonneg (F := F) hd
  have := Z9b_d_pos hd
  unfold Z9b_γ; positivity

theorem Z9b_γ_lt (hd : 1 ≤ d) : Z9b_γ d F < 1 := by
  have := Z9b_e_nonneg (F := F) hd
  have := Z9b_d_pos hd
  unfold Z9b_γ
  rw [div_lt_one (by positivity)]
  have : 0 < 1 / (d : ℝ) := by positivity
  linarith

theorem Z9b_γ_ge (hd : 1 ≤ d) (hF : StdSummand d 1 F) : 1 / 3 ≤ Z9b_γ d F := by
  have h1 := Z9b_e_le hd hF
  have h0 := Z9b_e_nonneg (F := F) hd
  have hd0 := Z9b_d_pos hd
  have : 1 / (d : ℝ) ≤ 1 := by rw [div_le_one hd0]; exact Z9b_d_one hd
  unfold Z9b_γ
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  linarith

theorem Z9b_γe (hd : 1 ≤ d) : Z9b_γ d F * (1 + Z9b_e d F) ≤ 1 := by
  have := Z9b_e_nonneg (F := F) hd
  have hd0 := Z9b_d_pos hd
  unfold Z9b_γ
  rw [one_div_mul_eq_div, div_le_one (by positivity)]
  have : 0 < 1 / (d : ℝ) := by positivity
  linarith

/-! ### the quadratic form of `M` -/

theorem Z9b_dotsq (hF : StdSummand d 1 F) (v : Vec d) :
    ∫ x, dot v x ^ 2 ∂F = enorm2 v ^ 2 := by
  obtain ⟨⟨-, hP, φ, hL, -⟩, hm, hc⟩ := hF
  have h := Z6b_covQuad_id hL hm hc v
  unfold covQuad at h
  rw [ClassA_mean_dot_zero hL hm v] at h
  simpa only [sub_zero] using h

theorem Z9b_M_quad (hd : 1 ≤ d) (hF : StdSummand d 1 F) (v : Vec d) :
    v ⬝ᵥ (Z9b_M d F *ᵥ v) = ∫ x, Z9b_w d x * dot v x ^ 2 ∂F := by
  have e : ∀ x : Vec d, Z9b_w d x * dot v x ^ 2 =
      ∑ i, ∑ j, v i * v j * (Z9b_w d x * (x i * x j)) := by
    intro x
    rw [sq, dot, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [e]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (Z9b_wxx_int hd hF i j).const_mul _]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (Z9b_wxx_int hd hF i j).const_mul _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]
  simp only [Z9b_M]
  ring

theorem Z9b_quad_le (hd : 1 ≤ d) (hF : StdSummand d 1 F) (v : Vec d) :
    ∫ x, Z9b_w d x * dot v x ^ 2 ∂F ≤ (1 + Z9b_e d F) * enorm2 v ^ 2 := by
  obtain ⟨⟨-, hP, φ, hL, -⟩, hm, hc⟩ := id hF
  have hsq := ClassA_int_sq hL v
  have hwe := Z9b_we_int hd hF
  have hpt : ∀ x : Vec d, Z9b_w d x * dot v x ^ 2 ≤
      dot v x ^ 2 + enorm2 v ^ 2 * ((Z9b_w d x - 1) * enorm2 x ^ 2) := by
    intro x
    have hw := Z9b_w_ge hd x
    have hd2 : dot v x ^ 2 ≤ enorm2 v ^ 2 * enorm2 x ^ 2 := by
      have := ZL_dot_abs v x
      rw [← mul_pow, ← sq_abs (dot v x)]
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
    have : (Z9b_w d x - 1) * dot v x ^ 2 ≤ (Z9b_w d x - 1) * (enorm2 v ^ 2 * enorm2 x ^ 2) :=
      mul_le_mul_of_nonneg_left hd2 (by linarith)
    nlinarith
  have hint : Integrable (fun x => Z9b_w d x * dot v x ^ 2) F := by
    refine (hsq.add (hwe.const_mul (enorm2 v ^ 2))).mono'
      (Z9b_w_meas.mul ((ClassA_dot_cont v).measurable.pow_const 2)).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith [Z9b_w_ge hd x]) (sq_nonneg _))]
    exact hpt x
  have h : ∫ x, Z9b_w d x * dot v x ^ 2 ∂F ≤
      ∫ x, (dot v x ^ 2 + enorm2 v ^ 2 * ((Z9b_w d x - 1) * enorm2 x ^ 2)) ∂F :=
    integral_mono hint (hsq.add (hwe.const_mul (enorm2 v ^ 2))) hpt
  rw [integral_add hsq (hwe.const_mul _), integral_const_mul, Z9b_dotsq hF v] at h
  unfold Z9b_e
  linarith

theorem Z9b_M_diag (hd : 1 ≤ d) (hF : StdSummand d 1 F) (k : Fin d) : 1 ≤ Z9b_M d F k k := by
  have h := integral_mono (Z9b_xx_int hF k k) (Z9b_wxx_int hd hF k k) (fun x => by
    have := Z9b_w_ge hd x
    have := mul_self_nonneg (x k)
    nlinarith)
  rw [hF.2.2 k k, if_pos rfl] at h
  exact h

theorem Z9b_S_psd (hd : 1 ≤ d) (hF : StdSummand d 1 F) : (Z9b_S d F).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · refine Matrix.IsHermitian.ext fun i j => ?_
    rw [star_trivial]
    by_cases h : i = j
    · rw [h]
    · have hM : Z9b_M d F j i = Z9b_M d F i j := by
        simp only [Z9b_M]; congr 1; funext x; ring
      simp only [Z9b_S, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply_ne h, Matrix.one_apply_ne (Ne.symm h), hM]
  · have hmv : Z9b_S d F *ᵥ v = v - (Z9b_γ d F / Z9b_c d F) • (Z9b_M d F *ᵥ v) := by
      rw [Z9b_S, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    rw [hmv, star_trivial, dotProduct_sub, dotProduct_smul, Z9b_M_quad hd hF v, smul_eq_mul]
    have hvv : v ⬝ᵥ v = enorm2 v ^ 2 := by
      rw [Z6b_enorm2_sq, dotProduct]; simp [sq]
    rw [hvv]
    have hq := Z9b_quad_le hd hF v
    have hq0 : 0 ≤ ∫ x, Z9b_w d x * dot v x ^ 2 ∂F :=
      integral_nonneg fun x => mul_nonneg (by linarith [Z9b_w_ge hd x]) (sq_nonneg _)
    have hγ0 := Z9b_γ_pos (F := F) hd
    have hk : Z9b_γ d F / Z9b_c d F ≤ Z9b_γ d F := div_le_self hγ0.le (Z9b_c_ge hd hF)
    have hγe := Z9b_γe (F := F) hd
    have h1 := mul_le_mul_of_nonneg_right hk hq0
    have h2 := mul_le_mul_of_nonneg_left hq hγ0.le
    have h3 : Z9b_γ d F * ((1 + Z9b_e d F) * enorm2 v ^ 2) ≤ enorm2 v ^ 2 := by
      have := sq_nonneg (enorm2 v)
      nlinarith
    linarith

theorem Z9b_S_diag (hd : 1 ≤ d) (hF : StdSummand d 1 F) (k : Fin d) :
    Z9b_S d F k k ≤ 5 / d := by
  have hM := Z9b_M_diag hd hF k
  have hγ0 := Z9b_γ_pos (F := F) hd
  have hc1 := Z9b_c_ge hd hF
  have hcs := Z9b_c_le_s hd hF
  have hs1 := Z9b_s_ge hd hF
  have hs2 := Z9b_s_le hd hF
  have he0 := Z9b_e_nonneg (F := F) hd
  have he1 := Z9b_e_le hd hF
  have hd0 := Z9b_d_pos hd
  have hu1 : 1 / (d : ℝ) ≤ 1 := by rw [div_le_one hd0]; exact Z9b_d_one hd
  have hu0 : 0 < 1 / (d : ℝ) := by positivity
  simp only [Z9b_S, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq]
  have hk0 : 0 ≤ Z9b_γ d F / Z9b_c d F := by positivity
  have hA : Z9b_γ d F / Z9b_c d F ≤ Z9b_γ d F / Z9b_c d F * Z9b_M d F k k := by
    nlinarith
  have hB : Z9b_γ d F / Z9b_s d F ≤ Z9b_γ d F / Z9b_c d F :=
    div_le_div_of_nonneg_left hγ0.le (by linarith) hcs
  set u := 1 / (d : ℝ) with hu
  set P := (1 + Z9b_e d F + u) * Z9b_s d F with hP
  have hγs : Z9b_γ d F / Z9b_s d F = 1 / P := by
    rw [hP, Z9b_γ, div_div]
  have hP1 : 1 ≤ P := by rw [hP]; nlinarith
  have hP5 : P ≤ 1 + 5 * u := by rw [hP]; nlinarith
  have h2P : 2 - P ≤ 1 / P := by
    rw [le_div_iff₀ (by linarith)]; nlinarith [sq_nonneg (P - 1)]
  have : 5 / (d : ℝ) = 5 * u := by rw [hu]; ring
  rw [this]
  linarith

end Constr

/-! ## Part 5: Yurinskii's two-point law (Lemma 9.3) -/

section Yur

def Z9b_r (γ : ℝ) : ℝ := Real.sqrt (1 + 4 * γ ^ 3)

/-- values of `μ`. -/
def Z9b_av (γ : ℝ) : Bool → ℝ
  | true => (1 + Z9b_r γ) * (1 / (2 * γ))
  | false => (1 - Z9b_r γ) * (1 / (2 * γ))

/-- probabilities of `μ`. -/
def Z9b_pv (γ : ℝ) : Bool → ℝ
  | true => 1 / 2 - 1 / (2 * Z9b_r γ)
  | false => 1 / 2 + 1 / (2 * Z9b_r γ)

/-- a fair sign. -/
def Z9b_sg : Bool → ℝ
  | true => 1
  | false => -1

theorem Z9b_sg_abs (σ : Bool) : |Z9b_sg σ| = 1 := by cases σ <;> simp [Z9b_sg]

theorem Z9b_r_ge {γ : ℝ} (hγ : 0 < γ) : 1 ≤ Z9b_r γ :=
  Real.one_le_sqrt.mpr (by nlinarith [pow_pos hγ 3])

theorem Z9b_r_le {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) : Z9b_r γ ≤ 3 := by
  have h2 : Z9b_r γ ^ 2 = 1 + 4 * γ ^ 3 := Real.sq_sqrt (by positivity)
  have h0 : 0 ≤ Z9b_r γ := Real.sqrt_nonneg _
  have : γ ^ 3 ≤ 1 := pow_le_one₀ hγ.le hγ1
  nlinarith

theorem Z9b_yur {γ : ℝ} (hγ : 0 < γ) :
    Z9b_pv γ true + Z9b_pv γ false = 1 ∧
    Z9b_pv γ true * Z9b_av γ true + Z9b_pv γ false * Z9b_av γ false = 0 ∧
    Z9b_pv γ true * Z9b_av γ true ^ 2 + Z9b_pv γ false * Z9b_av γ false ^ 2 = γ ∧
    Z9b_pv γ true * Z9b_av γ true ^ 3 + Z9b_pv γ false * Z9b_av γ false ^ 3 = 1 := by
  have hr2 : Z9b_r γ ^ 2 = 1 + 4 * γ ^ 3 := Real.sq_sqrt (by positivity)
  have hr1 := Z9b_r_ge hγ
  have hr0 : Z9b_r γ ≠ 0 := by linarith
  have hγ0 : γ ≠ 0 := hγ.ne'
  have hu1 : 2 * Z9b_r γ * (1 / (2 * Z9b_r γ)) = 1 := by field_simp
  have hv1 : 2 * γ * (1 / (2 * γ)) = 1 := by field_simp
  simp only [Z9b_pv, Z9b_av]
  set r := Z9b_r γ
  set u := 1 / (2 * r)
  set v := 1 / (2 * γ)
  refine ⟨by ring, ?_, ?_, ?_⟩
  · linear_combination (-v) * hu1
  · linear_combination (-2 * v ^ 2) * hu1 + v ^ 2 * hr2 + γ * (2 * γ * v + 1) * hv1
  · linear_combination (-(v ^ 3) * (3 + r ^ 2)) * hu1 + 2 * v ^ 3 * hr2 +
      (4 * γ ^ 2 * v ^ 2 + 2 * γ * v + 1) * hv1

theorem Z9b_pv_nonneg {γ : ℝ} (hγ : 0 < γ) (b : Bool) : 0 ≤ Z9b_pv γ b := by
  have hr1 := Z9b_r_ge hγ
  cases b
  · simp only [Z9b_pv]; positivity
  · simp only [Z9b_pv]
    rw [sub_nonneg, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith

theorem Z9b_av_abs {γ : ℝ} (hγ : 1 / 3 ≤ γ) (hγ1 : γ ≤ 1) (b : Bool) : |Z9b_av γ b| ≤ 6 := by
  have hγ0 : 0 < γ := by linarith
  have hr1 := Z9b_r_ge hγ0
  have hr3 := Z9b_r_le hγ0 hγ1
  have hv : 1 / (2 * γ) ≤ 3 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hv0 : 0 < 1 / (2 * γ) := by positivity
  cases b
  · simp only [Z9b_av]
    rw [abs_mul, abs_of_pos hv0, abs_of_nonpos (by linarith)]
    nlinarith
  · simp only [Z9b_av]
    rw [abs_mul, abs_of_pos hv0, abs_of_pos (by linarith)]
    nlinarith

end Yur

/-! ## Part 6: the law `G` -/

section GDef

variable (d : ℕ) (F : Measure (Vec d)) (X : Matrix (Fin d) (Fin d) ℝ)

/-- `√d · X e_k`. -/
def Z9b_V (k : Fin d) : Vec d := Real.sqrt d • fun i => X i k

/-- weight of the atom `(k, σ, β)`: `P(U = k) P(σ) P(μ = a_β)`. -/
def Z9b_wt (I : Fin d × Bool × Bool) : ℝ := Z9b_pv (Z9b_γ d F) I.2.2 / (2 * d)

/-- `x ↦ a_β Y(x) + σ √d X e_k`. -/
def Z9b_T (I : Fin d × Bool × Bool) (x : Vec d) : Vec d :=
  Z9b_av (Z9b_γ d F) I.2.2 • Z9b_Y d F x + Z9b_sg I.2.1 • Z9b_V d X I.1

/-- `ν = (w³/s) F`. -/
def Z9b_ν : Measure (Vec d) := F.withDensity fun x => ENNReal.ofReal (Z9b_ρ d F x)

/-- the replacement law `G`. -/
def Z9b_G : Measure (Vec d) := Z9b_mix (Z9b_ν d F) (Z9b_wt d F) (Z9b_T d F X)

variable {d F X}

theorem Z9b_sum_I (g : Fin d × Bool × Bool → ℝ) :
    ∑ I, g I = ∑ k, ((g (k, true, true) + g (k, true, false)) +
      (g (k, false, true) + g (k, false, false))) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]

theorem Z9b_ρ_meas : Measurable (Z9b_ρ d F) := (Z9b_w_meas.pow_const 3).div_const _

theorem Z9b_ρ_nonneg (hd : 1 ≤ d) (hF : StdSummand d 1 F) (x : Vec d) : 0 ≤ Z9b_ρ d F x :=
  div_nonneg (pow_nonneg (by linarith [Z9b_w_ge hd x]) 3) (by linarith [Z9b_s_ge hd hF])

theorem Z9b_ρ_int (hd : 1 ≤ d) (hF : StdSummand d 1 F) : Integrable (Z9b_ρ d F) F :=
  (Z9b_w3_int hd hF).div_const _

theorem Z9b_ρ_integral (hd : 1 ≤ d) (hF : StdSummand d 1 F) : ∫ x, Z9b_ρ d F x ∂F = 1 := by
  unfold Z9b_ρ; rw [integral_div]
  exact div_self (by linarith [Z9b_s_ge hd hF] : (0:ℝ) < Z9b_s d F).ne'

theorem Z9b_ν_prob (hd : 1 ≤ d) (hF : StdSummand d 1 F) : IsProbabilityMeasure (Z9b_ν d F) := by
  haveI := hF.1.2.1
  constructor
  rw [Z9b_ν, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (Z9b_ρ_int hd hF)
      (Eventually.of_forall (Z9b_ρ_nonneg hd hF)),
    Z9b_ρ_integral hd hF, ENNReal.ofReal_one]

theorem Z9b_Y_meas : Measurable (Z9b_Y d F) :=
  (measurable_const.div Z9b_w_meas).smul measurable_id

theorem Z9b_T_meas (I : Fin d × Bool × Bool) : Measurable (Z9b_T d F X I) := by
  show Measurable (fun x => Z9b_av (Z9b_γ d F) I.2.2 • Z9b_Y d F x + Z9b_sg I.2.1 • Z9b_V d X I.1)
  exact ((measurable_const (a := Z9b_av (Z9b_γ d F) I.2.2)).smul
    (Z9b_Y_meas (d := d) (F := F))).add measurable_const

theorem Z9b_wt_nonneg (hd : 1 ≤ d) (I : Fin d × Bool × Bool) : 0 ≤ Z9b_wt d F I :=
  div_nonneg (Z9b_pv_nonneg (Z9b_γ_pos hd) _) (by have := Z9b_d_pos hd; positivity)

theorem Z9b_wt_sum (hd : 1 ≤ d) : ∑ I, Z9b_wt d F I = 1 := by
  rw [Z9b_sum_I]
  simp only [Z9b_wt]
  have h0 := (Z9b_yur (Z9b_γ_pos (F := F) hd)).1
  have hd0 := Z9b_d_pos hd
  have e : ∀ a b : ℝ, (a / (2 * d) + b / (2 * d)) + (a / (2 * d) + b / (2 * d)) = (a + b) / d := by
    intro a b; ring
  simp only [e, h0]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem Z9b_Y_norm (hd : 1 ≤ d) (hF : StdSummand d 1 F) (x : Vec d) :
    ‖Z9b_Y d F x‖ ≤ Z9b_c d F * Z9b_R d := by
  have hc1 := Z9b_c_ge hd hF
  have hR := Z9b_R_ge hd
  have hw := Z9b_w_ge hd x
  rw [Z9b_Y, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by linarith) (by linarith))]
  by_cases h : ‖x‖ ≤ Z9b_R d
  · rw [Z9b_w, if_pos h, div_one]; exact mul_le_mul_of_nonneg_left h (by linarith)
  · rw [Z9b_w, if_neg h]
    push_neg at h
    have hx0 : 0 < ‖x‖ := by linarith
    have hd1 := Z9b_d_one hd
    have hd0 := Z9b_d_pos hd
    have e : Z9b_c d F / (d * ‖x‖ / Z9b_R d) * ‖x‖ = Z9b_c d F * Z9b_R d / d := by
      have := hx0.ne'
      have := hd0.ne'
      have : Z9b_R d ≠ 0 := by linarith
      field_simp
    rw [e]
    exact div_le_self (by positivity) hd1

theorem Z9b_V_sq (hX : X.transpose = X ∧ X * X = Z9b_S d F) (k : Fin d) :
    enorm2 (Z9b_V d X k) ^ 2 = d * Z9b_S d F k k := by
  rw [Z6b_enorm2_sq, ← hX.2, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs : X k i = X i k := by
    have := congrFun (congrFun hX.1 i) k
    rwa [Matrix.transpose_apply] at this
  simp only [Z9b_V, Pi.smul_apply, smul_eq_mul]
  rw [hs, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  ring

theorem Z9b_V_le (hd : 1 ≤ d) (hF : StdSummand d 1 F) (hX : X.transpose = X ∧ X * X = Z9b_S d F)
    (k : Fin d) : enorm2 (Z9b_V d X k) ≤ 3 := by
  have h := Z9b_V_sq hX k
  have hS := Z9b_S_diag hd hF k
  have hd0 := Z9b_d_pos hd
  have h5 : (d : ℝ) * Z9b_S d F k k ≤ 5 := by
    calc (d : ℝ) * Z9b_S d F k k ≤ d * (5 / d) := mul_le_mul_of_nonneg_left hS hd0.le
      _ = 5 := by field_simp
  have h0 := ClassA_enorm2_nonneg (Z9b_V d X k)
  nlinarith

theorem Z9b_VV (hX : X.transpose = X ∧ X * X = Z9b_S d F) (i j : Fin d) :
    ∑ k, Z9b_V d X k i * Z9b_V d X k j = d * Z9b_S d F i j := by
  rw [← hX.2, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hs : X k j = X j k := by
    have := congrFun (congrFun hX.1 j) k
    rwa [Matrix.transpose_apply] at this
  simp only [Z9b_V, Pi.smul_apply, smul_eq_mul]
  rw [hs]
  have := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) d)
  linear_combination (X i k * X j k) * this

theorem Z9b_T_norm (hd : 1 ≤ d) (hF : StdSummand d 1 F) (hX : X.transpose = X ∧ X * X = Z9b_S d F)
    (I : Fin d × Bool × Bool) (x : Vec d) : ‖Z9b_T d F X I x‖ ≤ 15 * Z9b_R d := by
  rcases I with ⟨k, σ, β⟩
  have hY := Z9b_Y_norm hd hF x
  have hc := Z9b_c_le hd hF
  have hR := Z9b_R_ge hd
  have hA := Z9b_av_abs (Z9b_γ_ge hd hF) (Z9b_γ_lt hd).le β
  have hV := (Z9b_norm_le_enorm2 _).trans (Z9b_V_le hd hF hX k)
  have hY2 : ‖Z9b_Y d F x‖ ≤ 2 * Z9b_R d :=
    hY.trans (mul_le_mul_of_nonneg_right hc (by linarith))
  simp only [Z9b_T]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Z9b_sg_abs, one_mul]
  have := mul_le_mul hA hY2 (norm_nonneg _) (by norm_num)
  linarith

theorem Z9b_G_prob (hd : 1 ≤ d) (hF : StdSummand d 1 F) : IsProbabilityMeasure (Z9b_G d F X) := by
  haveI := Z9b_ν_prob hd hF
  exact Z9b_mix_prob _ _ (Z9b_wt_nonneg hd) (Z9b_wt_sum hd) (fun I => Z9b_T_meas I)

theorem Z9b_G_int (hd : 1 ≤ d) (hF : StdSummand d 1 F) (hX : X.transpose = X ∧ X * X = Z9b_S d F)
    {f : Vec d → ℝ} (hf : Continuous f) :
    ∫ y, f y ∂(Z9b_G d F X) =
      ∫ x, Z9b_ρ d F x * ∑ I, Z9b_wt d F I * f (Z9b_T d F X I x) ∂F := by
  haveI := Z9b_ν_prob hd hF
  rw [Z9b_G, Z9b_mix_int _ _ (Z9b_wt_nonneg hd) (fun I => Z9b_T_meas I)
    (Z9b_T_norm hd hF hX) hf, Z9b_ν, Z9b_wd_int F Z9b_ρ_meas (Z9b_ρ_nonneg hd hF)]

theorem Z9b_G_ae (hd : 1 ≤ d) (hF : StdSummand d 1 F) (hX : X.transpose = X ∧ X * X = Z9b_S d F) :
    ∀ᵐ y ∂(Z9b_G d F X), ‖y‖ ≤ 600 * (1 + Real.log d) := by
  refine Z9b_mix_ae _ _ (fun I => Z9b_T_meas I)
    (measurableSet_le continuous_norm.measurable measurable_const) fun I x => ?_
  have := Z9b_T_norm hd hF hX I x
  unfold Z9b_R at this
  show ‖Z9b_T d F X I x‖ ≤ 600 * (1 + Real.log d)
  linarith

theorem Z9b_G_ae2 (hd : 1 ≤ d) (hF : StdSummand d 1 F) (hX : X.transpose = X ∧ X * X = Z9b_S d F) :
    ∀ᵐ y ∂(Z9b_G d F X), enorm2 y ≤ Real.sqrt d * (15 * Z9b_R d) :=
  Z9b_mix_ae _ _ (fun I => Z9b_T_meas I)
    (measurableSet_le ClassA_enorm2_cont.measurable measurable_const) fun I x =>
      (Z9b_enorm2_le _).trans (mul_le_mul_of_nonneg_left (Z9b_T_norm hd hF hX I x)
        (Real.sqrt_nonneg _))

/-! ### moments -/

theorem Z9b_ρYY (hd : 1 ≤ d) (hF : StdSummand d 1 F) (x : Vec d) (i j : Fin d) :
    Z9b_ρ d F x * (Z9b_Y d F x i * Z9b_Y d F x j) = Z9b_w d x * (x i * x j) / Z9b_c d F := by
  have hw : Z9b_w d x ≠ 0 := (by linarith [Z9b_w_ge hd x] : (0:ℝ) < Z9b_w d x).ne'
  have hc : Z9b_c d F ≠ 0 := (by linarith [Z9b_c_ge hd hF] : (0:ℝ) < Z9b_c d F).ne'
  simp only [Z9b_ρ, Z9b_Y, Pi.smul_apply, smul_eq_mul]
  rw [← Z9b_c_cube hd hF]
  field_simp

theorem Z9b_ρYYY (hd : 1 ≤ d) (hF : StdSummand d 1 F) (x : Vec d) (i j l : Fin d) :
    Z9b_ρ d F x * (Z9b_Y d F x i * Z9b_Y d F x j * Z9b_Y d F x l) = x i * x j * x l := by
  have hw : Z9b_w d x ≠ 0 := (by linarith [Z9b_w_ge hd x] : (0:ℝ) < Z9b_w d x).ne'
  have hc : Z9b_c d F ≠ 0 := (by linarith [Z9b_c_ge hd hF] : (0:ℝ) < Z9b_c d F).ne'
  simp only [Z9b_ρ, Z9b_Y, Pi.smul_apply, smul_eq_mul]
  rw [← Z9b_c_cube hd hF]
  field_simp

theorem Z9b_G_mean (hd : 1 ≤ d) (hF : StdSummand d 1 F) (hX : X.transpose = X ∧ X * X = Z9b_S d F)
    (i : Fin d) : ∫ y, y i ∂(Z9b_G d F X) = 0 := by
  rw [Z9b_G_int hd hF hX (continuous_apply i)]
  have h1 := (Z9b_yur (Z9b_γ_pos (F := F) hd)).2.1
  have : ∀ x, Z9b_ρ d F x * ∑ I, Z9b_wt d F I * (Z9b_T d F X I x) i = 0 := by
    intro x
    rw [Z9b_sum_I]
    simp only [Z9b_wt, Z9b_T, Z9b_sg, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_zero, mul_zero]
    intro k _
    linear_combination (Z9b_Y d F x i / d) * h1
  simp [this]

theorem Z9b_G_cov (hd : 1 ≤ d) (hF : StdSummand d 1 F) (hX : X.transpose = X ∧ X * X = Z9b_S d F)
    (i j : Fin d) : ∫ y, y i * y j ∂(Z9b_G d F X) = if i = j then 1 else 0 := by
  rw [Z9b_G_int hd hF hX (f := fun y => y i * y j) (by fun_prop)]
  obtain ⟨h0, h1, h2, h3⟩ := Z9b_yur (Z9b_γ_pos (F := F) hd)
  have hd0 := Z9b_d_pos hd
  have hpt : ∀ x, ∑ I, Z9b_wt d F I * ((Z9b_T d F X I x) i * (Z9b_T d F X I x) j) =
      Z9b_γ d F * (Z9b_Y d F x i * Z9b_Y d F x j) + Z9b_S d F i j := by
    intro x
    rw [Z9b_sum_I]
    simp only [Z9b_wt, Z9b_T, Z9b_sg, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine (Finset.sum_congr rfl (g := fun k : Fin d =>
      (Z9b_γ d F * (Z9b_Y d F x i * Z9b_Y d F x j) + Z9b_V d X k i * Z9b_V d X k j) / d)
      fun k _ => ?_).trans ?_
    · linear_combination (Z9b_Y d F x i * Z9b_Y d F x j / d) * h2 +
        (Z9b_V d X k i * Z9b_V d X k j / d) * h0
    · rw [← Finset.sum_div, Finset.sum_add_distrib, Z9b_VV hX i j, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_eq_iff hd0.ne']
      ring
  have hρYY := Z9b_ρYY hd hF
  calc ∫ x, Z9b_ρ d F x * ∑ I, Z9b_wt d F I * ((Z9b_T d F X I x) i * (Z9b_T d F X I x) j) ∂F
      = ∫ x, (Z9b_γ d F / Z9b_c d F * (Z9b_w d x * (x i * x j)) +
          Z9b_S d F i j * Z9b_ρ d F x) ∂F := by
        congr 1; funext x
        rw [hpt x]
        have := hρYY x i j
        linear_combination Z9b_γ d F * this
    _ = Z9b_γ d F / Z9b_c d F * Z9b_M d F i j + Z9b_S d F i j := by
        rw [integral_add ((Z9b_wxx_int hd hF i j).const_mul _) ((Z9b_ρ_int hd hF).const_mul _),
          integral_const_mul, integral_const_mul, Z9b_ρ_integral hd hF, mul_one]
        rfl
    _ = if i = j then 1 else 0 := by
        simp only [Z9b_S, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
        ring

theorem Z9b_G_third (hd : 1 ≤ d) (hF : StdSummand d 1 F)
    (hX : X.transpose = X ∧ X * X = Z9b_S d F) (i j l : Fin d) :
    ∫ y, y i * y j * y l ∂(Z9b_G d F X) = ∫ x, x i * x j * x l ∂F := by
  rw [Z9b_G_int hd hF hX (f := fun y => y i * y j * y l) (by fun_prop)]
  obtain ⟨h0, h1, h2, h3⟩ := Z9b_yur (Z9b_γ_pos (F := F) hd)
  have hd0 := Z9b_d_pos hd
  congr 1; funext x
  have hpt : ∑ I, Z9b_wt d F I *
      ((Z9b_T d F X I x) i * (Z9b_T d F X I x) j * (Z9b_T d F X I x) l) =
      Z9b_Y d F x i * Z9b_Y d F x j * Z9b_Y d F x l := by
    rw [Z9b_sum_I]
    simp only [Z9b_wt, Z9b_T, Z9b_sg, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine (Finset.sum_congr rfl (g := fun _ : Fin d =>
      Z9b_Y d F x i * Z9b_Y d F x j * Z9b_Y d F x l / d) fun k _ => ?_).trans ?_
    · linear_combination (Z9b_Y d F x i * Z9b_Y d F x j * Z9b_Y d F x l / d) * h3 +
        ((Z9b_Y d F x i * Z9b_V d X k j * Z9b_V d X k l +
          Z9b_V d X k i * Z9b_Y d F x j * Z9b_V d X k l +
          Z9b_V d X k i * Z9b_V d X k j * Z9b_Y d F x l) / d) * h1
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
  rw [hpt]
  exact Z9b_ρYYY hd hF x i j l

/-! ### exponential moments -/

theorem Z9b_T_dot (hd : 1 ≤ d) (hF : StdSummand d 1 F) (hX : X.transpose = X ∧ X * X = Z9b_S d F)
    (t : Vec d) (ht : enorm2 t ≤ 1) (I : Fin d × Bool × Bool) (x : Vec d) :
    |dot t (Z9b_T d F X I x)| ≤ 6 * |dot t (Z9b_Y d F x)| + 3 := by
  rcases I with ⟨k, σ, β⟩
  simp only [Z9b_T]
  rw [ClassA_dot_add_right, Z6b_dot_smul_right, Z6b_dot_smul_right]
  have hA := Z9b_av_abs (Z9b_γ_ge hd hF) (Z9b_γ_lt hd).le β
  have hV : |dot t (Z9b_V d X k)| ≤ 3 := by
    refine (ZL_dot_abs t _).trans ?_
    have := Z9b_V_le hd hF hX k
    have := ClassA_enorm2_nonneg (Z9b_V d X k)
    have := ClassA_enorm2_nonneg t
    nlinarith
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, Z9b_sg_abs, one_mul]
  have := mul_le_mul_of_nonneg_right hA (abs_nonneg (dot t (Z9b_Y d F x)))
  linarith

theorem Z9b_ρexp (hd : 1 ≤ d) (hF : StdSummand d 1 F) (t : Vec d) (ht : enorm2 t ≤ 1)
    (x : Vec d) :
    Z9b_ρ d F x * Real.exp (|dot t (Z9b_Y d F x)| / 4) ≤
      Real.exp (1 / 2 * |dot t x|) + Real.exp 40 * Z9b_w d x ^ 3 := by
  have hs1 := Z9b_s_ge hd hF
  have hc1 := Z9b_c_ge hd hF
  have hc2 := Z9b_c_le hd hF
  have hw := Z9b_w_ge hd x
  have hE40 : 0 ≤ Real.exp 40 * Z9b_w d x ^ 3 :=
    mul_nonneg (Real.exp_pos _).le (pow_nonneg (by linarith) 3)
  have hEx := Real.exp_pos (1 / 2 * |dot t x|)
  by_cases h : ‖x‖ ≤ Z9b_R d
  · have hw1 : Z9b_w d x = 1 := if_pos h
    have hρ1 : Z9b_ρ d F x ≤ 1 := by
      rw [Z9b_ρ, hw1, one_pow]; exact (div_le_one (by linarith)).2 hs1
    have hY : Z9b_Y d F x = Z9b_c d F • x := by rw [Z9b_Y, hw1, div_one]
    have h2 : Real.exp (|dot t (Z9b_Y d F x)| / 4) ≤ Real.exp (1 / 2 * |dot t x|) := by
      rw [hY, Z6b_dot_smul_right, abs_mul, abs_of_pos (by linarith : (0:ℝ) < Z9b_c d F)]
      apply Real.exp_le_exp.2
      have := abs_nonneg (dot t x)
      nlinarith
    calc Z9b_ρ d F x * Real.exp (|dot t (Z9b_Y d F x)| / 4) ≤
          1 * Real.exp (1 / 2 * |dot t x|) :=
          mul_le_mul hρ1 h2 (Real.exp_pos _).le zero_le_one
      _ ≤ _ := by linarith
  · have hw' : Z9b_w d x = d * ‖x‖ / Z9b_R d := if_neg h
    push_neg at h
    have hR := Z9b_R_ge hd
    have hRle := Z9b_R_le hd
    have hx0 : 0 < ‖x‖ := by linarith
    have hd0 := Z9b_d_pos hd
    have hsd := Real.sqrt_pos.2 hd0
    have hsd2 := Real.mul_self_sqrt hd0.le
    have hρw : Z9b_ρ d F x ≤ Z9b_w d x ^ 3 := div_le_self (pow_nonneg (by linarith) 3) hs1
    have hcw : 0 < Z9b_c d F / Z9b_w d x := div_pos (by linarith) (by linarith)
    have hYe : |dot t (Z9b_Y d F x)| ≤ 160 := by
      refine (ZL_dot_abs t _).trans ?_
      have hYn : enorm2 (Z9b_Y d F x) ≤ Z9b_c d F / Z9b_w d x * (Real.sqrt d * ‖x‖) := by
        rw [Z9b_Y, ClassA_enorm2_smul, abs_of_pos hcw]
        exact mul_le_mul_of_nonneg_left (Z9b_enorm2_le x) hcw.le
      have he : Z9b_c d F / Z9b_w d x * (Real.sqrt d * ‖x‖) =
          Z9b_c d F * Z9b_R d * Real.sqrt d / d := by
        have := hx0.ne'
        have := hd0.ne'
        have : Z9b_R d ≠ 0 := by linarith
        rw [hw']
        field_simp
      have hb : Z9b_c d F * Z9b_R d * Real.sqrt d / d ≤ 160 := by
        rw [div_le_iff₀ hd0]
        have h1 : Z9b_c d F * Z9b_R d * Real.sqrt d ≤ 2 * (80 * Real.sqrt d) * Real.sqrt d := by
          apply mul_le_mul_of_nonneg_right _ hsd.le
          exact mul_le_mul hc2 hRle (by linarith) (by norm_num)
        have e2 : 2 * (80 * Real.sqrt d) * Real.sqrt d = 160 * d := by linear_combination 160 * hsd2
        linarith
      have h0 := ClassA_enorm2_nonneg (Z9b_Y d F x)
      calc enorm2 t * enorm2 (Z9b_Y d F x) ≤ 1 * enorm2 (Z9b_Y d F x) :=
            mul_le_mul_of_nonneg_right ht h0
        _ ≤ 160 := by rw [one_mul]; linarith
    have h2 : Real.exp (|dot t (Z9b_Y d F x)| / 4) ≤ Real.exp 40 :=
      Real.exp_le_exp.2 (by linarith)
    calc Z9b_ρ d F x * Real.exp (|dot t (Z9b_Y d F x)| / 4) ≤ Z9b_w d x ^ 3 * Real.exp 40 :=
          mul_le_mul hρw h2 (Real.exp_pos _).le (pow_nonneg (by linarith) 3)
      _ ≤ _ := by linarith

theorem Z9b_G_exp (hd : 1 ≤ d) (hF : StdSummand d 1 F) (hX : X.transpose = X ∧ X * X = Z9b_S d F)
    (t : Vec d) (ht : enorm2 t ≤ 1) :
    ∫ y, Real.exp (1 / 24 * |dot t y|) ∂(Z9b_G d F X) ≤ 3 * (6 + 2 * Real.exp 40) := by
  rw [Z9b_G_int hd hF hX (f := fun y => Real.exp (1 / 24 * |dot t y|))
    (Real.continuous_exp.comp (continuous_const.mul (ClassA_dot_cont t).abs))]
  haveI := hF.1.2.1
  have hpt : ∀ x, Z9b_ρ d F x * ∑ I, Z9b_wt d F I * Real.exp (1 / 24 * |dot t (Z9b_T d F X I x)|) ≤
      Real.exp (1 / 8) * (Real.exp (1 / 2 * |dot t x|) + Real.exp 40 * Z9b_w d x ^ 3) := by
    intro x
    have hsum : ∑ I, Z9b_wt d F I * Real.exp (1 / 24 * |dot t (Z9b_T d F X I x)|) ≤
        Real.exp (1 / 24 * (6 * |dot t (Z9b_Y d F x)| + 3)) := by
      calc ∑ I, Z9b_wt d F I * Real.exp (1 / 24 * |dot t (Z9b_T d F X I x)|) ≤
            ∑ I, Z9b_wt d F I * Real.exp (1 / 24 * (6 * |dot t (Z9b_Y d F x)| + 3)) :=
            Finset.sum_le_sum fun I _ => mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.2 (by have := Z9b_T_dot hd hF hX t ht I x; linarith))
              (Z9b_wt_nonneg hd I)
        _ = _ := by rw [← Finset.sum_mul, Z9b_wt_sum hd, one_mul]
    have e : Real.exp (1 / 24 * (6 * |dot t (Z9b_Y d F x)| + 3)) =
        Real.exp (1 / 8) * Real.exp (|dot t (Z9b_Y d F x)| / 4) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Z9b_ρ d F x * ∑ I, Z9b_wt d F I * Real.exp (1 / 24 * |dot t (Z9b_T d F X I x)|) ≤
          Z9b_ρ d F x * Real.exp (1 / 24 * (6 * |dot t (Z9b_Y d F x)| + 3)) :=
          mul_le_mul_of_nonneg_left hsum (Z9b_ρ_nonneg hd hF x)
      _ = Real.exp (1 / 8) * (Z9b_ρ d F x * Real.exp (|dot t (Z9b_Y d F x)| / 4)) := by
          rw [e]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Z9b_ρexp hd hF t ht x) (Real.exp_pos _).le
  obtain ⟨i1, b1⟩ := Z9b_F_expabs hF t ht (b := 1 / 2) (by norm_num) (by norm_num)
  have i2 := Z9b_w3_int hd hF
  have hint : Integrable (fun x => Real.exp (1 / 8) *
      (Real.exp (1 / 2 * |dot t x|) + Real.exp 40 * Z9b_w d x ^ 3)) F :=
    (i1.add (i2.const_mul (Real.exp 40))).const_mul (Real.exp (1 / 8))
  have hle := integral_mono_of_nonneg (Eventually.of_forall fun x => mul_nonneg
    (Z9b_ρ_nonneg hd hF x) (Finset.sum_nonneg fun I _ => mul_nonneg (Z9b_wt_nonneg hd I)
      (Real.exp_pos _).le)) hint (Eventually.of_forall hpt)
  refine hle.trans ?_
  rw [integral_const_mul, integral_add i1 (i2.const_mul _), integral_const_mul]
  have hs2 : ∫ x, Z9b_w d x ^ 3 ∂F ≤ 1 + 1 / d := Z9b_s_le hd hF
  have hu1 : 1 / (d : ℝ) ≤ 1 := by rw [div_le_one (Z9b_d_pos hd)]; exact Z9b_d_one hd
  have hs0 : 0 ≤ ∫ x, Z9b_w d x ^ 3 ∂F := le_trans zero_le_one (Z9b_s_ge hd hF)
  have hI0 : 0 ≤ ∫ x, Real.exp (1 / 2 * |dot t x|) ∂F :=
    integral_nonneg fun x => (Real.exp_pos _).le
  have h8 : Real.exp (1 / 8) ≤ 3 := by
    have := Real.exp_one_lt_d9
    have := Real.exp_le_exp.2 (show (1 / 8 : ℝ) ≤ 1 by norm_num)
    linarith
  have hE := Real.exp_pos 40
  have hin : ∫ x, Real.exp (1 / 2 * |dot t x|) ∂F + Real.exp 40 * ∫ x, Z9b_w d x ^ 3 ∂F ≤
      6 + 2 * Real.exp 40 := by nlinarith
  exact mul_le_mul h8 hin (by positivity) (by norm_num)

end GDef

/-! ## Lemma 9.2 -/

/-- **Lemma 9.2** (p. 102), (9.13)–(9.14): a bounded (max norm `≤ c₆₉ (1 + log d)`)
replacement `η` with the same moments of orders 1–3 and `L(η) ∈ A_d(c₇₀)`.

FAITHFULNESS NOTE: `1 ≤ d` added; `SameMom123 F G` encodes `Eη = 0`, `cov η = I` and (9.14). -/
theorem _root_.Zaitsev.lemma_9_2 :
    ∃ c₆₉ c₇₀ : ℝ, 1 ≤ c₆₉ ∧ 1 ≤ c₇₀ ∧
      ∀ (d : ℕ) (F : Measure (Vec d)), 1 ≤ d → StdSummand d 1 F →
        ∃ G : Measure (Vec d), IsProbabilityMeasure G ∧ SameMom123 F G ∧
          (∀ᵐ x ∂G, ‖x‖ ≤ c₆₉ * (1 + Real.log d)) ∧ ClassA d c₇₀ G := by
  set K : ℝ := 3 * (6 + 2 * Real.exp 40) with hK
  have hK1 : 1 ≤ K := by have := Real.exp_pos 40; rw [hK]; linarith
  refine ⟨600, max (16 * (16 * K / (1 / 24))) (48 * (16 * K / (1 / 24)) ^ 3), by norm_num,
    le_trans (by rw [show 16 * (16 * K / (1 / 24)) = 6144 * K by ring]; linarith)
      (le_max_left _ _), fun d F hd hF => ?_⟩
  obtain ⟨X, hXt, hXX⟩ := ClassA_psd_factor (Z9b_S d F) (Z9b_S_psd hd hF)
  have hX : X.transpose = X ∧ X * X = Z9b_S d F := ⟨hXt, hXX⟩
  haveI hG := Z9b_G_prob (X := X) hd hF
  haveI := hF.1.2.1
  have hb := Z9b_G_ae hd hF hX
  refine ⟨Z9b_G d F X, hG, ⟨Z9b_F_pow3 hd hF, ?_, ?_, ?_, ?_⟩, hb, ?_⟩
  · refine Integrable.of_bound (continuous_norm.pow 3).aestronglyMeasurable
      ((600 * (1 + Real.log d)) ^ 3) (hb.mono fun x hx => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg x) 3)]
    exact pow_le_pow_left₀ (norm_nonneg x) hx 3
  · intro i; rw [hF.2.1 i, Z9b_G_mean hd hF hX i]
  · intro i j; rw [hF.2.2 i j, Z9b_G_cov hd hF hX i j]
  · intro i j l; rw [Z9b_G_third hd hF hX i j l]
  · exact Z9b_crit (Z9b_G_ae2 hd hF hX) (fun i => Z9b_G_mean hd hF hX i)
      (fun i j => Z9b_G_cov hd hF hX i j) (by norm_num) hK1 (fun t ht => Z9b_G_exp hd hF hX t ht)

end Zaitsev.Proved
