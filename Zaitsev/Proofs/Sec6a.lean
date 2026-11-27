import Zaitsev.Imported

/-!
# Zaitsev (1998), Section 6 (part a): the fixed law `H` and Lemma 6.2

* `Z6a_smoothH_nonempty`: a law `H` as in `SmoothH` exists.
* `lemma_6_2`: Lemma 6.2, (6.2)–(6.7), `Zaitsev.lemma_6_2`.

Helper lemmas are prefixed `Z6a_`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

namespace Zaitsev.Proved

/-! ## Existence of the fixed law `H` -/

/-- the bump function used to build `H`. -/
def Z6a_bump : ContDiffBump (0 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

/-- the normalised bump `ψ` (support `(-1/4, 1/4)`, integral `1`). -/
def Z6a_psi : ℝ → ℝ := Z6a_bump.normed volume

theorem Z6a_psi_zero {x : ℝ} (hx : 1 / 4 ≤ |x|) : Z6a_psi x = 0 := by
  by_contra h
  have : x ∈ Function.support Z6a_psi := h
  rw [Z6a_psi, ContDiffBump.support_normed_eq] at this
  simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at this
  exact absurd hx (not_le.2 (by simpa [Z6a_bump] using this))

theorem Z6a_psi_cont : Continuous Z6a_psi := ContDiffBump.continuous_normed _

theorem Z6a_psi_hcs : HasCompactSupport Z6a_psi := ContDiffBump.hasCompactSupport_normed _

/-- the variance of `ψ`. -/
def Z6a_vpsi : ℝ := ∫ x, x ^ 2 * Z6a_psi x

theorem Z6a_int_poly (k : ℕ) : Integrable (fun x : ℝ => x ^ k * Z6a_psi x) :=
  (continuous_pow k |>.mul Z6a_psi_cont).integrable_of_hasCompactSupport Z6a_psi_hcs.mul_left

theorem Z6a_vpsi_nonneg : 0 ≤ Z6a_vpsi :=
  integral_nonneg fun x => mul_nonneg (sq_nonneg x) (ContDiffBump.nonneg_normed _ x)

theorem Z6a_vpsi_le : Z6a_vpsi ≤ 1 / 16 := by
  have h1 : ∫ x, (1 / 16 : ℝ) * Z6a_psi x = 1 / 16 := by
    rw [integral_const_mul, Z6a_psi, ContDiffBump.integral_normed, mul_one]
  rw [Z6a_vpsi, ← h1]
  refine integral_mono (Z6a_int_poly 2) (Z6a_bump.integrable_normed.const_mul _) fun x => ?_
  by_cases hx : 1 / 4 ≤ |x|
  · simp [Z6a_psi_zero hx]
  · push Not at hx
    have : x ^ 2 ≤ 1 / 16 := by
      have := sq_abs x ▸ pow_le_pow_left₀ (abs_nonneg x) hx.le 2
      nlinarith
    exact mul_le_mul_of_nonneg_right this (ContDiffBump.nonneg_normed _ x)

/-- the shift `s = √(1/2 - var ψ)`. -/
def Z6a_s : ℝ := Real.sqrt (1 / 2 - Z6a_vpsi)

theorem Z6a_s_sq : Z6a_s ^ 2 = 1 / 2 - Z6a_vpsi :=
  Real.sq_sqrt (by linarith [Z6a_vpsi_le])

theorem Z6a_s_nonneg : 0 ≤ Z6a_s := Real.sqrt_nonneg _

theorem Z6a_s_le : Z6a_s ≤ 3 / 4 := by
  have := Z6a_s_sq; nlinarith [Z6a_vpsi_nonneg, Z6a_s_nonneg]

/-- the density `w(x) = (ψ(x - s) + ψ(x + s)) / 2`. -/
def Z6a_w (x : ℝ) : ℝ := (Z6a_psi (x - Z6a_s) + Z6a_psi (x + Z6a_s)) / 2

theorem Z6a_shift_int (k : ℕ) (c : ℝ) :
    ∫ x, x ^ k * Z6a_psi (x - c) = ∫ y, (y + c) ^ k * Z6a_psi y := by
  have := integral_sub_right_eq_self (μ := volume) (fun y : ℝ => (y + c) ^ k * Z6a_psi y) c
  simpa using this

theorem Z6a_shift_integrable (k : ℕ) (c : ℝ) :
    Integrable (fun x : ℝ => x ^ k * Z6a_psi (x - c)) := by
  have h := (Z6a_int_poly 0).add ((Z6a_int_poly 1).const_mul c)
  have h2 := ((Z6a_int_poly 0).add ((Z6a_int_poly 1).const_mul c))
  refine (Continuous.integrable_of_hasCompactSupport ?_ ?_)
  · exact (continuous_pow k).mul (Z6a_psi_cont.comp (continuous_id.sub continuous_const))
  · exact (Z6a_psi_hcs.comp_homeomorph (Homeomorph.subRight c)).mul_left

theorem Z6a_quad (c : ℝ) :
    ∫ y, (y + c) ^ 2 * Z6a_psi y = Z6a_vpsi + 2 * c * (∫ y, y ^ 1 * Z6a_psi y) +
      c ^ 2 * ∫ y, Z6a_psi y := by
  calc ∫ y, (y + c) ^ 2 * Z6a_psi y
      = ∫ y, ((y ^ 2 * Z6a_psi y + (2 * c) * (y ^ 1 * Z6a_psi y)) + c ^ 2 * Z6a_psi y) := by
        congr 1; funext y; ring
    _ = _ := by
        have i1 : Integrable (fun y : ℝ => y ^ 2 * Z6a_psi y + (2 * c) * (y ^ 1 * Z6a_psi y)) :=
          (Z6a_int_poly 2).add ((Z6a_int_poly 1).const_mul _)
        have i2 : Integrable (fun y : ℝ => c ^ 2 * Z6a_psi y) :=
          Z6a_bump.integrable_normed.const_mul _
        have i3 : Integrable (fun y : ℝ => (2 * c) * (y ^ 1 * Z6a_psi y)) :=
          (Z6a_int_poly 1).const_mul _
        rw [integral_add i1 i2, integral_add (Z6a_int_poly 2) i3,
          integral_const_mul, integral_const_mul, Z6a_vpsi]

theorem Z6a_smoothH_exists : ∃ _H : SmoothH, True := by
  have hψ1 : ∫ x, Z6a_psi x = 1 := ContDiffBump.integral_normed _
  have hI0 : Integrable Z6a_psi := Z6a_bump.integrable_normed
  refine ⟨⟨Z6a_w, ?_, ?_, ?_, ?_, ?_, ?_⟩, trivial⟩
  · have h : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Z6a_psi := ContDiffBump.contDiff_normed _
    unfold Z6a_w
    exact ((h.comp (contDiff_id.sub contDiff_const)).add
      (h.comp (contDiff_id.add contDiff_const))).div_const _
  · intro x
    unfold Z6a_w
    have := ContDiffBump.nonneg_normed Z6a_bump (μ := volume) (x - Z6a_s)
    have := ContDiffBump.nonneg_normed Z6a_bump (μ := volume) (x + Z6a_s)
    simp only [Z6a_psi] at *
    positivity
  · intro x hx
    unfold Z6a_w
    have hs := Z6a_s_le
    have hs0 := Z6a_s_nonneg
    rw [Z6a_psi_zero, Z6a_psi_zero]
    · norm_num
    · have := abs_sub_abs_le_abs_sub x (-Z6a_s)
      rw [abs_neg, abs_of_nonneg hs0, sub_neg_eq_add] at this
      linarith
    · have := abs_sub_abs_le_abs_sub x Z6a_s
      rw [abs_of_nonneg hs0] at this
      linarith
  · intro x
    unfold Z6a_w
    have h1 : Z6a_psi (-x - Z6a_s) = Z6a_psi (x + Z6a_s) := by
      rw [show -x - Z6a_s = -(x + Z6a_s) by ring, Z6a_psi, ContDiffBump.normed_neg]
    have h2 : Z6a_psi (-x + Z6a_s) = Z6a_psi (x - Z6a_s) := by
      rw [show -x + Z6a_s = -(x - Z6a_s) by ring, Z6a_psi, ContDiffBump.normed_neg]
    rw [h1, h2, add_comm]
  · unfold Z6a_w
    have e1 := Z6a_shift_int 0 Z6a_s
    have e2 := Z6a_shift_int 0 (-Z6a_s)
    simp only [pow_zero, one_mul, sub_neg_eq_add] at e1 e2
    have i1 := Z6a_shift_integrable 0 Z6a_s
    have i2 := Z6a_shift_integrable 0 (-Z6a_s)
    simp only [pow_zero, one_mul, sub_neg_eq_add] at i1 i2
    rw [integral_div, integral_add i1 i2, e1, e2, hψ1]; norm_num
  · unfold Z6a_w
    have e1 := Z6a_shift_int 2 Z6a_s
    have e2 := Z6a_shift_int 2 (-Z6a_s)
    simp only [sub_neg_eq_add] at e1 e2
    have i1 := Z6a_shift_integrable 2 Z6a_s
    have i2 := Z6a_shift_integrable 2 (-Z6a_s)
    simp only [sub_neg_eq_add] at i1 i2
    have hsplit : ∀ x : ℝ, x ^ 2 * ((Z6a_psi (x - Z6a_s) + Z6a_psi (x + Z6a_s)) / 2) =
        (x ^ 2 * Z6a_psi (x - Z6a_s) + x ^ 2 * Z6a_psi (x + Z6a_s)) / 2 := fun x => by ring
    simp_rw [hsplit]
    rw [integral_div, integral_add i1 i2, e1, e2]
    rw [Z6a_quad, Z6a_quad, hψ1]
    have := Z6a_s_sq
    rw [neg_sq]
    linarith

theorem Z6a_smoothH_nonempty : Nonempty SmoothH :=
  let ⟨H, _⟩ := Z6a_smoothH_exists; ⟨H⟩

/-! ## Basic facts on a fixed `H` -/

section Basic

variable (H : SmoothH)

theorem Z6a_wcont : Continuous H.w := H.smooth.continuous

theorem Z6a_abs_le_of_ne {H : SmoothH} {x : ℝ} (hx : H.w x ≠ 0) : |x| ≤ 1 := by
  by_contra h; exact hx (H.support x (not_le.1 h))

theorem Z6a_cs_of_zero {E : Type*} [Zero E] (f : ℝ → E) (hf : ∀ x, 1 < |x| → f x = 0) :
    HasCompactSupport f := by
  refine HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun x hx => hf x ?_
  simp only [mem_Icc, not_and_or, not_le] at hx
  rcases hx with h | h
  · rw [abs_of_neg (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)]; exact h

theorem Z6a_hcs : HasCompactSupport H.w := Z6a_cs_of_zero _ H.support

theorem Z6a_int_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → E}
    (hg : Continuous g) : Integrable (fun x => H.w x • g x) :=
  ((Z6a_wcont H).smul hg).integrable_of_hasCompactSupport ((Z6a_hcs H).smul_right)

theorem Z6a_int_mul {g : ℝ → ℝ} (hg : Continuous g) : Integrable (fun x => H.w x * g x) :=
  Z6a_int_smul H hg

theorem Z6a_wint : Integrable H.w := by
  simpa using Z6a_int_mul H (g := fun _ => (1 : ℝ)) continuous_const

instance Z6a_law_prob : IsProbabilityMeasure H.law := ⟨by
  unfold SmoothH.law
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (Z6a_wint H) (ae_of_all _ H.nonneg), H.integral_one,
    ENNReal.ofReal_one]⟩

theorem Z6a_law_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ → E) :
    ∫ x, g x ∂H.law = ∫ x, H.w x • g x := by
  unfold SmoothH.law
  rw [integral_withDensity_eq_integral_toReal_smul (Z6a_wcont H).measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  congr 1; funext x; rw [ENNReal.toReal_ofReal (H.nonneg x)]

theorem Z6a_klaw1_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ → E) :
    ∫ x, g (x 0) ∂(Klaw H 1) = ∫ y, g y ∂H.law := by
  have := (measurePreserving_funUnique H.law (Fin 1)).integral_comp' g
  exact this

/-- normalising constant `Z(h) = ∫ w(x) e^{hx} dx`. -/
def Z6a_Z (h : ℝ) : ℝ := ∫ y, H.w y * Real.exp (h * y)

/-- unnormalised conjugate characteristic function. -/
def Z6a_F (h t : ℝ) : ℂ := ∫ y, ((H.w y * Real.exp (h * y) : ℝ) : ℂ) * Complex.exp (↑(t * y) * Complex.I)

theorem Z6a_Hh_eq (h t : ℝ) :
    charFunV (conj (Klaw H 1) (fun _ => h)) (fun _ => t) = Z6a_F H h t / (Z6a_Z H h : ℂ) := by
  simp only [charFunV, cLaplace, conj, dot, Fin.sum_univ_one]
  rw [integral_tilted]
  have hZ : ∫ x : Vec 1, Real.exp (h * x 0) ∂(Klaw H 1) = Z6a_Z H h := by
    rw [Z6a_klaw1_integral H (fun y => Real.exp (h * y)), Z6a_law_integral]; rfl
  rw [hZ]
  have h1 := Z6a_klaw1_integral H
    (fun y => (Real.exp (h * y) / Z6a_Z H h) • Complex.exp (Complex.I * ↑t * ↑y))
  rw [h1, Z6a_law_integral, Z6a_F, ← integral_div]
  congr 1; funext y
  rw [Complex.real_smul, Complex.real_smul]
  push_cast
  ring_nf

theorem Z6a_hy {H : SmoothH} {R h y : ℝ} (hh : |h| ≤ R) (hy : H.w y ≠ 0) : |h * y| ≤ R := by
  rw [abs_mul]
  have := Z6a_abs_le_of_ne hy
  calc |h| * |y| ≤ R * 1 := mul_le_mul hh this (abs_nonneg _) (le_trans (abs_nonneg _) hh)
    _ = R := mul_one R

theorem Z6a_Z_bounds {R h : ℝ} (hh : |h| ≤ R) :
    Real.exp (-R) ≤ Z6a_Z H h ∧ Z6a_Z H h ≤ Real.exp R := by
  have hi : Integrable (fun y => H.w y * Real.exp (h * y)) := Z6a_int_mul H (by fun_prop)
  have e1 : ∫ y, H.w y * Real.exp (-R) = Real.exp (-R) := by
    rw [integral_mul_const, H.integral_one, one_mul]
  have e2 : ∫ y, H.w y * Real.exp R = Real.exp R := by
    rw [integral_mul_const, H.integral_one, one_mul]
  constructor
  · rw [← e1]
    refine integral_mono ((Z6a_wint H).mul_const _) hi fun y => ?_
    by_cases hy : H.w y = 0
    · simp [hy]
    · exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (by linarith [neg_abs_le (h * y), Z6a_hy hh hy])) (H.nonneg y)
  · rw [← e2]
    refine integral_mono hi ((Z6a_wint H).mul_const _) fun y => ?_
    by_cases hy : H.w y = 0
    · simp [hy]
    · exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (by linarith [le_abs_self (h * y), Z6a_hy hh hy])) (H.nonneg y)

theorem Z6a_Z_pos (h : ℝ) : 0 < Z6a_Z H h :=
  lt_of_lt_of_le (Real.exp_pos _) (Z6a_Z_bounds H (le_refl |h|)).1

theorem Z6a_F_norm (h t : ℝ) : ‖Z6a_F H h t‖ ≤ Z6a_Z H h := by
  unfold Z6a_F Z6a_Z
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  congr 1; funext y
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (H.nonneg y) (Real.exp_pos _).le)]

theorem Z6a_Hh_le_one (h t : ℝ) : ‖Z6a_F H h t / (Z6a_Z H h : ℂ)‖ ≤ 1 := by
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Z6a_Z_pos H h)]
  exact div_le_one_of_le₀ (Z6a_F_norm H h t) (Z6a_Z_pos H h).le

theorem Z6a_int_interval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ → E)
    (hg : ∀ x, 1 < |x| → g x = 0) : ∫ x, g x = ∫ x in (-2:ℝ)..2, g x := by
  rw [intervalIntegral.integral_of_le (by norm_num),
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro x hx
  apply hg
  simp only [mem_Ioc, not_and_or, not_lt, not_le] at hx
  rcases hx with h | h
  · rw [abs_of_neg (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)]; linarith

theorem Z6a_F_interval (h t : ℝ) : Z6a_F H h t =
    ∫ x in (-2:ℝ)..2, (H.w x : ℂ) * Complex.exp ((↑h + ↑t * Complex.I) * ↑x) := by
  rw [Z6a_F, Z6a_int_interval]
  · congr 1; funext x; push_cast; rw [mul_assoc, ← Complex.exp_add]; ring_nf
  · intro x hx; simp [H.support x hx]

theorem Z6a_ibp {g g' : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g' x) x) (hg' : Continuous g')
    (h2 : g 2 = 0) (hm2 : g (-2) = 0) {z : ℂ} (hz : z ≠ 0) :
    ∫ x in (-2:ℝ)..2, (g x : ℂ) * Complex.exp (z * x) =
      -(1 / z) * ∫ x in (-2:ℝ)..2, (g' x : ℂ) * Complex.exp (z * x) := by
  have hu : ∀ x ∈ uIcc (-2:ℝ) 2, HasDerivAt (fun x => (g x : ℂ)) (g' x : ℂ) x :=
    fun x _ => (hg x).ofReal_comp
  have hv : ∀ x ∈ uIcc (-2:ℝ) 2,
      HasDerivAt (fun x : ℝ => Complex.exp (z * x) / z) (Complex.exp (z * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun w : ℂ => Complex.exp (z * w) / z)
        (Complex.exp (z * x) * (z * 1) / z) (x : ℂ) :=
      (((hasDerivAt_id (x : ℂ)).const_mul z).cexp).div_const z
    have h2 := h1.comp_ofReal
    rwa [mul_one, mul_div_assoc, div_self hz, mul_one] at h2
  have hc1 : Continuous fun x : ℝ => (g' x : ℂ) := Complex.continuous_ofReal.comp hg'
  have hc2 : Continuous fun x : ℝ => Complex.exp (z * x) := by fun_prop
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv (hc1.intervalIntegrable _ _)
    (hc2.intervalIntegrable _ _)]
  simp only [h2, hm2, Complex.ofReal_zero, zero_mul, sub_zero, zero_sub]
  rw [neg_mul, ← intervalIntegral.integral_const_mul]
  congr 2; funext x; ring

theorem Z6a_D_zero (k : ℕ) : ∀ x, 1 < |x| → iteratedDeriv k H.w x = 0 := by
  induction k with
  | zero => intro x hx; simpa using H.support x hx
  | succ k ih =>
    intro x hx
    rw [iteratedDeriv_succ]
    have : iteratedDeriv k H.w =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs : IsOpen {b : ℝ | (1:ℝ) < |b|}).mem_nhds hx] with y hy
        using ih y hy
    rw [this.deriv_eq, deriv_const]

theorem Z6a_top_lt (k : ℕ) : (k : WithTop ℕ∞) < ((⊤ : ℕ∞) : WithTop ℕ∞) := by
  exact_mod_cast ENat.natCast_lt_top k

theorem Z6a_D_deriv (k : ℕ) (x : ℝ) :
    HasDerivAt (iteratedDeriv k H.w) (iteratedDeriv (k + 1) H.w x) x := by
  rw [iteratedDeriv_succ]
  exact ((H.smooth.differentiable_iteratedDeriv k (Z6a_top_lt k)) x).hasDerivAt

theorem Z6a_D_cont (k : ℕ) : Continuous (iteratedDeriv k H.w) :=
  H.smooth.continuous_iteratedDeriv k (Z6a_top_lt k).le

theorem Z6a_ibp_iter {z : ℂ} (hz : z ≠ 0) (k : ℕ) :
    ∫ x in (-2:ℝ)..2, (H.w x : ℂ) * Complex.exp (z * x) =
      (-(1 / z)) ^ k * ∫ x in (-2:ℝ)..2, ((iteratedDeriv k H.w x : ℝ) : ℂ) * Complex.exp (z * x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ih, Z6a_ibp (Z6a_D_deriv H k) (Z6a_D_cont H (k + 1)) (Z6a_D_zero H k 2 (by norm_num))
      (Z6a_D_zero H k (-2) (by norm_num)) hz, pow_succ, mul_assoc]

theorem Z6a_decay : ∃ B : ℝ, 0 ≤ B ∧ ∀ h t : ℝ, |h| ≤ 2 →
    |t| ^ 6 * ‖Z6a_F H h t / (Z6a_Z H h : ℂ)‖ ≤ B := by
  obtain ⟨M, hM⟩ := (Z6a_D_cont H 6).bounded_above_of_compact_support
    (Z6a_cs_of_zero _ (Z6a_D_zero H 6))
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0)
  refine ⟨M * Real.exp 4 * 4 * Real.exp 2, by positivity, fun h t hh => ?_⟩
  rcases eq_or_ne t 0 with rfl | ht
  · simp; positivity
  set z : ℂ := ↑h + ↑t * Complex.I with hzdef
  have hzt : |t| ≤ ‖z‖ := by
    have := Complex.abs_im_le_norm z; simpa [z] using this
  have hz : z ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hzt; exact ht (abs_nonpos_iff.1 hzt)
  have hJ : ‖∫ x in (-2:ℝ)..2, ((iteratedDeriv 6 H.w x : ℝ) : ℂ) * Complex.exp (z * x)‖ ≤
      M * Real.exp 4 * |2 - (-2)| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    rw [uIoc_of_le (by norm_num)] at hx
    rw [norm_mul, Complex.norm_real, Complex.norm_exp]
    have hxr : (z * x).re = h * x := by simp [z]
    rw [hxr]
    have : h * x ≤ 4 := by
      have hx2 : |x| ≤ 2 := abs_le.2 ⟨hx.1.le, hx.2⟩
      have : |h * x| ≤ 4 := by
        rw [abs_mul]; nlinarith [abs_nonneg h, abs_nonneg x]
      linarith [le_abs_self (h * x)]
    exact mul_le_mul (hM x) (Real.exp_le_exp.2 this) (Real.exp_pos _).le hM0
  have hF : ‖Z6a_F H h t‖ ≤ ‖z‖⁻¹ ^ 6 * (M * Real.exp 4 * 4) := by
    rw [Z6a_F_interval, Z6a_ibp_iter H hz 6, norm_mul, norm_pow, norm_neg, norm_div, norm_one,
      one_div]
    refine mul_le_mul_of_nonneg_left (hJ.trans (le_of_eq ?_)) (by positivity)
    norm_num
  have hZ := (Z6a_Z_bounds H hh).1
  have hZpos := Z6a_Z_pos H h
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hZpos]
  have h1 : |t| ^ 6 * ‖z‖⁻¹ ^ 6 ≤ 1 := by
    rw [← mul_pow]
    refine pow_le_one₀ (by positivity) ?_
    rw [← div_eq_mul_inv]
    exact div_le_one_of_le₀ hzt (norm_nonneg _)
  have h2 : 1 / Z6a_Z H h ≤ Real.exp 2 := by
    rw [div_le_iff₀ hZpos]
    have := mul_le_mul_of_nonneg_left hZ (Real.exp_pos 2).le
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
  calc |t| ^ 6 * (‖Z6a_F H h t‖ / Z6a_Z H h)
      = (|t| ^ 6 * ‖Z6a_F H h t‖) * (1 / Z6a_Z H h) := by ring
    _ ≤ (|t| ^ 6 * (‖z‖⁻¹ ^ 6 * (M * Real.exp 4 * 4))) * Real.exp 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hF (by positivity)) h2 (by positivity)
          (by positivity)
    _ = (|t| ^ 6 * ‖z‖⁻¹ ^ 6) * (M * Real.exp 4 * 4) * Real.exp 2 := by ring
    _ ≤ 1 * (M * Real.exp 4 * 4) * Real.exp 2 := by gcongr
    _ = M * Real.exp 4 * 4 * Real.exp 2 := by ring

theorem Z6a_Z_interval (h : ℝ) : Z6a_Z H h = ∫ x in (-2:ℝ)..2, H.w x * Real.exp (h * x) := by
  rw [Z6a_Z, Z6a_int_interval]; intro x hx; simp [H.support x hx]

theorem Z6a_Hh_cont : Continuous fun q : ℝ × ℝ => Z6a_F H q.1 q.2 / (Z6a_Z H q.1 : ℂ) := by
  have hw := Z6a_wcont H
  have hF : Continuous fun q : ℝ × ℝ => Z6a_F H q.1 q.2 := by
    simp_rw [Z6a_F_interval]
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    show Continuous (fun p : (ℝ × ℝ) × ℝ => ((H.w p.2 : ℝ) : ℂ) *
      Complex.exp ((↑p.1.1 + ↑p.1.2 * Complex.I) * ↑p.2))
    fun_prop
  have hZ : Continuous fun q : ℝ × ℝ => Z6a_Z H q.1 := by
    simp_rw [Z6a_Z_interval]
    refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (h : ℝ) x => H.w x * Real.exp (h * x)) ?_ _ _).comp continuous_fst
    show Continuous (fun p : ℝ × ℝ => H.w p.2 * Real.exp (p.1 * p.2))
    fun_prop
  exact hF.div (Complex.continuous_ofReal.comp hZ) fun q => by
    exact_mod_cast (Z6a_Z_pos H q.1).ne'

/-- the conjugate density `p_h(x) = w(x) e^{hx} / Z(h)`. -/
def Z6a_p (h x : ℝ) : ℝ := H.w x * Real.exp (h * x) / Z6a_Z H h

theorem Z6a_p_nonneg (h x : ℝ) : 0 ≤ Z6a_p H h x :=
  div_nonneg (mul_nonneg (H.nonneg x) (Real.exp_pos _).le) (Z6a_Z_pos H h).le

theorem Z6a_p_cont (h : ℝ) : Continuous (Z6a_p H h) := by
  have hw := Z6a_wcont H; unfold Z6a_p; fun_prop

theorem Z6a_p_supp (h x : ℝ) (hx : 1 < |x|) : Z6a_p H h x = 0 := by
  simp [Z6a_p, H.support x hx]

theorem Z6a_p_int1 (h : ℝ) : ∫ x, Z6a_p H h x = 1 := by
  unfold Z6a_p; rw [integral_div]; exact div_self (Z6a_Z_pos H h).ne'

theorem Z6a_Hh_p (h t : ℝ) : Z6a_F H h t / (Z6a_Z H h : ℂ) =
    ∫ x, (Z6a_p H h x : ℂ) * Complex.exp (↑(t * x) * Complex.I) := by
  rw [Z6a_F, ← integral_div]
  congr 1; funext x; simp only [Z6a_p]; push_cast; ring

/-! ### Integrability helpers for compactly supported continuous densities -/

theorem Z6a_cint {p : ℝ → ℝ} (hpc : Continuous p) (hps : ∀ x, 1 < |x| → p x = 0)
    {g : ℝ → ℂ} (hg : Continuous g) : Integrable (fun x => (p x : ℂ) * g x) := by
  refine ((Complex.continuous_ofReal.comp hpc).mul hg).integrable_of_hasCompactSupport ?_
  exact (Z6a_cs_of_zero (fun x => (p x : ℂ)) fun x hx => by simp [hps x hx]).mul_right

theorem Z6a_rint {p : ℝ → ℝ} (hpc : Continuous p) (hps : ∀ x, 1 < |x| → p x = 0)
    {g : ℝ → ℝ} (hg : Continuous g) : Integrable (fun x => g x * p x) :=
  (hg.mul hpc).integrable_of_hasCompactSupport (Z6a_cs_of_zero p hps).mul_left

/-! ### Strict inequality `|Ĥ_h(t)| < 1` for `t ≠ 0` -/

theorem Z6a_lt_one_gen {p : ℝ → ℝ} (hpc : Continuous p) (hp0 : ∀ x, 0 ≤ p x)
    (hps : ∀ x, 1 < |x| → p x = 0) (hp1 : ∫ x, p x = 1) {t : ℝ} (ht : t ≠ 0) :
    ‖∫ x, (p x : ℂ) * Complex.exp (↑(t * x) * Complex.I)‖ < 1 := by
  set e : ℝ → ℂ := fun x => Complex.exp (↑(t * x) * Complex.I) with he
  have hec : Continuous e := by rw [he]; fun_prop
  have hen : ∀ x, ‖e x‖ = 1 := fun x => Complex.norm_exp_ofReal_mul_I _
  set c := ∫ x, (p x : ℂ) * e x with hc
  have hle : ‖c‖ ≤ 1 := by
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    rw [← hp1]; congr 1; funext x
    rw [norm_mul, hen, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp0 x)]
  by_contra hlt
  have hc1 : ‖c‖ = 1 := le_antisymm hle (not_lt.1 hlt)
  set r : ℝ → ℝ := fun x => p x - (starRingEnd ℂ c * ((p x : ℂ) * e x)).re with hr
  have hint : Integrable (fun x => (p x : ℂ) * e x) := Z6a_cint hpc hps hec
  have hint2 : Integrable (fun x => starRingEnd ℂ c * ((p x : ℂ) * e x)) := hint.const_mul _
  have hpint : Integrable p := by simpa using Z6a_rint hpc hps (g := fun _ => (1:ℝ)) continuous_const
  have hr0 : ∀ x, 0 ≤ r x := by
    intro x
    have := Complex.re_le_norm (starRingEnd ℂ c * ((p x : ℂ) * e x))
    rw [norm_mul, norm_mul, Complex.norm_conj, hc1, hen, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hp0 x)] at this
    simp only [hr]; linarith
  have hrint : ∫ x, r x = 0 := by
    simp only [hr]
    rw [integral_sub hpint (by exact (Complex.reCLM.integrable_comp hint2)), hp1]
    have := integral_re (𝕜 := ℂ) hint2
    simp only [RCLike.re_to_complex] at this
    rw [this, integral_const_mul, ← hc, Complex.conj_mul']
    simp [hc1]
  have hrc : Continuous r := by
    rw [hr]; exact hpc.sub (Complex.continuous_re.comp (continuous_const.mul
      ((Complex.continuous_ofReal.comp hpc).mul hec)))
  have hrint' : Integrable r := hpint.sub (Complex.reCLM.integrable_comp hint2)
  have hr_zero : r = fun _ => 0 := by
    have := (integral_eq_zero_iff_of_nonneg hr0 hrint').1 hrint
    exact (hrc.ae_eq_iff_eq volume continuous_const).1 this
  -- a point where `p > 0`
  obtain ⟨x0, hx0⟩ : ∃ x0, 0 < p x0 := by
    by_contra hne
    push Not at hne
    have : p = fun _ => 0 := funext fun x => le_antisymm (hne x) (hp0 x)
    rw [this] at hp1; simp at hp1
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (isOpen_lt continuous_const hpc : IsOpen {b | (0:ℝ) < p b}) x0 hx0
  have hone : ∀ x, dist x x0 < δ → starRingEnd ℂ c * e x = 1 := by
    intro x hx
    have hpx : 0 < p x := hball hx
    have hrx := congrFun hr_zero x
    simp only [hr] at hrx
    set u := starRingEnd ℂ c * e x
    have hu1 : ‖u‖ = 1 := by rw [norm_mul, Complex.norm_conj, hc1, hen, one_mul]
    have hre : u.re = 1 := by
      have : (starRingEnd ℂ c * ((p x : ℂ) * e x)).re = p x * u.re := by
        rw [show starRingEnd ℂ c * ((p x : ℂ) * e x) = (p x : ℂ) * u by ring, Complex.re_ofReal_mul]
      rw [this] at hrx
      have : p x * (1 - u.re) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · linarith
    have him : u.im = 0 := by
      have h1 := Complex.sq_norm u
      rw [hu1, Complex.normSq_apply, hre] at h1
      nlinarith [sq_nonneg u.im]
    exact Complex.ext (by simp [hre]) (by simp [him])
  set s : ℝ := min (δ / 2) (1 / |t|) with hs
  have htpos : 0 < |t| := abs_pos.2 ht
  have hs0 : 0 < s := lt_min (by linarith) (by positivity)
  have hsd : dist (x0 + s) x0 < δ := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hs0]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have h1 := hone x0 (by simp [hδ])
  have h2 := hone (x0 + s) hsd
  have hcne : starRingEnd ℂ c ≠ 0 := by
    intro h0; rw [h0, zero_mul] at h1; exact zero_ne_one h1
  have hes : Complex.exp (↑(t * s) * Complex.I) = 1 := by
    have : e (x0 + s) = e x0 * Complex.exp (↑(t * s) * Complex.I) := by
      simp only [he]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    have h3 : starRingEnd ℂ c * e x0 * Complex.exp (↑(t * s) * Complex.I) =
        starRingEnd ℂ c * e x0 := by rw [mul_assoc, ← this, h2, h1]
    rw [h1, one_mul] at h3; exact h3
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 hes
  have hn' : t * s = n * (2 * Real.pi) := by
    have := congrArg Complex.im hn
    simpa using this
  have hts : |t * s| ≤ 1 := by
    rw [abs_mul, abs_of_pos hs0]
    calc |t| * s ≤ |t| * (1 / |t|) := mul_le_mul_of_nonneg_left (min_le_right _ _) htpos.le
      _ = 1 := by field_simp
  have hts0 : t * s ≠ 0 := mul_ne_zero ht hs0.ne'
  rcases eq_or_ne n 0 with hn0 | hn0
  · rw [hn0, Int.cast_zero, zero_mul] at hn'; exact hts0 hn'
  · have : (1 : ℝ) ≤ |(n : ℝ)| := by
      have := Int.one_le_abs hn0; exact_mod_cast this
    rw [hn', abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)] at hts
    nlinarith [Real.pi_gt_three]

theorem Z6a_Hh_lt_one (h t : ℝ) (ht : t ≠ 0) : ‖Z6a_F H h t / (Z6a_Z H h : ℂ)‖ < 1 := by
  rw [Z6a_Hh_p]
  exact Z6a_lt_one_gen (Z6a_p_cont H h) (Z6a_p_nonneg H h) (Z6a_p_supp H h) (Z6a_p_int1 H h) ht

/-- (6.2)-type uniform bound away from `t = 0`. -/
theorem Z6a_sup_lt {ε : ℝ} (hε : 0 < ε) : ∃ c < 1, ∀ h t : ℝ, |h| ≤ 1 → ε ≤ |t| →
    ‖Z6a_F H h t / (Z6a_Z H h : ℂ)‖ ≤ c := by
  obtain ⟨B, hB0, hB⟩ := Z6a_decay H
  set T := 2 * B + 1 + ε with hT
  set K : Set (ℝ × ℝ) := Icc (-1 : ℝ) 1 ×ˢ (Icc (-T) T ∩ {t | ε ≤ |t|}) with hK
  have hKc : IsCompact K := isCompact_Icc.prod
    (isCompact_Icc.inter_right (isClosed_le continuous_const continuous_abs))
  have hKne : K.Nonempty := ⟨(0, ε), by
    simp only [hK, mem_prod, mem_Icc, mem_inter_iff, mem_ofPred_eq, abs_of_pos hε]
    refine ⟨⟨by norm_num, by norm_num⟩, ⟨by linarith, by linarith⟩, le_rfl⟩⟩
  obtain ⟨q, hqK, hqmax⟩ := hKc.exists_isMaxOn hKne (Z6a_Hh_cont H).norm.continuousOn
  have hq0 : q.2 ≠ 0 := by
    intro h0; have := hqK.2.2; simp only [mem_ofPred_eq, h0, abs_zero] at this; linarith
  refine ⟨max ‖Z6a_F H q.1 q.2 / (Z6a_Z H q.1 : ℂ)‖ (1 / 2),
    max_lt (Z6a_Hh_lt_one H q.1 q.2 hq0) (by norm_num), fun h t hh ht => ?_⟩
  by_cases htT : |t| ≤ T
  · refine le_max_of_le_left (hqmax (a := (h, t)) ?_)
    exact ⟨abs_le.1 hh, abs_le.1 htT, ht⟩
  · refine le_max_of_le_right ?_
    push Not at htT
    have h1 : 1 ≤ |t| := by linarith
    have h6 : |t| ≤ |t| ^ 6 := by
      calc |t| = |t| ^ 1 := (pow_one _).symm
        _ ≤ |t| ^ 6 := pow_le_pow_right₀ h1 (by norm_num)
    have := hB h t (by linarith)
    have hpos : 0 < |t| ^ 6 := by positivity
    have h2 : (2 * B + 1) * ‖Z6a_F H h t / (Z6a_Z H h : ℂ)‖ ≤ B :=
      le_trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)) this
    nlinarith [norm_nonneg (Z6a_F H h t / (Z6a_Z H h : ℂ))]

/-! ### Taylor estimate near `t = 0`: (6.3) -/

theorem Z6a_R_bound (y : ℝ) (hy : |y| ≤ 1) :
    ‖Complex.exp (↑y * Complex.I) - (1 + ↑y * Complex.I - (↑y) ^ 2 / 2)‖ ≤ |y| ^ 3 := by
  have hn : ‖(↑y * Complex.I : ℂ)‖ = |y| := by simp
  have h := Complex.exp_bound (x := ↑y * Complex.I) (by rw [hn]; exact hy) (n := 3) (by norm_num)
  have e : ∑ m ∈ Finset.range 3, (↑y * Complex.I) ^ m / (m.factorial : ℂ) =
      1 + ↑y * Complex.I - (↑y) ^ 2 / 2 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    push_cast
    ring_nf
    rw [Complex.I_sq]; ring
  rw [e, hn] at h
  refine h.trans ?_
  have : (0:ℝ) ≤ |y| ^ 3 := by positivity
  norm_num
  nlinarith

theorem Z6a_taylor_gen {p : ℝ → ℝ} (hpc : Continuous p) (hp0 : ∀ x, 0 ≤ p x)
    (hps : ∀ x, 1 < |x| → p x = 0) (hp1 : ∫ x, p x = 1) {t : ℝ} (ht : |t| ≤ 1 / 4)
    (hV : 1 / 3 + 16 * |t| ≤ ∫ x, (x - ∫ y, y * p y) ^ 2 * p x) :
    ‖∫ x, (p x : ℂ) * Complex.exp (↑(t * x) * Complex.I)‖ ≤ 1 - t ^ 2 / 6 := by
  set m := ∫ y, y * p y with hm
  set V := ∫ x, (x - m) ^ 2 * p x with hVdef
  have hpint : Integrable p := by
    simpa using Z6a_rint hpc hps (g := fun _ => (1:ℝ)) continuous_const
  have hsupp : ∀ x, p x ≠ 0 → |x| ≤ 1 := fun x hx => by
    by_contra h; exact hx (hps x (not_le.1 h))
  have hmle : |m| ≤ 1 := by
    rw [← Real.norm_eq_abs, ← hp1]
    refine norm_integral_le_of_norm_le hpint (ae_of_all _ fun x => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hp0 x)]
    by_cases hx : p x = 0
    · simp [hx]
    · exact mul_le_of_le_one_left (hp0 x) (hsupp x hx)
  have hxm : ∀ x, p x ≠ 0 → |x - m| ≤ 2 := fun x hx => by
    have := hsupp x hx
    calc |x - m| ≤ |x| + |m| := abs_sub _ _
      _ ≤ 2 := by linarith
  have hVle : V ≤ 4 := by
    have : ∫ x, (4 : ℝ) * p x = 4 := by rw [integral_const_mul, hp1, mul_one]
    rw [← this]
    refine integral_mono (Z6a_rint hpc hps (by fun_prop)) (hpint.const_mul _) fun x => ?_
    by_cases hx : p x = 0
    · simp [hx]
    · refine mul_le_mul_of_nonneg_right ?_ (hp0 x)
      have := hxm x hx
      have h2 : (x - m) ^ 2 = |x - m| ^ 2 := (sq_abs _).symm
      nlinarith [abs_nonneg (x - m)]
  set e : ℝ → ℂ := fun s => Complex.exp (↑s * Complex.I) with he
  set R : ℝ → ℂ := fun x => e (t * (x - m)) -
    (1 + ↑(t * (x - m)) * Complex.I - (↑(t * (x - m))) ^ 2 / 2) with hR
  have hRc : Continuous R := by rw [hR, he]; fun_prop
  have hid : ∀ x, (p x : ℂ) * e (t * (x - m)) =
      ((p x - t ^ 2 / 2 * ((x - m) ^ 2 * p x) : ℝ) : ℂ) +
        ((t * (x * p x) - t * m * p x : ℝ) : ℂ) * Complex.I + (p x : ℂ) * R x := by
    intro x; simp only [hR]; push_cast; ring
  have i1 : Integrable fun x => p x - t ^ 2 / 2 * ((x - m) ^ 2 * p x) :=
    hpint.sub ((Z6a_rint hpc hps (by fun_prop)).const_mul _)
  have ix : Integrable fun x => x * p x := Z6a_rint hpc hps (g := fun x => x) continuous_id
  have i2 : Integrable fun x => t * (x * p x) - t * m * p x :=
    (ix.const_mul _).sub (hpint.const_mul _)
  have i3 : Integrable fun x => (p x : ℂ) * R x := Z6a_cint hpc hps hRc
  have I1 : ∫ x, (p x - t ^ 2 / 2 * ((x - m) ^ 2 * p x)) = 1 - t ^ 2 / 2 * V := by
    rw [integral_sub hpint ((Z6a_rint hpc hps (by fun_prop)).const_mul _), integral_const_mul, hp1]
  have I2 : ∫ x, (t * (x * p x) - t * m * p x) = 0 := by
    rw [integral_sub (ix.const_mul _) (hpint.const_mul _),
      integral_const_mul, integral_const_mul, hp1, ← hm]; ring
  have hrem : ‖∫ x, (p x : ℂ) * R x‖ ≤ 8 * |t| ^ 3 := by
    have : ∫ x, 8 * |t| ^ 3 * p x = 8 * |t| ^ 3 := by rw [integral_const_mul, hp1, mul_one]
    rw [← this]
    refine norm_integral_le_of_norm_le (hpint.const_mul _) (ae_of_all _ fun x => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp0 x)]
    by_cases hx : p x = 0
    · simp [hx]
    · rw [mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (hp0 x)
      have h2 : |t * (x - m)| ≤ 2 * |t| := by
        rw [abs_mul]; nlinarith [hxm x hx, abs_nonneg t]
      have h3 : |t * (x - m)| ≤ 1 := by linarith
      refine (Z6a_R_bound _ h3).trans ?_
      calc |t * (x - m)| ^ 3 ≤ (2 * |t|) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) h2 3
        _ = 8 * |t| ^ 3 := by ring
  have hmain : ∫ x, (p x : ℂ) * e (t * (x - m)) =
      ((1 - t ^ 2 / 2 * V : ℝ) : ℂ) + ∫ x, (p x : ℂ) * R x := by
    simp_rw [hid]
    have j1 : Integrable (fun x => ((p x - t ^ 2 / 2 * ((x - m) ^ 2 * p x) : ℝ) : ℂ)) := i1.ofReal
    have j2 : Integrable (fun x => ((t * (x * p x) - t * m * p x : ℝ) : ℂ) * Complex.I) :=
      i2.ofReal.mul_const _
    have j12 : Integrable (fun x => ((p x - t ^ 2 / 2 * ((x - m) ^ 2 * p x) : ℝ) : ℂ) +
        ((t * (x * p x) - t * m * p x : ℝ) : ℂ) * Complex.I) := j1.add j2
    rw [integral_add j12 i3, integral_add j1 j2, integral_mul_const, integral_complex_ofReal,
      integral_complex_ofReal, I1, I2]
    simp
  have hshift : e (-(t * m)) * ∫ x, (p x : ℂ) * Complex.exp (↑(t * x) * Complex.I) =
      ∫ x, (p x : ℂ) * e (t * (x - m)) := by
    rw [← integral_const_mul]; congr 1; funext x
    simp only [he]
    rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
  have hnorm : ‖∫ x, (p x : ℂ) * Complex.exp (↑(t * x) * Complex.I)‖ =
      ‖∫ x, (p x : ℂ) * e (t * (x - m))‖ := by
    rw [← hshift, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [hnorm, hmain]
  have hV0 : 0 ≤ 1 - t ^ 2 / 2 * V := by
    have : t ^ 2 ≤ 1 / 16 := by
      rw [← sq_abs]; nlinarith [abs_nonneg t]
    nlinarith [hVle, sq_nonneg t]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hV0]
  have key : 0 ≤ |t| ^ 2 * (V / 2 - 1 / 6 - 8 * |t|) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  have : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
  nlinarith

theorem Z6a_V_bound {h : ℝ} (hh : |h| ≤ 1 / 100) :
    49 / 100 ≤ ∫ x, (x - ∫ y, y * Z6a_p H h y) ^ 2 * Z6a_p H h x := by
  set m := ∫ y, y * Z6a_p H h y
  have hZ := Z6a_Z_bounds H hh
  have hZpos := Z6a_Z_pos H h
  have hvar : ∫ x, H.w x * x ^ 2 = 1 / 2 := by
    rw [← H.var_half]; congr 1; funext x; ring
  have hmean : ∫ x, H.w x * x = 0 := by
    have h1 := integral_neg_eq_self (fun x => H.w x * x) volume
    simp only [H.symm, mul_neg, integral_neg] at h1
    linarith
  have hq : ∫ x, H.w x * (x - m) ^ 2 = 1 / 2 + m ^ 2 := by
    have e : ∀ x, H.w x * (x - m) ^ 2 = H.w x * x ^ 2 - 2 * m * (H.w x * x) + m ^ 2 * H.w x :=
      fun x => by ring
    simp_rw [e]
    have k1 : Integrable (fun x => H.w x * x ^ 2) := Z6a_int_mul H (g := fun x => x ^ 2) (by fun_prop)
    have k2 : Integrable (fun x => 2 * m * (H.w x * x)) :=
      (Z6a_int_mul H (g := fun x => x) continuous_id).const_mul _
    have k3 : Integrable (fun x => m ^ 2 * H.w x) := (Z6a_wint H).const_mul _
    have k12 : Integrable (fun x => H.w x * x ^ 2 - 2 * m * (H.w x * x)) := k1.sub k2
    rw [integral_add k12 k3, integral_sub k1 k2, integral_const_mul, integral_const_mul,
      hvar, hmean, H.integral_one]
    ring
  have hlow : Real.exp (-(1 / 100)) * (1 / 2) ≤ ∫ x, H.w x * Real.exp (h * x) * (x - m) ^ 2 := by
    calc Real.exp (-(1 / 100)) * (1 / 2) ≤ Real.exp (-(1 / 100)) * (1 / 2 + m ^ 2) := by
          gcongr; nlinarith [sq_nonneg m]
      _ = ∫ x, Real.exp (-(1 / 100)) * (H.w x * (x - m) ^ 2) := by
          rw [integral_const_mul, hq]
      _ ≤ _ := by
        have k1 : Integrable (fun x => Real.exp (-(1 / 100)) * (H.w x * (x - m) ^ 2)) :=
          (Z6a_int_mul H (g := fun x => (x - m) ^ 2) (by fun_prop)).const_mul _
        have k2 : Integrable (fun x => H.w x * (Real.exp (h * x) * (x - m) ^ 2)) :=
          Z6a_int_mul H (g := fun x => Real.exp (h * x) * (x - m) ^ 2) (by fun_prop)
        have k2' : Integrable (fun x => H.w x * Real.exp (h * x) * (x - m) ^ 2) := by
          simpa only [mul_assoc] using k2
        refine integral_mono k1 k2' fun x => ?_
        by_cases hw : H.w x = 0
        · simp [hw]
        · have := Z6a_hy hh hw
          have : Real.exp (-(1 / 100)) ≤ Real.exp (h * x) :=
            Real.exp_le_exp.2 (by linarith [neg_abs_le (h * x)])
          have h0 : 0 ≤ H.w x * (x - m) ^ 2 := mul_nonneg (H.nonneg x) (sq_nonneg _)
          calc Real.exp (-(1 / 100)) * (H.w x * (x - m) ^ 2)
              ≤ Real.exp (h * x) * (H.w x * (x - m) ^ 2) := mul_le_mul_of_nonneg_right this h0
            _ = H.w x * Real.exp (h * x) * (x - m) ^ 2 := by ring
  have hV : ∫ x, (x - m) ^ 2 * Z6a_p H h x =
      (∫ x, H.w x * Real.exp (h * x) * (x - m) ^ 2) / Z6a_Z H h := by
    rw [← integral_div]; congr 1; funext x; simp only [Z6a_p]; ring
  rw [hV, le_div_iff₀ hZpos]
  have he : Real.exp (-(1 / 100)) * Real.exp (-(1 / 100)) ≥ 49 / 50 := by
    rw [← Real.exp_add]
    have := Real.add_one_le_exp (-(1 / 100) + -(1 / 100)); linarith
  have hZ' : Z6a_Z H h * Real.exp (-(1 / 100)) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hZ.2 (Real.exp_pos (-(1 / 100))).le
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
  have hE := Real.exp_pos (-(1 / 100))
  nlinarith

/-- (6.3) for the fixed constants `c₁ = 1/100`, `c₂ = 1/200`. -/
theorem Z6a_small {h t : ℝ} (hh : |h| ≤ 1 / 100) (ht : |t| ≤ 1 / 200) :
    ‖Z6a_F H h t / (Z6a_Z H h : ℂ)‖ ≤ Real.exp (-(t ^ 2 / 6)) := by
  rw [Z6a_Hh_p]
  refine (Z6a_taylor_gen (Z6a_p_cont H h) (Z6a_p_nonneg H h) (Z6a_p_supp H h) (Z6a_p_int1 H h)
    (by linarith) ?_).trans ?_
  · have := Z6a_V_bound H hh; linarith
  · have := Real.add_one_le_exp (-(t ^ 2 / 6)); linarith

/-! ### Polynomial decay and integrability: (6.4) -/

theorem Z6a_poly1 {u : ℝ} (hu : 0 ≤ u) : 1 + u ≤ 2 * (1 + u ^ 3) := by
  nlinarith [mul_nonneg hu (sq_nonneg (u - 1)), sq_nonneg (u - 1 / 2)]

theorem Z6a_poly2 {u : ℝ} (hu : 0 ≤ u) : u * (1 + u) ≤ 2 * (1 + u ^ 3) := by
  nlinarith [mul_nonneg hu (sq_nonneg (u - 1)), sq_nonneg (u - 1 / 2),
    mul_nonneg (sq_nonneg (u - 1)) (by linarith : 0 ≤ u + 1)]

theorem Z6a_pt : ∃ C : ℝ, 1 ≤ C ∧ ∀ h t : ℝ, |h| ≤ 2 →
    (1 + t ^ 6) * ‖Z6a_F H h t / (Z6a_Z H h : ℂ)‖ ≤ C := by
  obtain ⟨B, hB0, hB⟩ := Z6a_decay H
  refine ⟨1 + B, by linarith, fun h t hh => ?_⟩
  have h1 := Z6a_Hh_le_one H h t
  have h2 := hB h t hh
  have : |t| ^ 6 = t ^ 6 := by
    rw [show (6:ℕ) = 2 * 3 by rfl, pow_mul, pow_mul, sq_abs]
  rw [this] at h2
  nlinarith

theorem Z6a_pt1 {C : ℝ} (hC : ∀ h t : ℝ, |h| ≤ 2 →
    (1 + t ^ 6) * ‖Z6a_F H h t / (Z6a_Z H h : ℂ)‖ ≤ C) {h t : ℝ} (hh : |h| ≤ 2) :
    ‖Z6a_F H h t / (Z6a_Z H h : ℂ)‖ ≤ 2 * C * (1 + t ^ 2)⁻¹ ∧
    t ^ 2 * ‖Z6a_F H h t / (Z6a_Z H h : ℂ)‖ ≤ 2 * C * (1 + t ^ 2)⁻¹ := by
  set N := ‖Z6a_F H h t / (Z6a_Z H h : ℂ)‖
  have hN : 0 ≤ N := norm_nonneg _
  have hc := hC h t hh
  have hu : 0 ≤ t ^ 2 := sq_nonneg t
  have e6 : t ^ 6 = (t ^ 2) ^ 3 := by ring
  have hpos : 0 < 1 + t ^ 2 := by positivity
  rw [e6] at hc
  constructor
  · rw [← div_eq_mul_inv, le_div_iff₀ hpos]
    have := mul_le_mul_of_nonneg_left (Z6a_poly1 hu) hN
    nlinarith
  · rw [← div_eq_mul_inv, le_div_iff₀ hpos]
    have := mul_le_mul_of_nonneg_left (Z6a_poly2 hu) hN
    nlinarith

theorem Z6a_lint_bound {f : ℝ → ENNReal} {K : ℝ} (hK : 0 ≤ K)
    (hf : ∀ t, f t ≤ ENNReal.ofReal (K * (1 + t ^ 2)⁻¹)) :
    ∫⁻ t, f t ≤ ENNReal.ofReal (K * Real.pi) := by
  refine (lintegral_mono hf).trans (le_of_eq ?_)
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_inv_one_add_sq.const_mul K)
    (ae_of_all _ fun t => by positivity), integral_const_mul, integral_univ_inv_one_add_sq]

theorem Z6a_lint_prod {K : ℝ} (hK : 0 ≤ K) :
    ∫⁻ t : Vec 2, ENNReal.ofReal (K * ((1 + t 0 ^ 2)⁻¹ * (1 + t 1 ^ 2)⁻¹)) =
      ENNReal.ofReal (K * (Real.pi * Real.pi)) := by
  set g : ℝ → ENNReal := fun x => ENNReal.ofReal ((1 + x ^ 2)⁻¹)
  have hg : Measurable g := by
    refine ENNReal.measurable_ofReal.comp ?_
    have hc : Continuous (fun x : ℝ => (1 + x ^ 2)⁻¹) :=
      Continuous.inv₀ (continuous_const.add (continuous_pow 2)) (fun x => (by positivity : (0:ℝ) < 1 + x ^ 2).ne')
    exact hc.measurable
  have hgi : ∫⁻ x, g x = ENNReal.ofReal Real.pi := by
    rw [← ofReal_integral_eq_lintegral_ofReal integrable_inv_one_add_sq
      (ae_of_all _ fun t => by positivity), integral_univ_inv_one_add_sq]
  have e : ∀ t : Vec 2, ENNReal.ofReal (K * ((1 + t 0 ^ 2)⁻¹ * (1 + t 1 ^ 2)⁻¹)) =
      ENNReal.ofReal K * (g (t 0) * g (t 1)) := by
    intro t
    rw [ENNReal.ofReal_mul hK, ENNReal.ofReal_mul (by positivity)]
  simp_rw [e]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hpres := (measurePreserving_finTwoArrow (volume : Measure ℝ)).lintegral_comp_emb
    MeasurableEquiv.finTwoArrow.measurableEmbedding (fun q => g q.1 * g q.2)
  have hv : (volume : Measure (Vec 2)) = Measure.pi fun _ => volume := rfl
  rw [hv]
  simp only [MeasurableEquiv.finTwoArrow_apply] at hpres
  erw [hpres, lintegral_prod_mul hg.aemeasurable hg.aemeasurable, hgi,
    ← ENNReal.ofReal_mul Real.pi_pos.le, ← ENNReal.ofReal_mul hK]

/-! ### `H*`: factorisation of the conjugate characteristic function -/

theorem Z6a_klaw2_prod (f0 f1 : ℝ → ℂ) :
    ∫ e, f0 (e 0) * f1 (e 1) ∂(Klaw H 2) = (∫ y, f0 y ∂H.law) * ∫ y, f1 y ∂H.law := by
  have := integral_fintype_prod_eq_prod (𝕜 := ℂ) (fun i : Fin 2 => ![f0, f1] i)
    (μ := fun _ => H.law)
  simpa [Fin.prod_univ_two, Klaw] using this

theorem Z6a_klaw2_prodR (f0 f1 : ℝ → ℝ) :
    ∫ e, f0 (e 0) * f1 (e 1) ∂(Klaw H 2) = (∫ y, f0 y ∂H.law) * ∫ y, f1 y ∂H.law := by
  have := integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun i : Fin 2 => ![f0, f1] i)
    (μ := fun _ => H.law)
  simpa [Fin.prod_univ_two, Klaw] using this

theorem Z6a_F_law (a s : ℝ) :
    ∫ y, ((Real.exp (a * y) : ℝ) : ℂ) * Complex.exp (↑(s * y) * Complex.I) ∂H.law = Z6a_F H a s := by
  rw [Z6a_law_integral]; unfold Z6a_F; congr 1; funext y
  rw [Complex.real_smul]; push_cast; ring

theorem Z6a_Z_law (a : ℝ) : ∫ y, Real.exp (a * y) ∂H.law = Z6a_Z H a := by
  rw [Z6a_law_integral]; rfl

/-- the linear map `e ↦ (e₀ + e₁, e₀ - e₁)`. -/
def Z6a_A (e : Vec 2) : Vec 2 := ![e 0 + e 1, e 0 - e 1]

theorem Z6a_A_cont : Continuous Z6a_A := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · simp only [Z6a_A, Fin.zero_eta, Matrix.cons_val_zero]; fun_prop
  · simp only [Z6a_A, Fin.mk_one, Matrix.cons_val_one]; fun_prop

theorem Z6a_Hsh_eq (h t : Vec 2) :
    charFunV (conj (Hstar H) h) t =
      (Z6a_F H (h 0 + h 1) (t 0 + t 1) / (Z6a_Z H (h 0 + h 1) : ℂ)) *
        (Z6a_F H (h 0 - h 1) (t 0 - t 1) / (Z6a_Z H (h 0 - h 1) : ℂ)) := by
  have hAm : AEMeasurable Z6a_A (Klaw H 2) := Z6a_A_cont.measurable.aemeasurable
  have hHs : Hstar H = (Klaw H 2).map Z6a_A := rfl
  simp only [charFunV, cLaplace, conj]
  rw [integral_tilted, hHs]
  have hc1 : Continuous fun y : Vec 2 => Real.exp (dot h y) := by unfold dot; fun_prop
  have hc2 : Continuous fun y : Vec 2 =>
      Complex.exp (∑ i, Complex.I * ↑(t i) * ↑(y i)) := by fun_prop
  rw [integral_map hAm hc1.aestronglyMeasurable]
  rw [integral_map hAm (f := fun y : Vec 2 =>
    (Real.exp (dot h y) / ∫ x, Real.exp (dot h (Z6a_A x)) ∂Klaw H 2) •
      Complex.exp (∑ i, Complex.I * ↑(t i) * ↑(y i)))
    ((hc1.div_const _).smul hc2).aestronglyMeasurable]
  set a := h 0 + h 1
  set b := h 0 - h 1
  have hdot : ∀ x : Vec 2, dot h (Z6a_A x) = a * x 0 + b * x 1 := by
    intro x; simp only [dot, Fin.sum_univ_two, Z6a_A, Matrix.cons_val_zero, Matrix.cons_val_one,
      a, b]; ring
  have hZ2 : ∫ x, Real.exp (dot h (Z6a_A x)) ∂(Klaw H 2) = Z6a_Z H a * Z6a_Z H b := by
    have : (fun x => Real.exp (dot h (Z6a_A x))) =
        fun x : Vec 2 => Real.exp (a * x 0) * Real.exp (b * x 1) := by
      funext x; rw [hdot, Real.exp_add]
    rw [this, Z6a_klaw2_prodR H (fun y => Real.exp (a * y)) (fun y => Real.exp (b * y)),
      Z6a_Z_law, Z6a_Z_law]
  rw [hZ2]
  have hN : ∀ x : Vec 2, (Real.exp (dot h (Z6a_A x)) / (Z6a_Z H a * Z6a_Z H b)) •
      Complex.exp (∑ i, Complex.I * ↑(t i) * ↑(Z6a_A x i)) =
      (((Real.exp (a * x 0) : ℝ) : ℂ) * Complex.exp (↑((t 0 + t 1) * x 0) * Complex.I)) *
        (((Real.exp (b * x 1) : ℝ) : ℂ) * Complex.exp (↑((t 0 - t 1) * x 1) * Complex.I)) /
        ((Z6a_Z H a * Z6a_Z H b : ℝ) : ℂ) := by
    intro x
    rw [hdot, Complex.real_smul]
    simp only [Fin.sum_univ_two, Z6a_A, Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast
    rw [div_mul_eq_mul_div]
    congr 1
    rw [mul_mul_mul_comm, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 1; ring
  simp_rw [hN]
  rw [integral_div, Z6a_klaw2_prod H
    (fun y => ((Real.exp (a * y) : ℝ) : ℂ) * Complex.exp (↑((t 0 + t 1) * y) * Complex.I))
    (fun y => ((Real.exp (b * y) : ℝ) : ℂ) * Complex.exp (↑((t 0 - t 1) * y) * Complex.I)),
    Z6a_F_law, Z6a_F_law]
  push_cast
  rw [mul_div_mul_comm]

theorem Z6a_poly2D (t0 t1 : ℝ) :
    (1 + (t0 ^ 2 + t1 ^ 2)) * ((1 + t0 ^ 2) * (1 + t1 ^ 2)) ≤
      4 * ((1 + (t0 + t1) ^ 6) * (1 + (t0 - t1) ^ 6)) := by
  set x := t0 ^ 2
  set y := t1 ^ 2
  set r := x + y
  have hx : 0 ≤ x := sq_nonneg _
  have hy : 0 ≤ y := sq_nonneg _
  have hr : 0 ≤ r := add_nonneg hx hy
  have ha : (1 + x) * (1 + y) ≤ (1 + r) ^ 2 := by nlinarith
  have hb : (1 + r) ^ 3 ≤ 4 * (1 + r ^ 3) := by
    nlinarith [mul_nonneg (sq_nonneg (1 - r)) (by linarith : 0 ≤ 1 + r)]
  set A := (t0 + t1) ^ 2
  set B := (t0 - t1) ^ 2
  have hA : 0 ≤ A := sq_nonneg _
  have hB : 0 ≤ B := sq_nonneg _
  have hAB : A + B = 2 * r := by simp only [A, B, r, x, y]; ring
  have hc : 1 + r ^ 3 ≤ (1 + A ^ 3) * (1 + B ^ 3) := by
    have h1 : (A + B) ^ 3 ≤ 4 * (A ^ 3 + B ^ 3) := by
      nlinarith [mul_nonneg (add_nonneg hA hB) (sq_nonneg (A - B))]
    rw [hAB] at h1
    nlinarith [mul_nonneg (pow_nonneg hA 3) (pow_nonneg hB 3), pow_nonneg hr 3]
  have e6 : (t0 + t1) ^ 6 = A ^ 3 := by simp only [A]; ring
  have e6' : (t0 - t1) ^ 6 = B ^ 3 := by simp only [B]; ring
  rw [e6, e6']
  calc (1 + r) * ((1 + x) * (1 + y)) ≤ (1 + r) * (1 + r) ^ 2 :=
        mul_le_mul_of_nonneg_left ha (by linarith)
    _ = (1 + r) ^ 3 := by ring
    _ ≤ 4 * (1 + r ^ 3) := hb
    _ ≤ 4 * ((1 + A ^ 3) * (1 + B ^ 3)) := by linarith

theorem Z6a_pt2 {C : ℝ} (hC : ∀ h t : ℝ, |h| ≤ 2 →
    (1 + t ^ 6) * ‖Z6a_F H h t / (Z6a_Z H h : ℂ)‖ ≤ C) {a b : ℝ} (ha : |a| ≤ 2) (hb : |b| ≤ 2)
    (t : Vec 2) :
    (1 + (t 0 ^ 2 + t 1 ^ 2)) * (‖Z6a_F H a (t 0 + t 1) / (Z6a_Z H a : ℂ)‖ *
      ‖Z6a_F H b (t 0 - t 1) / (Z6a_Z H b : ℂ)‖) ≤
      4 * C ^ 2 * ((1 + t 0 ^ 2)⁻¹ * (1 + t 1 ^ 2)⁻¹) := by
  set N0 := ‖Z6a_F H a (t 0 + t 1) / (Z6a_Z H a : ℂ)‖
  set N1 := ‖Z6a_F H b (t 0 - t 1) / (Z6a_Z H b : ℂ)‖
  have h0 := hC a (t 0 + t 1) ha
  have h1 := hC b (t 0 - t 1) hb
  have hN0 : 0 ≤ N0 := norm_nonneg _
  have hN1 : 0 ≤ N1 := norm_nonneg _
  have hq0 : 0 ≤ (1 + (t 0 + t 1) ^ 6) * N0 := mul_nonneg (by positivity) hN0
  have hprod : ((1 + (t 0 + t 1) ^ 6) * N0) * ((1 + (t 0 - t 1) ^ 6) * N1) ≤ C * C :=
    mul_le_mul h0 h1 (mul_nonneg (by positivity) hN1) (hq0.trans h0)
  have hp := Z6a_poly2D (t 0) (t 1)
  have hpos : 0 < (1 + t 0 ^ 2) * (1 + t 1 ^ 2) := by positivity
  rw [← mul_inv, ← div_eq_mul_inv, le_div_iff₀ hpos]
  have := mul_le_mul_of_nonneg_right hp (mul_nonneg hN0 hN1)
  calc (1 + (t 0 ^ 2 + t 1 ^ 2)) * (N0 * N1) * ((1 + t 0 ^ 2) * (1 + t 1 ^ 2))
      = (1 + (t 0 ^ 2 + t 1 ^ 2)) * ((1 + t 0 ^ 2) * (1 + t 1 ^ 2)) * (N0 * N1) := by ring
    _ ≤ 4 * ((1 + (t 0 + t 1) ^ 6) * (1 + (t 0 - t 1) ^ 6)) * (N0 * N1) := this
    _ = 4 * (((1 + (t 0 + t 1) ^ 6) * N0) * ((1 + (t 0 - t 1) ^ 6) * N1)) := by ring
    _ ≤ 4 * (C * C) := by linarith
    _ = 4 * C ^ 2 := by ring

theorem Z6a_abs_le_enorm2 (h : Vec 2) (i : Fin 2) : |h i| ≤ enorm2 h := by
  unfold enorm2
  apply Real.abs_le_sqrt
  rw [Fin.sum_univ_two]
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (h 0), sq_nonneg (h 1)]

theorem Z6a_enorm2_sq (t : Vec 2) : enorm2 t ^ 2 = t 0 ^ 2 + t 1 ^ 2 := by
  unfold enorm2; rw [Real.sq_sqrt (by positivity), Fin.sum_univ_two]

end Basic

/-! ## Lemma 6.2 -/

/-- **Lemma 6.2** (p. 69), (6.2)–(6.7): conjugate characteristic functions of `H` and `H*`.
`H` is regarded as a law on `Vec 1`; `|t|` for `t ∈ ℝ²` is the max norm, `‖t‖` Euclidean.

FAITHFULNESS NOTE: the constants depend on the fixed `H` (as in the paper). -/
theorem _root_.Zaitsev.lemma_6_2 :
    ∀ H : SmoothH, ∃ c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀ : ℝ,
      0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ c₃ < 1 ∧ 0 < c₄ ∧ 0 < c₅ ∧ 0 < c₆ ∧ 0 < c₇ ∧ 0 < c₈ ∧
      c₈ < 1 ∧ 0 < c₉ ∧ 0 < c₁₀ ∧
      let Hh : ℝ → ℝ → ℂ := fun h t => charFunV (conj (Klaw H 1) (fun _ => h)) (fun _ => t)
      let Hsh : Vec 2 → Vec 2 → ℂ := fun h t => charFunV (conj (Hstar H) h) t
      -- (6.2), (6.3)
      (∀ h t : ℝ, |h| ≤ c₁ → c₂ ≤ |t| → ‖Hh h t‖ ≤ c₃) ∧
      (∀ h t : ℝ, |h| ≤ c₁ → |t| ≤ c₂ → ‖Hh h t‖ ≤ Real.exp (-(t ^ 2 / 6))) ∧
      -- (6.4)
      (∀ h : ℝ, |h| ≤ 1 →
        (∫⁻ t : ℝ, ‖Hh h t‖ₑ) ≤ ENNReal.ofReal c₄ ∧
        (∫⁻ t : ℝ, ENNReal.ofReal (t ^ 2) * ‖Hh h t‖ₑ) ≤ ENNReal.ofReal c₅) ∧
      -- (6.5), (6.6)
      (∀ h t : Vec 2, enorm2 h ≤ c₆ → c₇ ≤ ‖t‖ → ‖Hsh h t‖ ≤ c₈) ∧
      (∀ h t : Vec 2, enorm2 h ≤ c₆ → ‖t‖ ≤ c₇ → ‖Hsh h t‖ ≤ Real.exp (-(enorm2 t ^ 2 / 3))) ∧
      -- (6.7)
      (∀ h : Vec 2, enorm2 h ≤ 1 →
        (∫⁻ t : Vec 2, ‖Hsh h t‖ₑ) ≤ ENNReal.ofReal c₉ ∧
        (∫⁻ t : Vec 2, ENNReal.ofReal (enorm2 t ^ 2) * ‖Hsh h t‖ₑ) ≤ ENNReal.ofReal c₁₀) := by
  intro H
  obtain ⟨C, hC1, hC⟩ := Z6a_pt H
  obtain ⟨c3, hc3, hb3⟩ := Z6a_sup_lt H (ε := 1 / 200) (by norm_num)
  obtain ⟨c8, hc8, hb8⟩ := Z6a_sup_lt H (ε := 1 / 400) (by norm_num)
  have hC0 : 0 < C := by linarith
  refine ⟨1 / 100, 1 / 200, max c3 (1 / 2), 2 * C * Real.pi, 2 * C * Real.pi, 1 / 200, 1 / 400,
    max c8 (1 / 2), 4 * C ^ 2 * (Real.pi * Real.pi), 4 * C ^ 2 * (Real.pi * Real.pi),
    by norm_num, by norm_num, lt_max_of_lt_right (by norm_num), max_lt hc3 (by norm_num),
    by positivity, by positivity, by norm_num, by norm_num, lt_max_of_lt_right (by norm_num),
    max_lt hc8 (by norm_num), by positivity, by positivity, ?_⟩
  intro Hh Hsh
  -- 2D parameter bounds
  have hpar : ∀ h : Vec 2, ∀ R : ℝ, enorm2 h ≤ R → |h 0 + h 1| ≤ 2 * R ∧ |h 0 - h 1| ≤ 2 * R := by
    intro h R hR
    have a0 := Z6a_abs_le_enorm2 h 0
    have a1 := Z6a_abs_le_enorm2 h 1
    exact ⟨(abs_add_le _ _).trans (by linarith), (abs_sub _ _).trans (by linarith)⟩
  have hHh : ∀ h t, Hh h t = Z6a_F H h t / (Z6a_Z H h : ℂ) := fun h t => Z6a_Hh_eq H h t
  have hHsh : ∀ h t, Hsh h t = (Z6a_F H (h 0 + h 1) (t 0 + t 1) / (Z6a_Z H (h 0 + h 1) : ℂ)) *
      (Z6a_F H (h 0 - h 1) (t 0 - t 1) / (Z6a_Z H (h 0 - h 1) : ℂ)) :=
    fun h t => Z6a_Hsh_eq H h t
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h t hh ht
    rw [hHh]
    exact (hb3 h t (by linarith) ht).trans (le_max_left _ _)
  · intro h t hh ht
    rw [hHh]
    exact Z6a_small H hh ht
  · intro h hh
    simp_rw [hHh]
    constructor
    · refine Z6a_lint_bound (by positivity) fun t => ?_
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (Z6a_pt1 H hC (by linarith)).1
    · refine Z6a_lint_bound (by positivity) fun t => ?_
      rw [← ofReal_norm, ← ENNReal.ofReal_mul (sq_nonneg t)]
      exact ENNReal.ofReal_le_ofReal (Z6a_pt1 H hC (by linarith)).2
  · intro h t hh ht
    rw [hHsh, norm_mul]
    obtain ⟨ha, hb⟩ := hpar h _ hh
    have hex : ∃ i, 1 / 400 ≤ |t i| := by
      by_contra hne
      push Not at hne
      have : ‖t‖ < 1 / 400 := (pi_norm_lt_iff (by norm_num)).2 fun i => by
        rw [Real.norm_eq_abs]; exact hne i
      linarith
    have hex' : 1 / 400 ≤ |t 0| ∨ 1 / 400 ≤ |t 1| := by
      obtain ⟨i, hi⟩ := hex
      fin_cases i
      · left; simpa using hi
      · right; simpa using hi
    have hs : 1 / 400 ≤ |t 0 + t 1| ∨ 1 / 400 ≤ |t 0 - t 1| := by
      by_contra hne
      push Not at hne
      have a0 := abs_lt.1 hne.1
      have a1 := abs_lt.1 hne.2
      have b0 : |t 0| < 1 / 400 := abs_lt.2 ⟨by linarith, by linarith⟩
      have b1 : |t 1| < 1 / 400 := abs_lt.2 ⟨by linarith, by linarith⟩
      rcases hex' with h' | h' <;> linarith
    have n0 := Z6a_Hh_le_one H (h 0 + h 1) (t 0 + t 1)
    have n1 := Z6a_Hh_le_one H (h 0 - h 1) (t 0 - t 1)
    rcases hs with hs | hs
    · have := (hb8 (h 0 + h 1) (t 0 + t 1) (by linarith) hs).trans (le_max_left c8 (1 / 2))
      calc _ ≤ max c8 (1 / 2) * 1 :=
            mul_le_mul this n1 (norm_nonneg _) (le_max_of_le_right (by norm_num))
        _ = max c8 (1 / 2) := mul_one _
    · have := (hb8 (h 0 - h 1) (t 0 - t 1) (by linarith) hs).trans (le_max_left c8 (1 / 2))
      calc _ ≤ 1 * max c8 (1 / 2) := mul_le_mul n0 this (norm_nonneg _) (by norm_num)
        _ = max c8 (1 / 2) := one_mul _
  · intro h t hh ht
    rw [hHsh, norm_mul]
    obtain ⟨ha, hb⟩ := hpar h _ hh
    have ht' := (pi_norm_le_iff_of_nonneg (by norm_num)).1 ht
    have t0 := abs_le.1 (by simpa using ht' 0)
    have t1 := abs_le.1 (by simpa using ht' 1)
    have hs0 : |t 0 + t 1| ≤ 1 / 200 := abs_le.2 ⟨by linarith, by linarith⟩
    have hs1 : |t 0 - t 1| ≤ 1 / 200 := abs_le.2 ⟨by linarith, by linarith⟩
    have b0 := Z6a_small H (h := h 0 + h 1) (by linarith) hs0
    have b1 := Z6a_small H (h := h 0 - h 1) (by linarith) hs1
    refine (mul_le_mul b0 b1 (norm_nonneg _) (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [← Real.exp_add, Z6a_enorm2_sq]; congr 1; ring
  · intro h hh
    obtain ⟨ha, hb⟩ := hpar h _ hh
    simp_rw [hHsh]
    have ha' : |h 0 + h 1| ≤ 2 := by linarith
    have hb' : |h 0 - h 1| ≤ 2 := by linarith
    have key := fun t : Vec 2 => Z6a_pt2 H hC ha' hb' t
    have hr : ∀ t : Vec 2, 0 ≤ t 0 ^ 2 + t 1 ^ 2 := fun t => by positivity
    constructor
    · refine (lintegral_mono fun t => ?_).trans (le_of_eq (Z6a_lint_prod (K := 4 * C ^ 2) (by positivity)))
      rw [← ofReal_norm, norm_mul]
      refine ENNReal.ofReal_le_ofReal (le_trans ?_ (key t))
      exact le_mul_of_one_le_left (by positivity) (by linarith [hr t])
    · refine (lintegral_mono fun t => ?_).trans (le_of_eq (Z6a_lint_prod (K := 4 * C ^ 2) (by positivity)))
      rw [← ofReal_norm, norm_mul, ← ENNReal.ofReal_mul (sq_nonneg _), Z6a_enorm2_sq]
      refine ENNReal.ofReal_le_ofReal (le_trans ?_ (key t))
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end Zaitsev.Proved
