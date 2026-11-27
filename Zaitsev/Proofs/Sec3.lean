import Zaitsev.Imported
import Zaitsev.Proofs.Z96.Lemma71b

/-!
# Zaitsev (1998), Section 3 (WP3): Lemmas 3.2, 3.3, 3.1 from Lemma 2.14

Helpers take `h214 : Imported.Lemma214` as a hypothesis; the final theorems `Zaitsev.lemma_3_x`
instantiate it with `Zaitsev.Z96.lemma214`.  Helpers carry the prefix `Z3_`.

Proof strategy (simpler than the paper's inverse-function argument): on `[z, b]` the density
`v` is squeezed between `φ_σ(w ± λ(w)) (1 ± λ'(w))` (pointwise, from (2.17)), and these are
exact derivatives of `Φ_σ(w ± λ(w))`, so integrating gives (3.4) directly (change of variables).
For Lemma 3.3 the tail beyond `b` (bounded with (2.19)) is absorbed by the extra Gaussian mass
obtained from doubling the shift; for Lemma 3.1 the central part `|z| < 4σ` uses (2.17).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

namespace Zaitsev.Proved

/-! ## Gaussian helpers -/

theorem Z3_hv {σ : ℝ} (hσ : 0 < σ) : (σ ^ 2).toNNReal ≠ 0 := by
  simp only [ne_eq, Real.toNNReal_eq_zero, not_le]; exact pow_pos hσ 2

/-- the normalising constant of `φ_σ`. -/
def Z3_K (σ : ℝ) : ℝ := (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹

theorem Z3_K_pos {σ : ℝ} (hσ : 0 < σ) : 0 < Z3_K σ := by
  have : 0 < 2 * Real.pi * σ ^ 2 := by have := Real.pi_pos; have := pow_pos hσ 2; positivity
  exact inv_pos.2 (Real.sqrt_pos.2 this)

theorem Z3_K_eq {σ : ℝ} (hσ : 0 < σ) : Z3_K σ = 1 / (Real.sqrt (2 * Real.pi) * σ) := by
  rw [Z3_K, Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le, one_div]

/-- `1/(3σ) ≤ K ≤ 1/σ`. -/
theorem Z3_K_bounds {σ : ℝ} (hσ : 0 < σ) : 1 / (3 * σ) ≤ Z3_K σ ∧ Z3_K σ ≤ 1 / σ := by
  rw [Z3_K_eq hσ]
  have h1 : 1 ≤ Real.sqrt (2 * Real.pi) := by
    rw [Real.one_le_sqrt]; nlinarith [Real.pi_gt_three]
  have h2 : Real.sqrt (2 * Real.pi) ≤ 3 := by
    rw [Real.sqrt_le_left (by norm_num)]; nlinarith [Real.pi_lt_d2]
  constructor
  · apply one_div_le_one_div_of_le (by positivity); nlinarith
  · apply one_div_le_one_div_of_le hσ; nlinarith

theorem Z3_phiS_eq {σ : ℝ} (hσ : 0 < σ) (w : ℝ) :
    phiS σ w = Z3_K σ * Real.exp (-(w ^ 2) / (2 * σ ^ 2)) := by
  have hv : (((σ ^ 2).toNNReal : NNReal) : ℝ) = σ ^ 2 := Real.coe_toNNReal _ (by positivity)
  simp only [phiS, gaussianPDFReal, hv, sub_zero, Z3_K]

theorem Z3_phiS_cont {σ : ℝ} (hσ : 0 < σ) : Continuous (phiS σ) := by
  have : phiS σ = fun w => Z3_K σ * Real.exp (-(w ^ 2) / (2 * σ ^ 2)) :=
    funext (Z3_phiS_eq hσ)
  rw [this]; fun_prop

theorem Z3_phiS_int (σ : ℝ) : Integrable (phiS σ) := integrable_gaussianPDFReal 0 _

theorem Z3_phiS_nonneg (σ w : ℝ) : 0 ≤ phiS σ w := gaussianPDFReal_nonneg _ _ _

theorem Z3_phiS_pos {σ : ℝ} (hσ : 0 < σ) (w : ℝ) : 0 < phiS σ w :=
  gaussianPDFReal_pos _ _ _ (Z3_hv hσ)

theorem Z3_phiS_neg {σ : ℝ} (hσ : 0 < σ) (w : ℝ) : phiS σ (-w) = phiS σ w := by
  rw [Z3_phiS_eq hσ, Z3_phiS_eq hσ, neg_sq]

theorem Z3_phiS_le {σ : ℝ} (hσ : 0 < σ) (w : ℝ) : phiS σ w ≤ Z3_K σ := by
  rw [Z3_phiS_eq hσ]
  have : Real.exp (-(w ^ 2) / (2 * σ ^ 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    apply div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg w]) (by positivity)
  nlinarith [Z3_K_pos hσ]

theorem Z3_phiS_anti {σ : ℝ} (hσ : 0 < σ) {u w : ℝ} (h : |u| ≤ |w|) :
    phiS σ w ≤ phiS σ u := by
  rw [Z3_phiS_eq hσ, Z3_phiS_eq hσ]
  apply mul_le_mul_of_nonneg_left _ (Z3_K_pos hσ).le
  apply Real.exp_le_exp.2
  apply div_le_div_of_nonneg_right _ (by positivity)
  have : u ^ 2 ≤ w ^ 2 := sq_le_sq.2 h
  linarith

theorem Z3_PhiS_eq {σ : ℝ} (hσ : 0 < σ) (t : ℝ) : PhiS σ t = ∫ x in Iic t, phiS σ x := by
  rw [PhiS, cdf_eq_real, measureReal_def, gaussianReal_apply_eq_integral 0 (Z3_hv hσ)]
  exact ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun x _ => Z3_phiS_nonneg σ x)

theorem Z3_PhiS_sub {σ : ℝ} (hσ : 0 < σ) (a b : ℝ) :
    ∫ x in a..b, phiS σ x = PhiS σ b - PhiS σ a := by
  rw [Z3_PhiS_eq hσ, Z3_PhiS_eq hσ,
    intervalIntegral.integral_Iic_sub_Iic (Z3_phiS_int σ).integrableOn
      (Z3_phiS_int σ).integrableOn]

theorem Z3_phiS_total {σ : ℝ} (hσ : 0 < σ) : ∫ x, phiS σ x = 1 :=
  integral_gaussianPDFReal_eq_one 0 (Z3_hv hσ)

theorem Z3_PhiS_Ioi {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    ∫ x in Ioi t, phiS σ x = 1 - PhiS σ t := by
  have := integral_add_compl (measurableSet_Iic (a := t)) (Z3_phiS_int σ)
  rw [compl_Iic, Z3_phiS_total hσ] at this
  rw [Z3_PhiS_eq hσ]; linarith

theorem Z3_PhiS_mono (σ : ℝ) : Monotone (PhiS σ) := (cdf _).mono

theorem Z3_PhiS_le_one (σ t : ℝ) : PhiS σ t ≤ 1 := cdf_le_one _ t

theorem Z3_PhiS_neg {σ : ℝ} (hσ : 0 < σ) (t : ℝ) : PhiS σ (-t) = 1 - PhiS σ t := by
  rw [← Z3_PhiS_Ioi hσ, Z3_PhiS_eq hσ, ← integral_comp_neg_Ioi]
  simp only [Z3_phiS_neg hσ]

/-- mass lower bound: `(b - a) m ≤ Φ(b) - Φ(a)` if `φ ≥ m` on `[a, b]`. -/
theorem Z3_PhiS_gap {σ : ℝ} (hσ : 0 < σ) {a b m : ℝ} (hab : a ≤ b)
    (hm : ∀ x ∈ Icc a b, m ≤ phiS σ x) : (b - a) * m ≤ PhiS σ b - PhiS σ a := by
  rw [← Z3_PhiS_sub hσ]
  have := intervalIntegral.integral_mono_on hab (intervalIntegrable_const (μ := volume))
    ((Z3_phiS_cont hσ).intervalIntegrable a b) hm
  simpa [mul_comm] using this

theorem Z3_PhiS_lip {σ : ℝ} (hσ : 0 < σ) {a b : ℝ} (hab : a ≤ b) :
    PhiS σ b - PhiS σ a ≤ (b - a) * Z3_K σ := by
  rw [← Z3_PhiS_sub hσ]
  have := intervalIntegral.integral_mono_on hab ((Z3_phiS_cont hσ).intervalIntegrable a b)
    (intervalIntegrable_const (μ := volume)) (fun x _ => Z3_phiS_le hσ x)
  simpa [mul_comm] using this

/-! ## The shift `λ`, its derivative, and the exponent of (2.17) -/

/-- `λ(u) = c (P + Q + u Q/σ + τ u²/σ²)`, with `P = τ d^{3/2}`, `Q = τ d δ`. -/
def Z3_lam (c P Q τ σ u : ℝ) : ℝ := c * (P + Q + u * Q / σ + τ * u ^ 2 / σ ^ 2)

/-- `λ'(u)`. -/
def Z3_lamd (c Q τ σ u : ℝ) : ℝ := c * (Q / σ + 2 * τ * u / σ ^ 2)

/-- the exponent of (2.17): `c (τ/σ)(d^{3/2} + dδ(1 + w²/σ²) + |w|³/σ³)`. -/
def Z3_E (c P Q τ σ w : ℝ) : ℝ := c * (P / σ + Q / σ + Q * w ^ 2 / σ ^ 3 + τ * |w| ^ 3 / σ ^ 4)

theorem Z3_hasDeriv_lam (c P Q τ σ u : ℝ) :
    HasDerivAt (fun u => Z3_lam c P Q τ σ u) (Z3_lamd c Q τ σ u) u := by
  unfold Z3_lam Z3_lamd
  have h1 : HasDerivAt (fun u : ℝ => u * Q / σ) (Q / σ) u := by
    have := ((hasDerivAt_id' u).mul_const Q).div_const σ
    simpa using this
  have h2 : HasDerivAt (fun u : ℝ => τ * u ^ 2 / σ ^ 2) (2 * τ * u / σ ^ 2) u := by
    have := ((hasDerivAt_pow 2 u).const_mul τ).div_const (σ ^ 2)
    convert this using 1; push_cast; ring
  exact ((h1.const_add (P + Q)).add h2).const_mul c

theorem Z3_lam_nonneg {c P Q τ σ u : ℝ} (hc : 0 ≤ c) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hτ : 0 ≤ τ)
    (hσ : 0 < σ) (hu : 0 ≤ u) : 0 ≤ Z3_lam c P Q τ σ u := by
  unfold Z3_lam; positivity

theorem Z3_lamd_nonneg {c Q τ σ u : ℝ} (hc : 0 ≤ c) (hQ : 0 ≤ Q) (hτ : 0 ≤ τ)
    (hσ : 0 < σ) (hu : 0 ≤ u) : 0 ≤ Z3_lamd c Q τ σ u := by
  unfold Z3_lamd; positivity

theorem Z3_lam_mono {c P Q τ σ u u' : ℝ} (hc : 0 ≤ c) (hQ : 0 ≤ Q) (hτ : 0 ≤ τ)
    (hσ : 0 < σ) (hu : 0 ≤ u) (huu : u ≤ u') : Z3_lam c P Q τ σ u ≤ Z3_lam c P Q τ σ u' := by
  unfold Z3_lam
  apply mul_le_mul_of_nonneg_left _ hc
  have h1 : u * Q / σ ≤ u' * Q / σ :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right huu hQ) hσ.le
  have h2 : τ * u ^ 2 / σ ^ 2 ≤ τ * u' ^ 2 / σ ^ 2 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu huu 2) hτ)
      (by positivity)
  linarith

/-- the two exponent inequalities behind the pointwise comparison. -/
theorem Z3_expo {c P Q τ σ w : ℝ} (hc : 0 < c) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hτ : 0 ≤ τ)
    (hσ : 0 < σ) (hw : 4 * σ ≤ w) (hL : Z3_lam (4 * c) P Q τ σ w ≤ w / 8) :
    Z3_E c P Q τ σ w + 2 * Z3_lamd (4 * c) Q τ σ w ≤
        (w ^ 2 - (w - Z3_lam (4 * c) P Q τ σ w) ^ 2) / (2 * σ ^ 2) ∧
      Z3_E c P Q τ σ w + Z3_lamd (4 * c) Q τ σ w ≤
        ((w + Z3_lam (4 * c) P Q τ σ w) ^ 2 - w ^ 2) / (2 * σ ^ 2) := by
  have hw0 : 0 ≤ w := by linarith
  have hL0 := Z3_lam_nonneg (by linarith : (0:ℝ) ≤ 4 * c) hP hQ hτ hσ hw0
  set L := Z3_lam (4 * c) P Q τ σ w with hLdef
  have hs : 0 < σ ^ 2 := pow_pos hσ 2
  -- E ≤ L w /(4σ²)
  have hE : Z3_E c P Q τ σ w ≤ L * w / (4 * σ ^ 2) := by
    have : L * w / (4 * σ ^ 2) - Z3_E c P Q τ σ w = c * ((P + Q) * (w - σ) / σ ^ 2) := by
      rw [hLdef]; unfold Z3_lam Z3_E; rw [abs_of_nonneg hw0]; field_simp; ring
    have : 0 ≤ c * ((P + Q) * (w - σ) / σ ^ 2) := by
      apply mul_nonneg hc.le; apply div_nonneg _ hs.le
      exact mul_nonneg (by linarith) (by linarith)
    linarith
  have hd : Z3_lamd (4 * c) Q τ σ w ≤ L * w / (4 * σ ^ 2) := by
    have : L * w / (4 * σ ^ 2) - Z3_lamd (4 * c) Q τ σ w =
        c * (P * w / σ ^ 2 + Q * (w - 4 * σ) / σ ^ 2 + Q * w ^ 2 / σ ^ 3 +
          τ * w * (w ^ 2 - 8 * σ ^ 2) / σ ^ 4) := by
      rw [hLdef]; unfold Z3_lam Z3_lamd; field_simp; ring
    have : 0 ≤ c * (P * w / σ ^ 2 + Q * (w - 4 * σ) / σ ^ 2 + Q * w ^ 2 / σ ^ 3 +
          τ * w * (w ^ 2 - 8 * σ ^ 2) / σ ^ 4) := by
      apply mul_nonneg hc.le
      have h1 : 0 ≤ P * w / σ ^ 2 := by positivity
      have h2 : 0 ≤ Q * (w - 4 * σ) / σ ^ 2 :=
        div_nonneg (mul_nonneg hQ (by linarith)) hs.le
      have h3 : 0 ≤ Q * w ^ 2 / σ ^ 3 := by positivity
      have h4 : 0 ≤ τ * w * (w ^ 2 - 8 * σ ^ 2) / σ ^ 4 := by
        apply div_nonneg _ (by positivity)
        apply mul_nonneg (mul_nonneg hτ hw0); nlinarith
      linarith
    linarith
  constructor
  · have : (w ^ 2 - (w - L) ^ 2) / (2 * σ ^ 2) - 3 * (L * w / (4 * σ ^ 2)) =
        L * (w / 2 - L) / (2 * σ ^ 2) := by field_simp; ring
    have : 0 ≤ L * (w / 2 - L) / (2 * σ ^ 2) :=
      div_nonneg (mul_nonneg hL0 (by linarith)) (by positivity)
    linarith
  · have : ((w + L) ^ 2 - w ^ 2) / (2 * σ ^ 2) - 2 * (L * w / (4 * σ ^ 2)) =
        L * (w + L) / (2 * σ ^ 2) := by field_simp; ring
    have : 0 ≤ L * (w + L) / (2 * σ ^ 2) :=
      div_nonneg (mul_nonneg hL0 (by linarith)) (by positivity)
    linarith

theorem Z3_exp_neg_two_le {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1 / 2) :
    Real.exp (-(2 * a)) ≤ 1 - a := by
  have hq := Real.quadratic_le_exp_of_nonneg (by linarith : (0:ℝ) ≤ 2 * a)
  have hp : 0 < Real.exp (2 * a) := Real.exp_pos _
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ hp]
  nlinarith

/-- pointwise comparison on `[4σ, b]`. -/
theorem Z3_ptwise {c P Q τ σ w gw : ℝ} (hc : 0 < c) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hτ : 0 ≤ τ)
    (hσ : 0 < σ) (hw : 4 * σ ≤ w) (hL : Z3_lam (4 * c) P Q τ σ w ≤ w / 8)
    (hL' : Z3_lamd (4 * c) Q τ σ w ≤ 1 / 2) (hg : 0 < gw)
    (hgE : |Real.log (gw / phiS σ w)| ≤ Z3_E c P Q τ σ w) :
    gw ≤ phiS σ (w - Z3_lam (4 * c) P Q τ σ w) * (1 - Z3_lamd (4 * c) Q τ σ w) ∧
      phiS σ (w + Z3_lam (4 * c) P Q τ σ w) * (1 + Z3_lamd (4 * c) Q τ σ w) ≤ gw := by
  have hw0 : 0 ≤ w := by linarith
  have hd0 := Z3_lamd_nonneg (by linarith : (0:ℝ) ≤ 4 * c) hQ hτ hσ hw0
  obtain ⟨he1, he2⟩ := Z3_expo hc hP hQ hτ hσ hw hL
  set L := Z3_lam (4 * c) P Q τ σ w
  set L' := Z3_lamd (4 * c) Q τ σ w
  set E := Z3_E c P Q τ σ w
  have hφ := Z3_phiS_pos hσ w
  have hK := Z3_K_pos hσ
  have hs : 0 < 2 * σ ^ 2 := by positivity
  obtain ⟨hlo, hhi⟩ := abs_le.1 hgE
  have hr : 0 < gw / phiS σ w := div_pos hg hφ
  constructor
  · have h1 : gw / phiS σ w ≤ Real.exp E := by
      rw [← Real.log_le_iff_le_exp hr]; exact hhi
    have h2 : gw ≤ phiS σ w * Real.exp E := by rwa [div_le_iff₀ hφ, mul_comm] at h1
    refine h2.trans ?_
    rw [Z3_phiS_eq hσ, Z3_phiS_eq hσ, mul_assoc, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hK.le
    calc Real.exp (-w ^ 2 / (2 * σ ^ 2)) * Real.exp E
        = Real.exp (-(w - L) ^ 2 / (2 * σ ^ 2) + (E - (w ^ 2 - (w - L) ^ 2) / (2 * σ ^ 2))) := by
          rw [← Real.exp_add]; congr 1; field_simp; ring
      _ ≤ Real.exp (-(w - L) ^ 2 / (2 * σ ^ 2) + -(2 * L')) := by
          apply Real.exp_le_exp.2; linarith
      _ = Real.exp (-(w - L) ^ 2 / (2 * σ ^ 2)) * Real.exp (-(2 * L')) := Real.exp_add _ _
      _ ≤ Real.exp (-(w - L) ^ 2 / (2 * σ ^ 2)) * (1 - L') :=
          mul_le_mul_of_nonneg_left (Z3_exp_neg_two_le hd0 hL') (Real.exp_pos _).le
  · have h1 : Real.exp (-E) ≤ gw / phiS σ w := by
      rw [← Real.le_log_iff_exp_le hr]; exact hlo
    have h2 : phiS σ w * Real.exp (-E) ≤ gw := by rwa [le_div_iff₀ hφ, mul_comm] at h1
    refine le_trans ?_ h2
    rw [Z3_phiS_eq hσ, Z3_phiS_eq hσ, mul_assoc, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hK.le
    calc Real.exp (-(w + L) ^ 2 / (2 * σ ^ 2)) * (1 + L')
        ≤ Real.exp (-(w + L) ^ 2 / (2 * σ ^ 2)) * Real.exp L' := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          linarith [Real.add_one_le_exp L']
      _ = Real.exp (-(w + L) ^ 2 / (2 * σ ^ 2) + L') := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-w ^ 2 / (2 * σ ^ 2) + -E) := by
          apply Real.exp_le_exp.2
          have : -(w + L) ^ 2 / (2 * σ ^ 2) = -w ^ 2 / (2 * σ ^ 2) -
              ((w + L) ^ 2 - w ^ 2) / (2 * σ ^ 2) := by field_simp; ring
          linarith
      _ = Real.exp (-w ^ 2 / (2 * σ ^ 2)) * Real.exp (-E) := Real.exp_add _ _

/-! ## Integrated comparison on `[z, b]` (the core of Lemma 3.2) -/

theorem Z3_band {c P Q τ σ z b : ℝ} {g : ℝ → ℝ} (hc : 0 < c) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hτ : 0 ≤ τ) (hσ : 0 < σ) (hz : 4 * σ ≤ z) (hzb : z ≤ b)
    (hg : IntervalIntegrable g volume z b)
    (hgE : ∀ w ∈ Icc z b, 0 < g w ∧ |Real.log (g w / phiS σ w)| ≤ Z3_E c P Q τ σ w)
    (hL : ∀ w ∈ Icc z b, Z3_lam (4 * c) P Q τ σ w ≤ w / 8)
    (hL' : ∀ w ∈ Icc z b, Z3_lamd (4 * c) Q τ σ w ≤ 1 / 2) :
    PhiS σ (b + Z3_lam (4 * c) P Q τ σ b) - PhiS σ (z + Z3_lam (4 * c) P Q τ σ z) ≤
        ∫ w in z..b, g w ∧
      ∫ w in z..b, g w ≤
        PhiS σ (b - Z3_lam (4 * c) P Q τ σ b) - PhiS σ (z - Z3_lam (4 * c) P Q τ σ z) := by
  have hcd : Continuous fun x => Z3_lamd (4 * c) Q τ σ x := by unfold Z3_lamd; fun_prop
  have hcl : Continuous fun x => Z3_lam (4 * c) P Q τ σ x := by unfold Z3_lam; fun_prop
  have hφc := Z3_phiS_cont hσ
  constructor
  · have hf : ∀ x ∈ uIcc z b, HasDerivAt (fun u => u + Z3_lam (4 * c) P Q τ σ u)
        (1 + Z3_lamd (4 * c) Q τ σ x) x :=
      fun x _ => (hasDerivAt_id' x).add (Z3_hasDeriv_lam _ _ _ _ _ x)
    have heq := intervalIntegral.integral_comp_mul_deriv hf
      (continuous_const.add hcd).continuousOn hφc
    rw [Z3_PhiS_sub hσ] at heq
    rw [← heq]
    apply intervalIntegral.integral_mono_on hzb _ hg
    · intro w hw
      exact (Z3_ptwise hc hP hQ hτ hσ (hz.trans hw.1) (hL w hw) (hL' w hw) (hgE w hw).1
        (hgE w hw).2).2
    · exact ((hφc.comp (continuous_id.add hcl)).mul
        (continuous_const.add hcd)).intervalIntegrable _ _
  · have hf : ∀ x ∈ uIcc z b, HasDerivAt (fun u => u - Z3_lam (4 * c) P Q τ σ u)
        (1 - Z3_lamd (4 * c) Q τ σ x) x :=
      fun x _ => (hasDerivAt_id' x).sub (Z3_hasDeriv_lam _ _ _ _ _ x)
    have heq := intervalIntegral.integral_comp_mul_deriv hf
      (continuous_const.sub hcd).continuousOn hφc
    rw [Z3_PhiS_sub hσ] at heq
    rw [← heq]
    apply intervalIntegral.integral_mono_on hzb hg
    · exact ((hφc.comp (continuous_id.sub hcl)).mul
        (continuous_const.sub hcd)).intervalIntegrable _ _
    · intro w hw
      exact (Z3_ptwise hc hP hQ hτ hσ (hz.trans hw.1) (hL w hw) (hL' w hw) (hgE w hw).1
        (hgE w hw).2).1

/-- smallness of `λ` and `λ'` on `[4σ, b]`. -/
theorem Z3_lam_small {c e P Q τ σ w b : ℝ} (hc : 0 < c) (he0 : 0 ≤ e) (he : c * e ≤ 1 / 128)
    (hP0 : 0 ≤ P) (_hQ0 : 0 ≤ Q) (hτ : 0 ≤ τ) (hσ : 0 < σ) (hP : P ≤ e * σ) (hQ : Q ≤ e * σ)
    (hb : τ * b ≤ e * σ ^ 2) (hw : 4 * σ ≤ w) (hwb : w ≤ b) :
    Z3_lam (4 * c) P Q τ σ w ≤ w / 8 ∧ Z3_lamd (4 * c) Q τ σ w ≤ 1 / 2 := by
  have hw0 : 0 ≤ w := by linarith
  have hs : 0 < σ ^ 2 := pow_pos hσ 2
  have hτw : τ * w / σ ^ 2 ≤ e := by
    rw [div_le_iff₀ hs]; nlinarith
  have hQs : Q / σ ≤ e := by rw [div_le_iff₀ hσ]; linarith
  have e1 : Z3_lam (4 * c) P Q τ σ w = 4 * c * (P + Q + w * (Q / σ) + w * (τ * w / σ ^ 2)) := by
    unfold Z3_lam; ring
  have e2 : Z3_lamd (4 * c) Q τ σ w = 4 * c * (Q / σ + 2 * (τ * w / σ ^ 2)) := by
    unfold Z3_lamd; ring
  rw [e1, e2]
  constructor
  · have h1 : P + Q + w * (Q / σ) + w * (τ * w / σ ^ 2) ≤ 4 * e * w := by
      have := mul_le_mul_of_nonneg_left hQs hw0
      have := mul_le_mul_of_nonneg_left hτw hw0
      nlinarith
    have h2 : 4 * c * (P + Q + w * (Q / σ) + w * (τ * w / σ ^ 2)) ≤ 4 * c * (4 * e * w) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right he hw0]
  · have h1 : Q / σ + 2 * (τ * w / σ ^ 2) ≤ 3 * e := by linarith
    have h2 : 4 * c * (Q / σ + 2 * (τ * w / σ ^ 2)) ≤ 4 * c * (3 * e) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    nlinarith

/-- the core of Lemma 3.2 for a generic density `g` satisfying (2.17) on `[z, b]`. -/
theorem Z3_core32 {c e P Q τ σ z b : ℝ} {g : ℝ → ℝ} (hc : 0 < c) (he0 : 0 ≤ e)
    (he : c * e ≤ 1 / 128)
    (hP0 : 0 ≤ P) (hQ0 : 0 ≤ Q) (hτ : 0 ≤ τ) (hσ : 0 < σ) (hP : P ≤ e * σ) (hQ : Q ≤ e * σ)
    (hb : τ * b ≤ e * σ ^ 2) (hz : 4 * σ ≤ z) (hzb : z ≤ b)
    (hg : IntervalIntegrable g volume z b)
    (hgE : ∀ w ∈ Icc z b, 0 < g w ∧ |Real.log (g w / phiS σ w)| ≤ Z3_E c P Q τ σ w) :
    PhiS σ b - PhiS σ (z + Z3_lam (4 * c) P Q τ σ z) ≤ ∫ w in z..b, g w ∧
      ∫ w in z..b, g w ≤ 1 - PhiS σ (z - Z3_lam (4 * c) P Q τ σ z) ∧
      Z3_lam (4 * c) P Q τ σ z ≤ z / 8 := by
  have hsm := fun w (hw : w ∈ Icc z b) =>
    Z3_lam_small hc he0 he hP0 hQ0 hτ hσ hP hQ hb (hz.trans hw.1) hw.2
  obtain ⟨h1, h2⟩ := Z3_band hc hP0 hQ0 hτ hσ hz hzb hg hgE (fun w hw => (hsm w hw).1)
    (fun w hw => (hsm w hw).2)
  have hb0 : 0 ≤ b := by linarith
  have hlb := Z3_lam_nonneg (by linarith : (0:ℝ) ≤ 4 * c) hP0 hQ0 hτ hσ hb0 (Q := Q) (P := P)
  refine ⟨le_trans ?_ h1, h2.trans ?_, (hsm z ⟨le_rfl, hzb⟩).1⟩
  · have := Z3_PhiS_mono σ (by linarith : b ≤ b + Z3_lam (4 * c) P Q τ σ b)
    linarith
  · have := Z3_PhiS_le_one σ (b - Z3_lam (4 * c) P Q τ σ b)
    linarith

/-! ## Facts about the setting of Lemma 2.14 -/

theorem Z3_rpow {D : ℝ} (hD : 0 ≤ D) : D ^ ((3 : ℝ) / 2) = D * Real.sqrt D := by
  rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add' hD (by norm_num), Real.rpow_one,
    Real.sqrt_eq_rpow]

theorem Z3_enorm2_le {d : ℕ} (x : Vec d) : enorm2 x ≤ Real.sqrt ((d : ℝ) + 1) * ‖x‖ := by
  unfold enorm2
  have h1 : ∑ i, x i ^ 2 ≤ ∑ _i : Fin d, ‖x‖ ^ 2 := by
    apply Finset.sum_le_sum; intro i _
    have : |x i| ≤ ‖x‖ := by
      have := norm_le_pi_norm x i
      rwa [Real.norm_eq_abs] at this
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  calc Real.sqrt (∑ i, x i ^ 2) ≤ Real.sqrt (d * ‖x‖ ^ 2) := Real.sqrt_le_sqrt h1
    _ = Real.sqrt d * ‖x‖ := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    _ ≤ Real.sqrt ((d : ℝ) + 1) * ‖x‖ :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) (norm_nonneg _)

theorem Z3_Q_le {d : ℕ} {τ σ c : ℝ} {x' : Vec d} (hτ : 0 < τ) (hσ : 0 < σ)
    (hx : ‖x'‖ ≤ c * σ ^ 2 / (((d : ℝ) + 1) ^ ((3 : ℝ) / 2) * τ)) :
    τ * ((d : ℝ) + 1) * (enorm2 x' / σ) ≤ c * σ := by
  have hD : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hr := Z3_rpow hD.le
  have hpos : 0 < ((d : ℝ) + 1) ^ ((3 : ℝ) / 2) * τ := by positivity
  rw [le_div_iff₀ hpos] at hx
  have he := Z3_enorm2_le x'
  rw [mul_div_assoc', div_le_iff₀ hσ]
  have hsq : 0 ≤ Real.sqrt ((d : ℝ) + 1) := Real.sqrt_nonneg _
  calc τ * ((d : ℝ) + 1) * enorm2 x' ≤ τ * ((d : ℝ) + 1) * (Real.sqrt ((d : ℝ) + 1) * ‖x'‖) :=
        mul_le_mul_of_nonneg_left he (by positivity)
    _ = ‖x'‖ * (((d : ℝ) + 1) ^ ((3 : ℝ) / 2) * τ) := by rw [hr]; ring
    _ ≤ c * σ ^ 2 := hx
    _ = c * σ * σ := by ring

theorem Z3_E_eq {D τ σ e c w : ℝ} (hσ : 0 < σ) :
    c * (τ / σ) * (D ^ ((3 : ℝ) / 2) + D * (e / σ) * (1 + w ^ 2 / σ ^ 2) + |w| ^ 3 / σ ^ 3) =
      Z3_E c (τ * D ^ ((3 : ℝ) / 2)) (τ * D * (e / σ)) τ σ w := by
  unfold Z3_E; field_simp; ring

theorem Z3_E_neg (c P Q τ σ w : ℝ) : Z3_E c P Q τ σ (-w) = Z3_E c P Q τ σ w := by
  simp only [Z3_E, abs_neg, neg_sq]

/-- basic properties of `v = condDensShift`: integrable, nonnegative, total mass `1`. -/
theorem Z3_v_basic {d : ℕ} {τ : ℝ} {F : Measure (Vec (d + 1))} {p : Vec (d + 1) → ℝ}
    {x' : Vec d} (hp : IsContDensity F p) (hpos : 0 < condDensShift τ F p x' 0) :
    Integrable (condDensShift τ F p x') ∧ (∀ w, 0 ≤ condDensShift τ F p x' w) ∧
      ∫ w, condDensShift τ F p x' w = 1 := by
  have hq : Integrable (fun w => p (Fin.snoc (α := fun _ => ℝ) x' w)) := by
    by_contra h
    have : margDens p x' = 0 := integral_undef h
    simp [condDensShift, this] at hpos
  have hm0 : 0 ≤ margDens p x' := integral_nonneg (fun w => hp.2.1 _)
  have hm : margDens p x' ≠ 0 := by
    intro h; simp [condDensShift, h] at hpos
  refine ⟨?_, fun w => div_nonneg (hp.2.1 _) hm0, ?_⟩
  · exact (hq.comp_add_right (y0 τ F x')).div_const _
  · unfold condDensShift
    rw [integral_div, integral_add_right_eq_self
      (fun w => p (Fin.snoc (α := fun _ => ℝ) x' w)) (y0 τ F x')]
    exact div_self hm

/-- `Imported.Lemma214` repackaged for Section 3 (with `v` integrable, of total mass `1`, and
the exponent of (2.17) written as `Z3_E`). -/
theorem Z3_inst (h214 : Imported.Lemma214) :
    ∃ a1 a2 a3 a4 a5 a6 : ℝ, 0 < a1 ∧ 0 < a2 ∧ 0 < a3 ∧ 0 < a4 ∧ 0 < a5 ∧ 0 < a6 ∧
    ∀ (d : ℕ) (τ σ : ℝ) (F : Measure (Vec (d + 1))), Hyp214 d τ σ F →
      τ * ((d : ℝ) + 1) ^ ((3 : ℝ) / 2) ≤ a1 * σ →
      ∀ p, IsContDensity F p →
      ∀ x' : Vec d, ‖x'‖ ≤ a2 * σ ^ 2 / (((d : ℝ) + 1) ^ ((3 : ℝ) / 2) * τ) →
      0 < τ ∧ 0 < σ ∧ Integrable (condDensShift τ F p x') ∧
      (∀ w, 0 ≤ condDensShift τ F p x' w) ∧ ∫ w, condDensShift τ F p x' w = 1 ∧
      (∀ w : ℝ, |w| ≤ a3 * σ ^ 2 / (((d : ℝ) + 1) * τ) →
        0 < condDensShift τ F p x' w ∧
        |Real.log (condDensShift τ F p x' w / phiS σ w)| ≤
          Z3_E a4 (τ * ((d : ℝ) + 1) ^ ((3 : ℝ) / 2)) (τ * ((d : ℝ) + 1) * (enorm2 x' / σ))
            τ σ w) ∧
      (∀ w : ℝ, condDensShift τ F p x' w ≤
        a5 / σ * Real.exp (-(min (w ^ 2 / (4 * σ ^ 2)) (a6 * |w| / (((d : ℝ) + 1) * τ))))) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, ha1, ha2, ha3, ha4, ha5, ha6, H⟩ := h214
  refine ⟨a1, a2, a3, a4, a5, a6, ha1, ha2, ha3, ha4, ha5, ha6, ?_⟩
  intro d τ σ F hF h1 p hp x' hx
  have hτ : 0 < τ := hF.1
  have hσ : 0 < σ := hF.2.1.2.1
  obtain ⟨-, Hp⟩ := H d τ σ F hF h1
  obtain ⟨-, -, H217, H219⟩ := Hp p hp x' hx
  have hE : ∀ w : ℝ, |w| ≤ a3 * σ ^ 2 / (((d : ℝ) + 1) * τ) →
      0 < condDensShift τ F p x' w ∧
      |Real.log (condDensShift τ F p x' w / phiS σ w)| ≤
        Z3_E a4 (τ * ((d : ℝ) + 1) ^ ((3 : ℝ) / 2)) (τ * ((d : ℝ) + 1) * (enorm2 x' / σ))
          τ σ w := fun w hw => ⟨(H217 w hw).1.1, by rw [← Z3_E_eq hσ]; exact (H217 w hw).1.2⟩
  have h0 : |(0:ℝ)| ≤ a3 * σ ^ 2 / (((d : ℝ) + 1) * τ) := by
    rw [abs_zero]; positivity
  obtain ⟨hI, hN, h1'⟩ := Z3_v_basic hp (hE 0 h0).1
  exact ⟨hτ, hσ, hI, hN, h1', hE, H219⟩

theorem Z3_enorm2_nonneg {d : ℕ} (x : Vec d) : 0 ≤ enorm2 x := Real.sqrt_nonneg _

/-- `τ * (σ²·m/(Dτ)) ≤ m σ²`. -/
theorem Z3_tau_b {D τ σ m : ℝ} (hD : 1 ≤ D) (hτ : 0 < τ) (hm : 0 ≤ m) :
    τ * (m * σ ^ 2 / (D * τ)) ≤ m * σ ^ 2 := by
  have : τ * (m * σ ^ 2 / (D * τ)) = m * σ ^ 2 / D := by field_simp
  rw [this]
  exact div_le_self (by positivity) hD

theorem Z3_div_mono {a a' x y : ℝ} (h : a ≤ a') (hx : 0 ≤ x) (hy : 0 ≤ y) :
    a * x / y ≤ a' * x / y :=
  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h hx) hy

/-! ## Lemma 3.2 -/

/-- **Lemma 3.2** (p. 53), (3.3)–(3.6) (the paper's `λ(z)` is `lamf z`).
(3.5) is stated exactly as printed (the bounds are the `φ_σ`-integrals of (3.4), which is the
same as the reflected ones by symmetry of `φ_σ`). -/
theorem _root_.Zaitsev.lemma_3_2 :
    ∃ c₅ c₆ c₇ c₈ : ℝ, 0 < c₅ ∧ 0 < c₆ ∧ 0 < c₇ ∧ 0 < c₈ ∧
      ∀ (d : ℕ) (τ σ : ℝ) (F : Measure (Vec (d + 1))), Hyp214 d τ σ F →
        τ * ((d : ℝ) + 1) ^ ((3 : ℝ) / 2) ≤ c₅ * σ →
        ∀ p, IsContDensity F p →
        ∀ x' : Vec d, ‖x'‖ ≤ c₆ * σ ^ 2 / (((d : ℝ) + 1) ^ ((3 : ℝ) / 2) * τ) →
          let δ := enorm2 x' / σ
          let b := c₇ * σ ^ 2 / (((d : ℝ) + 1) * τ)
          let lamf : ℝ → ℝ := fun u => c₈ * τ * (((d : ℝ) + 1) ^ ((3 : ℝ) / 2) +
            ((d : ℝ) + 1) * δ + u * (((d : ℝ) + 1) * δ / σ + u / σ ^ 2))
          let v := condDensShift τ F p x'
          ∀ z : ℝ, 4 * σ ≤ z → z ≤ b →
            ((∫ u in (z + lamf (2 * z))..b, phiS σ u) ≤ ∫ y in z..b, v y ∧
              (∫ y in z..b, v y) ≤ ∫ u in Set.Ioi (z - lamf z), phiS σ u) ∧
            ((∫ u in (z + lamf (2 * z))..b, phiS σ u) ≤ ∫ y in (-b)..(-z), v y ∧
              (∫ y in (-b)..(-z), v y) ≤ ∫ u in Set.Ioi (z - lamf z), phiS σ u) ∧
            lamf z ≤ z / 8 := by
  have h214 : Imported.Lemma214 := Zaitsev.Z96.lemma214
  obtain ⟨a1, a2, a3, a4, a5, a6, ha1, ha2, ha3, ha4, ha5, ha6, H⟩ := Z3_inst h214
  set e := 1 / (128 * a4) with he_def
  have he : 0 < e := by positivity
  have hae : a4 * e ≤ 1 / 128 := by rw [he_def]; field_simp; rfl
  refine ⟨min a1 e, min a2 e, min a3 e, 4 * a4, lt_min ha1 he, lt_min ha2 he, lt_min ha3 he,
    by positivity, ?_⟩
  intro d τ σ F hF hτσ p hp x' hx' δ b lamf v z hz hzb
  have hσ' : 0 < σ := hF.2.1.2.1
  have hτ' : 0 < τ := hF.1
  have hD0 : (0:ℝ) < (d : ℝ) + 1 := by positivity
  have hD1 : (1:ℝ) ≤ (d : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) d; linarith
  obtain ⟨hτ, hσ, hI, -, -, hE, -⟩ := H d τ σ F hF
    (hτσ.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hσ'.le)) p hp x'
    (hx'.trans (Z3_div_mono (min_le_left _ _) (sq_nonneg _) (by positivity)))
  set P := τ * ((d : ℝ) + 1) ^ ((3 : ℝ) / 2) with hPdef
  set Q := τ * ((d : ℝ) + 1) * (enorm2 x' / σ) with hQdef
  have hP0 : 0 ≤ P := by positivity
  have hQ0 : 0 ≤ Q := by have := Z3_enorm2_nonneg x'; positivity
  have hP : P ≤ e * σ := hτσ.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hσ.le)
  have hQ : Q ≤ e * σ :=
    Z3_Q_le hτ hσ (hx'.trans (Z3_div_mono (min_le_right _ _) (sq_nonneg _) (by positivity)))
  have hb : τ * b ≤ e * σ ^ 2 :=
    (Z3_tau_b hD1 hτ (lt_min ha3 he).le).trans
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
  have hlam : ∀ u, lamf u = Z3_lam (4 * a4) P Q τ σ u := by
    intro u; simp only [lamf, δ, Z3_lam, hPdef, hQdef]; ring
  have hba : b ≤ a3 * σ ^ 2 / (((d : ℝ) + 1) * τ) :=
    Z3_div_mono (min_le_left _ _) (sq_nonneg _) (by positivity)
  have hzb' : ∀ w ∈ Icc z b, |w| ≤ a3 * σ ^ 2 / (((d : ℝ) + 1) * τ) := by
    intro w hw; rw [abs_of_nonneg (by linarith [hw.1])]; exact hw.2.trans hba
  have hc1 := Z3_core32 ha4 he.le hae hP0 hQ0 hτ.le hσ hP hQ hb hz hzb
    (hI.intervalIntegrable (a := z) (b := b)) (fun w hw => hE w (hzb' w hw))
  have hc2 := Z3_core32 (g := fun y => v (-y)) ha4 he.le hae hP0 hQ0 hτ.le hσ hP hQ hb hz hzb
    ((hI.comp_neg).intervalIntegrable (a := z) (b := b)) (by
      intro w hw
      have := hE (-w) (by rw [abs_neg]; exact hzb' w hw)
      rwa [Z3_phiS_neg hσ, Z3_E_neg] at this)
  have hneg : (∫ y in (-b)..(-z), v y) = ∫ y in z..b, v (-y) := by
    rw [intervalIntegral.integral_comp_neg]
  have hz0 : 0 ≤ z := by linarith
  have hmono := Z3_PhiS_mono σ (by
    have := Z3_lam_mono (P := P) (by linarith : (0:ℝ) ≤ 4 * a4) hQ0 hτ.le hσ hz0
      (by linarith : z ≤ 2 * z)
    linarith : z + Z3_lam (4 * a4) P Q τ σ z ≤ z + Z3_lam (4 * a4) P Q τ σ (2 * z))
  simp only [hlam, Z3_PhiS_sub hσ, Z3_PhiS_Ioi hσ, hneg]
  refine ⟨⟨?_, hc1.2.1⟩, ⟨?_, hc2.2.1⟩, hc1.2.2⟩
  · linarith [hc1.1]
  · linarith [hc2.1]

/-! ## Tails (for Lemma 3.3) -/

theorem Z3_exp_cmp {A B α β : ℝ} (hA : 0 < A) (h : B ≤ A * (β - α)) :
    B * Real.exp (-β) < A * Real.exp (-α) := by
  have h1 : β - α < Real.exp (β - α) := by linarith [Real.add_one_le_exp (β - α)]
  have h2 : B < A * Real.exp (β - α) := lt_of_le_of_lt h (mul_lt_mul_of_pos_left h1 hA)
  have h3 : A * Real.exp (-α) = A * Real.exp (β - α) * Real.exp (-β) := by
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [h3]; exact mul_lt_mul_of_pos_right h2 (Real.exp_pos _)

theorem Z3_int_exp_Ioi {k b : ℝ} (hk : 0 < k) :
    ∫ w in Ioi b, Real.exp (-k * w) = Real.exp (-k * b) / k := by
  rw [integral_exp_mul_Ioi (by linarith) b, neg_div_neg_eq]

/-- tail of a density obeying (2.19). -/
theorem Z3_tail_g {a5 a6 σ R b : ℝ} {g : ℝ → ℝ} (hσ : 0 < σ) (hR : 0 < R) (hb : 0 < b)
    (ha5 : 0 < a5) (ha6 : 0 < a6) (hg : Integrable g)
    (hg19 : ∀ w, g w ≤ a5 / σ * Real.exp (-(min (w ^ 2 / (4 * σ ^ 2)) (a6 * |w| / R)))) :
    ∫ w in Ioi b, g w ≤ a5 / σ * (Real.exp (-(b / (4 * σ ^ 2)) * b) / (b / (4 * σ ^ 2)) +
      Real.exp (-(a6 / R) * b) / (a6 / R)) := by
  have hk1 : 0 < b / (4 * σ ^ 2) := by positivity
  have hk2 : 0 < a6 / R := by positivity
  have hi1 := integrableOn_exp_mul_Ioi (neg_neg_of_pos hk1) b
  have hi2 := integrableOn_exp_mul_Ioi (neg_neg_of_pos hk2) b
  have key : ∫ w in Ioi b, g w ≤ ∫ w in Ioi b, a5 / σ * (Real.exp (-(b / (4 * σ ^ 2)) * w) +
      Real.exp (-(a6 / R) * w)) := by
    apply setIntegral_mono_on hg.integrableOn ((hi1.add hi2).const_mul _) measurableSet_Ioi
    intro w hw
    have hw' : b < w := hw
    refine (hg19 w).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    show Real.exp (-(min (w ^ 2 / (4 * σ ^ 2)) (a6 * |w| / R))) ≤
      Real.exp (-(b / (4 * σ ^ 2)) * w) + Real.exp (-(a6 / R) * w)
    rcases min_choice (w ^ 2 / (4 * σ ^ 2)) (a6 * |w| / R) with h | h <;> rw [h]
    · have : Real.exp (-(w ^ 2 / (4 * σ ^ 2))) ≤ Real.exp (-(b / (4 * σ ^ 2)) * w) := by
        apply Real.exp_le_exp.2
        have : b / (4 * σ ^ 2) * w ≤ w ^ 2 / (4 * σ ^ 2) := by
          rw [div_mul_eq_mul_div]
          apply div_le_div_of_nonneg_right _ (by positivity); nlinarith
        linarith
      linarith [Real.exp_pos (-(a6 / R) * w)]
    · have : -(a6 * |w| / R) = -(a6 / R) * w := by
        rw [abs_of_pos (hb.trans hw')]; ring
      rw [this]; linarith [Real.exp_pos (-(b / (4 * σ ^ 2)) * w)]
  refine key.trans (le_of_eq ?_)
  rw [integral_const_mul, integral_add hi1 hi2, Z3_int_exp_Ioi hk1, Z3_int_exp_Ioi hk2]

/-- Gaussian tail. -/
theorem Z3_gauss_tail {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) :
    1 - PhiS σ t ≤ Z3_K σ * (Real.exp (-(t / (2 * σ ^ 2)) * t) / (t / (2 * σ ^ 2))) := by
  have hk : 0 < t / (2 * σ ^ 2) := by positivity
  have hi := integrableOn_exp_mul_Ioi (neg_neg_of_pos hk) t
  rw [← Z3_PhiS_Ioi hσ, ← Z3_int_exp_Ioi hk, ← integral_const_mul]
  apply setIntegral_mono_on (Z3_phiS_int σ).integrableOn (hi.const_mul _) measurableSet_Ioi
  intro w hw
  have hw' : t < w := hw
  rw [Z3_phiS_eq hσ]
  apply mul_le_mul_of_nonneg_left _ (Z3_K_pos hσ).le
  apply Real.exp_le_exp.2
  have : t / (2 * σ ^ 2) * w ≤ w ^ 2 / (2 * σ ^ 2) := by
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity); nlinarith
  rw [neg_div]; linarith

/-- the core of Lemma 3.3 for a generic density `g` obeying (2.17) on `[z, b]` and (2.19). -/
theorem Z3_core33 {a4 a5 a6 e c7 c13 P Q τ σ R z : ℝ} {g : ℝ → ℝ}
    (ha4 : 0 < a4) (ha5 : 0 < a5) (ha6 : 0 < a6) (he0 : 0 ≤ e) (hae : a4 * e ≤ 1 / 128)
    (hc7 : 0 < c7) (hc13 : 0 < c13) (hc13a : c13 ≤ a6 / 4) (hc13c : c13 ≤ c7 / 4)
    (hP0 : 0 ≤ P) (hQ0 : 0 ≤ Q) (hτ : 0 ≤ τ) (hσ : 0 < σ) (hP : P ≤ e * σ) (hQ : Q ≤ e * σ)
    (hR : 0 < R) (hRP : R ≤ P) (hb : τ * (c7 * σ ^ 2 / R) ≤ e * σ ^ 2)
    (hbig : (a5 * (4 / c7 + 1 / a6) / (4 * a4 / 3) + 2 / c7 / (4 * a4 / 3)) * R ^ 2 ≤
      c13 ^ 2 * σ ^ 2)
    (hz : 4 * σ ≤ z) (hzc : z ≤ c13 * σ ^ 2 / R)
    (hg : Integrable g) (hg0 : ∀ w, 0 ≤ g w)
    (hgE : ∀ w ∈ Icc z (c7 * σ ^ 2 / R),
      0 < g w ∧ |Real.log (g w / phiS σ w)| ≤ Z3_E a4 P Q τ σ w)
    (hg19 : ∀ w, g w ≤ a5 / σ * Real.exp (-(min (w ^ 2 / (4 * σ ^ 2)) (a6 * |w| / R)))) :
    1 - PhiS σ (z + 2 * Z3_lam (4 * a4) P Q τ σ z) < ∫ w in Ioi z, g w ∧
      ∫ w in Ioi z, g w < 1 - PhiS σ (z - 2 * Z3_lam (4 * a4) P Q τ σ z) ∧
      Z3_lam (4 * a4) P Q τ σ z ≤ z / 8 := by
  set L := Z3_lam (4 * a4) P Q τ σ z with hLdef
  set b := c7 * σ ^ 2 / R with hbdef
  have hR2 : 0 < R ^ 2 := pow_pos hR 2
  have hs2 : 0 < σ ^ 2 := pow_pos hσ 2
  have hb0 : 0 < b := by positivity
  have hz0 : 0 ≤ z := by linarith
  have hzb : z ≤ b := hzc.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith) hs2.le) hR.le)
  obtain ⟨c1, c2, c3⟩ := Z3_core32 ha4 he0 hae hP0 hQ0 hτ hσ hP hQ hb hz hzb
    hg.intervalIntegrable hgE
  refine ⟨?_, ?_, c3⟩
  rotate_left
  all_goals
    have hsplit : (∫ w in z..b, g w) + ∫ w in Ioi b, g w = ∫ w in Ioi z, g w :=
      intervalIntegral.integral_interval_add_Ioi hg.integrableOn hg.integrableOn
    have htail0 : 0 ≤ ∫ w in Ioi b, g w := setIntegral_nonneg measurableSet_Ioi (fun w _ => hg0 w)
    have hL0 : 4 * a4 * R ≤ L := by
      rw [hLdef]; unfold Z3_lam
      have : 0 ≤ Q + z * Q / σ + τ * z ^ 2 / σ ^ 2 := by positivity
      have h1 : R ≤ P + Q + z * Q / σ + τ * z ^ 2 / σ ^ 2 := by linarith
      exact mul_le_mul_of_nonneg_left h1 (by linarith)
    have hLnn : 0 ≤ L := by have : 0 ≤ 4 * a4 * R := by positivity
                            linarith
    set W := c13 ^ 2 * σ ^ 2 / R ^ 2 with hWdef
    set A := 4 * a4 / 3 with hAdef
    have hA : 0 < A := by positivity
    have hW0 : 0 ≤ W := by positivity
    have hR0W : a5 * (4 / c7 + 1 / a6) / A + 2 / c7 / A ≤ W := by
      rw [hWdef, le_div_iff₀ hR2]; exact hbig
    have hc13sq : 16 * c13 ^ 2 ≤ c7 ^ 2 := by
      calc 16 * c13 ^ 2 = 16 * (c13 * c13) := by ring
        _ ≤ 16 * (c7 / 4 * (c7 / 4)) := by gcongr
        _ = c7 ^ 2 := by ring
    have hc13sq' : 16 * c13 ^ 2 ≤ a6 * c7 := by
      calc 16 * c13 ^ 2 = 16 * (c13 * c13) := by ring
        _ ≤ 16 * (a6 / 4 * (c7 / 4)) := by gcongr
        _ = a6 * c7 := by ring
    have hz2 : z ^ 2 / (2 * σ ^ 2) ≤ W / 2 := by
      have h1 : z ^ 2 ≤ (c13 * σ ^ 2 / R) ^ 2 := pow_le_pow_left₀ hz0 hzc 2
      have h2 : (c13 * σ ^ 2 / R) ^ 2 / (2 * σ ^ 2) = W / 2 := by
        rw [hWdef]; field_simp
      rw [← h2]; exact div_le_div_of_nonneg_right h1 (by positivity)
    have hK := Z3_K_bounds hσ
    have hRs : 0 < R / σ := by positivity
  · -- upper bound
    have hG1 : L * phiS σ z ≤ PhiS σ (z - L) - PhiS σ (z - 2 * L) := by
      have := Z3_PhiS_gap hσ (a := z - 2 * L) (b := z - L) (m := phiS σ z) (by linarith)
        (fun x hx => Z3_phiS_anti hσ (by
          rw [abs_of_nonneg (by linarith [hx.1]), abs_of_nonneg hz0]; linarith [hx.2]))
      have e : z - L - (z - 2 * L) = L := by ring
      rwa [e] at this
    have hφz : 1 / (3 * σ) * Real.exp (-(W / 2)) ≤ phiS σ z := by
      rw [Z3_phiS_eq hσ]
      apply mul_le_mul hK.1 (Real.exp_le_exp.2 (by rw [neg_div]; linarith))
        (Real.exp_pos _).le (Z3_K_pos hσ).le
    have hgain : R / σ * (A * Real.exp (-(W / 2))) ≤ L * phiS σ z := by
      calc R / σ * (A * Real.exp (-(W / 2))) = (4 * a4 * R) * (1 / (3 * σ) *
            Real.exp (-(W / 2))) := by rw [hAdef]; field_simp
        _ ≤ L * phiS σ z := mul_le_mul hL0 hφz (by positivity) hLnn
    have htail := Z3_tail_g hσ hR hb0 ha5 ha6 hg hg19
    have hk1b : -(b / (4 * σ ^ 2)) * b ≤ -(4 * W) := by
      have : b / (4 * σ ^ 2) * b - 4 * W = (c7 ^ 2 - 16 * c13 ^ 2) * σ ^ 2 / (4 * R ^ 2) := by
        rw [hbdef, hWdef]; field_simp; ring
      have : 0 ≤ (c7 ^ 2 - 16 * c13 ^ 2) * σ ^ 2 / (4 * R ^ 2) :=
        div_nonneg (mul_nonneg (by linarith) hs2.le) (by positivity)
      linarith
    have hk2b : -(a6 / R) * b ≤ -(4 * W) := by
      have : a6 / R * b - 4 * W = (a6 * c7 - 4 * c13 ^ 2) * σ ^ 2 / R ^ 2 := by
        rw [hbdef, hWdef]; field_simp
      have : 0 ≤ (a6 * c7 - 4 * c13 ^ 2) * σ ^ 2 / R ^ 2 :=
        div_nonneg (mul_nonneg (by linarith [sq_nonneg c13]) hs2.le) hR2.le
      linarith
    have hi1 : 1 / (b / (4 * σ ^ 2)) = R * (4 / c7) := by rw [hbdef]; field_simp
    have hi2 : 1 / (a6 / R) = R * (1 / a6) := by field_simp
    have hloss : ∫ w in Ioi b, g w ≤ R / σ * (a5 * (4 / c7 + 1 / a6) * Real.exp (-(4 * W))) := by
      refine htail.trans ?_
      rw [div_eq_mul_one_div (Real.exp _) (b / (4 * σ ^ 2)), hi1,
        div_eq_mul_one_div (Real.exp _) (a6 / R), hi2]
      have e1 := Real.exp_le_exp.2 hk1b
      have e2 := Real.exp_le_exp.2 hk2b
      have : Real.exp (-(b / (4 * σ ^ 2)) * b) * (R * (4 / c7)) +
          Real.exp (-(a6 / R) * b) * (R * (1 / a6)) ≤
          Real.exp (-(4 * W)) * (R * (4 / c7)) + Real.exp (-(4 * W)) * (R * (1 / a6)) := by
        gcongr
      calc a5 / σ * (Real.exp (-(b / (4 * σ ^ 2)) * b) * (R * (4 / c7)) +
            Real.exp (-(a6 / R) * b) * (R * (1 / a6)))
          ≤ a5 / σ * (Real.exp (-(4 * W)) * (R * (4 / c7)) +
            Real.exp (-(4 * W)) * (R * (1 / a6))) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = R / σ * (a5 * (4 / c7 + 1 / a6) * Real.exp (-(4 * W))) := by ring
    have hcmp : a5 * (4 / c7 + 1 / a6) * Real.exp (-(4 * W)) < A * Real.exp (-(W / 2)) := by
      apply Z3_exp_cmp hA
      have h1 : a5 * (4 / c7 + 1 / a6) = A * (a5 * (4 / c7 + 1 / a6) / A) := by field_simp
      have h2 : 0 ≤ 2 / c7 / A := by positivity
      rw [h1]; apply mul_le_mul_of_nonneg_left _ hA.le; linarith
    have := mul_lt_mul_of_pos_left hcmp hRs
    linarith
  · -- lower bound
    have hG2 : L * (1 / (3 * σ) * Real.exp (-W)) ≤ PhiS σ (z + 2 * L) - PhiS σ (z + L) := by
      have := Z3_PhiS_gap hσ (a := z + L) (b := z + 2 * L) (m := 1 / (3 * σ) * Real.exp (-W))
        (by linarith) (fun x hx => by
          have hx0 : 0 ≤ x := by linarith [hx.1]
          have hx1 : x ≤ 5 / 4 * z := by linarith [hx.2]
          rw [Z3_phiS_eq hσ]
          apply mul_le_mul hK.1 (Real.exp_le_exp.2 _) (Real.exp_pos _).le (Z3_K_pos hσ).le
          have h1 : x ^ 2 ≤ (5 / 4 * z) ^ 2 := pow_le_pow_left₀ hx0 hx1 2
          have h2 : x ^ 2 / (2 * σ ^ 2) ≤ 25 / 16 * (z ^ 2 / (2 * σ ^ 2)) := by
            rw [mul_div_assoc']
            have e : (5 / 4 * z) ^ 2 = 25 / 16 * z ^ 2 := by ring
            apply div_le_div_of_nonneg_right (by linarith) (by positivity)
          rw [neg_div]; linarith)
      have e : z + 2 * L - (z + L) = L := by ring
      rwa [e] at this
    have hgain : R / σ * (A * Real.exp (-W)) ≤ L * (1 / (3 * σ) * Real.exp (-W)) := by
      calc R / σ * (A * Real.exp (-W)) = (4 * a4 * R) * (1 / (3 * σ) *
            Real.exp (-W)) := by rw [hAdef]; field_simp
        _ ≤ L * (1 / (3 * σ) * Real.exp (-W)) :=
            mul_le_mul_of_nonneg_right hL0 (by positivity)
    have htail := Z3_gauss_tail hσ hb0
    have hkb : -(b / (2 * σ ^ 2)) * b ≤ -(8 * W) := by
      have : b / (2 * σ ^ 2) * b - 8 * W = (c7 ^ 2 - 16 * c13 ^ 2) * σ ^ 2 / (2 * R ^ 2) := by
        rw [hbdef, hWdef]; field_simp; ring
      have : 0 ≤ (c7 ^ 2 - 16 * c13 ^ 2) * σ ^ 2 / (2 * R ^ 2) :=
        div_nonneg (mul_nonneg (by linarith) hs2.le) (by positivity)
      linarith
    have hi : 1 / (b / (2 * σ ^ 2)) = R * (2 / c7) := by rw [hbdef]; field_simp
    have hloss : 1 - PhiS σ b ≤ R / σ * (2 / c7 * Real.exp (-(8 * W))) := by
      refine htail.trans ?_
      rw [div_eq_mul_one_div (Real.exp _), hi]
      have e1 := Real.exp_le_exp.2 hkb
      calc Z3_K σ * (Real.exp (-(b / (2 * σ ^ 2)) * b) * (R * (2 / c7)))
          ≤ 1 / σ * (Real.exp (-(8 * W)) * (R * (2 / c7))) := by
            apply mul_le_mul hK.2 _ (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right e1 (by positivity)
        _ = R / σ * (2 / c7 * Real.exp (-(8 * W))) := by ring
    have hcmp : 2 / c7 * Real.exp (-(8 * W)) < A * Real.exp (-W) := by
      apply Z3_exp_cmp hA
      have h1 : 2 / c7 = A * (2 / c7 / A) := by field_simp
      have h2 : 0 ≤ a5 * (4 / c7 + 1 / a6) / A := by positivity
      rw [h1]; apply mul_le_mul_of_nonneg_left _ hA.le; linarith
    have := mul_lt_mul_of_pos_left hcmp hRs
    linarith

theorem Z3_R_le_P {D τ : ℝ} (hD : 1 ≤ D) (hτ : 0 ≤ τ) : D * τ ≤ τ * D ^ ((3 : ℝ) / 2) := by
  rw [Z3_rpow (by linarith)]
  have : 1 ≤ Real.sqrt D := by rw [Real.one_le_sqrt]; exact hD
  have h : D * τ * 1 ≤ D * τ * Real.sqrt D :=
    mul_le_mul_of_nonneg_left this (by have : 0 ≤ D := by linarith
                                       positivity)
  linarith

/-! ## Lemma 3.3 -/

/-- **Lemma 3.3** (p. 55), (3.31)–(3.34) (the paper's `μ(z)` is `muf z`). -/
theorem _root_.Zaitsev.lemma_3_3 :
    ∃ c₁₁ c₁₂ c₁₃ c₁₄ : ℝ, 0 < c₁₁ ∧ 0 < c₁₂ ∧ 0 < c₁₃ ∧ 0 < c₁₄ ∧
      ∀ (d : ℕ) (τ σ : ℝ) (F : Measure (Vec (d + 1))), Hyp214 d τ σ F →
        τ * ((d : ℝ) + 1) ^ ((3 : ℝ) / 2) ≤ c₁₁ * σ →
        ∀ p, IsContDensity F p →
        ∀ x' : Vec d, ‖x'‖ ≤ c₁₂ * σ ^ 2 / (((d : ℝ) + 1) ^ ((3 : ℝ) / 2) * τ) →
          let δ := enorm2 x' / σ
          let muf : ℝ → ℝ := fun u => c₁₄ * τ * (((d : ℝ) + 1) ^ ((3 : ℝ) / 2) +
            ((d : ℝ) + 1) * δ + u * (((d : ℝ) + 1) * δ / σ + u / σ ^ 2))
          let v := condDensShift τ F p x'
          ∀ z : ℝ, 4 * σ ≤ z → z ≤ c₁₃ * σ ^ 2 / (((d : ℝ) + 1) * τ) →
            ((∫ u in Set.Ioi (z + muf (2 * z)), phiS σ u) < ∫ y in Set.Ioi z, v y ∧
              (∫ y in Set.Ioi z, v y) < ∫ u in Set.Ioi (z - muf z), phiS σ u) ∧
            ((∫ u in Set.Ioi (z + muf (2 * z)), phiS σ u) < ∫ y in Set.Iic (-z), v y ∧
              (∫ y in Set.Iic (-z), v y) < ∫ u in Set.Ioi (z - muf z), phiS σ u) ∧
            muf z ≤ z / 4 := by
  have h214 : Imported.Lemma214 := Zaitsev.Z96.lemma214
  obtain ⟨a1, a2, a3, a4, a5, a6, ha1, ha2, ha3, ha4, ha5, ha6, H⟩ := Z3_inst h214
  set e := 1 / (128 * a4) with he_def
  have he : 0 < e := by positivity
  have hae : a4 * e ≤ 1 / 128 := by rw [he_def]; field_simp; rfl
  set c7 := min a3 e with hc7def
  have hc7 : 0 < c7 := lt_min ha3 he
  set c13 := min a6 c7 / 4 with hc13def
  have hc13 : 0 < c13 := by positivity
  set R0 := a5 * (4 / c7 + 1 / a6) / (4 * a4 / 3) + 2 / c7 / (4 * a4 / 3) with hR0def
  have hR0 : 0 < R0 := by positivity
  set c11 := min (min a1 e) (min 1 (c13 ^ 2 / R0)) with hc11def
  have hc11 : 0 < c11 := lt_min (lt_min ha1 he) (lt_min one_pos (by positivity))
  refine ⟨c11, min a2 e, c13, 8 * a4, hc11, lt_min ha2 he, hc13, by positivity, ?_⟩
  intro d τ σ F hF hτσ p hp x' hx' δ muf v z hz hzc
  have hσ' : 0 < σ := hF.2.1.2.1
  have hτ' : 0 < τ := hF.1
  have hD0 : (0:ℝ) < (d : ℝ) + 1 := by positivity
  have hD1 : (1:ℝ) ≤ (d : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) d; linarith
  have hc11a : c11 ≤ min a1 e := min_le_left _ _
  obtain ⟨hτ, hσ, hI, hN, -, hE, h19⟩ := H d τ σ F hF
    (hτσ.trans (mul_le_mul_of_nonneg_right (hc11a.trans (min_le_left _ _)) hσ'.le)) p hp x'
    (hx'.trans (Z3_div_mono (min_le_left _ _) (sq_nonneg _) (by positivity)))
  set P := τ * ((d : ℝ) + 1) ^ ((3 : ℝ) / 2) with hPdef
  set Q := τ * ((d : ℝ) + 1) * (enorm2 x' / σ) with hQdef
  set R := ((d : ℝ) + 1) * τ with hRdef
  have hR : 0 < R := by positivity
  have hP0 : 0 ≤ P := by positivity
  have hQ0 : 0 ≤ Q := by have := Z3_enorm2_nonneg x'; positivity
  have hPc : P ≤ c11 * σ := hτσ
  have hP : P ≤ e * σ :=
    hPc.trans (mul_le_mul_of_nonneg_right (hc11a.trans (min_le_right _ _)) hσ.le)
  have hQ : Q ≤ e * σ :=
    Z3_Q_le hτ hσ (hx'.trans (Z3_div_mono (min_le_right _ _) (sq_nonneg _) (by positivity)))
  have hb : τ * (c7 * σ ^ 2 / R) ≤ e * σ ^ 2 :=
    (Z3_tau_b hD1 hτ hc7.le).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
  have hRP : R ≤ P := Z3_R_le_P hD1 hτ.le
  have hbig : R0 * R ^ 2 ≤ c13 ^ 2 * σ ^ 2 := by
    have h1 : R ≤ c11 * σ := hRP.trans hPc
    have h2 : R ^ 2 ≤ (c11 * σ) ^ 2 := pow_le_pow_left₀ hR.le h1 2
    have hc1 : c11 ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have hc2 : c11 ≤ c13 ^ 2 / R0 := (min_le_right _ _).trans (min_le_right _ _)
    have h3 : (c11 * σ) ^ 2 ≤ c11 * σ ^ 2 := by
      have : (c11 * σ) ^ 2 = c11 * (c11 * σ ^ 2) := by ring
      rw [this]
      have : c11 * σ ^ 2 ≤ 1 * σ ^ 2 := mul_le_mul_of_nonneg_right hc1 (sq_nonneg _)
      nlinarith
    have h4 : R0 * c11 ≤ c13 ^ 2 := by rwa [le_div_iff₀ hR0, mul_comm] at hc2
    calc R0 * R ^ 2 ≤ R0 * (c11 * σ ^ 2) := mul_le_mul_of_nonneg_left (h2.trans h3) hR0.le
      _ = (R0 * c11) * σ ^ 2 := by ring
      _ ≤ c13 ^ 2 * σ ^ 2 := mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
  have hca : c13 ≤ a6 / 4 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hcc : c13 ≤ c7 / 4 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hba : c7 * σ ^ 2 / R ≤ a3 * σ ^ 2 / (((d : ℝ) + 1) * τ) :=
    Z3_div_mono (min_le_left _ _) (sq_nonneg _) hR.le
  have hzb' : ∀ w ∈ Icc z (c7 * σ ^ 2 / R), |w| ≤ a3 * σ ^ 2 / (((d : ℝ) + 1) * τ) := by
    intro w hw; rw [abs_of_nonneg (by linarith [hw.1])]; exact hw.2.trans hba
  have k1 := Z3_core33 (g := v) ha4 ha5 ha6 he.le hae hc7 hc13 hca hcc hP0 hQ0 hτ.le hσ hP hQ
    hR hRP hb hbig hz hzc hI hN (fun w hw => hE w (hzb' w hw)) h19
  have k2 := Z3_core33 (g := fun y => v (-y)) ha4 ha5 ha6 he.le hae hc7 hc13 hca hcc hP0 hQ0
    hτ.le hσ hP hQ hR hRP hb hbig hz hzc (hI.comp_neg) (fun w => hN (-w))
    (by
      intro w hw
      have := hE (-w) (by rw [abs_neg]; exact hzb' w hw)
      rwa [Z3_phiS_neg hσ, Z3_E_neg] at this)
    (by
      intro w
      have := h19 (-w)
      rwa [neg_sq, abs_neg] at this)
  have hmu : ∀ u, muf u = 2 * Z3_lam (4 * a4) P Q τ σ u := by
    intro u; simp only [muf, δ, Z3_lam, hPdef, hQdef]; ring
  have hz0 : 0 ≤ z := by linarith
  have hmono := Z3_PhiS_mono σ (by
    have := Z3_lam_mono (P := P) (by linarith : (0:ℝ) ≤ 4 * a4) hQ0 hτ.le hσ hz0
      (by linarith : z ≤ 2 * z)
    linarith : z + 2 * Z3_lam (4 * a4) P Q τ σ z ≤ z + 2 * Z3_lam (4 * a4) P Q τ σ (2 * z))
  have hneg : (∫ y in Iic (-z), v y) = ∫ y in Ioi z, v (-y) := (integral_comp_neg_Ioi z v).symm
  simp only [hmu, Z3_PhiS_Ioi hσ, hneg]
  refine ⟨⟨by linarith [k1.1], k1.2.1⟩, ⟨by linarith [k2.1], k2.2.1⟩, by linarith [k1.2.2]⟩

/-! ## Lemma 3.1 -/

theorem Z3_log_bounds {g φ E : ℝ} (hg : 0 < g) (hφ : 0 < φ) (h : |Real.log (g / φ)| ≤ E) :
    g ≤ φ * Real.exp E ∧ φ * Real.exp (-E) ≤ g := by
  obtain ⟨hlo, hhi⟩ := abs_le.1 h
  have hr : 0 < g / φ := div_pos hg hφ
  constructor
  · have h1 : g / φ ≤ Real.exp E := by rw [← Real.log_le_iff_le_exp hr]; exact hhi
    rwa [div_le_iff₀ hφ, mul_comm] at h1
  · have h1 : Real.exp (-E) ≤ g / φ := by rw [← Real.le_log_iff_exp_le hr]; exact hlo
    rwa [le_div_iff₀ hφ, mul_comm] at h1

theorem Z3_E_small {a4 P Q τ σ y : ℝ} (ha4 : 0 ≤ a4) (_hP : 0 ≤ P) (hQ : 0 ≤ Q) (hτ : 0 ≤ τ)
    (hτP : τ ≤ P) (hσ : 0 < σ) (hy : |y| ≤ 4 * σ) :
    Z3_E a4 P Q τ σ y ≤ 65 * a4 * (P + Q) / σ := by
  set t := |y| / σ with htdef
  have ht0 : 0 ≤ t := by positivity
  have ht4 : t ≤ 4 := by rw [htdef, div_le_iff₀ hσ]; exact hy
  have e : Z3_E a4 P Q τ σ y = a4 / σ * (P + Q + Q * t ^ 2 + τ * t ^ 3) := by
    unfold Z3_E; rw [htdef, ← sq_abs y]; field_simp
  have h2 : t ^ 2 ≤ 16 := by nlinarith
  have h3 : t ^ 3 ≤ 64 := by nlinarith
  have hb : P + Q + Q * t ^ 2 + τ * t ^ 3 ≤ 65 * (P + Q) := by
    have := mul_le_mul_of_nonneg_left h2 hQ
    have := mul_le_mul_of_nonneg_left h3 hτ
    nlinarith
  rw [e]
  calc a4 / σ * (P + Q + Q * t ^ 2 + τ * t ^ 3) ≤ a4 / σ * (65 * (P + Q)) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = 65 * a4 * (P + Q) / σ := by ring

theorem Z3_lam_at {c P Q τ σ : ℝ} (hσ : 0 < σ) (m : ℝ) :
    Z3_lam c P Q τ σ (m * σ) = c * (P + Q + m * Q + τ * m ^ 2) := by
  unfold Z3_lam; field_simp

theorem Z3_lam_two {c P Q τ σ u : ℝ} (hc : 0 ≤ c) (_hP : 0 ≤ P) (hQ : 0 ≤ Q) (hσ : 0 < σ)
    (hu : 0 ≤ u) : Z3_lam c P Q τ σ (2 * u) ≤ 4 * Z3_lam c P Q τ σ u := by
  unfold Z3_lam
  have : 4 * (c * (P + Q + u * Q / σ + τ * u ^ 2 / σ ^ 2)) -
      c * (P + Q + 2 * u * Q / σ + τ * (2 * u) ^ 2 / σ ^ 2) =
      c * (3 * P + 3 * Q + 2 * (u * Q / σ)) := by ring
  have : 0 ≤ c * (3 * P + 3 * Q + 2 * (u * Q / σ)) := by positivity
  linarith

theorem Z3_lam_cmono {c c' P Q τ σ u : ℝ} (h : c ≤ c') (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hτ : 0 ≤ τ) (hσ : 0 < σ) (hu : 0 ≤ u) : Z3_lam c P Q τ σ u ≤ Z3_lam c' P Q τ σ u := by
  unfold Z3_lam
  exact mul_le_mul_of_nonneg_right h (by positivity)

theorem Z3_phiS_lb5 {σ x : ℝ} (hσ : 0 < σ) (hx : |x| ≤ 5 * σ) :
    1 / (3 * σ) * Real.exp (-(25 / 2)) ≤ phiS σ x := by
  rw [Z3_phiS_eq hσ]
  apply mul_le_mul (Z3_K_bounds hσ).1 (Real.exp_le_exp.2 _) (Real.exp_pos _).le
    (Z3_K_pos hσ).le
  have h1 : x ^ 2 ≤ (5 * σ) ^ 2 := by rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have h2 : x ^ 2 / (2 * σ ^ 2) ≤ 25 / 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  rw [neg_div]; linarith

/-- the central case `|z| ≤ 4σ` of Lemma 3.1, for a generic density `g`. -/
theorem Z3_central {σ z G ε μ4 μ8 : ℝ} {g : ℝ → ℝ} (hσ : 0 < σ) (hg : Integrable g)
    (hzl : |z| ≤ 4 * σ) (hG0 : 0 ≤ G) (hGσ : G ≤ σ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hμ4 : 0 ≤ μ4) (hμ8 : 0 ≤ μ8)
    (hA : μ4 / σ + 2 * ε ≤ G * (1 / (3 * σ) * Real.exp (-(25 / 2))))
    (hB : μ8 / σ + ε ≤ G * (1 / (3 * σ) * Real.exp (-(25 / 2))))
    (q3 : PhiS σ (-(4 * σ + μ8)) < ∫ y in Iic (-(4 * σ)), g y)
    (q4 : ∫ y in Iic (-(4 * σ)), g y < PhiS σ (-(4 * σ - μ4)))
    (hpt : ∀ y ∈ Icc (-(4 * σ)) z,
      g y ≤ phiS σ y * Real.exp ε ∧ phiS σ y * Real.exp (-ε) ≤ g y) :
    PhiS σ (z - G) < ∫ y in Iic z, g y ∧ ∫ y in Iic z, g y < PhiS σ (z + G) := by
  set m := 1 / (3 * σ) * Real.exp (-(25 / 2)) with hmdef
  obtain ⟨hz1, hz2⟩ := abs_le.1 hzl
  have hgap1 : G * m ≤ PhiS σ (z + G) - PhiS σ z := by
    have := Z3_PhiS_gap hσ (a := z) (b := z + G) (m := m) (by linarith) (fun x hx =>
      Z3_phiS_lb5 hσ (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩))
    have e : z + G - z = G := by ring
    rwa [e] at this
  have hgap2 : G * m ≤ PhiS σ z - PhiS σ (z - G) := by
    have := Z3_PhiS_gap hσ (a := z - G) (b := z) (m := m) (by linarith) (fun x hx =>
      Z3_phiS_lb5 hσ (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩))
    have e : z - (z - G) = G := by ring
    rwa [e] at this
  have hK := (Z3_K_bounds hσ).2
  have hL8 : PhiS σ (-(4 * σ)) - PhiS σ (-(4 * σ + μ8)) ≤ μ8 / σ := by
    have := Z3_PhiS_lip hσ (by linarith : -(4 * σ + μ8) ≤ -(4 * σ))
    have e : -(4 * σ) - -(4 * σ + μ8) = μ8 := by ring
    rw [e] at this
    refine this.trans ?_
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hK hμ8
  have hL4 : PhiS σ (-(4 * σ - μ4)) - PhiS σ (-(4 * σ)) ≤ μ4 / σ := by
    have := Z3_PhiS_lip hσ (by linarith : -(4 * σ) ≤ -(4 * σ - μ4))
    have e : -(4 * σ - μ4) - -(4 * σ) = μ4 := by ring
    rw [e] at this
    refine this.trans ?_
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hK hμ4
  have hsplit : (∫ y in Iic z, g y) - ∫ y in Iic (-(4 * σ)), g y = ∫ y in (-(4 * σ))..z, g y :=
    intervalIntegral.integral_Iic_sub_Iic hg.integrableOn hg.integrableOn
  have hzm : -(4 * σ) ≤ z := by linarith
  have hφi : IntervalIntegrable (fun y => phiS σ y * Real.exp ε) volume (-(4 * σ)) z :=
    ((Z3_phiS_cont hσ).mul continuous_const).intervalIntegrable _ _
  have hφi' : IntervalIntegrable (fun y => phiS σ y * Real.exp (-ε)) volume (-(4 * σ)) z :=
    ((Z3_phiS_cont hσ).mul continuous_const).intervalIntegrable _ _
  have hMup := intervalIntegral.integral_mono_on hzm hg.intervalIntegrable hφi
    (fun y hy => (hpt y hy).1)
  have hMlo := intervalIntegral.integral_mono_on hzm hφi' hg.intervalIntegrable
    (fun y hy => (hpt y hy).2)
  rw [intervalIntegral.integral_mul_const, Z3_PhiS_sub hσ] at hMup hMlo
  set X := PhiS σ z - PhiS σ (-(4 * σ)) with hXdef
  have hX0 : 0 ≤ X := by have := Z3_PhiS_mono σ hzm; linarith
  have hX1 : X ≤ 1 := by
    have := Z3_PhiS_le_one σ z
    have : 0 ≤ PhiS σ (-(4 * σ)) := cdf_nonneg _ _
    linarith
  have hexp1 : X * Real.exp ε ≤ X + 2 * ε := by
    have h := Real.abs_exp_sub_one_le (x := ε) (by rw [abs_of_nonneg hε0]; exact hε1)
    rw [abs_of_nonneg hε0] at h
    have h' : Real.exp ε - 1 ≤ 2 * ε := (le_abs_self _).trans h
    have h0 : 0 ≤ Real.exp ε - 1 := by linarith [Real.one_le_exp hε0]
    have : X * (Real.exp ε - 1) ≤ 1 * (Real.exp ε - 1) := mul_le_mul_of_nonneg_right hX1 h0
    nlinarith
  have hexp2 : X - ε ≤ X * Real.exp (-ε) := by
    have h := Real.add_one_le_exp (-ε)
    have : X * (-ε + 1) ≤ X * Real.exp (-ε) := mul_le_mul_of_nonneg_left h hX0
    have : X * ε ≤ 1 * ε := mul_le_mul_of_nonneg_right hX1 hε0
    nlinarith
  constructor
  · linarith
  · linarith

/-- **Lemma 3.1** (p. 52), (3.1)–(3.2). `δ = ‖(D')^{-1/2}x'‖ = ‖x'‖/σ`.

FAITHFULNESS NOTE: inherits the `D = σ² I`, `τ > 0` specialisation of `Imported.Lemma214`. -/
theorem _root_.Zaitsev.lemma_3_1 :
    ∃ c₁ c₂ c₃ c₄ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < c₄ ∧
      ∀ (d : ℕ) (τ σ : ℝ) (F : Measure (Vec (d + 1))), Hyp214 d τ σ F →
        τ * ((d : ℝ) + 1) ^ ((3 : ℝ) / 2) ≤ c₁ * σ →
        ∀ p, IsContDensity F p →
        ∀ x' : Vec d, ‖x'‖ ≤ c₂ * σ ^ 2 / (((d : ℝ) + 1) ^ ((3 : ℝ) / 2) * τ) →
        ∀ z : ℝ, |z| ≤ c₃ * σ ^ 2 / (((d : ℝ) + 1) * τ) →
          let δ := enorm2 x' / σ
          let γ := c₄ * τ * (((d : ℝ) + 1) ^ ((3 : ℝ) / 2) +
            ((d : ℝ) + 1) * δ * (1 + |z| / σ) + z ^ 2 / σ ^ 2)
          PhiS σ (z - γ) < ∫ y in Set.Iic z, condDensShift τ F p x' y ∧
          (∫ y in Set.Iic z, condDensShift τ F p x' y) < PhiS σ (z + γ) := by
  have h214 : Imported.Lemma214 := Zaitsev.Z96.lemma214
  obtain ⟨a1, a2, a3, a4, a5, a6, ha1, ha2, ha3, ha4, ha5, ha6, H⟩ := Z3_inst h214
  obtain ⟨c11, c12, c13, c14, hc11, hc12, hc13, hc14, H33⟩ := lemma_3_3
  obtain ⟨k, hkdef⟩ : ∃ k : ℝ, k = 65 * a4 := ⟨_, rfl⟩
  have hk : 0 < k := by rw [hkdef]; positivity
  obtain ⟨e4, he4def⟩ : ∃ e4 : ℝ, e4 = 3 * Real.exp (25 / 2) * (65 * c14 + 2 * k) := ⟨_, rfl⟩
  have he4 : 0 < e4 := by rw [he4def]; positivity
  have hex : 1 ≤ Real.exp (25 / 2) := Real.one_le_exp (by norm_num)
  have he4' : 3 * 1 * (65 * c14 + 2 * k) ≤ e4 := by
    rw [he4def]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have he4c : 4 * c14 ≤ e4 := by linarith
  have he4k : k ≤ 17 * e4 := by linarith
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = 1 / (34 * e4) := ⟨_, rfl⟩
  have hs : 0 < s := by rw [hsdef]; positivity
  obtain ⟨e1, he1def⟩ : ∃ e1 : ℝ, e1 = min (min a1 c11) (min (c13 / 4) (min (a3 / 4) s)) :=
    ⟨_, rfl⟩
  obtain ⟨e2, he2def⟩ : ∃ e2 : ℝ, e2 = min (min a2 c12) s := ⟨_, rfl⟩
  have he1 : 0 < e1 := by
    rw [he1def]
    exact lt_min (lt_min ha1 hc11) (lt_min (by positivity) (lt_min (by positivity) hs))
  have he2 : 0 < e2 := by rw [he2def]; exact lt_min (lt_min ha2 hc12) hs
  have he1a1 : e1 ≤ a1 := he1def ▸ (min_le_left _ _).trans (min_le_left _ _)
  have he1c11 : e1 ≤ c11 := he1def ▸ (min_le_left _ _).trans (min_le_right _ _)
  have he1c13 : e1 ≤ c13 / 4 := he1def ▸ (min_le_right _ _).trans (min_le_left _ _)
  have he1a3 : e1 ≤ a3 / 4 :=
    he1def ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have he1s : e1 ≤ s :=
    he1def ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have he2a2 : e2 ≤ a2 := he2def ▸ (min_le_left _ _).trans (min_le_left _ _)
  have he2c12 : e2 ≤ c12 := he2def ▸ (min_le_left _ _).trans (min_le_right _ _)
  have he2s : e2 ≤ s := he2def ▸ min_le_right _ _
  refine ⟨e1, e2, c13, e4, he1, he2, hc13, he4, ?_⟩
  intro d τ σ F hF hτσ p hp x' hx' z hz δ γ
  have hσ' : 0 < σ := hF.2.1.2.1
  have hτ' : 0 < τ := hF.1
  have hD0 : (0:ℝ) < (d : ℝ) + 1 := by positivity
  have hD1 : (1:ℝ) ≤ (d : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) d; linarith
  have hpos3 : 0 < ((d : ℝ) + 1) ^ ((3 : ℝ) / 2) * τ := by positivity
  have hx2 : ‖x'‖ ≤ a2 * σ ^ 2 / (((d : ℝ) + 1) ^ ((3 : ℝ) / 2) * τ) :=
    hx'.trans (Z3_div_mono he2a2 (sq_nonneg _) hpos3.le)
  have hx12 : ‖x'‖ ≤ c12 * σ ^ 2 / (((d : ℝ) + 1) ^ ((3 : ℝ) / 2) * τ) :=
    hx'.trans (Z3_div_mono he2c12 (sq_nonneg _) hpos3.le)
  have hxs : ‖x'‖ ≤ s * σ ^ 2 / (((d : ℝ) + 1) ^ ((3 : ℝ) / 2) * τ) :=
    hx'.trans (Z3_div_mono he2s (sq_nonneg _) hpos3.le)
  obtain ⟨hτ, hσ, hI, hN, h1, hE, -⟩ := H d τ σ F hF
    (hτσ.trans (mul_le_mul_of_nonneg_right he1a1 hσ'.le)) p hp x' hx2
  have H3 := H33 d τ σ F hF (hτσ.trans (mul_le_mul_of_nonneg_right he1c11 hσ'.le)) p hp x' hx12
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ, P = τ * ((d : ℝ) + 1) ^ ((3 : ℝ) / 2) := ⟨_, rfl⟩
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℝ, Q = τ * ((d : ℝ) + 1) * (enorm2 x' / σ) := ⟨_, rfl⟩
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = ((d : ℝ) + 1) * τ := ⟨_, rfl⟩
  rw [← hPdef] at hτσ
  rw [← hPdef, ← hQdef] at hE
  rw [← hRdef] at hz
  have hR : 0 < R := by rw [hRdef]; positivity
  have hP0 : 0 ≤ P := by rw [hPdef]; positivity
  have hQ0 : 0 ≤ Q := by have := Z3_enorm2_nonneg x'; rw [hQdef]; positivity
  have hRP : R ≤ P := by rw [hRdef, hPdef]; exact Z3_R_le_P hD1 hτ.le
  have hτP : τ ≤ P := le_trans (by rw [hRdef]; nlinarith) hRP
  have hPs : P ≤ s * σ := hτσ.trans (mul_le_mul_of_nonneg_right he1s hσ.le)
  have hQs : Q ≤ s * σ := by rw [hQdef]; exact Z3_Q_le hτ hσ hxs
  have H3' : ∀ t : ℝ, 4 * σ ≤ t → t ≤ c13 * σ ^ 2 / R →
      (1 - PhiS σ (t + Z3_lam c14 P Q τ σ (2 * t)) < ∫ y in Ioi t, condDensShift τ F p x' y ∧
        ∫ y in Ioi t, condDensShift τ F p x' y < 1 - PhiS σ (t - Z3_lam c14 P Q τ σ t)) ∧
      (1 - PhiS σ (t + Z3_lam c14 P Q τ σ (2 * t)) < ∫ y in Iic (-t), condDensShift τ F p x' y ∧
        ∫ y in Iic (-t), condDensShift τ F p x' y < 1 - PhiS σ (t - Z3_lam c14 P Q τ σ t)) := by
    intro t ht htc
    have hmu : ∀ u, c14 * τ * (((d : ℝ) + 1) ^ ((3 : ℝ) / 2) + ((d : ℝ) + 1) * (enorm2 x' / σ) +
        u * (((d : ℝ) + 1) * (enorm2 x' / σ) / σ + u / σ ^ 2)) = Z3_lam c14 P Q τ σ u := by
      intro u; simp only [Z3_lam, hPdef, hQdef]; ring
    rw [hRdef] at htc
    obtain ⟨⟨q1, q2⟩, ⟨q3, q4⟩, -⟩ := H3 t ht htc
    simp only [hmu, Z3_PhiS_Ioi hσ] at q1 q2 q3 q4
    exact ⟨⟨q1, q2⟩, ⟨q3, q4⟩⟩
  have hγ : γ = Z3_lam e4 P Q τ σ |z| := by
    simp only [γ, δ, Z3_lam, hPdef, hQdef]; rw [sq_abs]; ring
  rw [hγ]
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ, G = Z3_lam e4 P Q τ σ |z| := ⟨_, rfl⟩
  rw [← hGdef]
  have hz0 : 0 ≤ |z| := abs_nonneg z
  have hμG : Z3_lam c14 P Q τ σ (2 * |z|) ≤ G := by
    rw [hGdef]
    calc Z3_lam c14 P Q τ σ (2 * |z|) ≤ 4 * Z3_lam c14 P Q τ σ |z| :=
          Z3_lam_two hc14.le hP0 hQ0 hσ hz0
      _ = Z3_lam (4 * c14) P Q τ σ |z| := by unfold Z3_lam; ring
      _ ≤ Z3_lam e4 P Q τ σ |z| := Z3_lam_cmono he4c hP0 hQ0 hτ.le hσ hz0
  have hμG' : Z3_lam c14 P Q τ σ |z| ≤ G :=
    (Z3_lam_mono hc14.le hQ0 hτ.le hσ hz0 (by linarith)).trans hμG
  have hIz : (∫ y in Iic z, condDensShift τ F p x' y) + ∫ y in Ioi z, condDensShift τ F p x' y
      = 1 := by
    rw [← compl_Iic, integral_add_compl measurableSet_Iic hI, h1]
  have hneg1 : ∀ t, 1 - PhiS σ t = PhiS σ (-t) := fun t => (Z3_PhiS_neg hσ t).symm
  rcases le_or_gt (4 * σ) z with hz4 | hz4
  · -- case `z ≥ 4σ`
    have hza : |z| = z := abs_of_nonneg (by linarith)
    rw [hza] at hμG hμG' hz
    obtain ⟨⟨q1, q2⟩, -⟩ := H3' z hz4 hz
    have m1 := Z3_PhiS_mono σ (by linarith : z - G ≤ z - Z3_lam c14 P Q τ σ z)
    have m2 := Z3_PhiS_mono σ (by linarith : z + Z3_lam c14 P Q τ σ (2 * z) ≤ z + G)
    constructor <;> linarith
  rcases le_or_gt z (-(4 * σ)) with hz4' | hz4'
  · -- case `z ≤ -4σ`
    have hza : |z| = -z := abs_of_neg (by linarith)
    rw [hza] at hμG hμG' hz
    obtain ⟨-, ⟨q3, q4⟩⟩ := H3' (-z) (by linarith) hz
    rw [neg_neg, hneg1] at q3 q4
    have m1 := Z3_PhiS_mono σ (by linarith : z - G ≤ -(-z + Z3_lam c14 P Q τ σ (2 * -z)))
    have m2 := Z3_PhiS_mono σ (by linarith : -(-z - Z3_lam c14 P Q τ σ (-z)) ≤ z + G)
    constructor <;> linarith
  · -- central case `|z| < 4σ`
    have hzl : |z| ≤ 4 * σ := abs_le.2 ⟨by linarith, by linarith⟩
    obtain ⟨S, hSdef⟩ : ∃ S : ℝ, S = P + Q := ⟨_, rfl⟩
    have hS0 : 0 ≤ S := by rw [hSdef]; positivity
    have hSs : S ≤ 2 * s * σ := by rw [hSdef]; linarith
    obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = k * S / σ := ⟨_, rfl⟩
    have hε0 : 0 ≤ ε := by rw [hεdef]; positivity
    have hε1 : ε ≤ 1 := by
      have h1 : k * S ≤ k * (2 * s * σ) := mul_le_mul_of_nonneg_left hSs hk.le
      have h2 : k * (2 * s * σ) = k / (17 * e4) * σ := by
        rw [hsdef]; field_simp; ring
      have h3 : k / (17 * e4) ≤ 1 := by rw [div_le_one (by positivity)]; exact he4k
      have h4 : k / (17 * e4) * σ ≤ 1 * σ := mul_le_mul_of_nonneg_right h3 hσ.le
      rw [hεdef, div_le_one hσ]; linarith
    have hμ4 : Z3_lam c14 P Q τ σ (4 * σ) ≤ 65 * c14 * S := by
      rw [Z3_lam_at hσ]
      have : P + Q + 4 * Q + τ * 4 ^ 2 ≤ 65 * S := by rw [hSdef]; norm_num; linarith
      calc c14 * (P + Q + 4 * Q + τ * 4 ^ 2) ≤ c14 * (65 * S) :=
            mul_le_mul_of_nonneg_left this hc14.le
        _ = 65 * c14 * S := by ring
    have hμ8 : Z3_lam c14 P Q τ σ (8 * σ) ≤ 65 * c14 * S := by
      rw [Z3_lam_at hσ]
      have : P + Q + 8 * Q + τ * 8 ^ 2 ≤ 65 * S := by rw [hSdef]; norm_num; linarith
      calc c14 * (P + Q + 8 * Q + τ * 8 ^ 2) ≤ c14 * (65 * S) :=
            mul_le_mul_of_nonneg_left this hc14.le
        _ = 65 * c14 * S := by ring
    have hμ4' : 0 ≤ Z3_lam c14 P Q τ σ (4 * σ) :=
      Z3_lam_nonneg hc14.le hP0 hQ0 hτ.le hσ (by linarith)
    have hμ8' : 0 ≤ Z3_lam c14 P Q τ σ (8 * σ) :=
      Z3_lam_nonneg hc14.le hP0 hQ0 hτ.le hσ (by linarith)
    have hGS : e4 * S ≤ G := by
      rw [hGdef]; unfold Z3_lam
      have : 0 ≤ |z| * Q / σ + τ * |z| ^ 2 / σ ^ 2 := by positivity
      exact mul_le_mul_of_nonneg_left (by rw [hSdef]; linarith) he4.le
    have hGσ : G ≤ σ := by
      have h1 : G ≤ Z3_lam e4 P Q τ σ (4 * σ) := by
        rw [hGdef]; exact Z3_lam_mono he4.le hQ0 hτ.le hσ hz0 hzl
      rw [Z3_lam_at hσ] at h1
      have h2 : e4 * (P + Q + 4 * Q + τ * 4 ^ 2) ≤ e4 * (17 * S) :=
        mul_le_mul_of_nonneg_left (by rw [hSdef]; norm_num; linarith) he4.le
      have h3 : e4 * (17 * S) ≤ e4 * (17 * (2 * s * σ)) :=
        mul_le_mul_of_nonneg_left (by linarith) he4.le
      have h4 : e4 * (17 * (2 * s * σ)) = σ := by rw [hsdef]; field_simp; ring
      linarith
    have hG0 : 0 ≤ G := le_trans (by positivity) hGS
    have hGm : (65 * c14 + 2 * k) * S / σ ≤ G * (1 / (3 * σ) * Real.exp (-(25 / 2))) := by
      have e : e4 * (1 / (3 * σ) * Real.exp (-(25 / 2))) =
          (65 * c14 + 2 * k) / σ * (Real.exp (25 / 2) * Real.exp (-(25 / 2))) := by
        rw [he4def]; ring
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at e
      have h1 : e4 * S * (1 / (3 * σ) * Real.exp (-(25 / 2))) ≤
          G * (1 / (3 * σ) * Real.exp (-(25 / 2))) :=
        mul_le_mul_of_nonneg_right hGS (by positivity)
      have h2 : e4 * S * (1 / (3 * σ) * Real.exp (-(25 / 2))) = (65 * c14 + 2 * k) * S / σ := by
        rw [mul_right_comm, e]; ring
      linarith
    have he : (65 * c14 + 2 * k) * S / σ = 65 * c14 * S / σ + 2 * ε := by rw [hεdef]; ring
    have hd4 : Z3_lam c14 P Q τ σ (4 * σ) / σ ≤ 65 * c14 * S / σ :=
      div_le_div_of_nonneg_right hμ4 hσ.le
    have hd8 : Z3_lam c14 P Q τ σ (8 * σ) / σ ≤ 65 * c14 * S / σ :=
      div_le_div_of_nonneg_right hμ8 hσ.le
    have h4c : 4 * σ ≤ c13 * σ ^ 2 / R := by
      rw [le_div_iff₀ hR]
      have h1 : R ≤ c13 / 4 * σ :=
        hRP.trans (hτσ.trans (mul_le_mul_of_nonneg_right he1c13 hσ.le))
      have : 4 * σ * R ≤ 4 * σ * (c13 / 4 * σ) := mul_le_mul_of_nonneg_left h1 (by positivity)
      have e : 4 * σ * (c13 / 4 * σ) = c13 * σ ^ 2 := by ring
      linarith
    obtain ⟨-, ⟨q3, q4⟩⟩ := H3' (4 * σ) le_rfl h4c
    rw [show 2 * (4 * σ) = 8 * σ by ring] at q3
    rw [hneg1] at q3 q4
    have h4a : 4 * σ ≤ a3 * σ ^ 2 / (((d : ℝ) + 1) * τ) := by
      rw [← hRdef, le_div_iff₀ hR]
      have h1 : R ≤ a3 / 4 * σ :=
        hRP.trans (hτσ.trans (mul_le_mul_of_nonneg_right he1a3 hσ.le))
      have : 4 * σ * R ≤ 4 * σ * (a3 / 4 * σ) := mul_le_mul_of_nonneg_left h1 (by positivity)
      have e : 4 * σ * (a3 / 4 * σ) = a3 * σ ^ 2 := by ring
      linarith
    refine Z3_central hσ hI hzl hG0 hGσ hε0 hε1 hμ4' hμ8' (by linarith) (by linarith) q3 q4 ?_
    intro y hy
    have hy4 : |y| ≤ 4 * σ := abs_le.2 ⟨hy.1, by linarith [hy.2, (abs_le.1 hzl).2]⟩
    obtain ⟨hv, hl⟩ := hE y (hy4.trans h4a)
    have hEs := Z3_E_small ha4.le hP0 hQ0 hτ.le hτP hσ hy4
    have hEε : Z3_E a4 P Q τ σ y ≤ ε := by rw [hεdef, hkdef, ← hSdef] at *; exact hEs
    obtain ⟨b1, b2⟩ := Z3_log_bounds hv (Z3_phiS_pos hσ y) hl
    have hφ := Z3_phiS_nonneg σ y
    exact ⟨b1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hEε) hφ),
      le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hφ) b2⟩

end Zaitsev.Proved

/-! ## Type checks against the statement skeleton -/

