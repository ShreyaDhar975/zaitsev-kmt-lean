import Zaitsev.Proofs.Sec6e
import Zaitsev.Proofs.Sec4

/-!
# Zaitsev (1998), Section 7: towards Lemma 7.2

Helpers are prefixed `Z7_`.  See `Sec7_notes.md` for the status.

## Part A: the generic A*-lemma with fewer smoothing factors ((7.5)–(7.20))

In Section 7 only `2^{n-p}` of the `2^n` summands of a block are of `Ψ`-type, so the
product bound has exponent `2L` (`4L = 2^{n-p}`) while the covariance is `4L·2^p`.
The loss `(2^p)^{j/2}` is absorbed by the condition `τ'² j³ (p+1) ≤ ε L`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace Zaitsev.Proved

theorem Z7_sqrt_pow_le (p : ℕ) : Real.sqrt (2 ^ p) ≤ Real.exp p := by
  have h1 : Real.sqrt (2 ^ p) ≤ 2 ^ p := by
    rw [Real.sqrt_le_left (by positivity)]
    have : (1:ℝ) ≤ 2 ^ p := one_le_pow₀ (by norm_num)
    nlinarith
  have h2 : (2:ℝ) ^ p ≤ Real.exp p := by
    rw [← Real.exp_one_rpow, Real.rpow_natCast]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1:ℝ)]) p
  linarith

theorem Z7_one_le_m (p : ℕ) : 1 ≤ Real.sqrt (2 ^ p) := by
  rw [Real.le_sqrt (by norm_num) (by positivity), one_pow]; exact one_le_pow₀ (by norm_num)

/-- Numerics: `e^{-κx} M^j m^{j+3} (8x+j) ≤ 1`, `m = √(2^p)`. -/
theorem Z7_num {κ M x : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1 / 96) (hM : 1 ≤ M) {j p : ℕ}
    (hj : 1 ≤ j) (hx : (j:ℝ) ≤ κ ^ 2 / (144 * M) * x) (hxp : 8 * (p:ℝ) * j ≤ κ * x) :
    Real.exp (-(κ * x)) * M ^ j * Real.sqrt (2 ^ p) ^ (j + 3) * (8 * x + j) ≤ 1 := by
  have h1 := Z6c_num (κ := κ / 2) (by positivity) (by linarith) hM hj
    (by rw [div_pow]; convert hx using 2; ring)
  set m := Real.sqrt (2 ^ p) with hm
  have hm1 : 1 ≤ m := Z7_one_le_m p
  have hj1 : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hmj : m ^ (j + 3) ≤ Real.exp (κ / 2 * x) := by
    calc m ^ (j + 3) ≤ Real.exp p ^ (j + 3) := pow_le_pow_left₀ (by positivity) (Z7_sqrt_pow_le p) _
      _ = Real.exp (p * (j + 3 : ℕ)) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ _ := by
          apply Real.exp_le_exp.2
          push_cast
          have : (0:ℝ) ≤ p := Nat.cast_nonneg p
          nlinarith
  have e : Real.exp (-(κ * x)) = Real.exp (-(κ / 2 * x)) * Real.exp (-(κ / 2 * x)) := by
    rw [← Real.exp_add]; ring_nf
  have hpos : 0 ≤ M ^ j * (8 * x + j) := by
    have : 0 ≤ x := by
      by_contra h; push Not at h
      have : κ ^ 2 / (144 * M) * x < 0 := mul_neg_of_pos_of_neg (by positivity) h
      linarith
    positivity
  have h2 : Real.exp (-(κ / 2 * x)) * m ^ (j + 3) ≤ 1 := by
    calc Real.exp (-(κ / 2 * x)) * m ^ (j + 3) ≤ Real.exp (-(κ / 2 * x)) * Real.exp (κ / 2 * x) :=
          mul_le_mul_of_nonneg_left hmj (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  calc Real.exp (-(κ * x)) * M ^ j * m ^ (j + 3) * (8 * x + j)
      = (Real.exp (-(κ / 2 * x)) * m ^ (j + 3)) *
          (Real.exp (-(κ / 2 * x)) * M ^ j * (8 * x + j)) := by rw [e]; ring
    _ ≤ 1 * 1 := by
        apply mul_le_mul h2 h1 (by rw [mul_assoc]; exact mul_nonneg (Real.exp_pos _).le hpos) zero_le_one
    _ = 1 := one_mul 1

set_option maxHeartbeats 1000000 in
/-- Generic A*-lemma, Section 7 version: exponent `2L`, covariance `4L·2^p`. -/
theorem Z7_astar_genR {c2 c3 c4 c5 : ℝ} (hc3 : 0 ≤ c3) (hc31 : c3 < 1) (hc4 : 0 ≤ c4)
    (hc5 : 0 ≤ c5) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (j : ℕ) (Rm : Vec j →ₗ[ℝ] Vec j), (∀ t, enorm2 t ≤ enorm2 (Rm t)) →
      1 ≤ |LinearMap.det Rm| → ∀ (τ' : ℝ) (L p : ℕ) (G : Measure (Vec j))
      (φ : Vec j → Fin j → ℝ → ℝ),
      1 ≤ j → 1 ≤ τ' → 1 ≤ L → τ' ^ 2 * (j:ℝ) ^ 3 * (p + 1) ≤ ε * L →
      ClassA j τ' G → HasCovScalar G (4 * L * 2 ^ p) →
      (∀ h : Vec j, enorm2 h * τ' < 1 → ∀ i, Measurable (φ h i) ∧ (∀ t, 0 ≤ φ h i t) ∧
        (∀ t, φ h i t ≤ 1) ∧ (∀ t, |t| ≤ c2 → φ h i t ≤ Real.exp (-(t ^ 2 / 6))) ∧
        (∀ t, c2 ≤ |t| → φ h i t ≤ c3) ∧
        (∫⁻ t, ENNReal.ofReal (φ h i t)) ≤ ENNReal.ofReal c4 ∧
        (∫⁻ t, ENNReal.ofReal (t ^ 2 * φ h i t)) ≤ ENNReal.ofReal c5) →
      (∀ h : Vec j, enorm2 h * τ' < 1 → ∀ t,
        ‖charFunV (conj G h) t‖ ≤ ∏ i, φ h i (Rm t i) ^ (2 * L)) →
      ClassAstar j τ' 4 4 (Real.sqrt (4 * L * 2 ^ p)) G := by
  set c3' := max c3 (1 / 2) with hc3'
  have hc3'0 : 0 ≤ c3' := le_max_of_le_right (by norm_num)
  have hc3'h : 1 / 2 ≤ c3' := le_max_right _ _
  have hc3'1 : c3' < 1 := max_lt hc31 (by norm_num)
  obtain ⟨C, hC1, hC⟩ := Z6c_pow_bound hc3'0 hc3'1
  set κ := min (1 / 96) (-Real.log c3') with hκ
  have hlog : Real.log c3' < 0 := Real.log_neg (by linarith) hc3'1
  have hκ0 : 0 < κ := lt_min (by norm_num) (by linarith)
  have hκ1 : κ ≤ 1 / 96 := min_le_left _ _
  have hκ2 : κ ≤ -Real.log c3' := min_le_right _ _
  set A0 := Real.sqrt (6 * Real.pi) + C * c4 with hA0
  set B0 := 12 * Real.sqrt (12 * Real.pi) + C * c5 with hB0
  have hA00 : 0 ≤ A0 := by positivity
  have hB00 : 0 ≤ B0 := by positivity
  set a := 2 * A0 with ha
  have ha0 : 0 ≤ a := by positivity
  set M := 1 + a + 8 * B0 * 4 with hM
  have hbB : 0 ≤ 8 * B0 * 4 := by positivity
  have hM1 : 1 ≤ M := by linarith
  have haM : a ≤ M := by linarith
  have hbM : 8 * B0 * 4 ≤ M := by linarith
  refine ⟨κ ^ 2 / (144 * M), by positivity, ?_⟩
  intro j Rm hR1 hRdet τ' L p G φ hj hτ' hL hsmall hA hcov hφ hprod
  have hj1 : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hL0 : (0:ℝ) < L := by exact_mod_cast hL
  set s := Real.sqrt L with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hL0
  have hss : s * s = L := Real.mul_self_sqrt hL0.le
  set m := Real.sqrt (2 ^ p) with hm
  have hm1 : 1 ≤ m := Z7_one_le_m p
  have hm0 : 0 < m := by linarith
  have hmsq : m ^ 2 = 2 ^ p := Real.sq_sqrt (by positivity)
  set σ := Real.sqrt (4 * L * 2 ^ p) with hσ
  have hσs : σ = 2 * s * m := by
    rw [hσ, hs, hm, Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
      show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hσ0 : 0 < σ := by rw [hσs]; positivity
  have hσsq : σ ^ 2 = 4 * L * 2 ^ p := Real.sq_sqrt (by positivity)
  set x := (L:ℝ) / (τ' ^ 2 * (j:ℝ) ^ 2) with hx
  have hτj : 1 ≤ τ' ^ 2 * (j:ℝ) ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hτ') (one_le_pow₀ hj1)
  have hx0 : 0 < x := by positivity
  have hLx : (L:ℝ) = x * (τ' ^ 2 * (j:ℝ) ^ 2) := by rw [hx]; field_simp
  have hp0 : (0:ℝ) ≤ p := Nat.cast_nonneg p
  have hjx : (j:ℝ) * (p + 1) ≤ κ ^ 2 / (144 * M) * x := by
    rw [hx, mul_div_assoc', le_div_iff₀ (by positivity)]
    calc (j:ℝ) * (p + 1) * (τ' ^ 2 * (j:ℝ) ^ 2) = τ' ^ 2 * (j:ℝ) ^ 3 * (p + 1) := by ring
      _ ≤ _ := hsmall
  have hjx1 : (j:ℝ) ≤ κ ^ 2 / (144 * M) * x := le_trans (le_mul_of_one_le_right (by positivity) (by linarith)) hjx
  have hεκ : κ ^ 2 / (144 * M) ≤ κ / 8 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hxp : 8 * (p:ℝ) * j ≤ κ * x := by
    have : κ ^ 2 / (144 * M) * x ≤ κ / 8 * x := mul_le_mul_of_nonneg_right hεκ hx0.le
    nlinarith
  have hε1 : κ ^ 2 / (144 * M) ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  have hx1 : 1 ≤ x := by nlinarith
  -- `q^L ≤ e^{-κ x}`
  set r := 1 / (4 * τ' * j) with hr
  have hr0 : 0 ≤ r := by positivity
  set q := max (Real.exp (-(r ^ 2 / 6))) c3' with hq
  have hq0 : 0 ≤ q := le_max_of_le_right hc3'0
  have hqb : q ≤ Real.exp (-(κ / (τ' ^ 2 * (j:ℝ) ^ 2))) := by
    apply max_le
    · apply Real.exp_le_exp.2
      have : r ^ 2 / 6 = 1 / 96 / (τ' ^ 2 * (j:ℝ) ^ 2) := by rw [hr]; field_simp; ring
      rw [this, neg_le_neg_iff]
      exact div_le_div_of_nonneg_right hκ1 (by positivity)
    · calc c3' = Real.exp (Real.log c3') := (Real.exp_log (by linarith)).symm
        _ ≤ _ := by
          apply Real.exp_le_exp.2
          have : κ / (τ' ^ 2 * (j:ℝ) ^ 2) ≤ κ := div_le_self hκ0.le hτj
          linarith
  have hqL : q ^ L ≤ Real.exp (-(κ * x)) := by
    calc q ^ L ≤ Real.exp (-(κ / (τ' ^ 2 * (j:ℝ) ^ 2))) ^ L := pow_le_pow_left₀ hq0 hqb L
      _ = Real.exp (-(κ * x)) := by
          rw [← Real.exp_nat_mul]; congr 1; rw [hx]; field_simp
  have hnum := Z7_num hκ0 hκ1 hM1 hj hjx1 hxp
  have hexp0 : 0 ≤ Real.exp (-(κ * x)) := (Real.exp_pos _).le
  have haj : (a * m) ^ j ≤ M ^ j * m ^ j := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha0 haM j) (by positivity)
  have hE1 : q ^ L * (a * m) ^ j * (4 * x * m ^ 2) ≤ 1 := by
    have h4 : 4 * x * m ^ 2 ≤ m ^ 3 * (8 * x + j) := by
      calc 4 * x * m ^ 2 ≤ (8 * x + j) * m ^ 2 := by nlinarith [sq_nonneg m]
        _ ≤ (8 * x + j) * m ^ 2 * m := le_mul_of_one_le_right (by positivity) hm1
        _ = m ^ 3 * (8 * x + j) := by ring
    calc q ^ L * (a * m) ^ j * (4 * x * m ^ 2)
        ≤ Real.exp (-(κ * x)) * (M ^ j * m ^ j) * (m ^ 3 * (8 * x + j)) :=
          mul_le_mul (mul_le_mul hqL haj (by positivity) hexp0) h4 (by positivity) (by positivity)
      _ = Real.exp (-(κ * x)) * M ^ j * m ^ (j + 3) * (8 * x + j) := by ring
      _ ≤ 1 := hnum
  have hE2 : q ^ L * (a * m) ^ j ≤ 1 / 4 := by
    have hmj3 : m ^ j ≤ m ^ (j + 3) := pow_le_pow_right₀ hm1 (by omega)
    have h0 : 0 ≤ Real.exp (-(κ * x)) * M ^ j := by positivity
    have : Real.exp (-(κ * x)) * (M ^ j * m ^ j) * 4 ≤
        Real.exp (-(κ * x)) * M ^ j * m ^ (j + 3) * (8 * x + j) := by
      calc Real.exp (-(κ * x)) * (M ^ j * m ^ j) * 4
          = (Real.exp (-(κ * x)) * M ^ j) * (m ^ j * 4) := by ring
        _ ≤ (Real.exp (-(κ * x)) * M ^ j) * (m ^ (j + 3) * (8 * x + j)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hmj3 (by linarith) (by norm_num)
              (by positivity)) h0
        _ = _ := by ring
    have h1 : q ^ L * (a * m) ^ j ≤ Real.exp (-(κ * x)) * (M ^ j * m ^ j) :=
      mul_le_mul hqL haj (by positivity) hexp0
    linarith
  -- the product bounds
  have hAe : (A0 / s) = a * m / σ := by rw [hσs, ha]; field_simp
  have hBe : B0 / (L * s) = 8 * B0 * m ^ 3 / σ ^ 3 := by
    rw [hσs, ← hss]; field_simp; ring
  set R := {t : Vec j | 1 ≤ 4 * enorm2 t * τ' * j} with hR
  have hRm : MeasurableSet R :=
    measurableSet_le measurable_const
      (((measurable_const.mul ClassA_enorm2_cont.measurable).mul measurable_const).mul
        measurable_const)
  have hRr : ∀ t ∈ R, r ≤ enorm2 t := by
    intro t ht
    simp only [hR, Set.mem_ofPred_eq] at ht
    rw [hr, div_le_iff₀ (by positivity)]; linarith
  refine ⟨hA, hσ0, by rw [hσsq]; exact hcov, fun h hh v => ?_⟩
  have hφh := hφ h hh
  obtain ⟨TB1, TB2⟩ := Z6d_T_boundR Rm hR1 hRdet (c2 := c2) (φ := φ h) hc3'0 hC hC1 hc4 hc5
    (fun i => (hφh i).1) (fun i => (hφh i).2.1) (fun i => (hφh i).2.2.1) (fun i => (hφh i).2.2.2.1)
    (fun i t ht => ((hφh i).2.2.2.2.1 t ht).trans (le_max_left _ _))
    (fun i => (hφh i).2.2.2.2.2.1) (fun i => (hφh i).2.2.2.2.2.2) hL hr0 R hRm hRr
  simp only [← hA0, ← hB0, ← hs, ← hq] at TB1 TB2
  rw [hAe] at TB1
  rw [hAe, hBe] at TB2
  have hP := Z6c_one_le_P j
  set P := (2 * Real.pi) ^ ((j:ℝ) / 2) with hPdef
  have hP0 : 0 < P := by linarith
  have hπ := Z6c_two_pi_rpow j
  rw [← hPdef] at hπ
  have hmeasP : Measurable (fun t : Vec j => ENNReal.ofReal (∏ i, φ h i (Rm t i) ^ (2 * L))) :=
    ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun i _ =>
      ((hφh i).1.pow_const _).comp ((measurable_pi_apply i).comp Rm.continuous_of_finiteDimensional.measurable))
  have hmeasP2 : Measurable (fun t : Vec j =>
      ENNReal.ofReal (enorm2 t ^ 2 * ∏ i, φ h i (Rm t i) ^ (2 * L))) :=
    ENNReal.measurable_ofReal.comp ((ClassA_enorm2_cont.measurable.pow_const 2).mul
      (Finset.measurable_prod _ fun i _ =>
        ((hφh i).1.pow_const _).comp ((measurable_pi_apply i).comp Rm.continuous_of_finiteDimensional.measurable)))
  have hprod0 : ∀ t : Vec j, 0 ≤ ∏ i, φ h i (Rm t i) ^ (2 * L) :=
    fun t => Finset.prod_nonneg fun i _ => pow_nonneg ((hφh i).2.1 _) _
  constructor
  · calc (∫⁻ t in R, ‖charFunV (conj G h) t‖ₑ)
        ≤ ∫⁻ t in R, ENNReal.ofReal (∏ i, φ h i (Rm t i) ^ (2 * L)) := by
          refine setLIntegral_mono' hRm fun t _ => ?_
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hprod h hh t)
      _ ≤ ENNReal.ofReal (q ^ L * (a * m / σ) ^ j) := TB1
      _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          rw [hπ, div_pow]
          have h1 : q ^ L * (a * m) ^ j ≤ τ' ^ 2 * (j:ℝ) ^ 2 / σ ^ 2 := by
            rw [hσsq, le_div_iff₀ (by positivity), hLx, ← hmsq]
            calc q ^ L * (a * m) ^ j * (4 * (x * (τ' ^ 2 * (j:ℝ) ^ 2)) * m ^ 2)
                = (q ^ L * (a * m) ^ j * (4 * x * m ^ 2)) * (τ' ^ 2 * (j:ℝ) ^ 2) := by ring
              _ ≤ 1 * (τ' ^ 2 * (j:ℝ) ^ 2) := mul_le_mul_of_nonneg_right hE1 (by positivity)
              _ = _ := one_mul _
          have h2 : q ^ L * ((a * m) ^ j / σ ^ j) ≤ τ' ^ 2 * (j:ℝ) ^ 2 / σ ^ 2 / σ ^ j := by
            rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right h1 (by positivity)
          calc q ^ L * ((a * m) ^ j / σ ^ j) ≤ τ' ^ 2 * (j:ℝ) ^ 2 / σ ^ 2 / σ ^ j := h2
            _ ≤ P * (τ' ^ 2 * (j:ℝ) ^ 2 / σ ^ 2 / σ ^ j) := le_mul_of_one_le_left (by positivity) hP
            _ = P * P * (τ' ^ 2 * (j:ℝ) ^ 2 / (σ ^ 2 * P * σ ^ j)) := by
                rw [div_div, mul_div_assoc', mul_div_assoc',
                  div_eq_div_iff (by positivity) (by positivity)]
                ring
  · have hev := ClassA_enorm2_nonneg v
    calc (∫⁻ t in R, ‖(dot t v : ℂ) * charFunV (conj G h) t‖ₑ)
        ≤ ∫⁻ t in R, (ENNReal.ofReal (enorm2 v / (2 * σ)) *
            ENNReal.ofReal (∏ i, φ h i (Rm t i) ^ (2 * L)) +
          ENNReal.ofReal (enorm2 v * σ / 2) *
            ENNReal.ofReal (enorm2 t ^ 2 * ∏ i, φ h i (Rm t i) ^ (2 * L))) := by
          refine setLIntegral_mono' hRm fun t _ => ?_
          have hev2 : 0 ≤ enorm2 v / (2 * σ) := div_nonneg hev (by positivity)
          have hev3 : 0 ≤ enorm2 v * σ / 2 := div_nonneg (mul_nonneg hev hσ0.le) (by norm_num)
          rw [← ofReal_norm, ← ENNReal.ofReal_mul hev2,
            ← ENNReal.ofReal_mul hev3,
            ← ENNReal.ofReal_add (mul_nonneg hev2 (hprod0 t))
              (mul_nonneg hev3 (mul_nonneg (sq_nonneg _) (hprod0 t)))]
          apply ENNReal.ofReal_le_ofReal
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have h1 := Z6c_abs_dot_le t v
          have h2 := Z6c_amgm hσ0 (u := enorm2 t)
          have h3 := hprod h hh t
          have h4 : 0 ≤ ‖charFunV (conj G h) t‖ := norm_nonneg _
          calc |dot t v| * ‖charFunV (conj G h) t‖
              ≤ (enorm2 t * enorm2 v) * ∏ i, φ h i (Rm t i) ^ (2 * L) :=
                mul_le_mul h1 h3 h4 (mul_nonneg (ClassA_enorm2_nonneg _) hev)
            _ ≤ ((1 / (2 * σ) + σ / 2 * enorm2 t ^ 2) * enorm2 v) *
                  ∏ i, φ h i (Rm t i) ^ (2 * L) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hev) (hprod0 t)
            _ = _ := by ring
      _ = ENNReal.ofReal (enorm2 v / (2 * σ)) *
            (∫⁻ t in R, ENNReal.ofReal (∏ i, φ h i (Rm t i) ^ (2 * L))) +
          ENNReal.ofReal (enorm2 v * σ / 2) *
            (∫⁻ t in R, ENNReal.ofReal (enorm2 t ^ 2 * ∏ i, φ h i (Rm t i) ^ (2 * L))) := by
          rw [lintegral_add_left (hmeasP.const_mul _), lintegral_const_mul _ hmeasP,
            lintegral_const_mul _ hmeasP2]
      _ ≤ ENNReal.ofReal (enorm2 v / (2 * σ)) * ENNReal.ofReal (q ^ L * (a * m / σ) ^ j) +
          ENNReal.ofReal (enorm2 v * σ / 2) *
            ENNReal.ofReal (q ^ L * (j * (8 * B0 * m ^ 3 / σ ^ 3 * (a * m / σ) ^ (j - 1)))) := by
          gcongr
      _ = ENNReal.ofReal (enorm2 v / (2 * σ) * (q ^ L * (a * m / σ) ^ j) +
          enorm2 v * σ / 2 * (q ^ L * (j * (8 * B0 * m ^ 3 / σ ^ 3 * (a * m / σ) ^ (j - 1))))) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
          simp only [Nat.add_sub_cancel]
          have hF2 : q ^ L * (((j' + 1 : ℕ) : ℝ) * (8 * B0 * m ^ 3 * (a * m) ^ j')) ≤ 1 / 4 := by
            have hb4 : 8 * B0 * 4 ≤ M := hbM
            have haj' : (a * m) ^ j' ≤ M ^ j' * m ^ j' := by
              rw [mul_pow]
              exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha0 haM j') (by positivity)
            have hj8 : (((j' + 1 : ℕ) : ℝ)) ≤ 8 * x + ((j' + 1 : ℕ) : ℝ) := by linarith
            have hm23 : m ^ (j' + 3) ≤ m ^ (j' + 1 + 3) := pow_le_pow_right₀ hm1 (by omega)
            calc q ^ L * (((j' + 1 : ℕ) : ℝ) * (8 * B0 * m ^ 3 * (a * m) ^ j'))
                ≤ Real.exp (-(κ * x)) * (((j' + 1 : ℕ) : ℝ) * (M / 4 * m ^ 3 * (M ^ j' * m ^ j'))) := by
                  apply mul_le_mul hqL _ (by positivity) hexp0
                  apply mul_le_mul_of_nonneg_left _ (by positivity)
                  exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) haj'
                    (by positivity) (by positivity)
              _ = (Real.exp (-(κ * x)) * M ^ (j' + 1) * m ^ (j' + 3) * ((j' + 1 : ℕ) : ℝ)) / 4 := by
                  ring
              _ ≤ (Real.exp (-(κ * x)) * M ^ (j' + 1) * m ^ (j' + 1 + 3) *
                    (8 * x + ((j' + 1 : ℕ) : ℝ))) / 4 := by
                  gcongr
              _ ≤ 1 / 4 := by linarith
          have hσne : σ ≠ 0 := hσ0.ne'
          have e1 : enorm2 v / (2 * σ) * (q ^ L * (a * m / σ) ^ (j' + 1)) =
              enorm2 v / (2 * σ ^ (j' + 2)) * (q ^ L * (a * m) ^ (j' + 1)) := by
            rw [div_pow, mul_div_assoc', div_mul_div_comm, div_mul_eq_mul_div]; congr 1; ring
          have e2 : enorm2 v * σ / 2 * (q ^ L * (((j' + 1 : ℕ) : ℝ) *
              (8 * B0 * m ^ 3 / σ ^ 3 * (a * m / σ) ^ j'))) =
              enorm2 v / (2 * σ ^ (j' + 2)) *
                (q ^ L * (((j' + 1 : ℕ) : ℝ) * (8 * B0 * m ^ 3 * (a * m) ^ j'))) := by
            rw [div_pow, div_mul_div_comm, mul_div_assoc', mul_div_assoc', div_mul_div_comm,
              div_mul_eq_mul_div]
            rw [div_eq_div_iff (by positivity) (by positivity)]
            ring
          rw [e1, e2, hπ]
          have hc : 0 ≤ enorm2 v / (2 * σ ^ (j' + 2)) := by positivity
          calc enorm2 v / (2 * σ ^ (j' + 2)) * (q ^ L * (a * m) ^ (j' + 1)) +
                enorm2 v / (2 * σ ^ (j' + 2)) *
                  (q ^ L * (((j' + 1 : ℕ) : ℝ) * (8 * B0 * m ^ 3 * (a * m) ^ j')))
              ≤ enorm2 v / (2 * σ ^ (j' + 2)) * (1 / 4) +
                enorm2 v / (2 * σ ^ (j' + 2)) * (1 / 4) := by gcongr
            _ = enorm2 v / σ / (4 * σ ^ (j' + 1)) := by ring
            _ ≤ P * (enorm2 v / σ / (4 * σ ^ (j' + 1))) :=
                le_mul_of_one_le_left (div_nonneg (div_nonneg hev hσ0.le) (by positivity)) hP
            _ = P * P * (enorm2 v / σ / (4 * P * σ ^ (j' + 1))) := by
                rw [div_div, div_div, mul_div_assoc', mul_div_assoc',
                  div_eq_div_iff (by positivity) (by positivity)]
                ring

/-! ## Part B: the product bound (7.6) with `Ψ`-factors only at indices `≡ 0 mod 2^p` -/

theorem Z7_card {N A Q r : ℕ} (hr : 0 < r) (hb : r * A + r * Q ≤ 2 ^ N) :
    ((Finset.univ : Finset (Fin (2 ^ N))).filter (fun i : Fin (2 ^ N) =>
      r * A ≤ (i : ℕ) ∧ (i : ℕ) < r * A + r * Q ∧ (i : ℕ) % r = 0)).card = Q := by
  classical
  rw [Finset.card_filter, Fin.sum_univ_eq_sum_range
    (fun i => if r * A ≤ i ∧ i < r * A + r * Q ∧ i % r = 0 then 1 else 0), ← Finset.card_filter]
  have : (Finset.range (2 ^ N)).filter (fun i => r * A ≤ i ∧ i < r * A + r * Q ∧ i % r = 0) =
      (Finset.range Q).image (fun m => r * A + r * m) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨-, h1, h2, h3⟩
      obtain ⟨c, rfl⟩ := Nat.dvd_of_mod_eq_zero h3
      have hAc : A ≤ c := Nat.le_of_mul_le_mul_left h1 hr
      have hcQ : c < A + Q := by rw [← mul_add] at h2; exact Nat.lt_of_mul_lt_mul_left h2
      refine ⟨c - A, by omega, ?_⟩
      rw [← mul_add]; congr 1; omega
    · rintro ⟨m, hm, rfl⟩
      have := (Nat.mul_lt_mul_left hr).2 hm
      refine ⟨by omega, by omega, by omega, ?_⟩
      rw [← mul_add, Nat.mul_mod_right]
  rw [this, Finset.card_image_of_injective _ (fun a b h =>
    Nat.eq_of_mul_eq_mul_left hr (Nat.add_left_cancel h)), Finset.card_range]

/-- (7.6): if `ν i = Ψ(F i)` for `i ≡ 0 (mod 2^p)`, the conjugate ch.f. of the law of the first
`j` coordinates of `(U*_{n,k}, Ũ*_{n,k})` is bounded by the product with exponent `2^{n-1-p}`. -/
theorem Z7_PL_prod (H : SmoothH) {d N : ℕ} (ν F : Fin (2 ^ N) → Measure (Vec d))
    [∀ i, IsProbabilityMeasure (ν i)] [∀ i, IsProbabilityMeasure (F i)] (p : ℕ)
    (hν : ∀ i : Fin (2 ^ N), (i : ℕ) % 2 ^ p = 0 → ν i = Psi H (F i))
    {n k : ℕ} (hn : p + 1 ≤ n) (hnN : n ≤ N)
    (hk : k < 2 ^ (N - n)) {j : ℕ} (hj : j ≤ d + d) (h t : Vec j) :
    ‖charFunV (conj (Z6e_PL (Measure.pi ν) n k hj) h) t‖ ≤
      (∏ a, ‖Z6c_Hh H (Z6e_R d j h a) (Z6e_R d j t a)‖) ^ (2 ^ (n - 1 - p)) := by
  classical
  have hn1 : 1 ≤ n := by omega
  unfold Z6e_PL
  rw [Z6c_charFun_proj, Z6e_PL_sum, Z6c_charFun_sum, norm_prod]
  simp_rw [Z6e_charFun_lift]
  set zh := Z6c_pad hj h with hzh
  set zt := Z6c_pad hj t with hzt
  set f : ℝ → ℝ → ℝ := fun a b =>
    ∏ l, ‖Z6c_Hh H (Z6e_liftT d a b zh l) (Z6e_liftT d a b zt l)‖ with hf
  have hf0 : ∀ a b, 0 ≤ f a b := fun a b => Finset.prod_nonneg fun _ _ => norm_nonneg _
  have hf1 : ∀ a b, f a b ≤ 1 := fun a b =>
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => Z6c_charFun_le_one _ _ _
  have hX : ∀ i : Fin (2 ^ N), (i : ℕ) % 2 ^ p = 0 → ‖charFunV (conj (ν i)
      (Z6e_liftT d (Z6e_w n k i) (Z6e_s n k i) zh)) (Z6e_liftT d (Z6e_w n k i) (Z6e_s n k i) zt)‖
      ≤ f (Z6e_w n k i) (Z6e_s n k i) := fun i hi => by
    rw [hν i hi]
    exact (Z6c_charFun_psi_le H (F i) _ _).trans (le_of_eq (by rw [Z6c_charFun_klaw, norm_prod]))
  set r := 2 ^ p with hr
  have hr0 : 0 < r := by positivity
  set A' := k * 2 ^ (n - p) with hA'
  set Q := 2 ^ (n - 1 - p) with hQ
  have hA : k * 2 ^ n = r * A' := by
    rw [hA', hr, ← mul_assoc, mul_comm (2 ^ p) k, mul_assoc, ← pow_add]; congr 2; omega
  have hP : 2 ^ (n - 1) = r * Q := by rw [hr, hQ, ← pow_add]; congr 1; omega
  have h2P : 2 ^ n = 2 * 2 ^ (n - 1) := by
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ]; ring
  have hN : 2 ^ N = 2 ^ (N - n) * 2 ^ n := by rw [← pow_add]; congr 1; omega
  have hk' : k * 2 ^ n + 2 * 2 ^ (n - 1) ≤ 2 ^ N := by
    rw [← h2P, hN, show k * 2 ^ n + 2 ^ n = (k + 1) * 2 ^ n by ring]
    exact Nat.mul_le_mul_right _ hk
  have hmA : r * (A' + Q) = r * A' + r * Q := mul_add _ _ _
  set Y : Fin (2 ^ N) → ℝ := fun i =>
    (if r * A' ≤ (i : ℕ) ∧ (i : ℕ) < r * A' + r * Q ∧ (i : ℕ) % r = 0 then f 1 1 else 1) *
      (if r * (A' + Q) ≤ (i : ℕ) ∧ (i : ℕ) < r * (A' + Q) + r * Q ∧ (i : ℕ) % r = 0
        then f 1 (-1) else 1) with hY
  have hXY : ∀ i : Fin (2 ^ N), ‖charFunV (conj (ν i)
      (Z6e_liftT d (Z6e_w n k i) (Z6e_s n k i) zh)) (Z6e_liftT d (Z6e_w n k i) (Z6e_s n k i) zt)‖
      ≤ Y i := by
    intro i
    by_cases hi : (i : ℕ) % r = 0
    · refine (hX i hi).trans ?_
      obtain ⟨v1, v2⟩ := Z6e_ws_vals (k := k) hn1 i
      simp only [hY]
      by_cases h1 : r * A' ≤ (i : ℕ) ∧ (i : ℕ) < r * A' + r * Q
      · obtain ⟨e1, e2⟩ := v1 (by omega)
        rw [if_pos ⟨h1.1, h1.2, hi⟩, if_neg (by omega), e1, e2, mul_one]
      · by_cases h2 : r * (A' + Q) ≤ (i : ℕ) ∧ (i : ℕ) < r * (A' + Q) + r * Q
        · obtain ⟨e1, e2⟩ := v2 (by omega)
          rw [if_neg (by tauto), if_pos ⟨h2.1, h2.2, hi⟩, e1, e2, one_mul]
        · rw [if_neg (by tauto), if_neg (by tauto), mul_one]; exact hf1 _ _
    · simp only [hY]
      rw [if_neg (by tauto), if_neg (by tauto), mul_one]
      exact Z6c_charFun_le_one _ _ _
  have hprodY : ∏ i, Y i = f 1 1 ^ Q * f 1 (-1) ^ Q := by
    simp only [hY]
    rw [Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_ite, Finset.prod_const_one,
      Finset.prod_const_one, Finset.prod_const, Finset.prod_const, mul_one, mul_one,
      Z7_card hr0 (by omega), Z7_card hr0 (by omega)]
  have hpair : f 1 1 * f 1 (-1) ≤ ∏ a, ‖Z6c_Hh H (Z6e_R d j h a) (Z6e_R d j t a)‖ := by
    rw [Z6e_prod_pair hj, hf, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun l _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      fun l _ => ?_
    simp only [Z6e_liftT, hzh, hzt, Z6e_pad_castAdd, Z6e_pad_natAdd, Z6e_R_apply]
    by_cases h2 : d + (l : ℕ) < j
    · have h1 : (l : ℕ) < j := by omega
      simp only [dif_pos h1, dif_pos h2, Z6e_Rf_lo _ l l.isLt h1, Z6e_Rf_hi hj _ l h2]
      apply le_of_eq
      congr 4 <;> ring
    · by_cases h1 : (l : ℕ) < j
      · simp only [dif_pos h1, dif_neg h2, Z6e_Rf_lo _ l l.isLt h1, mul_one]
        refine mul_le_of_le_one_right (norm_nonneg _) (Z6c_charFun_le_one _ _ _) |>.trans
          (le_of_eq ?_)
        congr 3 <;> ring
      · simp only [dif_neg h1, dif_neg h2, mul_one]
        exact mul_le_one₀ (Z6c_charFun_le_one _ _ _) (norm_nonneg _) (Z6c_charFun_le_one _ _ _)
  calc ∏ i, ‖charFunV (conj (ν i) (Z6e_liftT d (Z6e_w n k i) (Z6e_s n k i) zh))
        (Z6e_liftT d (Z6e_w n k i) (Z6e_s n k i) zt)‖ ≤ ∏ i, Y i :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => hXY i
    _ = (f 1 1 * f 1 (-1)) ^ Q := by rw [hprodY, mul_pow]
    _ ≤ _ := pow_le_pow_left₀ (mul_nonneg (hf0 _ _) (hf0 _ _)) hpair Q

/-! ## Part C: the hypotheses of Lemma 2.14 for the pair laws (7.5)–(7.20) -/

/-- The smallness condition of Lemma 7.2 forces `n ≥ p + 2` and gives a natural-power form. -/
theorem Z7_np {c τ : ℝ} {d n p : ℕ} (hc0 : 0 < c) (hc : c ≤ 1 / 4) (hd : 1 ≤ d) (hp : 1 ≤ p)
    (hτ : 1 ≤ τ) (h : τ ^ 2 * (d:ℝ) ^ 3 * p / (2:ℝ) ^ ((n:ℝ) - p) ≤ c) :
    p + 2 ≤ n ∧ τ ^ 2 * (d:ℝ) ^ 3 * p ≤ c * (2:ℝ) ^ (n - p) := by
  have hpos : (0:ℝ) < (2:ℝ) ^ ((n:ℝ) - p) := by positivity
  have hD : 1 ≤ τ ^ 2 * (d:ℝ) ^ 3 * p := by
    have h1 : (1:ℝ) ≤ τ ^ 2 := one_le_pow₀ hτ
    have h2 : (1:ℝ) ≤ (d:ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hd)
    have h3 : (1:ℝ) ≤ p := by exact_mod_cast hp
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
  rw [div_le_iff₀ hpos] at h
  have hn : p + 2 ≤ n := by
    by_contra hlt
    push Not at hlt
    have hle : (n:ℝ) - p ≤ 1 := by
      have : (n:ℝ) ≤ p + 1 := by exact_mod_cast (show n ≤ p + 1 by omega)
      linarith
    have : (2:ℝ) ^ ((n:ℝ) - p) ≤ 2 := by
      calc (2:ℝ) ^ ((n:ℝ) - p) ≤ (2:ℝ) ^ (1:ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
        _ = 2 := Real.rpow_one 2
    nlinarith
  refine ⟨hn, ?_⟩
  have e : (2:ℝ) ^ ((n:ℝ) - p) = (2:ℝ) ^ (n - p) := by
    rw [← Real.rpow_natCast]; congr 1; push_cast [show p ≤ n by omega]; ring
  rwa [e] at h

set_option maxHeartbeats 1000000 in
/-- **(7.5)–(7.20)**: the law of the first `j ≤ 2d` coordinates of `(U*_{n,k}, Ũ*_{n,k})` for a
family `ν` with `ν i = Ψ(F i)` at `i ≡ 0 (mod 2^p)` is in `A*_j(c₃₄ τ, 4, 4)`, `σ² = 2^n`. -/
theorem Z7_verif (H : SmoothH) {c15 : ℝ} (hc15 : 0 < c15) :
    ∃ c43 c34 : ℝ, 0 < c43 ∧ c43 ≤ 1 / 4 ∧ 1 ≤ c34 ∧ Real.sqrt 2 * c15 ≤ c34 ∧
    ∀ (d N p : ℕ) (τ : ℝ) (ν F : Fin (2 ^ N) → Measure (Vec d))
      [∀ i, IsProbabilityMeasure (ν i)] [∀ i, IsProbabilityMeasure (F i)],
      1 ≤ d → 1 ≤ p → 1 ≤ τ →
      (∀ i, ClassA d (c15 * τ) (ν i)) → (∀ i, HasMeanZero (ν i)) →
      (∀ i a b, ∫ x, x a * x b ∂(ν i) = if a = b then 1 else 0) →
      (∀ i : Fin (2 ^ N), (i : ℕ) % 2 ^ p = 0 → ν i = Psi H (F i)) →
      ∀ n k : ℕ, n ≤ N → k < 2 ^ (N - n) →
      τ ^ 2 * (d:ℝ) ^ 3 * p / (2:ℝ) ^ ((n:ℝ) - p) ≤ c43 →
      ∀ (j : ℕ) (hj : j ≤ d + d), 1 ≤ j →
        ClassAstar j (c34 * τ) 4 4 (Real.sqrt (2 ^ n)) (Z6e_PL (Measure.pi ν) n k hj) ∧
          HasMeanZero (Z6e_PL (Measure.pi ν) n k hj) := by
  obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, c₁₀, hc1, hc2, hc3, hc31, hc4, hc5, -, -, -, -,
    -, -, hrest⟩ := lemma_6_2 H
  dsimp only at hrest
  obtain ⟨h62, h63, h64, -, -, -⟩ := hrest
  obtain ⟨ε, hε, hgen⟩ := Z7_astar_genR (c2 := c₂) hc3.le hc31 hc4.le hc5.le
  set c34 := max (Real.sqrt 2 * c15) (max 2 (2 / c₁)) with hc34
  have hc34_2 : 2 ≤ c34 := le_max_of_le_right (le_max_left _ _)
  have hc34_1 : 1 ≤ c34 := by linarith
  have hc34_c1 : 2 / c₁ ≤ c34 := le_max_of_le_right (le_max_right _ _)
  have hc34_15 : Real.sqrt 2 * c15 ≤ c34 := le_max_left _ _
  have hc34p : 0 < c34 := by linarith
  set c43 := min (1 / 4) (ε / (64 * c34 ^ 2)) with hc43
  have hc43p : 0 < c43 := lt_min (by norm_num) (by positivity)
  refine ⟨c43, c34, hc43p, min_le_left _ _, hc34_1, hc34_15, ?_⟩
  intro d N p τ ν F _ _ hd hp hτ hνA hνm hνc hν n k hnN hk hsm j hj hj1
  obtain ⟨hnp, hD⟩ := Z7_np hc43p (min_le_left _ _) hd hp hτ hsm
  set τ' := c34 * τ with hτ'
  have hτ'1 : 1 ≤ τ' := by nlinarith
  have hτ'2 : 2 ≤ τ' := by nlinarith
  have hτ'c1 : 2 / c₁ ≤ τ' := by nlinarith
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + p + 2 := ⟨n - p - 2, by omega⟩
  set L := 2 ^ n' with hL
  have hL1 : 1 ≤ L := Nat.one_le_two_pow
  have h4L : (2:ℝ) ^ (n' + p + 2) = 4 * (L:ℝ) * 2 ^ p := by rw [hL]; push_cast; ring
  have h2L : 2 ^ (n' + p + 2 - 1 - p) = 2 * L := by
    rw [show n' + p + 2 - 1 - p = n' + 1 by omega, pow_succ, hL]; ring
  have hnp' : (2:ℝ) ^ (n' + p + 2 - p) = 4 * L := by
    rw [show n' + p + 2 - p = n' + 2 by omega, hL]; push_cast; ring
  rw [hnp'] at hD
  obtain ⟨hmean, hcov⟩ := Z6e_PL_mean_cov ν hνA hνm hνc (by omega) hnN hk hj
  refine ⟨?_, hmean⟩
  set G := Z6e_PL (Measure.pi ν) (n' + p + 2) k hj with hG
  have hGA : ClassA j τ' G :=
    classA_mono j _ _ _ (by nlinarith) (Z6e_PL_classA ν (by positivity) hνA (by omega) hj)
  have hcov' : HasCovScalar G (4 * (L:ℝ) * 2 ^ p) := by rw [← h4L]; exact hcov
  have hsmall : τ' ^ 2 * (j:ℝ) ^ 3 * (p + 1) ≤ ε * L := by
    have hjd : (j:ℝ) ≤ 2 * d := by
      have : j ≤ 2 * d := by omega
      exact_mod_cast this
    have hp1 : (p:ℝ) + 1 ≤ 2 * p := by
      have : (1:ℝ) ≤ p := by exact_mod_cast hp
      linarith
    have e1 : τ' ^ 2 * (j:ℝ) ^ 3 * (p + 1) ≤ 16 * c34 ^ 2 * (τ ^ 2 * (d:ℝ) ^ 3 * p) := by
      have e0 : τ' ^ 2 = c34 ^ 2 * τ ^ 2 := by rw [hτ', mul_pow]
      have : (j:ℝ) ^ 3 ≤ (2 * (d:ℝ)) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg j) hjd 3
      have h0 : 0 ≤ c34 ^ 2 * τ ^ 2 := by positivity
      have h00 : 0 ≤ (j:ℝ) ^ 3 := by positivity
      rw [e0]
      calc c34 ^ 2 * τ ^ 2 * (j:ℝ) ^ 3 * (p + 1) ≤ c34 ^ 2 * τ ^ 2 * (2 * (d:ℝ)) ^ 3 * (2 * p) := by
            gcongr
        _ = _ := by ring
    have hc43s : c43 ≤ ε / (64 * c34 ^ 2) := min_le_right _ _
    calc τ' ^ 2 * (j:ℝ) ^ 3 * (p + 1) ≤ 16 * c34 ^ 2 * (τ ^ 2 * (d:ℝ) ^ 3 * p) := e1
      _ ≤ 16 * c34 ^ 2 * (c43 * (4 * L)) := mul_le_mul_of_nonneg_left hD (by positivity)
      _ ≤ 16 * c34 ^ 2 * (ε / (64 * c34 ^ 2) * (4 * L)) := by gcongr
      _ = ε * L := by field_simp; ring
  have hφ : ∀ h : Vec j, enorm2 h * τ' < 1 → ∀ i,
      Measurable (fun t => ‖Z6c_Hh H (Z6e_R d j h i) t‖) ∧
      (∀ t, 0 ≤ ‖Z6c_Hh H (Z6e_R d j h i) t‖) ∧
      (∀ t, ‖Z6c_Hh H (Z6e_R d j h i) t‖ ≤ 1) ∧
      (∀ t, |t| ≤ c₂ → ‖Z6c_Hh H (Z6e_R d j h i) t‖ ≤ Real.exp (-(t ^ 2 / 6))) ∧
      (∀ t, c₂ ≤ |t| → ‖Z6c_Hh H (Z6e_R d j h i) t‖ ≤ c₃) ∧
      (∫⁻ t, ENNReal.ofReal ‖Z6c_Hh H (Z6e_R d j h i) t‖) ≤ ENNReal.ofReal c₄ ∧
      (∫⁻ t, ENNReal.ofReal (t ^ 2 * ‖Z6c_Hh H (Z6e_R d j h i) t‖)) ≤ ENNReal.ofReal c₅ := by
    intro h hh i
    have hhi : |Z6e_R d j h i| ≤ 2 * enorm2 h := Z6e_R_coord_le h i
    have hτ0 : 0 < τ' := by linarith
    have hh1 : enorm2 h < 1 / τ' := by rw [lt_div_iff₀ hτ0]; exact hh
    have hτc : 2 / τ' ≤ c₁ := by
      rw [div_le_iff₀ hτ0]
      have := mul_le_mul_of_nonneg_left hτ'c1 hc1.le
      rw [mul_div_cancel₀ _ hc1.ne'] at this
      linarith
    have hτ1 : 2 / τ' ≤ 1 := by rw [div_le_one hτ0]; exact hτ'2
    have h2 : 2 * enorm2 h < 2 / τ' := by
      have := mul_lt_mul_of_pos_left hh1 (by norm_num : (0:ℝ) < 2)
      rwa [mul_one_div] at this
    have hc1' : |Z6e_R d j h i| ≤ c₁ := by linarith
    have hle1 : |Z6e_R d j h i| ≤ 1 := by linarith
    refine ⟨(continuous_norm.comp (Z6c_Hh_cont H _)).measurable, fun t => norm_nonneg _,
      fun t => Z6c_charFun_le_one _ _ _, fun t ht => h63 _ _ hc1' ht,
      fun t ht => h62 _ _ hc1' ht, ?_, ?_⟩
    · simp_rw [ofReal_norm]; exact (h64 _ hle1).1
    · simp_rw [ENNReal.ofReal_mul (sq_nonneg _), ofReal_norm]; exact (h64 _ hle1).2
  have hprodb : ∀ h : Vec j, enorm2 h * τ' < 1 → ∀ t,
      ‖charFunV (conj G h) t‖ ≤ ∏ i, ‖Z6c_Hh H (Z6e_R d j h i) (Z6e_R d j t i)‖ ^ (2 * L) := by
    intro h _ t
    rw [Finset.prod_pow, ← h2L]
    exact Z7_PL_prod H ν F p hν (by omega) hnN hk hj h t
  have := hgen j (Z6e_R d j) (Z6e_norm_le hj) (Z6e_det hj) τ' L p G
    (fun h i t => ‖Z6c_Hh H (Z6e_R d j h i) t‖) hj1 hτ'1 hL1 hsmall hGA hcov' hφ hprodb
  rw [h4L]
  exact this

/-! ## Part D: `R_{2d}(c τ, 0)` for the pair laws (7.4) and the hypotheses of Lemma 2.15 -/

theorem Z7_PL_pairR {d N : ℕ} (ν μ : Fin (2 ^ N) → Measure (Vec d))
    [∀ i, IsProbabilityMeasure (ν i)] [∀ i, IsProbabilityMeasure (μ i)] {τ0 : ℝ}
    (hτ0 : 0 ≤ τ0) (hP : ∀ i, PairR d τ0 0 (ν i) (μ i)) {n k : ℕ} (hn : 1 ≤ n) {j : ℕ}
    (hj : j ≤ d + d) :
    PairR j (Real.sqrt 2 * τ0) 0 (Z6e_PL (Measure.pi ν) n k hj) (Z6e_PL (Measure.pi μ) n k hj) := by
  unfold Z6e_PL
  rw [Z6e_PL_sum ν, Z6e_PL_sum μ]
  have hS : PairR (d + d) (Real.sqrt 2 * τ0) 0
      (sumLaw (fun i => (ν i).map (Z6e_liftL d (Z6e_w n k i) (Z6e_s n k i))))
      (sumLaw (fun i => (μ i).map (Z6e_liftL d (Z6e_w n k i) (Z6e_s n k i)))) := by
    refine ClassA_pairR_sumLaw (by positivity) _ _ _ fun i => ?_
    exact ClassA_pairR_lin (hP i) (LinearMap.toMatrix' (Z6e_liftL d (Z6e_w n k i) (Z6e_s n k i)))
      (Real.sqrt_nonneg 2)
      (fun y => by rw [LinearMap.toMatrix'_mulVec]; exact Z6e_lift_norm (Z6e_w_sq _) (Z6e_s_sq hn _) y)
      _ (fun y => (LinearMap.toMatrix'_mulVec _ y).symm)
  exact (cor_2_6 _ _ _ _ hS).2.2 j (Fin.castLE hj) (Fin.castLE_injective hj)

/-- Hypotheses of Lemma 2.14 for the pair laws of a family with `Ψ`-summands at `2^p`-multiples. -/
theorem Z7_hyp214 (H : SmoothH) {c15 : ℝ} (hc15 : 0 < c15) :
    ∃ c43 c34 : ℝ, 0 < c43 ∧ c43 ≤ 1 / 4 ∧ 1 ≤ c34 ∧ Real.sqrt 2 * c15 ≤ c34 ∧
    ∀ (d N p : ℕ) (τ : ℝ) (ν F : Fin (2 ^ N) → Measure (Vec d))
      [∀ i, IsProbabilityMeasure (ν i)] [∀ i, IsProbabilityMeasure (F i)],
      1 ≤ d → 1 ≤ p → 1 ≤ τ →
      (∀ i, ClassA d (c15 * τ) (ν i)) → (∀ i, HasMeanZero (ν i)) →
      (∀ i a b, ∫ x, x a * x b ∂(ν i) = if a = b then 1 else 0) →
      (∀ i : Fin (2 ^ N), (i : ℕ) % 2 ^ p = 0 → ν i = Psi H (F i)) →
      ∀ n k : ℕ, n ≤ N → k < 2 ^ (N - n) →
      τ ^ 2 * (d:ℝ) ^ 3 * p / (2:ℝ) ^ ((n:ℝ) - p) ≤ c43 →
      ∀ (j : ℕ) (hj : j + 1 ≤ d + d),
        Hyp214 j (c34 * τ) (Real.sqrt (2 ^ n)) (Z6e_PL (Measure.pi ν) n k hj) := by
  obtain ⟨c43, c34, h43, h43', h34, h34', hv⟩ := Z7_verif H hc15
  refine ⟨c43, c34, h43, h43', h34, h34', ?_⟩
  intro d N p τ ν F _ _ hd hp hτ hA hm hc hν n k hnN hk hsm j hj
  obtain ⟨hA1, hM1⟩ := hv d N p τ ν F hd hp hτ hA hm hc hν n k hnN hk hsm (j + 1) hj (by omega)
  refine ⟨by positivity, hA1, fun hj1 => ?_, hM1⟩
  rw [Z6e_PL_marg]
  exact (hv d N p τ ν F hd hp hτ hA hm hc hν n k hnN hk hsm j (Nat.le_of_succ_le hj) hj1).1

/-- The summand facts of Section 7: `η̃_k` is a standard summand. -/
theorem Z7_std_E {d : ℕ} {τ : ℝ} {F E : Measure (Vec d)} (hF : StdSummand d τ F)
    (hE : ClassA d τ E ∧ SameMom123 F E) : StdSummand d τ E := by
  obtain ⟨hA, hm, hc⟩ := hF
  obtain ⟨hEA, -, -, e1, e2, -⟩ := hE
  exact ⟨hEA, fun i => (e1 i) ▸ hm i, fun i j => (e2 i j) ▸ hc i j⟩

/-- **(7.4) and the hypotheses of Lemmas 2.15, 4.1** for `(L(L^{j+1}_{n,k}), L(R^{j+1}_{n,k}))`. -/
theorem Z7_hyp215 (H : SmoothH) :
    ∃ c43 c34 : ℝ, 0 < c43 ∧ c43 ≤ 1 / 4 ∧ 1 ≤ c34 ∧
    ∀ (d N p : ℕ) (τ : ℝ) (F E : ℕ → Measure (Vec d)), 1 ≤ d → 1 ≤ p → 1 ≤ τ →
      (∀ k, StdSummand d τ (F k)) → (∀ k, ClassA d τ (E k) ∧ SameMom123 (F k) (E k)) →
      ∀ n k : ℕ, n ≤ N → k < 2 ^ (N - n) →
      τ ^ 2 * (d:ℝ) ^ 3 * p / (2:ℝ) ^ ((n:ℝ) - p) ≤ c43 →
      ∀ (j : ℕ) (hj : j + 1 ≤ d + d),
        Hyp215 j (c34 * τ) (Real.sqrt (2 ^ n))
          (Z6e_PL (piLaws N fun k => if k % 2 ^ p = 0 then Psi H (E k) else F k) n k hj)
          (Z6e_PL (piLaws N fun k => Psi H (E k)) n k hj) := by
  obtain ⟨c14, c15, -, hc15, -, hPsi, -⟩ := claim_6_14 H
  obtain ⟨c43, c34, h43, h43', h34, h34', hv⟩ := Z7_hyp214 H (by linarith : (0:ℝ) < c15)
  refine ⟨c43, c34, h43, h43', h34, ?_⟩
  intro d N p τ F E hd hp hτ hF hE n k hnN hk hsm j hj
  have hEs : ∀ k, StdSummand d τ (E k) := fun k => Z7_std_E (hF k) (hE k)
  have hPF : ∀ k, IsProbabilityMeasure (F k) := fun k => (hF k).1.2.1
  have hPE : ∀ k, IsProbabilityMeasure (E k) := fun k => (hEs k).1.2.1
  set tg : ℕ → Measure (Vec d) := fun k => if k % 2 ^ p = 0 then Psi H (E k) else F k with htg
  set sr : ℕ → Measure (Vec d) := fun k => Psi H (E k) with hsr
  have : ∀ i : Fin (2 ^ N), IsProbabilityMeasure (tg i) := fun i => by
    simp only [htg]; split_ifs <;> infer_instance
  have : ∀ i : Fin (2 ^ N), IsProbabilityMeasure (sr i) := fun i => by
    simp only [hsr]; infer_instance
  have : ∀ i : Fin (2 ^ N), IsProbabilityMeasure (E i) := fun i => hPE i
  have hpsiA : ∀ k, ClassA d (c15 * τ) (Psi H (E k)) := fun k => (hPsi d τ (E k) hτ (hEs k)).1
  have hFA : ∀ k, ClassA d (c15 * τ) (F k) := fun k =>
    classA_mono d _ _ _ (by nlinarith) (hF k).1
  have hsame : ∀ k, SameMom123 (F k) (Psi H (E k)) := fun k =>
    remark_7_1 H d (F k) (E k) inferInstance inferInstance (hF k).2.1 (hF k).2.2 (hE k).2
  have htgA : ∀ i : Fin (2 ^ N), ClassA d (c15 * τ) (tg i) := fun i => by
    simp only [htg]; split_ifs; exacts [hpsiA i, hFA i]
  have htgm : ∀ i : Fin (2 ^ N), HasMeanZero (tg i) := fun i => by
    simp only [htg]; split_ifs; exacts [(Z6c_psi_moments H (hEs i)).1, (hF i).2.1]
  have htgc : ∀ (i : Fin (2 ^ N)) a b, ∫ x, x a * x b ∂(tg i) = if a = b then 1 else 0 :=
    fun i => by simp only [htg]; split_ifs; exacts [(Z6c_psi_moments H (hEs i)).2, (hF i).2.2]
  have hP : piLaws N tg = Measure.pi fun i : Fin (2 ^ N) => tg i := rfl
  have hQ : piLaws N sr = Measure.pi fun i : Fin (2 ^ N) => sr i := rfl
  have hpair : ∀ i : Fin (2 ^ N), PairR d (c15 * τ) 0 (tg i) (sr i) := fun i => by
    simp only [htg, hsr]
    split_ifs
    · exact remark_2_3 d _ _ _ (hpsiA i) (hpsiA i)
        (ZEasyK_same_trans (ZEasyK_same_symm (hsame i)) (hsame i))
    · exact remark_2_3 d _ _ _ (hFA i) (hpsiA i) (hsame i)
  refine ⟨?_, ?_, ?_⟩
  · rw [hP, hQ]
    exact ClassA_pairR_mono (by nlinarith [Real.sqrt_nonneg 2])
      (Z7_PL_pairR (fun i : Fin (2 ^ N) => tg i) (fun i : Fin (2 ^ N) => sr i)
        (by positivity) hpair (n := n) (k := k) (by
          have := (Z7_np h43 h43' hd hp hτ hsm).1; omega) hj)
  · rw [hP]
    exact hv d N p τ (fun i : Fin (2 ^ N) => tg i) (fun i : Fin (2 ^ N) => E i) hd hp hτ htgA
      htgm htgc (fun i hi => by simp only [htg, if_pos hi]) n k hnN hk hsm j hj
  · rw [hQ]
    exact hv d N p τ (fun i : Fin (2 ^ N) => sr i) (fun i : Fin (2 ^ N) => E i) hd hp hτ
      (fun i => hpsiA i) (fun i => (Z6c_psi_moments H (hEs i)).1)
      (fun i => (Z6c_psi_moments H (hEs i)).2) (fun i _ => rfl) n k hnN hk hsm j hj

/-! ## Part E: the coordinatewise quantile step from Lemma 4.1 and (2.22) ((7.21)) -/

theorem Z7_between {T : ℝ → ℝ} (hT : Monotone T) {a b s : ℝ} (ha : T a < s) (hb : s < T b) :
    a ≤ quantile T s ∧ quantile T s ≤ b := by
  have hbdd : BddAbove {x | T x ≤ s} := ⟨b, fun x hx => by
    by_contra hlt; push Not at hlt
    have := hT hlt.le; simp only [mem_setOf_eq] at hx; linarith⟩
  have hne : ({x | T x ≤ s} : Set ℝ).Nonempty := ⟨a, ha.le⟩
  refine ⟨le_csSup hbdd ha.le, csSup_le hne fun x hx => ?_⟩
  by_contra hlt; push Not at hlt
  have := hT hlt.le; simp only [mem_setOf_eq] at hx; linarith

theorem Z7_margDens_pos {d : ℕ} {τ : ℝ} {F : Measure (Vec (d + 1))} {p : Vec (d + 1) → ℝ}
    (hp : IsContDensity F p) (x : Vec d) {w : ℝ} (hw : 0 < condDensShift τ F p x w) :
    0 < margDens p x := by
  have h0 : 0 ≤ margDens p x := integral_nonneg fun w => hp.2.1 _
  rcases h0.lt_or_eq with h | h
  · exact h
  · exfalso; unfold condDensShift at hw; rw [← h, div_zero] at hw; exact lt_irrefl _ hw

theorem Z7_cd_eq {d : ℕ} (τ : ℝ) (F : Measure (Vec (d + 1))) (p : Vec (d + 1) → ℝ) (x : Vec d)
    (hm : 0 < margDens p x) (t : ℝ) :
    Z6c_cd p x t = ∫ w in Iic (t - y0 τ F x), condDensShift τ F p x w := by
  unfold Z6c_cd
  rw [if_pos hm]
  unfold condDensShift
  rw [integral_div, Z6c_Iic_shift (fun w => p (Fin.snoc (α := fun _ => ℝ) x w))]

/-- `ϕ` of Lemma 4.1. -/
def Z7_phi (c τ σ : ℝ) (d : ℕ) (x₁ x₂ : Vec d) (z : ℝ) : ℝ :=
  c * (τ ^ 2 / σ) * (((d : ℝ) + 1) ^ 2 +
    ((max (enorm2 x₁) (enorm2 x₂) / σ) ^ 2 + σ / τ * (enorm2 (x₁ - x₂) / σ)) *
      (((d : ℝ) + 1) + |z| / σ) + |z| ^ 3 / σ ^ 3)

/-- the bound (2.22) on the difference of the shifts. -/
def Z7_ydiff (c τ σ : ℝ) {d : ℕ} (x₁ x₂ : Vec d) : ℝ :=
  c * (τ ^ 2 / σ * (max (enorm2 x₁) (enorm2 x₂) / σ) ^ 3 +
    τ * (enorm2 (x₁ - x₂) / σ) * (max (enorm2 x₁) (enorm2 x₂) / σ))

/-! ## Part F: identification of the conditional d.f.s (target side via §5, source side direct) -/

/-- Target side: a.e. in the source law, `SF.diff` at the constructed point is the density
conditional d.f. of the pair law of the target family (generic in the families). -/
theorem Z7_SF_ae {d N : ℕ} (T S : ℕ → Measure (Vec d)) (hT : ∀ k, IsProbabilityMeasure (T k))
    (hS : ∀ k, IsProbabilityMeasure (S k)) (hac : ∀ k, S k ≪ volume) (SF SG : CDFSystem d)
    (hSF : IsCDFSystem N (piLaws N T) SF)
    (hSG : IsCDFSystem N (piLaws N S) SG) :
    ∀ᵐ y ∂(piLaws N S), ∀ n k : ℕ, ∀ hn : 1 ≤ n, n ≤ N → k < 2 ^ (N - n) →
      ∀ (i : Fin d) (p : Vec (d + (i : ℕ) + 1) → ℝ),
        IsContDensity (Z6e_PL (piLaws N T) n k
          (show d + (i : ℕ) + 1 ≤ d + d by omega)) p →
        SF.diff n k i (schemeU SG SF N (ext0 y) (N - n) k)
            (truncBelow i (schemeUt SG SF N (ext0 y) n k)) =
          Z6c_cd p ((Z6e_join (schemeU SG SF N (ext0 y) (N - n) k)
            (schemeUt SG SF N (ext0 y) n k)) ∘ Fin.castLE (show d + (i : ℕ) ≤ d + d by omega)) := by
  have hPF : ∀ k, IsProbabilityMeasure (T k) := hT
  have hPS : ∀ k, IsProbabilityMeasure (S k) := hS
  have hPFm : IsProbabilityMeasure (piLaws N T) := by
    unfold piLaws; infer_instance
  have h50 := claim_5_0 d N T S hPF hS hac SF SG hSF hSG
  have hsm : AEMeasurable (schemeMap SG SF N) (piLaws N S) := by
    refine Measurable.aemeasurable (measurable_pi_iff.2 fun k => ?_)
    exact ZQ_measurable_schemeU (ZQ_good_of hSG) (ZQ_good_of hSF) (fun y => ext0 y)
      (fun i => ZQ_measurable_ext0 i) N le_rfl k k.isLt
  refine ae_all_iff.2 fun n => ae_all_iff.2 fun k => ?_
  by_cases hc : 1 ≤ n ∧ n ≤ N ∧ k < 2 ^ (N - n)
  · obtain ⟨hn, hnN, hk⟩ := hc
    have hQ := Z6e_pairLaw_prob (piLaws N T) n k
    set μ := (piLaws N T).map (Z6e_jmap n k) with hμ
    have hμP : IsProbabilityMeasure μ :=
      (Measure.isProbabilityMeasure_map_iff (Z6e_meas_jmap n k).aemeasurable).2 hPFm
    have hall : ∀ i : Fin d, ∀ᵐ y ∂(piLaws N S),
        ∀ (p : Vec (d + (i : ℕ) + 1) → ℝ),
        IsContDensity (Z6e_PL (piLaws N T) n k
          (show d + (i : ℕ) + 1 ≤ d + d by omega)) p →
        SF.diff n k i (schemeU SG SF N (ext0 y) (N - n) k)
            (truncBelow i (schemeUt SG SF N (ext0 y) n k)) =
          Z6c_cd p ((Z6e_join (schemeU SG SF N (ext0 y) (N - n) k)
            (schemeUt SG SF N (ext0 y) n k)) ∘ Fin.castLE (show d + (i : ℕ) ≤ d + d by omega)) := by
      intro i
      by_cases hex : ∃ p₀ : Vec (d + (i : ℕ) + 1) → ℝ, IsContDensity (Z6e_PL
          (piLaws N T) n k (show d + (i : ℕ) + 1 ≤ d + d by omega)) p₀
      · obtain ⟨p₀, hp₀⟩ := hex
        have hcond0 := Z6c_target_cond μ (Fin.natAdd d i) (p := p₀) hp₀
        rw [← Z6e_pair_join] at hcond0
        have htr := Z6e_transfer _ i _ hcond0
        have hu := Z6c_cond_unique _ i (hSF.2 n hn hnN k hk i) htr
        have hm : Measurable fun y : Fin (2 ^ N) → Vec d =>
            (blockSum (ext0 y) n k, blockDiff (ext0 y) n k) :=
          (ZQ_measurable_blockSum n k).prodMk (ZQ_measurable_blockDiff n k)
        have hu2 := ae_of_ae_map hm.aemeasurable hu
        rw [← h50] at hu2
        have hu3 := ae_of_ae_map hsm hu2
        filter_upwards [hu3] with y hy
        intro p hp
        rw [Z6c_contDensity_unique hp hp₀]
        have hag := Z6e_restr_agree hnN hk (schemeX SG SF N (ext0 y))
        have e1 : blockSum (ext0 (schemeMap SG SF N y)) n k = schemeU SG SF N (ext0 y) (N - n) k := by
          rw [schemeMap, ZQ_blockSum_congr hag, (eq_5_12 d SG SF N (ext0 y) n k hnN).1]
        have e2 : blockDiff (ext0 (schemeMap SG SF N y)) n k = schemeUt SG SF N (ext0 y) n k := by
          rw [schemeMap, ZQ_blockDiff_congr hn hag, (eq_5_12 d SG SF N (ext0 y) n k hnN).2 hn]
        simp only [e1, e2] at hy
        have e := (hSF.2 n hn hnN k hk i).2.1 (schemeU SG SF N (ext0 y) (N - n) k)
          (schemeUt SG SF N (ext0 y) n k)
        rw [← e]
        exact hy
      · exact Eventually.of_forall fun y p hp => absurd ⟨p, hp⟩ hex
    filter_upwards [ae_all_iff.2 hall] with y hy
    intro _ _ _ i
    exact hy i
  · exact Eventually.of_forall fun y hn hnN hk => absurd ⟨hn, hnN, hk⟩ hc

/-- Source side: a.e. in the source law, `SG.diff` at `(V_{n,k}, Ṽ^{<i}_{n,k})` is the density
conditional d.f. of the pair law of the source family. -/
theorem Z7_SG_ae {d N : ℕ} (S : ℕ → Measure (Vec d)) (hS : ∀ k, IsProbabilityMeasure (S k))
    (SG : CDFSystem d) (hSG : IsCDFSystem N (piLaws N S) SG) :
    ∀ᵐ y ∂(piLaws N S), ∀ n k : ℕ, ∀ hn : 1 ≤ n, n ≤ N → k < 2 ^ (N - n) →
      ∀ (i : Fin d) (p : Vec (d + (i : ℕ) + 1) → ℝ),
        IsContDensity (Z6e_PL (piLaws N S) n k
          (show d + (i : ℕ) + 1 ≤ d + d by omega)) p →
        SG.diff n k i (blockSum (ext0 y) n k) (truncBelow i (blockDiff (ext0 y) n k)) =
          Z6c_cd p ((Z6e_join (blockSum (ext0 y) n k) (blockDiff (ext0 y) n k)) ∘
            Fin.castLE (show d + (i : ℕ) ≤ d + d by omega)) := by
  have hPS : ∀ k, IsProbabilityMeasure (S k) := hS
  have hPSm : IsProbabilityMeasure (piLaws N S) := by
    unfold piLaws; infer_instance
  refine ae_all_iff.2 fun n => ae_all_iff.2 fun k => ?_
  by_cases hc : 1 ≤ n ∧ n ≤ N ∧ k < 2 ^ (N - n)
  · obtain ⟨hn, hnN, hk⟩ := hc
    have hQ := Z6e_pairLaw_prob (piLaws N S) n k
    set μ := (piLaws N S).map (Z6e_jmap n k) with hμ
    have hμP : IsProbabilityMeasure μ :=
      (Measure.isProbabilityMeasure_map_iff (Z6e_meas_jmap n k).aemeasurable).2 hPSm
    have hall : ∀ i : Fin d, ∀ᵐ y ∂(piLaws N S),
        ∀ (p : Vec (d + (i : ℕ) + 1) → ℝ),
        IsContDensity (Z6e_PL (piLaws N S) n k
          (show d + (i : ℕ) + 1 ≤ d + d by omega)) p →
        SG.diff n k i (blockSum (ext0 y) n k) (truncBelow i (blockDiff (ext0 y) n k)) =
          Z6c_cd p ((Z6e_join (blockSum (ext0 y) n k) (blockDiff (ext0 y) n k)) ∘
            Fin.castLE (show d + (i : ℕ) ≤ d + d by omega)) := by
      intro i
      by_cases hex : ∃ p₀ : Vec (d + (i : ℕ) + 1) → ℝ, IsContDensity (Z6e_PL
          (piLaws N S) n k (show d + (i : ℕ) + 1 ≤ d + d by omega)) p₀
      · obtain ⟨p₀, hp₀⟩ := hex
        have hcond0 := Z6c_target_cond μ (Fin.natAdd d i) (p := p₀) hp₀
        rw [← Z6e_pair_join] at hcond0
        have htr := Z6e_transfer _ i _ hcond0
        have hu := Z6c_cond_unique _ i (hSG.2 n hn hnN k hk i) htr
        have hm : Measurable fun y : Fin (2 ^ N) → Vec d =>
            (blockSum (ext0 y) n k, blockDiff (ext0 y) n k) :=
          (ZQ_measurable_blockSum n k).prodMk (ZQ_measurable_blockDiff n k)
        have hu2 := ae_of_ae_map hm.aemeasurable hu
        filter_upwards [hu2] with y hy
        intro p hp
        rw [Z6c_contDensity_unique hp hp₀]
        have e := (hSG.2 n hn hnN k hk i).2.1 (blockSum (ext0 y) n k) (blockDiff (ext0 y) n k)
        rw [← e]
        exact hy
      · exact Eventually.of_forall fun y p hp => absurd ⟨p, hp⟩ hex
    filter_upwards [ae_all_iff.2 hall] with y hy
    intro _ _ _ i
    exact hy i
  · exact Eventually.of_forall fun y hn hnN hk => absurd ⟨hn, hnN, hk⟩ hc

/-- The source laws `Ψ(L(η̃_k))` are absolutely continuous (needed for `claim_5_0`). -/
theorem Z7_psi_ac (H : SmoothH) {d : ℕ} {τ : ℝ} {E : Measure (Vec d)} (hτ : 1 ≤ τ)
    (hE : StdSummand d τ E) : Psi H E ≪ volume := by
  obtain ⟨c14, c15, -, -, -, hPsi, -⟩ := claim_6_14 H
  obtain ⟨-, p, -, -, hp⟩ := hPsi d τ E hτ hE
  rw [hp]; exact withDensity_absolutelyContinuous _ _

end Zaitsev.Proved
