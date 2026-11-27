import Zaitsev.Proofs.Easy
import Zaitsev.Proofs.Sec6b
import Zaitsev.Proofs.Sec3
import Zaitsev.Proofs.Quantile

/-!
# Zaitsev (1998), Section 6 (part c): the `A*`-verification (WP8) for Lemma 6.5

* Part B: the analytic core of (6.23)–(6.37): one-dimensional integrals of powers of
  `|Ĥ_h|`, the sup bound (6.23) on the region `T`, the product integrals (6.29)/(6.36) and the
  numerical choices (6.30)/(6.37); the **generic WP8 lemma** `Z6c_astar_gen`: a law whose
  conjugate characteristic function is bounded by a product `∏ φ_i(t_i)^{2L}` of factors
  satisfying (6.2)–(6.4) belongs to `A*_j(τ', 4, 4)` with `σ² = 2L`, provided `τ'² j³ ≤ ε L`.
* Part A: the product bound (6.22) for marginals of sums of independent `Ψ`-type vectors.
* Part C/D: the laws `L(U^j_{N,0})` satisfy the hypotheses of Lemma 2.14 (`Hyp214`).

Helpers are prefixed `Z6c_`.  See `Sec6c_notes.md`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

namespace Zaitsev.Proved

/-! ## Part B: analytic core -/

theorem Z6c_pow_bound {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, ((n:ℝ) + 1) ^ 2 * c ^ n ≤ C := by
  have ht : Tendsto (fun n : ℕ => ((n:ℝ) + 1) ^ 2 * c ^ n) atTop (𝓝 0) := by
    have h1 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 (r := c)
      (by rw [abs_of_nonneg hc0]; exact hc1)
    have h2 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 (r := c)
      (by rw [abs_of_nonneg hc0]; exact hc1)
    have h3 := tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1
    have := (h1.add (h2.const_mul 2)).add h3
    simp only [mul_zero, add_zero] at this
    refine this.congr fun n => ?_
    ring
  obtain ⟨C, hC⟩ := ht.bddAbove_range
  refine ⟨max C 1, le_max_right _ _, fun n => le_trans (hC ⟨n, rfl⟩) (le_max_left _ _)⟩

theorem Z6c_gauss_lint {b : ℝ} (hb : 0 < b) :
    ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (-b * t ^ 2)) = ENNReal.ofReal (Real.sqrt (Real.pi / b)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq hb)
    (ae_of_all _ fun _ => (Real.exp_pos _).le), integral_gaussian]

theorem Z6c_meas_gauss (b : ℝ) : Measurable (fun t : ℝ => ENNReal.ofReal (Real.exp (-b * t ^ 2))) :=
  ENNReal.measurable_ofReal.comp (by fun_prop)

theorem Z6c_cpow_le {c3 C : ℝ} (hC : ∀ n : ℕ, ((n:ℝ) + 1) ^ 2 * c3 ^ n ≤ C) {L : ℕ}
    (hL : 1 ≤ L) : c3 ^ (L - 1) ≤ C / (L:ℝ) ^ 2 := by
  have h := hC (L - 1)
  have e : ((L - 1 : ℕ) : ℝ) + 1 = L := by
    rw [Nat.cast_sub hL]; push_cast; ring
  rw [e] at h
  have hL0 : (0:ℝ) < L := by exact_mod_cast hL
  rw [le_div_iff₀ (by positivity)]
  linarith

theorem Z6c_xexp (u : ℝ) : u * Real.exp (-u) ≤ 1 := by
  have h := Real.add_one_le_exp u
  have hp := Real.exp_pos (-u)
  have : u * Real.exp (-u) ≤ Real.exp u * Real.exp (-u) := by
    rcases le_or_gt 0 u with hu | hu
    · exact mul_le_mul_of_nonneg_right (by linarith) hp.le
    · nlinarith [Real.exp_pos u]
  rw [← Real.exp_add] at this
  simpa using this

theorem Z6c_pt {φ : ℝ → ℝ} {c2 c3 : ℝ} (hc3 : 0 ≤ c3) (h0 : ∀ t, 0 ≤ φ t)
    (hs : ∀ t, |t| ≤ c2 → φ t ≤ Real.exp (-(t ^ 2 / 6))) (hl : ∀ t, c2 ≤ |t| → φ t ≤ c3)
    {L : ℕ} (hL : 1 ≤ L) (t : ℝ) :
    φ t ^ L ≤ Real.exp (-((L:ℝ) / 6) * t ^ 2) + c3 ^ (L - 1) * φ t := by
  by_cases ht : |t| ≤ c2
  · have h1 : φ t ^ L ≤ Real.exp (-(t ^ 2 / 6)) ^ L := pow_le_pow_left₀ (h0 t) (hs t ht) L
    rw [← Real.exp_nat_mul] at h1
    have h2 : (L:ℝ) * -(t ^ 2 / 6) = -((L:ℝ) / 6) * t ^ 2 := by ring
    rw [h2] at h1
    have : 0 ≤ c3 ^ (L - 1) * φ t := mul_nonneg (pow_nonneg hc3 _) (h0 t)
    linarith
  · push Not at ht
    obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [pow_succ]
    have : φ t ^ n * φ t ≤ c3 ^ n * φ t :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h0 t) (hl t ht.le) n) (h0 t)
    linarith [Real.exp_pos (-(((n + 1 : ℕ) : ℝ) / 6) * t ^ 2)]

/-- one-dimensional integrals (6.26)–(6.28) and (6.33)–(6.35). -/
theorem Z6c_1d {φ : ℝ → ℝ} {c2 c3 c4 c5 C : ℝ} (hc3 : 0 ≤ c3)
    (hC : ∀ n : ℕ, ((n:ℝ) + 1) ^ 2 * c3 ^ n ≤ C)
    (hC1 : 1 ≤ C) (hc4 : 0 ≤ c4) (hc5 : 0 ≤ c5)
    (hφm : Measurable φ) (h0 : ∀ t, 0 ≤ φ t)
    (hs : ∀ t, |t| ≤ c2 → φ t ≤ Real.exp (-(t ^ 2 / 6))) (hl : ∀ t, c2 ≤ |t| → φ t ≤ c3)
    (i4 : ∫⁻ t, ENNReal.ofReal (φ t) ≤ ENNReal.ofReal c4)
    (i5 : ∫⁻ t, ENNReal.ofReal (t ^ 2 * φ t) ≤ ENNReal.ofReal c5) {L : ℕ} (hL : 1 ≤ L) :
    ∫⁻ t, ENNReal.ofReal (φ t ^ L) ≤
        ENNReal.ofReal ((Real.sqrt (6 * Real.pi) + C * c4) / Real.sqrt L) ∧
      ∫⁻ t, ENNReal.ofReal (t ^ 2 * φ t ^ L) ≤
        ENNReal.ofReal ((12 * Real.sqrt (12 * Real.pi) + C * c5) / (L * Real.sqrt L)) := by
  have hL0 : (0:ℝ) < L := by exact_mod_cast hL
  have hL1 : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hsq0 : 0 < Real.sqrt L := Real.sqrt_pos.2 hL0
  have hsqsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL0.le
  have hsq1 : 1 ≤ Real.sqrt L := by rw [Real.one_le_sqrt]; exact hL1
  have hsqL : Real.sqrt L ≤ L := by nlinarith
  have hcp := Z6c_cpow_le hC hL
  have hcp0 : 0 ≤ c3 ^ (L - 1) := pow_nonneg hc3 _
  have hpt := Z6c_pt hc3 h0 hs hl hL
  have hmφ : Measurable (fun t => ENNReal.ofReal (φ t)) := ENNReal.measurable_ofReal.comp hφm
  have hmφ2 : Measurable (fun t : ℝ => ENNReal.ofReal (t ^ 2 * φ t)) :=
    ENNReal.measurable_ofReal.comp ((measurable_id.pow_const 2).mul hφm)
  -- C / L² ≤ C / √L and ≤ C / (L √L)
  have hCL1 : C / (L:ℝ) ^ 2 ≤ C / Real.sqrt L := by
    apply div_le_div_of_nonneg_left (by linarith) hsq0; nlinarith
  have hCL2 : C / (L:ℝ) ^ 2 ≤ C / (L * Real.sqrt L) := by
    apply div_le_div_of_nonneg_left (by linarith) (by positivity); nlinarith
  constructor
  · calc ∫⁻ t, ENNReal.ofReal (φ t ^ L)
        ≤ ∫⁻ t, (ENNReal.ofReal (Real.exp (-((L:ℝ) / 6) * t ^ 2)) +
            ENNReal.ofReal (c3 ^ (L - 1)) * ENNReal.ofReal (φ t)) := by
          refine lintegral_mono fun t => ?_
          rw [← ENNReal.ofReal_mul hcp0, ← ENNReal.ofReal_add (Real.exp_pos _).le
            (mul_nonneg hcp0 (h0 t))]
          exact ENNReal.ofReal_le_ofReal (hpt t)
      _ = ENNReal.ofReal (Real.sqrt (Real.pi / ((L:ℝ) / 6))) +
            ENNReal.ofReal (c3 ^ (L - 1)) * ∫⁻ t, ENNReal.ofReal (φ t) := by
          rw [lintegral_add_left (Z6c_meas_gauss _), lintegral_const_mul _ hmφ,
            Z6c_gauss_lint (by positivity)]
      _ ≤ ENNReal.ofReal (Real.sqrt (Real.pi / ((L:ℝ) / 6))) +
            ENNReal.ofReal (c3 ^ (L - 1)) * ENNReal.ofReal c4 := by gcongr
      _ = ENNReal.ofReal (Real.sqrt (Real.pi / ((L:ℝ) / 6)) + c3 ^ (L - 1) * c4) := by
          rw [← ENNReal.ofReal_mul hcp0, ← ENNReal.ofReal_add (Real.sqrt_nonneg _)
            (mul_nonneg hcp0 hc4)]
      _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          have e : Real.sqrt (Real.pi / ((L:ℝ) / 6)) = Real.sqrt (6 * Real.pi) / Real.sqrt L := by
            rw [← Real.sqrt_div' _ hL0.le]; congr 1; field_simp
          rw [e, add_div]
          have : c3 ^ (L - 1) * c4 ≤ C * c4 / Real.sqrt L := by
            calc c3 ^ (L - 1) * c4 ≤ C / (L:ℝ) ^ 2 * c4 :=
                  mul_le_mul_of_nonneg_right hcp hc4
              _ ≤ C / Real.sqrt L * c4 := mul_le_mul_of_nonneg_right hCL1 hc4
              _ = C * c4 / Real.sqrt L := by ring
          linarith
  · have hpt2 : ∀ t : ℝ, t ^ 2 * φ t ^ L ≤
        12 / L * Real.exp (-((L:ℝ) / 12) * t ^ 2) + c3 ^ (L - 1) * (t ^ 2 * φ t) := by
      intro t
      have h1 := mul_le_mul_of_nonneg_left (hpt t) (sq_nonneg t)
      have h2 : t ^ 2 * Real.exp (-((L:ℝ) / 6) * t ^ 2) ≤
          12 / L * Real.exp (-((L:ℝ) / 12) * t ^ 2) := by
        set u := (L:ℝ) / 12 * t ^ 2 with hu
        have e1 : Real.exp (-((L:ℝ) / 6) * t ^ 2) = Real.exp (-u) * Real.exp (-u) := by
          rw [← Real.exp_add]; congr 1; rw [hu]; ring
        have e2 : t ^ 2 = 12 / L * u := by rw [hu]; field_simp
        have e3 : -((L:ℝ) / 12) * t ^ 2 = -u := by rw [hu]; ring
        rw [e1, e3]
        calc t ^ 2 * (Real.exp (-u) * Real.exp (-u))
            = 12 / L * (u * Real.exp (-u)) * Real.exp (-u) := by rw [e2]; ring
          _ ≤ 12 / L * 1 * Real.exp (-u) := by
              gcongr
              exact Z6c_xexp u
          _ = 12 / L * Real.exp (-u) := by ring
      nlinarith
    calc ∫⁻ t, ENNReal.ofReal (t ^ 2 * φ t ^ L)
        ≤ ∫⁻ t, (ENNReal.ofReal (12 / L) * ENNReal.ofReal (Real.exp (-((L:ℝ) / 12) * t ^ 2)) +
            ENNReal.ofReal (c3 ^ (L - 1)) * ENNReal.ofReal (t ^ 2 * φ t)) := by
          refine lintegral_mono fun t => ?_
          rw [← ENNReal.ofReal_mul hcp0, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (mul_nonneg hcp0 (mul_nonneg (sq_nonneg t) (h0 t)))]
          exact ENNReal.ofReal_le_ofReal (hpt2 t)
      _ = ENNReal.ofReal (12 / L) * ENNReal.ofReal (Real.sqrt (Real.pi / ((L:ℝ) / 12))) +
            ENNReal.ofReal (c3 ^ (L - 1)) * ∫⁻ t, ENNReal.ofReal (t ^ 2 * φ t) := by
          rw [lintegral_add_left ((Z6c_meas_gauss _).const_mul _), lintegral_const_mul _ hmφ2,
            lintegral_const_mul _ (Z6c_meas_gauss _), Z6c_gauss_lint (by positivity)]
      _ ≤ ENNReal.ofReal (12 / L) * ENNReal.ofReal (Real.sqrt (Real.pi / ((L:ℝ) / 12))) +
            ENNReal.ofReal (c3 ^ (L - 1)) * ENNReal.ofReal c5 := by gcongr
      _ = ENNReal.ofReal (12 / L * Real.sqrt (Real.pi / ((L:ℝ) / 12)) + c3 ^ (L - 1) * c5) := by
          rw [← ENNReal.ofReal_mul hcp0, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (mul_nonneg hcp0 hc5)]
      _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          have e : 12 / L * Real.sqrt (Real.pi / ((L:ℝ) / 12)) =
              12 * Real.sqrt (12 * Real.pi) / (L * Real.sqrt L) := by
            have : Real.pi / ((L:ℝ) / 12) = 12 * Real.pi / L := by field_simp
            rw [this, Real.sqrt_div' _ hL0.le]; field_simp
          rw [e, add_div]
          have : c3 ^ (L - 1) * c5 ≤ C * c5 / (L * Real.sqrt L) := by
            calc c3 ^ (L - 1) * c5 ≤ C / (L:ℝ) ^ 2 * c5 :=
                  mul_le_mul_of_nonneg_right hcp hc5
              _ ≤ C / (L * Real.sqrt L) * c5 := mul_le_mul_of_nonneg_right hCL2 hc5
              _ = C * c5 / (L * Real.sqrt L) := by ring
          linarith

/-- (6.23): on `{‖t‖ ≥ r}` the product of the factors is at most `max (e^{-r²/6}) c₃`. -/
theorem Z6c_sup_T {j : ℕ} {φ : Fin j → ℝ → ℝ} {c2 c3 r : ℝ} (hc3 : 0 ≤ c3)
    (h0 : ∀ i t, 0 ≤ φ i t) (h1 : ∀ i t, φ i t ≤ 1)
    (hs : ∀ i t, |t| ≤ c2 → φ i t ≤ Real.exp (-(t ^ 2 / 6))) (hl : ∀ i t, c2 ≤ |t| → φ i t ≤ c3)
    (t : Vec j) (hr : 0 ≤ r) (ht : r ≤ enorm2 t) :
    ∏ i, φ i (t i) ≤ max (Real.exp (-(r ^ 2 / 6))) c3 := by
  by_cases hall : ∀ i, |t i| ≤ c2
  · calc ∏ i, φ i (t i) ≤ ∏ i, Real.exp (-(t i ^ 2 / 6)) :=
          Finset.prod_le_prod₀ (fun i _ => h0 i _) (fun i _ => hs i _ (hall i))
      _ = Real.exp (-(enorm2 t ^ 2 / 6)) := by
          rw [← Real.exp_sum, Z6b_enorm2_sq]; congr 1
          rw [Finset.sum_neg_distrib, Finset.sum_div]
      _ ≤ Real.exp (-(r ^ 2 / 6)) := by
          apply Real.exp_le_exp.2
          have : r ^ 2 ≤ enorm2 t ^ 2 := pow_le_pow_left₀ hr ht 2
          linarith
      _ ≤ _ := le_max_left _ _
  · push Not at hall
    obtain ⟨i, hi⟩ := hall
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    calc φ i (t i) * ∏ k ∈ Finset.univ.erase i, φ k (t k) ≤ c3 * 1 :=
          mul_le_mul (hl i _ hi.le) (Finset.prod_le_one₀ (fun k _ => h0 k _) (fun k _ => h1 k _))
            (Finset.prod_nonneg fun k _ => h0 k _) hc3
      _ ≤ _ := by rw [mul_one]; exact le_max_right _ _

theorem Z6c_vol_pi (j : ℕ) : (volume : Measure (Vec j)) = Measure.pi fun _ => volume := rfl

theorem Z6c_int_of_lint {g : ℝ → ℝ} (hg0 : ∀ t, 0 ≤ g t) (hgm : Measurable g)
    (hgf : ∫⁻ t, ENNReal.ofReal (g t) ≠ ⊤) : Integrable g := by
  refine ⟨hgm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hg0)]
  exact lt_top_iff_ne_top.2 hgf

/-- product formula for `∫⁻` over `Vec j`. -/
theorem Z6c_lint_prod {j : ℕ} (g : Fin j → ℝ → ℝ) (hg0 : ∀ i t, 0 ≤ g i t)
    (hgm : ∀ i, Measurable (g i)) (hgf : ∀ i, ∫⁻ t, ENNReal.ofReal (g i t) ≠ ⊤) :
    ∫⁻ t : Vec j, ENNReal.ofReal (∏ i, g i (t i)) = ∏ i, ∫⁻ t, ENNReal.ofReal (g i t) := by
  have hint : ∀ i, Integrable (g i) := fun i => Z6c_int_of_lint (hg0 i) (hgm i) (hgf i)
  rw [Z6c_vol_pi, ← ofReal_integral_eq_lintegral_ofReal
    (Integrable.fintype_prod (f := g) (μ := fun _ => volume) hint)
    (ae_of_all _ fun t => Finset.prod_nonneg fun i _ => hg0 i _),
    integral_fintype_prod_eq_prod (f := fun i => g i) (μ := fun _ => volume),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (hg0 i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact ofReal_integral_eq_lintegral_ofReal (hint i) (ae_of_all _ (hg0 i))

theorem Z6c_prod_pow_split {j : ℕ} (a : Fin j → ℝ) (L : ℕ) :
    ∏ i, a i ^ (2 * L) = (∏ i, a i) ^ L * ∏ i, a i ^ L := by
  rw [Finset.prod_pow, Finset.prod_pow, two_mul, pow_add]

theorem Z6c_sumsq_prod {j : ℕ} (a : Fin j → ℝ) (t : Vec j) :
    enorm2 t ^ 2 * ∏ i, a i = ∑ i, ∏ k, (if k = i then t k ^ 2 else 1) * a k := by
  rw [Z6b_enorm2_sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i]
  simp

/-- (6.29) and (6.36): integrals over the region `T` of the product bound. -/
theorem Z6c_T_bound {j : ℕ} {φ : Fin j → ℝ → ℝ} {c2 c3 c4 c5 C r : ℝ} (hc3 : 0 ≤ c3)
    (hC : ∀ n : ℕ, ((n:ℝ) + 1) ^ 2 * c3 ^ n ≤ C) (hC1 : 1 ≤ C) (hc4 : 0 ≤ c4) (hc5 : 0 ≤ c5)
    (hφm : ∀ i, Measurable (φ i)) (h0 : ∀ i t, 0 ≤ φ i t) (h1 : ∀ i t, φ i t ≤ 1)
    (hs : ∀ i t, |t| ≤ c2 → φ i t ≤ Real.exp (-(t ^ 2 / 6))) (hl : ∀ i t, c2 ≤ |t| → φ i t ≤ c3)
    (i4 : ∀ i, ∫⁻ t, ENNReal.ofReal (φ i t) ≤ ENNReal.ofReal c4)
    (i5 : ∀ i, ∫⁻ t, ENNReal.ofReal (t ^ 2 * φ i t) ≤ ENNReal.ofReal c5) {L : ℕ} (hL : 1 ≤ L)
    (hr : 0 ≤ r) (T : Set (Vec j)) (hTm : MeasurableSet T) (hT : ∀ t ∈ T, r ≤ enorm2 t) :
    (∫⁻ t in T, ENNReal.ofReal (∏ i, φ i (t i) ^ (2 * L))) ≤
        ENNReal.ofReal (max (Real.exp (-(r ^ 2 / 6))) c3 ^ L *
          ((Real.sqrt (6 * Real.pi) + C * c4) / Real.sqrt L) ^ j) ∧
      (∫⁻ t in T, ENNReal.ofReal (enorm2 t ^ 2 * ∏ i, φ i (t i) ^ (2 * L))) ≤
        ENNReal.ofReal (max (Real.exp (-(r ^ 2 / 6))) c3 ^ L * (j *
          ((12 * Real.sqrt (12 * Real.pi) + C * c5) / (L * Real.sqrt L) *
            ((Real.sqrt (6 * Real.pi) + C * c4) / Real.sqrt L) ^ (j - 1)))) := by
  set q := max (Real.exp (-(r ^ 2 / 6))) c3 with hq
  set A := (Real.sqrt (6 * Real.pi) + C * c4) / Real.sqrt L with hA
  set B := (12 * Real.sqrt (12 * Real.pi) + C * c5) / (L * Real.sqrt L) with hB
  have hL0 : (0:ℝ) < L := by exact_mod_cast hL
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  have hq0 : 0 ≤ q := le_max_of_le_right hc3
  have hqL : 0 ≤ q ^ L := pow_nonneg hq0 L
  have h1d := fun i => Z6c_1d hc3 hC hC1 hc4 hc5 (hφm i) (h0 i) (hs i) (hl i) (i4 i) (i5 i) hL
  have hpow0 : ∀ i t, 0 ≤ φ i t ^ L := fun i t => pow_nonneg (h0 i t) L
  have hmpow : ∀ i, Measurable (fun t => φ i t ^ L) := fun i => (hφm i).pow_const L
  have hfin1 : ∀ i, ∫⁻ t, ENNReal.ofReal (φ i t ^ L) ≠ ⊤ :=
    fun i => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h1d i).1
  have hfin2 : ∀ i, ∫⁻ t, ENNReal.ofReal (t ^ 2 * φ i t ^ L) ≠ ⊤ :=
    fun i => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h1d i).2
  -- pointwise on `T`
  have hptT : ∀ t ∈ T, ∏ i, φ i (t i) ^ (2 * L) ≤ q ^ L * ∏ i, φ i (t i) ^ L := by
    intro t ht
    rw [Z6c_prod_pow_split]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Finset.prod_nonneg fun i _ => h0 i _)
        (Z6c_sup_T hc3 h0 h1 hs hl t hr (hT t ht)) L)
      (Finset.prod_nonneg fun i _ => hpow0 i _)
  have hmeasP : Measurable (fun t : Vec j => ENNReal.ofReal (∏ i, φ i (t i) ^ L)) :=
    ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun i _ =>
      (hmpow i).comp (measurable_pi_apply i))
  constructor
  · calc (∫⁻ t in T, ENNReal.ofReal (∏ i, φ i (t i) ^ (2 * L)))
        ≤ ∫⁻ t in T, ENNReal.ofReal (q ^ L) * ENNReal.ofReal (∏ i, φ i (t i) ^ L) := by
          refine setLIntegral_mono' hTm fun t ht => ?_
          rw [← ENNReal.ofReal_mul hqL]
          exact ENNReal.ofReal_le_ofReal (hptT t ht)
      _ ≤ ∫⁻ t : Vec j, ENNReal.ofReal (q ^ L) * ENNReal.ofReal (∏ i, φ i (t i) ^ L) :=
          lintegral_mono' Measure.restrict_le_self le_rfl
      _ = ENNReal.ofReal (q ^ L) * ∏ i, ∫⁻ t, ENNReal.ofReal (φ i t ^ L) := by
          rw [lintegral_const_mul _ hmeasP,
            Z6c_lint_prod (fun i t => φ i t ^ L) hpow0 hmpow hfin1]
      _ ≤ ENNReal.ofReal (q ^ L) * ∏ _i : Fin j, ENNReal.ofReal A := by
          gcongr with i
          exact (h1d i).1
      _ = _ := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow hA0,
            ← ENNReal.ofReal_mul hqL]
  · have hg0 : ∀ (i k : Fin j) (s : ℝ), 0 ≤ (if k = i then s ^ 2 else 1) * φ k s ^ L :=
      fun i k s => mul_nonneg (by split_ifs <;> positivity) (hpow0 k s)
    have hgm : ∀ i k : Fin j, Measurable (fun s : ℝ => (if k = i then s ^ 2 else 1) * φ k s ^ L) := by
      intro i k
      by_cases hki : k = i
      · simp only [hki, ↓reduceIte]; exact (measurable_id.pow_const 2).mul (hmpow i)
      · simp only [hki, ↓reduceIte, one_mul]; exact hmpow k
    have hgf : ∀ i k : Fin j,
        ∫⁻ s, ENNReal.ofReal ((if k = i then s ^ 2 else 1) * φ k s ^ L) ≠ ⊤ := by
      intro i k
      by_cases hki : k = i
      · simp only [hki, ↓reduceIte]; exact hfin2 i
      · simp only [hki, ↓reduceIte, one_mul]; exact hfin1 k
    have hterm : ∀ i : Fin j, ∫⁻ t : Vec j,
        ENNReal.ofReal (∏ k, (if k = i then t k ^ 2 else 1) * φ k (t k) ^ L) ≤
          ENNReal.ofReal (B * A ^ (j - 1)) := by
      intro i
      rw [Z6c_lint_prod (fun k s => (if k = i then s ^ 2 else 1) * φ k s ^ L) (hg0 i) (hgm i)
        (hgf i), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      simp only [↓reduceIte]
      calc (∫⁻ s, ENNReal.ofReal (s ^ 2 * φ i s ^ L)) *
            ∏ k ∈ Finset.univ.erase i, ∫⁻ s, ENNReal.ofReal ((if k = i then s ^ 2 else 1) * φ k s ^ L)
          ≤ ENNReal.ofReal B * ∏ _k ∈ Finset.univ.erase i, ENNReal.ofReal A := by
            gcongr with k hk
            · exact (h1d i).2
            · simp only [Finset.ne_of_mem_erase hk, ↓reduceIte, one_mul]; exact (h1d k).1
        _ = _ := by
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
              Fintype.card_fin, ← ENNReal.ofReal_pow hA0, ← ENNReal.ofReal_mul hB0]
    have hmeasT : ∀ i : Fin j, Measurable (fun t : Vec j =>
        ENNReal.ofReal (∏ k, (if k = i then t k ^ 2 else 1) * φ k (t k) ^ L)) := by
      intro i
      exact ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun k _ =>
        (hgm i k).comp (measurable_pi_apply k))
    calc (∫⁻ t in T, ENNReal.ofReal (enorm2 t ^ 2 * ∏ i, φ i (t i) ^ (2 * L)))
        ≤ ∫⁻ t in T, ENNReal.ofReal (q ^ L) *
            ∑ i, ENNReal.ofReal (∏ k, (if k = i then t k ^ 2 else 1) * φ k (t k) ^ L) := by
          refine setLIntegral_mono' hTm fun t ht => ?_
          rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.prod_nonneg fun k _ => hg0 i k _),
            ← ENNReal.ofReal_mul hqL]
          apply ENNReal.ofReal_le_ofReal
          rw [← Z6c_sumsq_prod]
          calc enorm2 t ^ 2 * ∏ i, φ i (t i) ^ (2 * L)
              ≤ enorm2 t ^ 2 * (q ^ L * ∏ i, φ i (t i) ^ L) :=
                mul_le_mul_of_nonneg_left (hptT t ht) (sq_nonneg _)
            _ = _ := by ring
      _ ≤ ∫⁻ t : Vec j, ENNReal.ofReal (q ^ L) *
            ∑ i, ENNReal.ofReal (∏ k, (if k = i then t k ^ 2 else 1) * φ k (t k) ^ L) :=
          lintegral_mono' Measure.restrict_le_self le_rfl
      _ = ENNReal.ofReal (q ^ L) * ∑ i, ∫⁻ t : Vec j,
            ENNReal.ofReal (∏ k, (if k = i then t k ^ 2 else 1) * φ k (t k) ^ L) := by
          rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i _ => hmeasT i),
            lintegral_finsetSum _ fun i _ => hmeasT i]
      _ ≤ ENNReal.ofReal (q ^ L) * ∑ _i : Fin j, ENNReal.ofReal (B * A ^ (j - 1)) := by
          gcongr with i
          exact hterm i
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul hqL]

/-- the numerical core of (6.30) and (6.37). -/
theorem Z6c_num {κ M x : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1 / 96) (hM : 1 ≤ M) {j : ℕ} (hj : 1 ≤ j)
    (hx : (j:ℝ) ≤ κ ^ 2 / (36 * M) * x) :
    Real.exp (-(κ * x)) * M ^ j * (8 * x + j) ≤ 1 := by
  set ε := κ ^ 2 / (36 * M) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by
    rw [hε, div_le_one (by positivity)]; nlinarith
  have hj1 : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hx0 : 0 < x := by
    by_contra hneg; push Not at hneg; nlinarith
  have hjx : (j:ℝ) ≤ x := by nlinarith
  set y := κ * x / 2 with hy
  have hy0 : 0 ≤ y := by positivity
  have e1 : Real.exp (-(κ * x)) = Real.exp (-y) * Real.exp (-y) := by
    rw [← Real.exp_add]; congr 1; rw [hy]; ring
  have e2 : y * Real.exp (-y) ≤ 1 := Z6c_xexp y
  set Y := κ / (2 * ε) with hY
  have hYv : Y = 18 * M / κ := by
    rw [hY, hε]; field_simp; ring
  have hY0 : 0 < Y := by rw [hYv]; positivity
  have e3 : Real.exp (-y) ≤ Real.exp (-Y) ^ j := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    have : (j:ℝ) * Y ≤ y := by
      rw [hY, hy]
      have : (j:ℝ) * (κ / (2 * ε)) = κ / 2 * (j / ε) := by field_simp
      rw [this]
      have hjε : (j:ℝ) / ε ≤ x := by rw [div_le_iff₀ hε0]; linarith
      nlinarith
    linarith
  have e4 : M * Real.exp (-Y) ≤ κ / 18 := by
    have h1 : Y + 1 ≤ Real.exp Y := Real.add_one_le_exp Y
    have h2 : Real.exp (-Y) = 1 / Real.exp Y := by rw [Real.exp_neg, one_div]
    rw [h2, mul_one_div, div_le_iff₀ (Real.exp_pos Y)]
    have h3 : κ / 18 * (Y + 1) = M + κ / 18 := by rw [hYv]; field_simp
    have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ κ / 18)
    linarith
  have e5 : (M * Real.exp (-Y)) ^ j ≤ κ / 18 := by
    have h0 : 0 ≤ M * Real.exp (-Y) := by positivity
    have h1 : M * Real.exp (-Y) ≤ 1 := by linarith
    exact (pow_le_of_le_one h0 h1 (by omega)).trans (by simpa using e4)
  have e6 : 8 * x + j ≤ 18 * y / κ := by
    rw [hy]; field_simp; linarith
  calc Real.exp (-(κ * x)) * M ^ j * (8 * x + j)
      ≤ Real.exp (-y) * Real.exp (-y) * M ^ j * (18 * y / κ) := by
        rw [e1]; gcongr
    _ = 18 / κ * (y * Real.exp (-y)) * (Real.exp (-y) * M ^ j) := by ring
    _ ≤ 18 / κ * 1 * (Real.exp (-Y) ^ j * M ^ j) := by
        gcongr
    _ = 18 / κ * (M * Real.exp (-Y)) ^ j := by rw [mul_pow]; ring
    _ ≤ 18 / κ * (κ / 18) := by gcongr
    _ = 1 := by field_simp

theorem Z6c_abs_dot_le {d : ℕ} (t v : Vec d) : |dot t v| ≤ enorm2 t * enorm2 v := by
  rw [abs_le]
  constructor
  · have h := ClassA_cs (-t) v
    rw [ClassA_enorm2_neg] at h
    have : ∑ i, (-t) i * v i = -dot t v := by
      simp [dot, Finset.sum_neg_distrib]
    linarith
  · exact ClassA_cs t v

theorem Z6c_amgm {σ u : ℝ} (hσ : 0 < σ) : u ≤ 1 / (2 * σ) + σ / 2 * u ^ 2 := by
  have h : 0 ≤ (σ * u - 1) ^ 2 := sq_nonneg _
  rw [div_add' _ _ _ (by positivity), le_div_iff₀ (by positivity)]
  nlinarith

theorem Z6c_two_pi_rpow (j : ℕ) :
    (2 * Real.pi) ^ j = (2 * Real.pi) ^ ((j:ℝ) / 2) * (2 * Real.pi) ^ ((j:ℝ) / 2) := by
  rw [← Real.rpow_add (by positivity), add_halves, Real.rpow_natCast]

theorem Z6c_one_le_P (j : ℕ) : 1 ≤ (2 * Real.pi) ^ ((j:ℝ) / 2) :=
  Real.one_le_rpow (by nlinarith [Real.pi_gt_three]) (by positivity)

theorem Z6c_facts {κ M x q a b : ℝ} {j L : ℕ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1 / 96) (hM1 : 1 ≤ M)
    (ha0 : 0 ≤ a) (haM : a ≤ M) (hb0 : 0 ≤ b) (hbM : b * 4 ≤ M) (hj : 1 ≤ j)
    (hjx : (j:ℝ) ≤ κ ^ 2 / (36 * M) * x) (hq0 : 0 ≤ q) (hqL : q ^ L ≤ Real.exp (-(κ * x))) :
    q ^ L * a ^ j * (2 * x) ≤ 1 ∧ q ^ L * a ^ j ≤ 1 / 4 ∧
      q ^ L * (j * (b * a ^ (j - 1))) ≤ 1 / 4 := by
  have hnum := Z6c_num hκ0 hκ1 hM1 hj hjx
  have hj1 : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hεle : κ ^ 2 / (36 * M) ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  have hε0 : 0 < κ ^ 2 / (36 * M) := by positivity
  have hxpos : 0 < x := by
    by_contra hneg
    push Not at hneg
    have : κ ^ 2 / (36 * M) * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hε0.le hneg
    linarith
  have hεle2 : κ ^ 2 / (36 * M) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hx0 : 2 ≤ x := by
    have : κ ^ 2 / (36 * M) * x ≤ 1 / 2 * x := mul_le_mul_of_nonneg_right hεle2 hxpos.le
    linarith
  have hqL0 : 0 ≤ q ^ L := pow_nonneg hq0 L
  have hex : 0 < Real.exp (-(κ * x)) := Real.exp_pos _
  have hMj : 0 < M ^ j := by positivity
  have haj : a ^ j ≤ M ^ j := pow_le_pow_left₀ ha0 haM j
  have h1 : q ^ L * a ^ j * (2 * x) ≤ 1 := by
    calc q ^ L * a ^ j * (2 * x) ≤ Real.exp (-(κ * x)) * M ^ j * (8 * x + j) := by
          gcongr; linarith
      _ ≤ 1 := hnum
  refine ⟨h1, ?_, ?_⟩
  · have : q ^ L * a ^ j * 4 ≤ q ^ L * a ^ j * (2 * x) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  · have hb : b * 4 * a ^ (j - 1) ≤ M ^ j := by
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      simp only [Nat.add_sub_cancel, pow_succ]
      have : a ^ j' ≤ M ^ j' := pow_le_pow_left₀ ha0 haM j'
      calc b * 4 * a ^ j' ≤ M * M ^ j' := mul_le_mul hbM this (by positivity) (by positivity)
        _ = M ^ j' * M := by ring
    calc q ^ L * (j * (b * a ^ (j - 1)))
        = (q ^ L * (b * 4 * a ^ (j - 1)) * j) / 4 := by ring
      _ ≤ (Real.exp (-(κ * x)) * M ^ j * (8 * x + j)) / 4 := by
          gcongr; linarith
      _ ≤ 1 / 4 := by gcongr

set_option maxHeartbeats 1000000 in
/-- **The generic WP8 lemma.**  If the conjugate characteristic functions of a law `G ∈ A_j(τ')`
with covariance `2L·I` are bounded by a product `∏ φ_i(t_i)^{2L}` of factors satisfying
(6.2)–(6.4), then `G ∈ A*_j(τ', 4, 4)` (with `σ = √(2L)`), as soon as `τ'² j³ ≤ ε L`.
This is (6.19)–(6.37). -/
theorem Z6c_astar_gen {c2 c3 c4 c5 : ℝ} (hc3 : 0 ≤ c3) (hc31 : c3 < 1) (hc4 : 0 ≤ c4)
    (hc5 : 0 ≤ c5) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (j : ℕ) (τ' : ℝ) (L : ℕ) (G : Measure (Vec j))
      (φ : Vec j → Fin j → ℝ → ℝ),
      1 ≤ j → 1 ≤ τ' → 1 ≤ L → τ' ^ 2 * (j:ℝ) ^ 3 ≤ ε * L →
      ClassA j τ' G → HasCovScalar G (2 * L) →
      (∀ h : Vec j, enorm2 h * τ' < 1 → ∀ i, Measurable (φ h i) ∧ (∀ t, 0 ≤ φ h i t) ∧
        (∀ t, φ h i t ≤ 1) ∧ (∀ t, |t| ≤ c2 → φ h i t ≤ Real.exp (-(t ^ 2 / 6))) ∧
        (∀ t, c2 ≤ |t| → φ h i t ≤ c3) ∧
        (∫⁻ t, ENNReal.ofReal (φ h i t)) ≤ ENNReal.ofReal c4 ∧
        (∫⁻ t, ENNReal.ofReal (t ^ 2 * φ h i t)) ≤ ENNReal.ofReal c5) →
      (∀ h : Vec j, enorm2 h * τ' < 1 → ∀ t,
        ‖charFunV (conj G h) t‖ ≤ ∏ i, φ h i (t i) ^ (2 * L)) →
      ClassAstar j τ' 4 4 (Real.sqrt (2 * L)) G := by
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
  set r2 := Real.sqrt 2 with hr2
  have hr2sq : r2 * r2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hr20 : 0 < r2 := by positivity
  set a := r2 * A0 with ha
  have ha0 : 0 ≤ a := by positivity
  set M := 1 + a + 2 * r2 * B0 * 4 with hM
  have hbB : 0 ≤ 2 * r2 * B0 * 4 := by positivity
  have hM1 : 1 ≤ M := by linarith
  have haM : a ≤ M := by linarith
  have hbM : 2 * r2 * B0 * 4 ≤ M := by linarith
  have hεle : κ ^ 2 / (36 * M) ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  refine ⟨κ ^ 2 / (36 * M), by positivity, ?_⟩
  intro j τ' L G φ hj hτ' hL hsmall hA hcov hφ hprod
  have hj1 : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hL0 : (0:ℝ) < L := by exact_mod_cast hL
  set s := Real.sqrt L with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hL0
  have hss : s * s = L := Real.mul_self_sqrt hL0.le
  set σ := Real.sqrt (2 * L) with hσ
  have hσs : σ = r2 * s := by rw [hσ, hr2, hs, Real.sqrt_mul (by norm_num)]
  have hσ0 : 0 < σ := by rw [hσs]; positivity
  have hσsq : σ ^ 2 = 2 * L := Real.sq_sqrt (by positivity)
  set x := (L:ℝ) / (τ' ^ 2 * (j:ℝ) ^ 2) with hx
  have hτj : 1 ≤ τ' ^ 2 * (j:ℝ) ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hτ') (one_le_pow₀ hj1)
  have hx0 : 0 < x := by positivity
  have hLx : (L:ℝ) = x * (τ' ^ 2 * (j:ℝ) ^ 2) := by rw [hx]; field_simp
  have hjx : (j:ℝ) ≤ κ ^ 2 / (36 * M) * x := by
    rw [hx, mul_div_assoc', le_div_iff₀ (by positivity)]
    nlinarith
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
  have hqL0 : 0 ≤ q ^ L := pow_nonneg hq0 L
  obtain ⟨hE1, hE2, hF2⟩ := Z6c_facts hκ0 hκ1 hM1 ha0 haM (by positivity : (0:ℝ) ≤ 2 * r2 * B0)
    hbM hj hjx hq0 hqL
  -- the product bounds
  have hAe : (A0 / s) = a / σ := by rw [hσs, ha]; field_simp
  have hBe : B0 / (L * s) = 2 * r2 * B0 / σ ^ 3 := by
    rw [hσs, ← hss]; field_simp; nlinarith [hr2sq]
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
  obtain ⟨TB1, TB2⟩ := Z6c_T_bound (c2 := c2) (φ := φ h) hc3'0 hC hC1 hc4 hc5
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
  have hmeasP : Measurable (fun t : Vec j => ENNReal.ofReal (∏ i, φ h i (t i) ^ (2 * L))) :=
    ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun i _ =>
      ((hφh i).1.pow_const _).comp (measurable_pi_apply i))
  have hmeasP2 : Measurable (fun t : Vec j =>
      ENNReal.ofReal (enorm2 t ^ 2 * ∏ i, φ h i (t i) ^ (2 * L))) :=
    ENNReal.measurable_ofReal.comp ((ClassA_enorm2_cont.measurable.pow_const 2).mul
      (Finset.measurable_prod _ fun i _ =>
        ((hφh i).1.pow_const _).comp (measurable_pi_apply i)))
  have hprod0 : ∀ t : Vec j, 0 ≤ ∏ i, φ h i (t i) ^ (2 * L) :=
    fun t => Finset.prod_nonneg fun i _ => pow_nonneg ((hφh i).2.1 _) _
  constructor
  · calc (∫⁻ t in R, ‖charFunV (conj G h) t‖ₑ)
        ≤ ∫⁻ t in R, ENNReal.ofReal (∏ i, φ h i (t i) ^ (2 * L)) := by
          refine setLIntegral_mono' hRm fun t _ => ?_
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hprod h hh t)
      _ ≤ ENNReal.ofReal (q ^ L * (a / σ) ^ j) := TB1
      _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          rw [hπ, div_pow]
          have h1 : q ^ L * a ^ j ≤ τ' ^ 2 * (j:ℝ) ^ 2 / σ ^ 2 := by
            rw [hσsq, le_div_iff₀ (by positivity), hLx]
            nlinarith
          have h2 : q ^ L * (a ^ j / σ ^ j) ≤ τ' ^ 2 * (j:ℝ) ^ 2 / σ ^ 2 / σ ^ j := by
            rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right h1 (by positivity)
          calc q ^ L * (a ^ j / σ ^ j) ≤ τ' ^ 2 * (j:ℝ) ^ 2 / σ ^ 2 / σ ^ j := h2
            _ ≤ P * (τ' ^ 2 * (j:ℝ) ^ 2 / σ ^ 2 / σ ^ j) := le_mul_of_one_le_left (by positivity) hP
            _ = P * P * (τ' ^ 2 * (j:ℝ) ^ 2 / (σ ^ 2 * P * σ ^ j)) := by
                rw [div_div, mul_div_assoc', mul_div_assoc',
                  div_eq_div_iff (by positivity) (by positivity)]
                ring
  · have hev := ClassA_enorm2_nonneg v
    calc (∫⁻ t in R, ‖(dot t v : ℂ) * charFunV (conj G h) t‖ₑ)
        ≤ ∫⁻ t in R, (ENNReal.ofReal (enorm2 v / (2 * σ)) *
            ENNReal.ofReal (∏ i, φ h i (t i) ^ (2 * L)) +
          ENNReal.ofReal (enorm2 v * σ / 2) *
            ENNReal.ofReal (enorm2 t ^ 2 * ∏ i, φ h i (t i) ^ (2 * L))) := by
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
              ≤ (enorm2 t * enorm2 v) * ∏ i, φ h i (t i) ^ (2 * L) :=
                mul_le_mul h1 h3 h4 (mul_nonneg (ClassA_enorm2_nonneg _) hev)
            _ ≤ ((1 / (2 * σ) + σ / 2 * enorm2 t ^ 2) * enorm2 v) *
                  ∏ i, φ h i (t i) ^ (2 * L) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hev) (hprod0 t)
            _ = _ := by ring
      _ = ENNReal.ofReal (enorm2 v / (2 * σ)) *
            (∫⁻ t in R, ENNReal.ofReal (∏ i, φ h i (t i) ^ (2 * L))) +
          ENNReal.ofReal (enorm2 v * σ / 2) *
            (∫⁻ t in R, ENNReal.ofReal (enorm2 t ^ 2 * ∏ i, φ h i (t i) ^ (2 * L))) := by
          rw [lintegral_add_left (hmeasP.const_mul _), lintegral_const_mul _ hmeasP,
            lintegral_const_mul _ hmeasP2]
      _ ≤ ENNReal.ofReal (enorm2 v / (2 * σ)) * ENNReal.ofReal (q ^ L * (a / σ) ^ j) +
          ENNReal.ofReal (enorm2 v * σ / 2) *
            ENNReal.ofReal (q ^ L * (j * (2 * r2 * B0 / σ ^ 3 * (a / σ) ^ (j - 1)))) := by
          gcongr
      _ = ENNReal.ofReal (enorm2 v / (2 * σ) * (q ^ L * (a / σ) ^ j) +
          enorm2 v * σ / 2 * (q ^ L * (j * (2 * r2 * B0 / σ ^ 3 * (a / σ) ^ (j - 1))))) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
          simp only [Nat.add_sub_cancel] at hF2 ⊢
          have hσne : σ ≠ 0 := hσ0.ne'
          have e1 : enorm2 v / (2 * σ) * (q ^ L * (a / σ) ^ (j' + 1)) =
              enorm2 v / (2 * σ ^ (j' + 2)) * (q ^ L * a ^ (j' + 1)) := by
            rw [div_pow, mul_div_assoc', div_mul_div_comm, div_mul_eq_mul_div]; congr 1; ring
          have e2 : enorm2 v * σ / 2 * (q ^ L * (((j' + 1 : ℕ) : ℝ) *
              (2 * r2 * B0 / σ ^ 3 * (a / σ) ^ j'))) =
              enorm2 v / (2 * σ ^ (j' + 2)) *
                (q ^ L * (((j' + 1 : ℕ) : ℝ) * (2 * r2 * B0 * a ^ j'))) := by
            rw [div_pow, div_mul_div_comm, mul_div_assoc', mul_div_assoc', div_mul_div_comm,
              div_mul_eq_mul_div]
            rw [div_eq_div_iff (by positivity) (by positivity)]
            ring
          rw [e1, e2, hπ]
          have hc : 0 ≤ enorm2 v / (2 * σ ^ (j' + 2)) := by positivity
          calc enorm2 v / (2 * σ ^ (j' + 2)) * (q ^ L * a ^ (j' + 1)) +
                enorm2 v / (2 * σ ^ (j' + 2)) *
                  (q ^ L * (((j' + 1 : ℕ) : ℝ) * (2 * r2 * B0 * a ^ j')))
              ≤ enorm2 v / (2 * σ ^ (j' + 2)) * (1 / 4) +
                enorm2 v / (2 * σ ^ (j' + 2)) * (1 / 4) := by gcongr
            _ = enorm2 v / σ / (4 * σ ^ (j' + 1)) := by ring
            _ ≤ P * (enorm2 v / σ / (4 * σ ^ (j' + 1))) :=
                le_mul_of_one_le_left (div_nonneg (div_nonneg hev hσ0.le) (by positivity)) hP
            _ = P * P * (enorm2 v / σ / (4 * P * σ ^ (j' + 1))) := by
                rw [div_div, div_div, mul_div_assoc', mul_div_assoc',
                  div_eq_div_iff (by positivity) (by positivity)]
                ring

/-! ## Part A: the product bound (6.22) for marginals of sums of `Ψ`-type vectors -/

/-- integrand of the unnormalised conjugate characteristic function. -/
def Z6c_e {d : ℕ} (h t x : Vec d) : ℂ :=
  ((Real.exp (dot h x) : ℝ) : ℂ) * Complex.exp (Complex.I * (dot t x : ℂ))

def Z6c_N {d : ℕ} (μ : Measure (Vec d)) (h t : Vec d) : ℂ := ∫ x, Z6c_e h t x ∂μ

def Z6c_Z {d : ℕ} (μ : Measure (Vec d)) (h : Vec d) : ℝ := ∫ x, Real.exp (dot h x) ∂μ

theorem Z6c_e_cont {d : ℕ} (h t : Vec d) : Continuous (Z6c_e h t) := by
  unfold Z6c_e
  exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (ClassA_dot_cont h))).mul
    (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (ClassA_dot_cont t))))

theorem Z6c_exp_cont {d : ℕ} (h : Vec d) : Continuous (fun x : Vec d => Real.exp (dot h x)) :=
  Real.continuous_exp.comp (ClassA_dot_cont h)

theorem Z6c_charFun_eq {d : ℕ} (μ : Measure (Vec d)) (h t : Vec d) :
    charFunV (conj μ h) t = Z6c_N μ h t / (Z6c_Z μ h : ℂ) := by
  simp only [charFunV, cLaplace, conj]
  rw [integral_tilted]
  unfold Z6c_N Z6c_Z
  rw [← integral_div]
  congr 1; funext x
  rw [Complex.real_smul]
  have : ∑ i, Complex.I * (t i : ℂ) * (x i : ℂ) = Complex.I * (dot t x : ℂ) := by
    simp only [dot]; push_cast; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [this, Z6c_e]
  push_cast
  ring

theorem Z6c_norm_e {d : ℕ} (h t x : Vec d) : ‖Z6c_e h t x‖ = Real.exp (dot h x) := by
  unfold Z6c_e
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Complex.norm_exp_I_mul_ofReal, mul_one]

/-- `|F̂_h(t)| ≤ 1`. -/
theorem Z6c_ratio_le_one {d : ℕ} (μ : Measure (Vec d)) (h t : Vec d) :
    ‖Z6c_N μ h t / (Z6c_Z μ h : ℂ)‖ ≤ 1 := by
  have hZ : 0 ≤ Z6c_Z μ h := integral_nonneg fun x => (Real.exp_pos _).le
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hZ]
  rcases hZ.lt_or_eq with hZ | hZ
  · rw [div_le_one hZ]
    calc ‖Z6c_N μ h t‖ ≤ ∫ x, ‖Z6c_e h t x‖ ∂μ := norm_integral_le_integral_norm _
      _ = Z6c_Z μ h := by unfold Z6c_Z; simp_rw [Z6c_norm_e]
  · rw [← hZ, div_zero]; exact zero_le_one

theorem Z6c_charFun_le_one {d : ℕ} (μ : Measure (Vec d)) (h t : Vec d) :
    ‖charFunV (conj μ h) t‖ ≤ 1 := by
  rw [Z6c_charFun_eq]; exact Z6c_ratio_le_one μ h t

theorem Z6c_N_map {α : Type*} [MeasurableSpace α] {d' : ℕ} (μ : Measure α) {g : α → Vec d'}
    (hg : Measurable g)
    (h t : Vec d') : Z6c_N (μ.map g) h t = ∫ x, Z6c_e h t (g x) ∂μ :=
  integral_map hg.aemeasurable (Z6c_e_cont h t).aestronglyMeasurable

theorem Z6c_Z_map {α : Type*} [MeasurableSpace α] {d' : ℕ} (μ : Measure α) {g : α → Vec d'}
    (hg : Measurable g)
    (h : Vec d') : Z6c_Z (μ.map g) h = ∫ x, Real.exp (dot h (g x)) ∂μ :=
  integral_map hg.aemeasurable (Z6c_exp_cont h).aestronglyMeasurable

theorem Z6c_dot_sum {d m : ℕ} (h : Vec d) (x : Fin m → Vec d) :
    dot h (∑ k, x k) = ∑ k, dot h (x k) := by
  simp only [dot, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

theorem Z6c_e_sum {d m : ℕ} (h t : Vec d) (x : Fin m → Vec d) :
    Z6c_e h t (∑ k, x k) = ∏ k, Z6c_e h t (x k) := by
  unfold Z6c_e
  rw [Z6c_dot_sum, Z6c_dot_sum, Real.exp_sum, Complex.ofReal_prod, Complex.ofReal_sum,
    Finset.mul_sum, Complex.exp_sum, ← Finset.prod_mul_distrib]

theorem Z6c_exp_sum {d m : ℕ} (h : Vec d) (x : Fin m → Vec d) :
    Real.exp (dot h (∑ k, x k)) = ∏ k, Real.exp (dot h (x k)) := by
  rw [Z6c_dot_sum, Real.exp_sum]

/-- the conjugate characteristic function of an independent sum is the product. -/
theorem Z6c_charFun_sum {d m : ℕ} (ν : Fin m → Measure (Vec d)) [∀ k, SigmaFinite (ν k)]
    (h t : Vec d) : charFunV (conj (sumLaw ν) h) t = ∏ k, charFunV (conj (ν k) h) t := by
  simp_rw [Z6c_charFun_eq]
  unfold sumLaw
  rw [Z6c_N_map _ ClassA_meas_sum, Z6c_Z_map _ ClassA_meas_sum]
  simp_rw [Z6c_e_sum, Z6c_exp_sum]
  rw [integral_fintype_prod_eq_prod (f := fun _ y => Z6c_e h t y),
    integral_fintype_prod_eq_prod (f := fun _ y => Real.exp (dot h y)),
    Complex.ofReal_prod, ← Finset.prod_div_distrib]
  rfl

/-- padding a `Vec j` by zeros to a `Vec d`. -/
def Z6c_pad {j d : ℕ} (hj : j ≤ d) (h : Vec j) : Vec d :=
  fun i => if hi : (i : ℕ) < j then h ⟨i, hi⟩ else 0

theorem Z6c_sum_castLE {j d : ℕ} (hj : j ≤ d) {M : Type*} [AddCommMonoid M] (f : Fin d → M)
    (hf : ∀ i : Fin d, j ≤ (i : ℕ) → f i = 0) :
    ∑ i, f i = ∑ a : Fin j, f (Fin.castLE hj a) := by
  let e : Fin j ↪ Fin d := ⟨Fin.castLE hj, Fin.castLE_injective hj⟩
  have : ∑ a : Fin j, f (Fin.castLE hj a) = ∑ i ∈ Finset.univ.map e, f i := by
    rw [Finset.sum_map]; rfl
  rw [this]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hf i ?_
  by_contra hlt
  push Not at hlt
  exact hi (Finset.mem_map.2 ⟨⟨i, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)

theorem Z6c_prod_castLE {j d : ℕ} (hj : j ≤ d) {M : Type*} [CommMonoid M] (f : Fin d → M)
    (hf : ∀ i : Fin d, j ≤ (i : ℕ) → f i = 1) :
    ∏ i, f i = ∏ a : Fin j, f (Fin.castLE hj a) := by
  let e : Fin j ↪ Fin d := ⟨Fin.castLE hj, Fin.castLE_injective hj⟩
  have : ∏ a : Fin j, f (Fin.castLE hj a) = ∏ i ∈ Finset.univ.map e, f i := by
    rw [Finset.prod_map]; rfl
  rw [this]
  symm
  refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi => hf i ?_
  by_contra hlt
  push Not at hlt
  exact hi (Finset.mem_map.2 ⟨⟨i, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)

theorem Z6c_pad_castLE {j d : ℕ} (hj : j ≤ d) (h : Vec j) (a : Fin j) :
    Z6c_pad hj h (Fin.castLE hj a) = h a := by
  simp [Z6c_pad, a.isLt]

theorem Z6c_pad_ge {j d : ℕ} (hj : j ≤ d) (h : Vec j) (i : Fin d) (hi : j ≤ (i : ℕ)) :
    Z6c_pad hj h i = 0 := by
  simp [Z6c_pad, not_lt.2 hi]

theorem Z6c_dot_proj {j d : ℕ} (hj : j ≤ d) (h : Vec j) (x : Vec d) :
    dot h (x ∘ Fin.castLE hj) = dot (Z6c_pad hj h) x := by
  unfold dot
  rw [Z6c_sum_castLE hj (fun i => Z6c_pad hj h i * x i)
    (fun i hi => by simp only [Z6c_pad_ge hj h i hi, zero_mul])]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Z6c_pad_castLE]
  rfl

theorem Z6c_meas_proj {j d : ℕ} (hj : j ≤ d) :
    Measurable (fun x : Vec d => x ∘ Fin.castLE hj) :=
  measurable_pi_iff.2 fun a => measurable_pi_apply _

theorem Z6c_charFun_proj {j d : ℕ} (hj : j ≤ d) (μ : Measure (Vec d)) (h t : Vec j) :
    charFunV (conj (μ.map (fun x => x ∘ Fin.castLE hj)) h) t =
      charFunV (conj μ (Z6c_pad hj h)) (Z6c_pad hj t) := by
  rw [Z6c_charFun_eq, Z6c_charFun_eq, Z6c_N_map _ (Z6c_meas_proj hj),
    Z6c_Z_map _ (Z6c_meas_proj hj)]
  simp only [Z6c_e, Z6c_dot_proj]
  rfl

/-- one-dimensional conjugate characteristic function of `H`. -/
def Z6c_Hh (H : SmoothH) (a s : ℝ) : ℂ :=
  charFunV (conj (Klaw H 1) (fun _ => a)) (fun _ => s)

def Z6c_e1 (a s y : ℝ) : ℂ := ((Real.exp (a * y) : ℝ) : ℂ) * Complex.exp (Complex.I * ((s * y : ℝ) : ℂ))

theorem Z6c_e_pi {d : ℕ} (h t x : Vec d) : Z6c_e h t x = ∏ i, Z6c_e1 (h i) (t i) (x i) := by
  unfold Z6c_e Z6c_e1 dot
  rw [Real.exp_sum, Complex.ofReal_prod, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum,
    ← Finset.prod_mul_distrib]

theorem Z6c_charFun_pi {d : ℕ} (μ1 : Measure ℝ) [SigmaFinite μ1] (h t : Vec d) :
    charFunV (conj (Measure.pi fun _ : Fin d => μ1) h) t =
      ∏ i, (∫ y, Z6c_e1 (h i) (t i) y ∂μ1) / ((∫ y, Real.exp (h i * y) ∂μ1 : ℝ) : ℂ) := by
  rw [Z6c_charFun_eq]
  unfold Z6c_N Z6c_Z
  simp_rw [Z6c_e_pi]
  have : ∀ x : Vec d, Real.exp (dot h x) = ∏ i, Real.exp (h i * x i) := by
    intro x; unfold dot; rw [Real.exp_sum]
  simp_rw [this]
  rw [integral_fintype_prod_eq_prod (f := fun i y => Z6c_e1 (h i) (t i) y),
    integral_fintype_prod_eq_prod (f := fun i y => Real.exp (h i * y)),
    Complex.ofReal_prod, ← Finset.prod_div_distrib]

theorem Z6c_charFun_klaw (H : SmoothH) (d : ℕ) (h t : Vec d) :
    charFunV (conj (Klaw H d) h) t = ∏ i, Z6c_Hh H (h i) (t i) := by
  unfold Z6c_Hh Klaw
  rw [Z6c_charFun_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Z6c_charFun_pi, Fin.prod_univ_one]

instance Z6c_psi_prob (H : SmoothH) {d : ℕ} (F : Measure (Vec d)) [IsProbabilityMeasure F] :
    IsProbabilityMeasure (Psi H F) := by
  rw [Z6b_psi_eq H F]
  have := Z6b_mix_prob F
  have : IsProbabilityMeasure (Klaw H d) := by unfold Klaw; infer_instance
  exact ClassA_isProb_convV _ _

theorem Z6c_e_add {d : ℕ} (h t x y : Vec d) : Z6c_e h t (x + y) = Z6c_e h t x * Z6c_e h t y := by
  unfold Z6c_e
  rw [ClassA_dot_add_right, ClassA_dot_add_right, Real.exp_add]
  push_cast
  rw [mul_add, Complex.exp_add]
  ring

/-- `|Ψ(F)^_h(t)| ≤ |K̂_h(t)|`. -/
theorem Z6c_charFun_psi_le (H : SmoothH) {d : ℕ} (F : Measure (Vec d)) [IsProbabilityMeasure F]
    (h t : Vec d) : ‖charFunV (conj (Psi H F) h) t‖ ≤ ‖charFunV (conj (Klaw H d) h) t‖ := by
  have := Z6b_mix_prob F
  have : IsProbabilityMeasure (Klaw H d) := by unfold Klaw; infer_instance
  rw [Z6b_psi_eq H F, ClassA_convV_eq, Z6c_charFun_eq, Z6c_N_map _ ClassA_meas_add,
    Z6c_Z_map _ ClassA_meas_add, Z6c_charFun_eq (Klaw H d)]
  simp_rw [Z6c_e_add, ClassA_dot_add_right, Real.exp_add]
  rw [integral_prod_mul (fun x => Z6c_e h t x) (fun y => Z6c_e h t y),
    integral_prod_mul (fun x => Real.exp (dot h x)) (fun y => Real.exp (dot h y))]
  have e : (∫ x, Z6c_e h t x ∂Z6b_mix F) * (∫ y, Z6c_e h t y ∂Klaw H d) /
      (((∫ x, Real.exp (dot h x) ∂Z6b_mix F) * ∫ y, Real.exp (dot h y) ∂Klaw H d : ℝ) : ℂ) =
      (Z6c_N (Z6b_mix F) h t / (Z6c_Z (Z6b_mix F) h : ℂ)) *
        (Z6c_N (Klaw H d) h t / (Z6c_Z (Klaw H d) h : ℂ)) := by
    unfold Z6c_N Z6c_Z; push_cast; rw [mul_div_mul_comm]
  rw [e, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (Z6c_ratio_le_one _ _ _)

/-- **(6.22)**: `|F̂_h(t)| ≤ ∏_i |Ĥ_{h_i}(t_i)|^m` for the law `F` of the first `j` coordinates
of a sum of `m` independent `Ψ`-type vectors. -/
theorem Z6c_prod_bound (H : SmoothH) {d j m : ℕ} (hj : j ≤ d) (F : Fin m → Measure (Vec d))
    [∀ k, IsProbabilityMeasure (F k)] (h t : Vec j) :
    ‖charFunV (conj ((sumLaw fun k => Psi H (F k)).map (fun x => x ∘ Fin.castLE hj)) h) t‖ ≤
      ∏ a, ‖Z6c_Hh H (h a) (t a)‖ ^ m := by
  rw [Z6c_charFun_proj, Z6c_charFun_sum, norm_prod]
  have hK : ∀ k : Fin m, ‖charFunV (conj (Psi H (F k)) (Z6c_pad hj h)) (Z6c_pad hj t)‖ ≤
      ∏ i, ‖Z6c_Hh H (Z6c_pad hj h i) (Z6c_pad hj t i)‖ := by
    intro k
    refine (Z6c_charFun_psi_le H (F k) _ _).trans (le_of_eq ?_)
    rw [Z6c_charFun_klaw, norm_prod]
  calc ∏ k, ‖charFunV (conj (Psi H (F k)) (Z6c_pad hj h)) (Z6c_pad hj t)‖
      ≤ ∏ _k : Fin m, ∏ i, ‖Z6c_Hh H (Z6c_pad hj h i) (Z6c_pad hj t i)‖ :=
        Finset.prod_le_prod₀ (fun k _ => norm_nonneg _) (fun k _ => hK k)
    _ = (∏ i, ‖Z6c_Hh H (Z6c_pad hj h i) (Z6c_pad hj t i)‖) ^ m := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ (∏ a, ‖Z6c_Hh H (h a) (t a)‖) ^ m := by
        apply pow_le_pow_left₀ (Finset.prod_nonneg fun i _ => norm_nonneg _)
        set f' : Fin d → ℝ := fun i => if j ≤ (i : ℕ) then 1 else
          ‖Z6c_Hh H (Z6c_pad hj h i) (Z6c_pad hj t i)‖ with hf'
        calc ∏ i, ‖Z6c_Hh H (Z6c_pad hj h i) (Z6c_pad hj t i)‖ ≤ ∏ i, f' i := by
              refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
              simp only [hf']
              split_ifs
              · exact Z6c_charFun_le_one _ _ _
              · exact le_rfl
          _ = ∏ a : Fin j, f' (Fin.castLE hj a) :=
              Z6c_prod_castLE hj f' fun i hi => by simp only [hf', hi, ↓reduceIte]
          _ = ∏ a, ‖Z6c_Hh H (h a) (t a)‖ := by
              refine Finset.prod_congr rfl fun a _ => ?_
              have : ¬ j ≤ ((Fin.castLE hj a : Fin d) : ℕ) := by simp [a.isLt]
              simp only [hf', this, ↓reduceIte, Z6c_pad_castLE]
    _ = ∏ a, ‖Z6c_Hh H (h a) (t a)‖ ^ m := by rw [Finset.prod_pow]

/-! ## Part C: moments and class membership of `L(U^j_{N,0})` -/

theorem Z6c_abs_le_enorm2 {d : ℕ} (h : Vec d) (i : Fin d) : |h i| ≤ enorm2 h := by
  unfold enorm2
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i => h i ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ i))

theorem Z6c_abs_pow_int {d : ℕ} {τ : ℝ} {F : Measure (Vec d)} (hA : ClassA d τ F) (j : Fin d)
    (n : ℕ) : Integrable (fun x : Vec d => |x j| ^ n) F := by
  obtain ⟨_, _, φ, hφ, _⟩ := hA
  have := integrable_pow_of_mem_interior_integrableExpSet
    (ZEasy_zero_mem_interior hφ (Pi.single j 1)) n
  simp only [ZEasy_dot_single] at this
  refine this.abs.congr (Eventually.of_forall fun x => ?_)
  simp [abs_pow]

theorem Z6c_coord_int {d : ℕ} {τ : ℝ} {F : Measure (Vec d)} (hA : ClassA d τ F) (j : Fin d) :
    Integrable (fun x : Vec d => x j) F := by
  obtain ⟨_, _, φ, hφ, _⟩ := hA
  have := ZEasy_integrable_dot hφ (Pi.single j 1)
  simpa only [ZEasy_dot_single] using this

theorem Z6c_mom3 {d : ℕ} {τ : ℝ} {F : Measure (Vec d)} (hA : ClassA d τ F) : Mom3Finite F := by
  unfold Mom3Finite
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    have : (fun x : Vec 0 => ‖x‖ ^ 3) = fun _ => 0 := by
      funext x; rw [Subsingleton.elim x 0]; simp
    rw [this]; exact integrable_zero _ _ _
  · refine (integrable_finsetSum Finset.univ fun j _ => Z6c_abs_pow_int hA j 3).mono'
      (continuous_norm.pow 3).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    obtain ⟨j, hj⟩ := ZEasy_exists_norm_eq hd x
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hj]
    exact Finset.single_le_sum (f := fun j => |x j| ^ 3) (fun _ _ => by positivity)
      (Finset.mem_univ j)

section PiMom

variable {ι E : Type*} [Fintype ι] [MeasurableSpace E]

theorem Z6c_pi_comp (G : ι → Measure E) [∀ i, IsProbabilityMeasure (G i)] (i : ι) {f : E → ℝ}
    (hf : Measurable f) : ∫ z, f (z i) ∂(Measure.pi G) = ∫ x, f x ∂(G i) := by
  rw [← (measurePreserving_eval G i).map_eq,
    integral_map (measurable_pi_apply i).aemeasurable hf.aestronglyMeasurable]

theorem Z6c_pi_integrable (G : ι → Measure E) [∀ i, IsProbabilityMeasure (G i)] (i : ι)
    {f : E → ℝ} (hf : Measurable f) (hi : Integrable f (G i)) :
    Integrable (fun z => f (z i)) (Measure.pi G) :=
  ((measurePreserving_eval G i).integrable_comp hf.aestronglyMeasurable).2 hi

theorem Z6c_pi_mul (G : ι → Measure E) [∀ i, IsProbabilityMeasure (G i)] {i k : ι} (hik : i ≠ k)
    {a b : E → ℝ} (ha : Measurable a) (hb : Measurable b) :
    ∫ z, a (z i) * b (z k) ∂(Measure.pi G) = (∫ x, a x ∂(G i)) * ∫ x, b x ∂(G k) := by
  have hind := (iIndepFun_pi (μ := G) (X := fun _ => id) (fun _ => aemeasurable_id)).indepFun hik
  have := hind.integral_comp_mul_comp (f := a) (g := b) (measurable_pi_apply i).aemeasurable
    (measurable_pi_apply k).aemeasurable ha.aestronglyMeasurable hb.aestronglyMeasurable
  simp only [Pi.mul_def, Function.comp_def, id] at this
  rw [this, Z6c_pi_comp G i ha, Z6c_pi_comp G k hb]

end PiMom

theorem Z6c_int2 {d m : ℕ} (G : Fin m → Measure (Vec d)) [∀ i, IsProbabilityMeasure (G i)]
    {τ : ℝ} (hA : ∀ i, ClassA d τ (G i)) (i k : Fin m) (j l : Fin d) :
    Integrable (fun z : Fin m → Vec d => z i j * z k l) (Measure.pi G) := by
  have h1 := Z6c_pi_integrable G i (f := fun x : Vec d => |x j| ^ 2)
    ((measurable_pi_apply j).abs.pow_const 2) (Z6c_abs_pow_int (hA i) j 2)
  have h2 := Z6c_pi_integrable G k (f := fun x : Vec d => |x l| ^ 2)
    ((measurable_pi_apply l).abs.pow_const 2) (Z6c_abs_pow_int (hA k) l 2)
  refine (h1.add h2).mono'
    (by fun_prop : Measurable fun z : Fin m → Vec d => z i j * z k l).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul, Pi.add_apply]
  nlinarith [sq_nonneg (|z i j| - |z k l|), abs_nonneg (z i j), abs_nonneg (z k l)]

/-- moments of `Ψ(F)` (Lemma 6.1 / Remark 7.1). -/
theorem Z6c_psi_moments (H : SmoothH) {d : ℕ} {τ : ℝ} {F : Measure (Vec d)}
    (hF : StdSummand d τ F) :
    HasMeanZero (Psi H F) ∧ (∀ i i', ∫ x, x i * x i' ∂(Psi H F) = if i = i' then 1 else 0) := by
  have hP := hF.1.2.1
  have hm3 := Z6c_mom3 hF.1
  have hS := remark_7_1 H d F F hP hP hF.2.1 hF.2.2
    ⟨hm3, hm3, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
  exact ⟨fun i => by rw [← hS.2.2.1 i]; exact hF.2.1 i,
    fun i i' => by rw [← hS.2.2.2.1 i i']; exact hF.2.2 i i'⟩

/-- mean and covariance of the marginal `L(U^j)` of an independent sum. -/
theorem Z6c_sum_mean_cov {d m j : ℕ} (hj : j ≤ d) (ν : Fin m → Measure (Vec d))
    [∀ k, IsProbabilityMeasure (ν k)] {τ0 : ℝ} (hA : ∀ k, ClassA d τ0 (ν k))
    (hm : ∀ k, HasMeanZero (ν k))
    (hc : ∀ k i i', ∫ x, x i * x i' ∂(ν k) = if i = i' then 1 else 0) :
    HasMeanZero ((sumLaw ν).map (fun x => x ∘ Fin.castLE hj)) ∧
      HasCovScalar ((sumLaw ν).map (fun x => x ∘ Fin.castLE hj)) m := by
  set G := (sumLaw ν).map (fun x => x ∘ Fin.castLE hj) with hG
  have hmap : G = (Measure.pi ν).map (fun x => (∑ k, x k) ∘ Fin.castLE hj) := by
    rw [hG, sumLaw, Measure.map_map (Z6c_meas_proj hj) ClassA_meas_sum]; rfl
  have hmeasS : Measurable (fun x : Fin m → Vec d => (∑ k, x k) ∘ Fin.castLE hj) :=
    (Z6c_meas_proj hj).comp ClassA_meas_sum
  have hint : ∀ f : Vec j → ℝ, Continuous f →
      ∫ y, f y ∂G = ∫ x, f ((∑ k, x k) ∘ Fin.castLE hj) ∂(Measure.pi ν) := by
    intro f hf
    rw [hmap, integral_map hmeasS.aemeasurable hf.aestronglyMeasurable]
  have hmean : ∀ a : Fin j, ∫ y, y a ∂G = 0 := by
    intro a
    rw [hint _ (continuous_apply a)]
    simp only [Function.comp_apply, Finset.sum_apply]
    rw [integral_finsetSum _ fun k _ =>
      Z6c_pi_integrable ν k (measurable_pi_apply _) (Z6c_coord_int (hA k) _)]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Z6c_pi_comp ν k (f := fun y : Vec d => y (Fin.castLE hj a)) (measurable_pi_apply _)]
    exact hm k _
  refine ⟨hmean, fun a b => ?_⟩
  have hcov : covEntry G a b = ∫ y, y a * y b ∂G := by
    unfold covEntry meanV; rw [hmean a, hmean b]; simp
  rw [hcov, hint (fun y : Vec j => y a * y b) ((continuous_apply a).mul (continuous_apply b))]
  simp only [Function.comp_apply, Finset.sum_apply]
  simp_rw [Finset.sum_mul_sum]
  have hi2 := Z6c_int2 ν hA
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hi2 k l _ _]
  have hterm : ∀ k l : Fin m, ∫ x, x k (Fin.castLE hj a) * x l (Fin.castLE hj b) ∂(Measure.pi ν) =
      if k = l then (if a = b then 1 else 0) else 0 := by
    intro k l
    by_cases hkl : k = l
    · subst hkl
      rw [Z6c_pi_comp ν k (f := fun y : Vec d => y (Fin.castLE hj a) * y (Fin.castLE hj b))
        ((measurable_pi_apply _).mul (measurable_pi_apply _)), hc k]
      simp only [↓reduceIte, (Fin.castLE_injective hj).eq_iff]
    · rw [Z6c_pi_mul ν hkl (a := fun y : Vec d => y (Fin.castLE hj a))
        (b := fun y : Vec d => y (Fin.castLE hj b)) (measurable_pi_apply _) (measurable_pi_apply _),
        hm k]
      simp [hkl]
  simp_rw [fun k => integral_finsetSum (μ := Measure.pi ν) (Finset.univ : Finset (Fin m))
    (f := fun l x => x k (Fin.castLE hj a) * x l (Fin.castLE hj b)) fun l _ => hi2 k l _ _, hterm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  split_ifs <;> simp

/-! ## Part D: the laws `L(U^j_{N,0})` satisfy the hypotheses of Lemmas 2.14 and 3.1 -/

/-- `L(U^j_{N,0})`: the law of the first `j` coordinates of `U*_{N,0}`. -/
def Z6c_UL (H : SmoothH) {d : ℕ} (N : ℕ) (F : ℕ → Measure (Vec d)) {j : ℕ} (hj : j ≤ d) :
    Measure (Vec j) :=
  ((piLaws N fun k => Psi H (F k)).map (fun x => blockSum (ext0 x) N 0)).map
    (fun x => x ∘ Fin.castLE hj)

theorem Z6c_blockSum_top {d N : ℕ} (x : Fin (2 ^ N) → Vec d) :
    blockSum (ext0 x) N 0 = ∑ i, x i := by
  unfold blockSum
  simp only [zero_mul, zero_add, one_mul]
  rw [← Finset.range_eq_Ico, ← Fin.sum_univ_eq_sum_range (fun i => ext0 x i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [ext0, i.isLt]

theorem Z6c_UL_eq (H : SmoothH) {d : ℕ} (N : ℕ) (F : ℕ → Measure (Vec d)) {j : ℕ} (hj : j ≤ d) :
    Z6c_UL H N F hj =
      (sumLaw fun k : Fin (2 ^ N) => Psi H (F k)).map (fun x => x ∘ Fin.castLE hj) := by
  unfold Z6c_UL sumLaw piLaws
  congr 2
  funext x
  exact Z6c_blockSum_top x

theorem Z6c_Hh_cont (H : SmoothH) (a : ℝ) : Continuous (fun s => Z6c_Hh H a s) := by
  have : (fun s => Z6c_Hh H a s) = fun s => Z6a_F H (a, s).1 (a, s).2 / (Z6a_Z H (a, s).1 : ℂ) := by
    funext s; exact Z6a_Hh_eq H a s
  rw [this]
  exact (Z6a_Hh_cont H).comp (continuous_const.prodMk continuous_id)

theorem Z6c_rpow_sq_d (d : ℕ) : ((d:ℝ) ^ ((3:ℝ) / 2)) ^ 2 = (d:ℝ) ^ 3 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg d)]
  norm_num

theorem Z6c_rpow_sq_two (N : ℕ) : ((2:ℝ) ^ ((N:ℝ) / 2)) ^ 2 = (2:ℝ) ^ N := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  have : (N:ℝ) / 2 * ((2:ℕ):ℝ) = N := by push_cast; ring
  rw [this, Real.rpow_natCast]

/-- **(6.19)–(6.20) and their `j`-dimensional analogues** (p. 72–74): for `j ≤ d` the law
`L(U^j_{N,0})` is in `A*_j(c₂₄ τ, 4, 4)` with `σ² = 2^N`, and has mean zero. -/
theorem Z6c_verif_a (H : SmoothH) : ∃ c18 c24 : ℝ, 0 < c18 ∧ 1 ≤ c24 ∧
    ∀ (d N : ℕ) (τ : ℝ) (F : ℕ → Measure (Vec d)), 1 ≤ N → 1 ≤ τ →
      (∀ k, StdSummand d τ (F k)) →
      (d:ℝ) ^ ((3:ℝ) / 2) * τ ≤ c18 * (2:ℝ) ^ ((N:ℝ) / 2) →
      ∀ (j : ℕ) (hj : j ≤ d), 1 ≤ j →
        ClassAstar j (c24 * τ) 4 4 (Real.sqrt (2 ^ N)) (Z6c_UL H N F hj) ∧
          HasMeanZero (Z6c_UL H N F hj) := by
  obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, c₁₀, hc1, hc2, hc3, hc31, hc4, hc5, -, -, -, -,
    -, -, hrest⟩ := lemma_6_2 H
  dsimp only at hrest
  obtain ⟨h62, h63, h64, -, -, -⟩ := hrest
  obtain ⟨c14, c15, -, hc15, -, hPsi, hSum⟩ := claim_6_14 H
  obtain ⟨ε, hε, hgen⟩ := Z6c_astar_gen (c2 := c₂) hc3.le hc31 hc4.le hc5.le
  set c24 := max c15 (max 1 (1 / c₁)) with hc24
  have hc24_1 : 1 ≤ c24 := le_max_of_le_right (le_max_left _ _)
  have hc24_c1 : 1 / c₁ ≤ c24 := le_max_of_le_right (le_max_right _ _)
  have hc24_15 : c15 ≤ c24 := le_max_left _ _
  refine ⟨Real.sqrt (ε / (2 * c24 ^ 2)), c24, Real.sqrt_pos.2 (by positivity), hc24_1, ?_⟩
  intro d N τ F hN hτ hF hdt j hj hj1
  have hPF : ∀ k, IsProbabilityMeasure (F k) := fun k => (hF k).1.2.1
  set τ' := c24 * τ with hτ'
  have hτ'1 : 1 ≤ τ' := by nlinarith
  have hτ'c1 : 1 / c₁ ≤ τ' := by nlinarith
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  set L := 2 ^ N' with hL
  have hL1 : 1 ≤ L := Nat.one_le_two_pow
  have h2L : (2:ℕ) ^ (N' + 1) = 2 * L := by rw [pow_succ, hL]; ring
  have h2Lr : (2:ℝ) ^ (N' + 1) = 2 * (L:ℝ) := by rw [hL]; push_cast; ring
  haveI : ∀ k : Fin (2 ^ (N' + 1)), IsProbabilityMeasure (F k) := fun k => hPF k
  set ν : Fin (2 ^ (N' + 1)) → Measure (Vec d) := fun k => Psi H (F k) with hν
  have hνA : ∀ k, ClassA d (c15 * τ) (ν k) := fun k => (hPsi d τ (F k) hτ (hF k)).1
  have hmom := fun k : Fin (2 ^ (N' + 1)) => Z6c_psi_moments H (hF k)
  obtain ⟨hmean, hcov⟩ := Z6c_sum_mean_cov hj ν hνA (fun k => (hmom k).1) (fun k => (hmom k).2)
  rw [Z6c_UL_eq]
  refine ⟨?_, hmean⟩
  set G := (sumLaw ν).map (fun x => x ∘ Fin.castLE hj) with hG
  have hS : ClassA d (c15 * τ) (sumLaw ν) := hSum d τ (2 ^ (N' + 1)) ν hτ (fun i => ⟨F i, hF i, rfl⟩)
  have hG0 := (lemma_2_5 d _ _ hS).2.2 j (Fin.castLE hj) (Fin.castLE_injective hj)
  have hGA : ClassA j τ' G := classA_mono j _ _ _ (by nlinarith) hG0
  have hcov' : HasCovScalar G (2 * (L:ℝ)) := by
    have e : ((2 ^ (N' + 1) : ℕ) : ℝ) = 2 * (L:ℝ) := by rw [h2L]; push_cast; ring
    rw [← e]; exact hcov
  have hsmall : τ' ^ 2 * (j:ℝ) ^ 3 ≤ ε * L := by
    have hjd : (j:ℝ) ≤ d := by exact_mod_cast hj
    have e1 : τ' ^ 2 * (j:ℝ) ^ 3 ≤ c24 ^ 2 * ((d:ℝ) ^ ((3:ℝ) / 2) * τ) ^ 2 := by
      rw [mul_pow ((d:ℝ) ^ ((3:ℝ) / 2)) τ 2, Z6c_rpow_sq_d]
      have e0 : τ' ^ 2 = c24 ^ 2 * τ ^ 2 := by rw [hτ', mul_pow]
      have : (j:ℝ) ^ 3 ≤ (d:ℝ) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg j) hjd 3
      have h0 : 0 ≤ c24 ^ 2 * τ ^ 2 := by positivity
      nlinarith
    have e2 : ((d:ℝ) ^ ((3:ℝ) / 2) * τ) ^ 2 ≤
        Real.sqrt (ε / (2 * c24 ^ 2)) ^ 2 * ((2:ℝ) ^ (((N' + 1 : ℕ) : ℝ) / 2)) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hdt 2
    rw [Real.sq_sqrt (by positivity), Z6c_rpow_sq_two, h2Lr] at e2
    have e3 : c24 ^ 2 * (ε / (2 * c24 ^ 2) * (2 * (L:ℝ))) = ε * L := by
      field_simp
    calc τ' ^ 2 * (j:ℝ) ^ 3 ≤ c24 ^ 2 * ((d:ℝ) ^ ((3:ℝ) / 2) * τ) ^ 2 := e1
      _ ≤ c24 ^ 2 * (ε / (2 * c24 ^ 2) * (2 * (L:ℝ))) :=
          mul_le_mul_of_nonneg_left e2 (by positivity)
      _ = ε * L := e3
  have hφ : ∀ h : Vec j, enorm2 h * τ' < 1 → ∀ i,
      Measurable (fun t => ‖Z6c_Hh H (h i) t‖) ∧ (∀ t, 0 ≤ ‖Z6c_Hh H (h i) t‖) ∧
      (∀ t, ‖Z6c_Hh H (h i) t‖ ≤ 1) ∧
      (∀ t, |t| ≤ c₂ → ‖Z6c_Hh H (h i) t‖ ≤ Real.exp (-(t ^ 2 / 6))) ∧
      (∀ t, c₂ ≤ |t| → ‖Z6c_Hh H (h i) t‖ ≤ c₃) ∧
      (∫⁻ t, ENNReal.ofReal ‖Z6c_Hh H (h i) t‖) ≤ ENNReal.ofReal c₄ ∧
      (∫⁻ t, ENNReal.ofReal (t ^ 2 * ‖Z6c_Hh H (h i) t‖)) ≤ ENNReal.ofReal c₅ := by
    intro h hh i
    have hhi : |h i| ≤ enorm2 h := Z6c_abs_le_enorm2 h i
    have hτ0 : 0 < τ' := by linarith
    have hh1 : enorm2 h < 1 / τ' := by rw [lt_div_iff₀ hτ0]; exact hh
    have hτc : 1 / τ' ≤ c₁ := by
      rw [div_le_iff₀ hτ0]
      have := mul_le_mul_of_nonneg_left hτ'c1 hc1.le
      rw [mul_one_div_cancel hc1.ne'] at this
      linarith
    have hτ1 : 1 / τ' ≤ 1 := by rw [div_le_one hτ0]; exact hτ'1
    have hc1' : |h i| ≤ c₁ := by linarith
    have hle1 : |h i| ≤ 1 := by linarith
    refine ⟨(continuous_norm.comp (Z6c_Hh_cont H _)).measurable, fun t => norm_nonneg _,
      fun t => Z6c_charFun_le_one _ _ _, fun t ht => h63 _ _ hc1' ht,
      fun t ht => h62 _ _ hc1' ht, ?_, ?_⟩
    · simp_rw [ofReal_norm]; exact (h64 (h i) hle1).1
    · simp_rw [ENNReal.ofReal_mul (sq_nonneg _), ofReal_norm]; exact (h64 (h i) hle1).2
  have hprodb : ∀ h : Vec j, enorm2 h * τ' < 1 → ∀ t,
      ‖charFunV (conj G h) t‖ ≤ ∏ i, ‖Z6c_Hh H (h i) (t i)‖ ^ (2 * L) := by
    intro h _ t
    calc ‖charFunV (conj G h) t‖ ≤ ∏ i, ‖Z6c_Hh H (h i) (t i)‖ ^ (2 ^ (N' + 1)) :=
          Z6c_prod_bound H hj (fun k : Fin (2 ^ (N' + 1)) => F k) h t
      _ = ∏ i, ‖Z6c_Hh H (h i) (t i)‖ ^ (2 * L) := by rw [h2L]
  have := hgen j τ' L G (fun h i t => ‖Z6c_Hh H (h i) t‖) hj1 hτ'1 hL1 hsmall hGA hcov' hφ hprodb
  rw [h2Lr]
  exact this

/-- **Hypotheses of Lemma 2.14** for `L(U^{j+1}_{N,0})` (p. 72: "these distributions satisfy the
conditions of Lemmas 2.14 and 3.1 with `D = 2^N I`, `σ² = 2^N` and `τ` changed to `c₂₄ τ`"). -/
theorem Z6c_hyp214_a (H : SmoothH) : ∃ c18 c24 : ℝ, 0 < c18 ∧ 1 ≤ c24 ∧
    ∀ (d N : ℕ) (τ : ℝ) (F : ℕ → Measure (Vec d)), 1 ≤ N → 1 ≤ τ →
      (∀ k, StdSummand d τ (F k)) →
      (d:ℝ) ^ ((3:ℝ) / 2) * τ ≤ c18 * (2:ℝ) ^ ((N:ℝ) / 2) →
      ∀ (j : ℕ) (hj : j + 1 ≤ d),
        Hyp214 j (c24 * τ) (Real.sqrt (2 ^ N)) (Z6c_UL H N F hj) := by
  obtain ⟨c18, c24, hc18, hc24, hv⟩ := Z6c_verif_a H
  refine ⟨c18, c24, hc18, hc24, fun d N τ F hN hτ hF hdt j hj => ?_⟩
  have hmarg : margInit (Z6c_UL H N F hj) = Z6c_UL H N F (Nat.le_of_succ_le hj) := by
    unfold margInit Z6c_UL
    have hinit : Measurable (Fin.init : Vec (j + 1) → Vec j) :=
      measurable_pi_iff.2 fun a => measurable_pi_apply _
    rw [Measure.map_map hinit (Z6c_meas_proj hj)]
    rfl
  obtain ⟨hA1, hM1⟩ := hv d N τ F hN hτ hF hdt (j + 1) hj (by omega)
  refine ⟨by positivity, hA1, fun hj1 => ?_, hM1⟩
  rw [hmarg]
  exact (hv d N τ F hN hτ hF hdt j (Nat.le_of_succ_le hj) hj1).1

/-! ## Part E: one coordinate of the quantile transform ((6.39)–(6.41) from Lemma 3.1, (2.16)) -/

theorem Z6c_cdf_of_density {v : ℝ → ℝ} (hi : Integrable v) (h0 : ∀ w, 0 ≤ v w)
    (h1 : ∫ w, v w = 1) :
    ZQ_IsCDF (fun t => ∫ w in Iic t, v w) ∧ Continuous (fun t => ∫ w in Iic t, v w) := by
  have hon : ∀ s : Set ℝ, IntegrableOn v s := fun s => hi.integrableOn
  have he : ∀ t, ∫ w in Iic t, v w = (∫ w in Iic 0, v w) + ∫ w in (0:ℝ)..t, v w := by
    intro t
    rw [← intervalIntegral.integral_Iic_sub_Iic (hon _) (hon _)]; ring
  have hfe : (fun t => ∫ w in Iic t, v w) =
      fun t => (∫ w in Iic 0, v w) + ∫ w in (0:ℝ)..t, v w := funext he
  have hc : Continuous (fun t => ∫ w in Iic t, v w) := by
    rw [hfe]
    exact continuous_const.add
      (intervalIntegral.continuous_primitive (fun a b => hi.intervalIntegrable) 0)
  refine ⟨⟨fun a b hab => ?_, fun t => hc.continuousAt.continuousWithinAt, ?_, ?_⟩, hc⟩
  · exact setIntegral_mono_set (hon _) (ae_of_all _ h0)
      (Iic_subset_Iic.2 hab).eventuallySubset
  · have he' : ∀ t, ∫ w in Iic t, v w = (∫ w in Iic 0, v w) - ∫ w in t..(0:ℝ), v w := by
      intro t
      rw [← intervalIntegral.integral_Iic_sub_Iic (hon _) (hon _)]; ring
    rw [show (fun t => ∫ w in Iic t, v w) =
      fun t => (∫ w in Iic 0, v w) - ∫ w in t..(0:ℝ), v w from funext he']
    have := intervalIntegral_tendsto_integral_Iic (f := v) (μ := volume) 0 (hon _) tendsto_id
    have h2 := (tendsto_const_nhds (x := ∫ w in Iic 0, v w)).sub this
    simpa using h2
  · rw [hfe]
    have := intervalIntegral_tendsto_integral_Ioi (f := v) (μ := volume) 0 (hon _) tendsto_id
    have h2 := (tendsto_const_nhds (x := ∫ w in Iic 0, v w)).add this
    rw [intervalIntegral.integral_Iic_add_Ioi (hon _) (hon _), h1] at h2
    exact h2

theorem Z6c_quantile_eq {f : ℝ → ℝ} (hf : ZQ_IsCDF f) (hc : Continuous f) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) : f (quantile f s) = s := by
  set q := quantile f s
  apply le_antisymm
  · have := ZQ_quantile_lt_iff hf hs q
    by_contra hlt
    push Not at hlt
    exact lt_irrefl q (this.2 hlt)
  · have hev : ∀ᶠ t in 𝓝[>] q, s ≤ f t :=
      eventually_nhdsWithin_of_forall fun t ht => ((ZQ_quantile_lt_iff hf hs t).1 ht).le
    exact ge_of_tendsto (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hev

theorem Z6c_PhiS_mem {σ : ℝ} (hσ : 0 < σ) (w : ℝ) : PhiS σ w ∈ Ioo (0 : ℝ) 1 := by
  have hpos : ∀ s : Set ℝ, 0 < volume s → 0 < ∫ x in s, phiS σ x := by
    intro s hs
    rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun x => Z3_phiS_nonneg σ x)
      (Z3_phiS_int σ).integrableOn]
    have : Function.support (phiS σ) = univ := by
      ext x; simp [(Z3_phiS_pos hσ x).ne']
    rw [this, univ_inter]; exact hs
  constructor
  · rw [Z3_PhiS_eq hσ]; exact hpos _ (by simp)
  · have := hpos (Ioi w) (by simp)
    rw [Z3_PhiS_Ioi hσ] at this; linarith

theorem Z6c_sq_sub_le (u a : ℝ) : (u - a) ^ 2 ≤ 2 * u ^ 2 + 2 * a ^ 2 := by
  nlinarith [sq_nonneg (u + a)]

theorem Z6c_final_alg {τ c₄ b2 P U Uq δ2 : ℝ} (hτ : 0 ≤ τ) (hc : 0 ≤ c₄) (hP : 0 ≤ P)
    (hU : 0 ≤ U) (hUq : 0 ≤ Uq) (hδ : 0 ≤ δ2) (hb : 2.88 * b2 ≤ 3) (hb0 : 0 ≤ b2) :
    2.88 * τ * δ2 + c₄ * τ * (P + U + 2 * Uq + (2.88 * b2 + 2 * 9) * δ2) ≤
      (22 * c₄ + 3) * τ * (P + U + Uq + δ2) := by
  have inner : 2.88 * δ2 + c₄ * (P + U + 2 * Uq + (2.88 * b2 + 2 * 9) * δ2) ≤
      (22 * c₄ + 3) * (P + U + Uq + δ2) := by
    nlinarith [mul_nonneg hc hP, mul_nonneg hc hU, mul_nonneg hc hUq, mul_nonneg hc hδ,
      mul_nonneg (mul_nonneg hc hδ) (by linarith : (0:ℝ) ≤ 3 - 2.88 * b2)]
  have := mul_le_mul_of_nonneg_left inner hτ
  nlinarith [this]

set_option maxHeartbeats 1000000 in
/-- **One step of the Rosenblatt transform** ((6.40) for one coordinate, including the shift
removal by (2.16)): for a law `G` satisfying the hypotheses of Lemma 2.14, if
`u = F⁻¹(Φ_σ(w₀) | x')` with `F(· | x')` the conditional d.f. of the last coordinate, then
`|u - w₀| ≤ B τ ((j+1)^{3/2} + (j+1) δ (1 + |u|/σ) + u²/σ² + δ²)`, `δ = ‖x'‖/σ`. -/
theorem Z6c_quantile_step (h214 : Imported.Lemma214) :
    ∃ b1 b2 b3 B : ℝ, 0 < b1 ∧ 0 < b2 ∧ 0 < b3 ∧ 0 < B ∧
      ∀ (j : ℕ) (τ σ : ℝ) (G : Measure (Vec (j + 1))), Hyp214 j τ σ G →
        τ * ((j : ℝ) + 1) ^ ((3 : ℝ) / 2) ≤ b1 * σ →
        ∀ p, IsContDensity G p →
        ∀ x' : Vec j, ‖x'‖ ≤ b2 * σ ^ 2 / (((j : ℝ) + 1) ^ ((3 : ℝ) / 2) * τ) →
        0 < margDens p x' ∧ ∀ w0 : ℝ,
          |quantile (fun t => ∫ w in Iic (t - y0 τ G x'), condDensShift τ G p x' w)
              (PhiS σ w0)| ≤ b3 * σ ^ 2 / (((j : ℝ) + 1) * τ) →
          |quantile (fun t => ∫ w in Iic (t - y0 τ G x'), condDensShift τ G p x' w)
              (PhiS σ w0) - w0| ≤
            B * τ * (((j : ℝ) + 1) ^ ((3 : ℝ) / 2) +
              ((j : ℝ) + 1) * (enorm2 x' / σ) *
                (1 + |quantile (fun t => ∫ w in Iic (t - y0 τ G x'), condDensShift τ G p x' w)
                  (PhiS σ w0)| / σ) +
              quantile (fun t => ∫ w in Iic (t - y0 τ G x'), condDensShift τ G p x' w)
                  (PhiS σ w0) ^ 2 / σ ^ 2 + (enorm2 x' / σ) ^ 2) := by
  obtain ⟨c₁, c₂, c₃, c₄, hc₁, hc₂, hc₃, hc₄, H31⟩ := lemma_3_1
  obtain ⟨a1, a2, a3, a4, a5, a6, ha1, ha2, ha3, ha4, ha5, ha6, HI⟩ := Z3_inst h214
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, he₁, he₂, -, -, -, -, H14⟩ := h214
  set b2 := min (min c₂ e₂) (min a2 (min 1 (c₃ / 6))) with hb2
  have hb2c : b2 ≤ c₂ := (min_le_left _ _).trans (min_le_left _ _)
  have hb2e : b2 ≤ e₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hb2a : b2 ≤ a2 := (min_le_right _ _).trans (min_le_left _ _)
  have hb21 : b2 ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hb23 : b2 ≤ c₃ / 6 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hb20 : 0 < b2 := lt_min (lt_min hc₂ he₂) (lt_min ha2 (lt_min one_pos (by positivity)))
  refine ⟨min c₁ (min e₁ a1), b2, c₃ / 2, 22 * c₄ + 3, lt_min hc₁ (lt_min he₁ ha1), hb20,
    by positivity, by positivity, ?_⟩
  intro j τ σ G hG hb1 p hp x' hx'
  set D : ℝ := (j : ℝ) + 1 with hD
  have hD1 : 1 ≤ D := by rw [hD]; linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
  have hb1c : τ * D ^ ((3 : ℝ) / 2) ≤ c₁ * σ := hb1.trans (mul_le_mul_of_nonneg_right
    (min_le_left _ _) hG.2.1.2.1.le)
  have hb1e : τ * D ^ ((3 : ℝ) / 2) ≤ e₁ * σ := hb1.trans (mul_le_mul_of_nonneg_right
    ((min_le_right _ _).trans (min_le_left _ _)) hG.2.1.2.1.le)
  have hb1a : τ * D ^ ((3 : ℝ) / 2) ≤ a1 * σ := hb1.trans (mul_le_mul_of_nonneg_right
    ((min_le_right _ _).trans (min_le_right _ _)) hG.2.1.2.1.le)
  have hτ : 0 < τ := hG.1
  have hσ : 0 < σ := hG.2.1.2.1
  have hDp : 0 < D ^ ((3 : ℝ) / 2) := by positivity
  have hxle : ∀ c, b2 ≤ c → ‖x'‖ ≤ c * σ ^ 2 / (D ^ ((3 : ℝ) / 2) * τ) := by
    intro c hc
    refine hx'.trans ?_
    gcongr
  obtain ⟨-, -, hvI, hv0, hv1, hpos3, -⟩ := HI j τ σ G hG hb1a p hp x' (hxle a2 hb2a)
  have hmpos : 0 < margDens p x' := by
    have h0 := (hpos3 0 (by rw [abs_zero]; positivity)).1
    unfold condDensShift at h0
    have hm0 : 0 ≤ margDens p x' := integral_nonneg fun w => hp.2.1 _
    rcases hm0.lt_or_eq with h | h
    · exact h
    · rw [← h, div_zero] at h0; exact absurd h0 (lt_irrefl 0)
  refine ⟨hmpos, fun w0 => ?_⟩
  obtain ⟨-, Hp⟩ := H14 j τ σ G hG hb1e
  obtain ⟨-, hy0, -⟩ := Hp p hp x' (hxle e₂ hb2e)
  set v := condDensShift τ G p x' with hv
  set a := y0 τ G x' with ha
  set e := enorm2 x' with he
  have he0 : 0 ≤ e := Real.sqrt_nonneg _
  obtain ⟨hcdf, hcont⟩ := Z6c_cdf_of_density hvI hv0 hv1
  set Fv := fun t => ∫ w in Iic t, v w with hFv
  have hcdf' : ZQ_IsCDF (fun t => Fv (t - a)) := by
    refine ⟨fun x y hxy => hcdf.1 (by linarith), fun t =>
      ((hcont.comp (continuous_id.sub continuous_const)).continuousAt).continuousWithinAt, ?_, ?_⟩
    · exact hcdf.2.2.1.comp (tendsto_atBot_add_const_right _ (-a) tendsto_id)
    · exact hcdf.2.2.2.comp (tendsto_atTop_add_const_right _ (-a) tendsto_id)
  have hcont' : Continuous (fun t => Fv (t - a)) := hcont.comp (continuous_id.sub continuous_const)
  intro hu
  set u := quantile (fun t => Fv (t - a)) (PhiS σ w0) with hudef
  have hFu : Fv (u - a) = PhiS σ w0 := Z6c_quantile_eq hcdf' hcont' (Z6c_PhiS_mem hσ w0)
  set z := u - a with hz
  -- bounds on `e` and `a`
  have hsq : Real.sqrt D * ‖x'‖ ≤ b2 * σ ^ 2 / (D * τ) := by
    have h3 : D ^ ((3 : ℝ) / 2) = D * Real.sqrt D := Z3_rpow (by linarith)
    rw [h3] at hx'
    have hsD : 0 < Real.sqrt D := Real.sqrt_pos.2 (by linarith)
    calc Real.sqrt D * ‖x'‖ ≤ Real.sqrt D * (b2 * σ ^ 2 / (D * Real.sqrt D * τ)) :=
          mul_le_mul_of_nonneg_left hx' hsD.le
      _ = b2 * σ ^ 2 / (D * τ) := by field_simp
  have heb : e ≤ b2 * σ ^ 2 / (D * τ) := (Z3_enorm2_le x').trans hsq
  have ha1 : |a| ≤ 2.88 * τ * e ^ 2 / σ ^ 2 := hy0
  have ha2 : |a| ≤ 2.88 * b2 * e / D := by
    calc |a| ≤ 2.88 * τ * e ^ 2 / σ ^ 2 := ha1
      _ = 2.88 * τ * e * e / σ ^ 2 := by ring
      _ ≤ 2.88 * τ * e * (b2 * σ ^ 2 / (D * τ)) / σ ^ 2 := by gcongr
      _ = 2.88 * b2 * e / D := by field_simp
  have ha3 : |a| ≤ 2.88 * b2 ^ 2 * σ ^ 2 / (D * τ) := by
    calc |a| ≤ 2.88 * b2 * e / D := ha2
      _ ≤ 2.88 * b2 * (b2 * σ ^ 2 / (D * τ)) / D := by gcongr
      _ = 2.88 * b2 ^ 2 * σ ^ 2 / (D * τ) / D := by ring
      _ ≤ 2.88 * b2 ^ 2 * σ ^ 2 / (D * τ) := div_le_self (by positivity) hD1
  have hz3 : |z| ≤ c₃ * σ ^ 2 / (D * τ) := by
    have h1 : |z| ≤ |u| + |a| := by rw [hz]; exact (abs_sub _ _)
    have h2 : 2.88 * b2 ^ 2 ≤ c₃ / 2 := by nlinarith
    have h3 : 2.88 * b2 ^ 2 * σ ^ 2 / (D * τ) ≤ c₃ / 2 * σ ^ 2 / (D * τ) := by gcongr
    have h4 : c₃ / 2 * σ ^ 2 / (D * τ) + c₃ / 2 * σ ^ 2 / (D * τ) = c₃ * σ ^ 2 / (D * τ) := by ring
    linarith
  have h31 := H31 j τ σ G hG hb1c p hp x' (hxle c₂ hb2c) z hz3
  simp only at h31
  have hFz : (∫ y in Iic z, condDensShift τ G p x' y) = PhiS σ w0 := hFu
  rw [hFz, ← hD, ← he] at h31
  obtain ⟨hl, hr⟩ := h31
  set γ := c₄ * τ * (D ^ ((3 : ℝ) / 2) + D * (e / σ) * (1 + |z| / σ) + z ^ 2 / σ ^ 2) with hγ
  have hw1 : z - γ < w0 := by
    by_contra hc; push Not at hc
    exact absurd (Z3_PhiS_mono σ hc) (not_le.2 hl)
  have hw2 : w0 < z + γ := by
    by_contra hc; push Not at hc
    exact absurd (Z3_PhiS_mono σ hc) (not_le.2 hr)
  have hzw : |z - w0| ≤ γ := by rw [abs_le]; constructor <;> linarith
  -- assemble
  set δ := e / σ with hδ
  have hδ0 : 0 ≤ δ := div_nonneg he0 hσ.le
  have hA1 : |a| ≤ 2.88 * τ * δ ^ 2 := by
    calc |a| ≤ 2.88 * τ * e ^ 2 / σ ^ 2 := ha1
      _ = 2.88 * τ * δ ^ 2 := by rw [hδ, div_pow]; ring
  have hAσ : |a| / σ ≤ 2.88 * b2 * δ / D := by
    calc |a| / σ ≤ 2.88 * b2 * e / D / σ := by gcongr
      _ = 2.88 * b2 * δ / D := by rw [hδ]; ring
  have hZ : |z| ≤ |u| + |a| := by rw [hz]; exact abs_sub _ _
  have hT1 : D * δ * (1 + |z| / σ) ≤ D * δ * (1 + |u| / σ) + 2.88 * b2 * δ ^ 2 := by
    have : |z| / σ ≤ |u| / σ + |a| / σ := by rw [← add_div]; gcongr
    have hDδ : 0 ≤ D * δ := by positivity
    calc D * δ * (1 + |z| / σ) ≤ D * δ * (1 + (|u| / σ + |a| / σ)) := by gcongr
      _ = D * δ * (1 + |u| / σ) + D * δ * (|a| / σ) := by ring
      _ ≤ D * δ * (1 + |u| / σ) + D * δ * (2.88 * b2 * δ / D) := by gcongr
      _ = D * δ * (1 + |u| / σ) + 2.88 * b2 * δ ^ 2 := by field_simp
  have hT2 : z ^ 2 / σ ^ 2 ≤ 2 * (u ^ 2 / σ ^ 2) + 2 * (2.88 * b2) ^ 2 * δ ^ 2 := by
    have h1 : z ^ 2 ≤ 2 * u ^ 2 + 2 * a ^ 2 := by rw [hz]; exact Z6c_sq_sub_le u a
    have h2 : a ^ 2 / σ ^ 2 ≤ (2.88 * b2 * δ) ^ 2 := by
      have : (|a| / σ) ^ 2 ≤ (2.88 * b2 * δ / D) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hAσ 2
      have h5 : (2.88 * b2 * δ / D) ^ 2 ≤ (2.88 * b2 * δ) ^ 2 := by
        apply pow_le_pow_left₀ (by positivity)
        exact div_le_self (by positivity) hD1
      rw [div_pow, sq_abs] at this
      linarith
    calc z ^ 2 / σ ^ 2 ≤ (2 * u ^ 2 + 2 * a ^ 2) / σ ^ 2 := by gcongr
      _ = 2 * (u ^ 2 / σ ^ 2) + 2 * (a ^ 2 / σ ^ 2) := by ring
      _ ≤ 2 * (u ^ 2 / σ ^ 2) + 2 * (2.88 * b2 * δ) ^ 2 := by gcongr
      _ = _ := by ring
  have hb2' : 2.88 * b2 ≤ 3 := by linarith
  have hb2sq : (2.88 * b2) ^ 2 ≤ 9 := by
    have := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 2.88 * b2) hb2' 2
    norm_num at this ⊢; linarith
  have hfin : |u - w0| ≤ |a| + |z - w0| := by
    have : u - w0 = a + (z - w0) := by rw [hz]; ring
    rw [this]; exact abs_add_le _ _
  have hP0 : 0 ≤ D ^ ((3 : ℝ) / 2) := hDp.le
  have hU0 : 0 ≤ D * δ * (1 + |u| / σ) := by positivity
  have hU1 : 0 ≤ u ^ 2 / σ ^ 2 := by positivity
  have hδ2 : 0 ≤ δ ^ 2 := sq_nonneg δ
  have hγb : γ ≤ c₄ * τ * (D ^ ((3 : ℝ) / 2) + D * δ * (1 + |u| / σ) + 2 * (u ^ 2 / σ ^ 2) +
      (2.88 * b2 + 2 * 9) * δ ^ 2) := by
    rw [hγ]
    have hc4τ : 0 ≤ c₄ * τ := by positivity
    apply mul_le_mul_of_nonneg_left _ hc4τ
    have := mul_le_mul_of_nonneg_right hb2sq hδ2
    linarith
  calc |u - w0| ≤ |a| + |z - w0| := hfin
    _ ≤ 2.88 * τ * δ ^ 2 + c₄ * τ * (D ^ ((3 : ℝ) / 2) + D * δ * (1 + |u| / σ) +
          2 * (u ^ 2 / σ ^ 2) + (2.88 * b2 + 2 * 9) * δ ^ 2) := add_le_add hA1 (hzw.trans hγb)
    _ ≤ (22 * c₄ + 3) * τ * (D ^ ((3 : ℝ) / 2) + D * δ * (1 + |u| / σ) + u ^ 2 / σ ^ 2 +
          δ ^ 2) := Z6c_final_alg hτ.le hc₄.le hP0 hU0 hU1 hδ2 hb2'
        (by positivity)

/-- the conditional d.f. of the last coordinate given by a density `p` (a fixed d.f. where the
marginal density vanishes). -/
def Z6c_cd {n : ℕ} (p : Vec (n + 1) → ℝ) (x' : Vec n) (t : ℝ) : ℝ :=
  if 0 < margDens p x' then (∫ w in Iic t, p (Fin.snoc (α := fun _ => ℝ) x' w)) / margDens p x'
  else PhiS 1 t

/-! ## Part F: (6.17) from the coordinatewise step, given the conditional d.f.s -/

theorem Z6c_rosAux_lt {d : ℕ} (G F : Fin d → Vec d → ℝ → ℝ) (v : Vec d) :
    ∀ k (i : Fin d), (i : ℕ) < k → rosAux G F v k i = rosAux G F v ((i : ℕ) + 1) i := by
  intro k
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hi) with h | h
    · have e : rosAux G F v (k + 1) i = rosAux G F v k i := by
        simp only [rosAux]
        split_ifs with hk
        · rw [Function.update_of_ne (Fin.ne_of_val_ne (Nat.ne_of_lt h))]
        · rfl
      rw [e, ih i h]
    · subst h; rfl

theorem Z6c_ros_apply {d : ℕ} (G F : Fin d → Vec d → ℝ → ℝ) (v : Vec d) (i : Fin d) :
    rosenblatt G F v i =
      quantile (F i (truncBelow i (rosAux G F v i))) (G i (truncBelow i v) (v i)) := by
  unfold rosenblatt
  rw [Z6c_rosAux_lt G F v d i i.isLt]
  simp only [rosAux, dif_pos i.isLt, Fin.eta, Function.update_self]

theorem Z6c_ros_trunc {d : ℕ} (G F : Fin d → Vec d → ℝ → ℝ) (v : Vec d) (i : Fin d) :
    truncBelow i (rosAux G F v i) = truncBelow i (rosenblatt G F v) := by
  funext l
  unfold truncBelow rosenblatt
  split_ifs with hl
  · rw [Z6c_rosAux_lt G F v i l hl, Z6c_rosAux_lt G F v d l l.isLt]
  · rfl

theorem Z6c_ros_apply' {d : ℕ} (G F : Fin d → Vec d → ℝ → ℝ) (v : Vec d) (i : Fin d) :
    rosenblatt G F v i =
      quantile (F i (truncBelow i (rosenblatt G F v))) (G i (truncBelow i v) (v i)) := by
  rw [Z6c_ros_apply, Z6c_ros_trunc]

theorem Z6c_Iic_shift (f : ℝ → ℝ) (a t : ℝ) :
    ∫ w in Iic (t - a), f (w + a) = ∫ w in Iic t, f w := by
  rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Iic]
  have : (Iic (t - a)).indicator (fun w => f (w + a)) = fun w => (Iic t).indicator f (w + a) := by
    funext w
    simp only [indicator, mem_Iic, le_sub_iff_add_le]
  rw [this, integral_add_right_eq_self (fun w => (Iic t).indicator f w) a]

theorem Z6c_sqrt_two_pow (N : ℕ) : Real.sqrt (2 ^ N) = (2:ℝ) ^ ((N:ℝ) / 2) := by
  rw [← Z6c_rpow_sq_two N, Real.sqrt_sq (by positivity)]

theorem Z6c_norm_comp_le {d j : ℕ} (u : Vec d) (hj : j ≤ d) : ‖u ∘ Fin.castLE hj‖ ≤ ‖u‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg u)).2 fun a => norm_le_pi_norm u _

theorem Z6c_coord_alg {B τ' dd D U δ ui σ : ℝ} (hB : 0 ≤ B) (hτ : 0 ≤ τ') (hσ : 0 < σ)
    (hD1 : 1 ≤ D) (hDd : D ^ ((3 : ℝ) / 2) ≤ dd) (hDdd : D ≤ dd) (hU : 0 ≤ U) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ Real.sqrt D * U) (hui : |ui| / σ ≤ U) :
    B * τ' * (D ^ ((3 : ℝ) / 2) + D * δ * (1 + |ui| / σ) + ui ^ 2 / σ ^ 2 + δ ^ 2) ≤
      4 * B * τ' * dd * (1 + U ^ 2) := by
  have hsD : 0 ≤ Real.sqrt D := Real.sqrt_nonneg _
  have hD32 : D ^ ((3 : ℝ) / 2) = D * Real.sqrt D := Z3_rpow (by linarith)
  have hdd1 : 1 ≤ dd := hD1.trans hDdd
  have h1 : D * δ ≤ dd * U := by
    calc D * δ ≤ D * (Real.sqrt D * U) := mul_le_mul_of_nonneg_left hδ (by linarith)
      _ = D ^ ((3 : ℝ) / 2) * U := by rw [hD32]; ring
      _ ≤ dd * U := mul_le_mul_of_nonneg_right hDd hU
  have h2 : D * δ * (1 + |ui| / σ) ≤ dd * U * (1 + U) := by
    apply mul_le_mul h1 (by linarith) (by positivity) (by positivity)
  have h3 : ui ^ 2 / σ ^ 2 ≤ U ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hui 2
    rw [div_pow, sq_abs] at this; exact this
  have h4 : δ ^ 2 ≤ dd * U ^ 2 := by
    calc δ ^ 2 ≤ (Real.sqrt D * U) ^ 2 := pow_le_pow_left₀ hδ0 hδ 2
      _ = D * U ^ 2 := by rw [mul_pow, Real.sq_sqrt (by linarith)]
      _ ≤ dd * U ^ 2 := mul_le_mul_of_nonneg_right hDdd (sq_nonneg U)
  have h5 : D ^ ((3 : ℝ) / 2) + D * δ * (1 + |ui| / σ) + ui ^ 2 / σ ^ 2 + δ ^ 2 ≤
      4 * dd * (1 + U ^ 2) := by
    have hU2 : U ≤ (1 + U ^ 2) / 2 := by nlinarith [sq_nonneg (U - 1)]
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ dd) hU, mul_le_mul_of_nonneg_left hU2
      (by linarith : (0:ℝ) ≤ dd), mul_nonneg (by linarith : (0:ℝ) ≤ dd - 1) (sq_nonneg U)]
  have := mul_le_mul_of_nonneg_left h5 (mul_nonneg hB hτ)
  linarith

set_option maxHeartbeats 1000000 in
/-- **(6.17), analytic core**: if the Gaussian source d.f.s are `Φ_σ` and the target conditional
d.f.s at the constructed point are those given by the (continuous) densities of `L(U^{i+1}_{N,0})`,
then the Rosenblatt image `u` of `v` satisfies `|u - v| ≤ c₁₉ d^{3/2} τ (1 + 2^{-N} |u|²)`. -/
theorem Z6c_6_17_core (h214 : Imported.Lemma214) (H : SmoothH) :
    ∃ c18 c19 c20 : ℝ, 0 < c18 ∧ 0 < c19 ∧ 0 < c20 ∧
      ∀ (d N : ℕ) (τ : ℝ) (F : ℕ → Measure (Vec d)), 1 ≤ d → 1 ≤ N → 1 ≤ τ →
        (∀ k, StdSummand d τ (F k)) →
        ∀ (SG SF : CDFSystem d) (v : Vec d),
          (∀ i : Fin d, SG.top i (truncBelow i v) (v i) = PhiS (Real.sqrt (2 ^ N)) (v i)) →
          (∀ (i : Fin d) (p : Vec ((i : ℕ) + 1) → ℝ), IsContDensity (Z6c_UL H N F i.isLt) p →
            SF.top i (truncBelow i (rosenblatt SG.top SF.top v)) =
              Z6c_cd p ((rosenblatt SG.top SF.top v) ∘ Fin.castLE (Nat.le_of_lt i.isLt))) →
          (d:ℝ) ^ ((3:ℝ) / 2) * τ ≤ c18 * (2:ℝ) ^ ((N:ℝ) / 2) →
          ‖rosenblatt SG.top SF.top v‖ ≤ c20 * 2 ^ N / ((d:ℝ) ^ ((3:ℝ) / 2) * τ) →
          ‖rosenblatt SG.top SF.top v - v‖ ≤
            c19 * ((d:ℝ) ^ ((3:ℝ) / 2) * τ) *
              (1 + (2:ℝ) ^ (-(N:ℝ)) * ‖rosenblatt SG.top SF.top v‖ ^ 2) := by
  obtain ⟨c18a, c24, hc18a, hc24, hHyp⟩ := Z6c_hyp214_a H
  obtain ⟨b1, b2, b3, B, hb1, hb2, hb3, hB, hQ⟩ := Z6c_quantile_step h214
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, he₁, -, -, -, -, -, H14⟩ := h214
  have hc24p : 0 < c24 := by linarith
  refine ⟨min c18a (min (b1 / c24) (e₁ / c24)), 4 * B * c24, min (b2 / c24) (b3 / c24),
    lt_min hc18a (lt_min (by positivity) (by positivity)), by positivity,
    lt_min (by positivity) (by positivity), ?_⟩
  intro d N τ F hd hN hτ hF SG SF v hSG hSF hdt hu
  set u := rosenblatt SG.top SF.top v with hudef
  set σ := Real.sqrt (2 ^ N) with hσdef
  set dd := (d:ℝ) ^ ((3:ℝ) / 2) with hdd
  set τ' := c24 * τ with hτ'
  have hσe : σ = (2:ℝ) ^ ((N:ℝ) / 2) := Z6c_sqrt_two_pow N
  have hσ0 : 0 < σ := by rw [hσe]; positivity
  have hσsq : σ ^ 2 = 2 ^ N := Real.sq_sqrt (by positivity)
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hdd_d : (d:ℝ) ≤ dd := by
    rw [hdd, Z3_rpow (by linarith)]
    have : 1 ≤ Real.sqrt (d:ℝ) := by rw [Real.one_le_sqrt]; exact hd1
    nlinarith
  have hdd1 : 1 ≤ dd := hd1.trans hdd_d
  have hdt0 : 0 < dd * τ := by positivity
  have hdtA : dd * τ ≤ c18a * (2:ℝ) ^ ((N:ℝ) / 2) :=
    hdt.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
  have hdtb : c24 * (dd * τ) ≤ b1 * σ := by
    have h := hdt.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _))
      (by positivity : (0:ℝ) ≤ (2:ℝ) ^ ((N:ℝ) / 2)))
    rw [← hσe] at h
    calc c24 * (dd * τ) ≤ c24 * (b1 / c24 * σ) := mul_le_mul_of_nonneg_left h hc24p.le
      _ = b1 * σ := by field_simp
  have hdte : c24 * (dd * τ) ≤ e₁ * σ := by
    have h := hdt.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _))
      (by positivity : (0:ℝ) ≤ (2:ℝ) ^ ((N:ℝ) / 2)))
    rw [← hσe] at h
    calc c24 * (dd * τ) ≤ c24 * (e₁ / c24 * σ) := mul_le_mul_of_nonneg_left h hc24p.le
      _ = e₁ * σ := by field_simp
  have hub2 : ‖u‖ ≤ b2 * σ ^ 2 / (c24 * (dd * τ)) := by
    refine hu.trans ?_
    rw [hσsq]
    calc min (b2 / c24) (b3 / c24) * 2 ^ N / (dd * τ) ≤ b2 / c24 * 2 ^ N / (dd * τ) := by
          gcongr; exact min_le_left _ _
      _ = b2 * 2 ^ N / (c24 * (dd * τ)) := by field_simp
  have hub3 : ‖u‖ ≤ b3 * σ ^ 2 / (c24 * (dd * τ)) := by
    refine hu.trans ?_
    rw [hσsq]
    calc min (b2 / c24) (b3 / c24) * 2 ^ N / (dd * τ) ≤ b3 / c24 * 2 ^ N / (dd * τ) := by
          gcongr; exact min_le_right _ _
      _ = b3 * 2 ^ N / (c24 * (dd * τ)) := by field_simp
  have hrhs : 0 ≤ 4 * B * c24 * (dd * τ) * (1 + (2:ℝ) ^ (-(N:ℝ)) * ‖u‖ ^ 2) := by positivity
  refine (pi_norm_le_iff_of_nonneg hrhs).2 fun i => ?_
  rw [Pi.sub_apply, Real.norm_eq_abs]
  -- coordinate `i`
  set j := (i : ℕ) with hjdef
  have hG := hHyp d N τ F hN hτ hF hdtA j i.isLt
  set G := Z6c_UL H N F i.isLt with hGdef
  set D : ℝ := (j : ℝ) + 1 with hD
  have hD1 : 1 ≤ D := by rw [hD]; linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
  have hDd : D ≤ d := by rw [hD]; exact_mod_cast i.isLt
  have hD32 : D ^ ((3:ℝ) / 2) ≤ dd := Real.rpow_le_rpow (by linarith) hDd (by norm_num)
  have hDdd : D ≤ dd := hDd.trans hdd_d
  have hτ'0 : 0 ≤ τ' := by positivity
  have hDτ : D ^ ((3:ℝ) / 2) * τ' ≤ c24 * (dd * τ) := by
    calc D ^ ((3:ℝ) / 2) * τ' ≤ dd * τ' := mul_le_mul_of_nonneg_right hD32 hτ'0
      _ = c24 * (dd * τ) := by rw [hτ']; ring
  have hDτ' : D * τ' ≤ c24 * (dd * τ) := by
    calc D * τ' ≤ dd * τ' := mul_le_mul_of_nonneg_right hDdd hτ'0
      _ = c24 * (dd * τ) := by rw [hτ']; ring
  have hb1' : τ' * D ^ ((3:ℝ) / 2) ≤ b1 * σ := by linarith
  have he1' : τ' * D ^ ((3:ℝ) / 2) ≤ e₁ * σ := by linarith
  obtain ⟨p, hp⟩ := (H14 j τ' σ G hG he1').1
  set x' : Vec j := u ∘ Fin.castLE (Nat.le_of_lt i.isLt) with hx'def
  have hx'u : ‖x'‖ ≤ ‖u‖ := Z6c_norm_comp_le u _
  have hDp : 0 < D ^ ((3:ℝ) / 2) := by positivity
  have hx' : ‖x'‖ ≤ b2 * σ ^ 2 / (D ^ ((3:ℝ) / 2) * τ') := by
    refine hx'u.trans (hub2.trans ?_)
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hDτ
  have hui0 : |u i| ≤ ‖u‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm u i
  have hui : |u i| ≤ b3 * σ ^ 2 / (D * τ') := by
    refine hui0.trans (hub3.trans ?_)
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hDτ'
  -- `u i` is the quantile
  obtain ⟨hmpos, hQ'⟩ := hQ j τ' σ G hG hb1' p hp x' hx'
  have hqu : u i = quantile (fun t => ∫ w in Iic (t - y0 τ' G x'), condDensShift τ' G p x' w)
      (PhiS σ (v i)) := by
    rw [hudef, Z6c_ros_apply', ← hudef, hSG i, hSF i p hp]
    congr 1
    funext t
    unfold Z6c_cd
    rw [if_pos hmpos]
    unfold condDensShift
    rw [integral_div, Z6c_Iic_shift (fun w => p (Fin.snoc (α := fun _ => ℝ) x' w))]
  have hstep := hQ' (v i) (by rw [← hqu]; exact hui)
  rw [← hqu] at hstep
  -- final arithmetic
  set U := ‖u‖ / σ with hU
  have hU0 : 0 ≤ U := by positivity
  have hδ0 : 0 ≤ enorm2 x' / σ := div_nonneg (Real.sqrt_nonneg _) hσ0.le
  have hδ : enorm2 x' / σ ≤ Real.sqrt D * U := by
    have := Z3_enorm2_le x'
    rw [hU, mul_div_assoc']
    apply div_le_div_of_nonneg_right _ hσ0.le
    exact this.trans (mul_le_mul_of_nonneg_left hx'u (Real.sqrt_nonneg _))
  have huiU : |u i| / σ ≤ U := div_le_div_of_nonneg_right hui0 hσ0.le
  have hfin := Z6c_coord_alg hB.le hτ'0 hσ0 hD1 hD32 hDdd hU0 hδ0 hδ huiU
  have hU2 : U ^ 2 = (2:ℝ) ^ (-(N:ℝ)) * ‖u‖ ^ 2 := by
    rw [hU, div_pow, hσsq, Real.rpow_neg (by norm_num), Real.rpow_natCast]; ring
  calc |u i - v i| ≤ _ := hstep
    _ ≤ 4 * B * τ' * dd * (1 + U ^ 2) := hfin
    _ = 4 * B * c24 * (dd * τ) * (1 + (2:ℝ) ^ (-(N:ℝ)) * ‖u‖ ^ 2) := by rw [hU2, hτ']; ring

/-! ## Part G: (6.17) of Lemma 6.5 modulo the identification of the conditional d.f.s -/

/-- the (precise) remaining measure-theoretic input for (6.17) at the source point `y`:
the Gaussian source d.f.s are `Φ_σ` at `V_{N,0}`, and the target d.f.s at the constructed point
`U_{N,0}` are the conditional d.f.s given by the continuous densities of `L(U^{i+1}_{N,0})`. -/
def Z6c_IdentTop (H : SmoothH) {d : ℕ} (N : ℕ) (F : ℕ → Measure (Vec d)) (SG SF : CDFSystem d)
    (y : Fin (2 ^ N) → Vec d) : Prop :=
  let v := blockSum (ext0 y) N 0
  (∀ i : Fin d, SG.top i (truncBelow i v) (v i) = PhiS (Real.sqrt (2 ^ N)) (v i)) ∧
  (∀ (i : Fin d) (p : Vec ((i : ℕ) + 1) → ℝ), IsContDensity (Z6c_UL H N F i.isLt) p →
    SF.top i (truncBelow i (rosenblatt SG.top SF.top v)) =
      Z6c_cd p ((rosenblatt SG.top SF.top v) ∘ Fin.castLE (Nat.le_of_lt i.isLt)))

theorem Z6c_blockSum_scheme_top {d : ℕ} (SG SF : CDFSystem d) (N : ℕ) (y : ℕ → Vec d) :
    blockSum (schemeX SG SF N y) N 0 = rosenblatt SG.top SF.top (blockSum y N 0) := by
  rw [(eq_5_12 d SG SF N y N 0 le_rfl).1, Nat.sub_self]
  rfl

/-- **Lemma 6.5 a), (6.17)**, in the exact form of the final statement, for every source family
`y` at which the conditional d.f.s are identified (`Z6c_IdentTop`). -/
theorem Z6c_6_17_of_ident (h214 : Imported.Lemma214) (H : SmoothH) :
    ∃ c18 c19 c20 : ℝ, 0 < c18 ∧ 0 < c19 ∧ 0 < c20 ∧
      ∀ (d N : ℕ) (τ : ℝ) (F : ℕ → Measure (Vec d)), 1 ≤ d → 1 ≤ N → 1 ≤ τ →
        (∀ k, StdSummand d τ (F k)) →
        ∀ (SF SG : CDFSystem d) (y : Fin (2 ^ N) → Vec d), Z6c_IdentTop H N F SG SF y →
          let X := schemeX SG SF N (ext0 y)
          let Y := ext0 y
          let dt := (d : ℝ) ^ ((3 : ℝ) / 2) * τ
          (dt ≤ c18 * (2 : ℝ) ^ ((N : ℝ) / 2) → ‖blockSum X N 0‖ ≤ c20 * 2 ^ N / dt →
            ‖blockSum X N 0 - blockSum Y N 0‖ ≤
              c19 * dt * (1 + (2 : ℝ) ^ (-(N : ℝ)) * ‖blockSum X N 0‖ ^ 2)) := by
  obtain ⟨c18, c19, c20, h18, h19, h20, hcore⟩ := Z6c_6_17_core h214 H
  refine ⟨c18, c19, c20, h18, h19, h20, ?_⟩
  intro d N τ F hd hN hτ hF SF SG y hid X Y dt h1 h2
  simp only [X, Y, dt] at h1 h2 ⊢
  rw [Z6c_blockSum_scheme_top] at h2 ⊢
  exact hcore d N τ F hd hN hτ hF SG SF _ hid.1 hid.2 h1 h2

/-- the same, almost everywhere, given that the identification holds almost everywhere. -/
theorem Z6c_6_17_ae (h214 : Imported.Lemma214) (H : SmoothH) :
    ∃ c18 c19 c20 : ℝ, 0 < c18 ∧ 0 < c19 ∧ 0 < c20 ∧
      ∀ (d N : ℕ) (τ : ℝ) (F : ℕ → Measure (Vec d)), 1 ≤ d → 1 ≤ N → 1 ≤ τ →
        (∀ k, StdSummand d τ (F k)) →
        ∀ SF SG : CDFSystem d,
          (∀ᵐ y ∂(piLaws N fun _ => stdGauss d), Z6c_IdentTop H N F SG SF y) →
          ∀ᵐ y ∂(piLaws N fun _ => stdGauss d),
            let X := schemeX SG SF N (ext0 y)
            let Y := ext0 y
            let dt := (d : ℝ) ^ ((3 : ℝ) / 2) * τ
            (dt ≤ c18 * (2 : ℝ) ^ ((N : ℝ) / 2) → ‖blockSum X N 0‖ ≤ c20 * 2 ^ N / dt →
              ‖blockSum X N 0 - blockSum Y N 0‖ ≤
                c19 * dt * (1 + (2 : ℝ) ^ (-(N : ℝ)) * ‖blockSum X N 0‖ ^ 2)) := by
  obtain ⟨c18, c19, c20, h18, h19, h20, h⟩ := Z6c_6_17_of_ident h214 H
  refine ⟨c18, c19, c20, h18, h19, h20, fun d N τ F hd hN hτ hF SF SG hae => ?_⟩
  filter_upwards [hae] with y hy
  exact h d N τ F hd hN hτ hF SF SG y hy

/-! ## Part H: uniqueness of conditional d.f. versions; the Gaussian source side of Gap 1 -/

theorem Z6c_eq_of_rat {f g : ℝ → ℝ} (hf : ∀ t, ContinuousWithinAt f (Iio t) t)
    (hg : ∀ t, ContinuousWithinAt g (Iio t) t) (h : ∀ r : ℚ, f r = g r) : f = g := by
  funext t
  have hseq : ∀ n : ℕ, ∃ r : ℚ, t - 1 / ((n:ℝ) + 1) < r ∧ (r:ℝ) < t := fun n =>
    exists_rat_btwn (by have : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
                        linarith)
  choose r hr using hseq
  have hlim : Tendsto (fun n => (r n : ℝ)) atTop (𝓝[<] t) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => (hr n).2⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n : ℕ => t - 1 / ((n:ℝ) + 1))
      (h := fun _ => t) ?_ tendsto_const_nhds (fun n => (hr n).1.le) (fun n => (hr n).2.le)
    have := (tendsto_const_nhds (x := t)).sub tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using this
  have h1 := (hf t).tendsto.comp hlim
  have h2 := (hg t).tendsto.comp hlim
  have e : (f ∘ fun n => (r n : ℝ)) = (g ∘ fun n => (r n : ℝ)) := funext fun n => h (r n)
  rw [e] at h1
  exact tendsto_nhds_unique h1 h2

/-- two versions of a regular conditional d.f. agree almost everywhere (as functions of `t`). -/
theorem Z6c_cond_unique {d : ℕ} (Q : Measure (Vec d × Vec d)) [IsProbabilityMeasure Q] (j : Fin d)
    {cF₁ cF₂ : Vec d → Vec d → ℝ → ℝ} (h1 : IsCondCDF Q j cF₁) (h2 : IsCondCDF Q j cF₂) :
    ∀ᵐ q ∂Q, cF₁ q.1 q.2 = cF₂ q.1 q.2 := by
  set T : Vec d × Vec d → Vec d × Vec d := fun q => (q.1, truncBelow j q.2) with hTdef
  have hT : Measurable T := measurable_fst.prodMk ((ZQ_measurable_trunc j).comp measurable_snd)
  have key : ∀ t : ℝ, ∀ᵐ q ∂Q, cF₁ q.1 q.2 t = cF₂ q.1 q.2 t := by
    intro t
    have hm1 : Measurable fun q : Vec d × Vec d => ENNReal.ofReal (cF₁ q.1 q.2 t) :=
      ENNReal.measurable_ofReal.comp (h1.2.2.1 t)
    have hm2 : Measurable fun q : Vec d × Vec d => ENNReal.ofReal (cF₂ q.1 q.2 t) :=
      ENNReal.measurable_ofReal.comp (h2.2.2.1 t)
    have hae : (fun q : Vec d × Vec d => ENNReal.ofReal (cF₁ q.1 q.2 t)) =ᵐ[Q.map T]
        (fun q => ENNReal.ofReal (cF₂ q.1 q.2 t)) := by
      apply ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hm1 hm2
      intro s hs _
      rw [setLIntegral_map hs hm1 hT, setLIntegral_map hs hm2 hT]
      have e1 : (fun x : Vec d × Vec d => ENNReal.ofReal (cF₁ (T x).1 (T x).2 t)) =
          fun x => ENNReal.ofReal (cF₁ x.1 x.2 t) := by
        funext x; simp only [hTdef]; rw [← h1.2.1]
      have e2 : (fun x : Vec d × Vec d => ENNReal.ofReal (cF₂ (T x).1 (T x).2 t)) =
          fun x => ENNReal.ofReal (cF₂ x.1 x.2 t) := by
        funext x; simp only [hTdef]; rw [← h2.2.1]
      rw [e1, e2]
      exact (h1.2.2.2 t s hs).symm.trans (h2.2.2.2 t s hs)
    have := ae_of_ae_map hT.aemeasurable hae
    filter_upwards [this] with q hq
    simp only [hTdef] at hq
    rw [← h1.2.1, ← h2.2.1] at hq
    exact (ENNReal.ofReal_eq_ofReal_iff (ZQ_nonneg (h1.1 _ _) _) (ZQ_nonneg (h2.1 _ _) _)).1 hq
  have hall : ∀ᵐ q ∂Q, ∀ r : ℚ, cF₁ q.1 q.2 r = cF₂ q.1 q.2 r := ae_all_iff.2 fun r => key r
  filter_upwards [hall] with q hq
  exact Z6c_eq_of_rat (h1.1 _ _).2.1 (h2.1 _ _).2.1 hq

/-- variance `2^N` as used in `PhiS (√(2^N))`. -/
def Z6c_vN (N : ℕ) : NNReal := ((Real.sqrt (2 ^ N)) ^ 2).toNNReal

theorem Z6c_vN_coe (N : ℕ) : (Z6c_vN N : ℝ) = 2 ^ N := by
  rw [Z6c_vN, Real.sq_sqrt (by positivity), Real.coe_toNNReal _ (by positivity)]

instance Z6c_stdGauss_prob (d : ℕ) : IsProbabilityMeasure (stdGauss d) := by
  unfold stdGauss; infer_instance

theorem Z6c_charFun_stdGauss (d : ℕ) (t : Vec d) :
    charFunV (stdGauss d) t = Complex.exp (-((∑ i, t i ^ 2 : ℝ) : ℂ) / 2) := by
  rw [charFunV, (ClassA_stdGauss_cLaplace d _).2, ClassA_phi0]
  congr 1
  push_cast
  rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring_nf; rw [Complex.I_sq]; ring

theorem Z6c_charFun_pi_gauss (d : ℕ) (v : NNReal) (t : Vec d) :
    charFunV (Measure.pi fun _ : Fin d => gaussianReal 0 v) t =
      Complex.exp (-((v : ℝ) * ∑ i, t i ^ 2 : ℝ) / 2) := by
  unfold charFunV cLaplace
  have e : (fun x : Vec d => Complex.exp (∑ i, Complex.I * (t i : ℂ) * (x i : ℂ))) =
      fun x => ∏ i, Complex.exp ((t i : ℂ) * (x i : ℂ) * Complex.I) := by
    funext x; rw [Complex.exp_sum]; congr 1; funext i; ring_nf
  rw [e, integral_fintype_prod_eq_prod (f := fun i (y : ℝ) => Complex.exp ((t i : ℂ) * (y : ℂ) * Complex.I))]
  have e2 : ∀ i, ∫ y, Complex.exp ((t i : ℂ) * (y : ℂ) * Complex.I) ∂(gaussianReal 0 v) =
      Complex.exp (-((v : ℝ) * t i ^ 2 : ℝ) / 2) := by
    intro i
    rw [← charFun_apply_real, charFun_gaussianReal]
    congr 1; push_cast; ring
  simp_rw [e2]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum, neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- `V_{N,0}` is `N(0, 2^N I)` with independent coordinates. -/
theorem Z6c_gauss_sum (d N : ℕ) :
    (piLaws N fun _ => stdGauss d).map (fun x => blockSum (ext0 x) N 0) =
      Measure.pi fun _ : Fin d => gaussianReal 0 (Z6c_vN N) := by
  have hS : (piLaws N fun _ => stdGauss d).map (fun x => blockSum (ext0 x) N 0) =
      sumLaw fun _ : Fin (2 ^ N) => stdGauss d := by
    unfold sumLaw piLaws; congr 2; funext x; exact Z6c_blockSum_top x
  rw [hS]
  have : IsProbabilityMeasure (sumLaw fun _ : Fin (2 ^ N) => stdGauss d) := by
    unfold sumLaw; exact (Measure.isProbabilityMeasure_map_iff ClassA_meas_sum.aemeasurable).2 inferInstance
  refine ClassA_ext_charFunV _ _ fun t => ?_
  have h := Z6c_charFun_sum (fun _ : Fin (2 ^ N) => stdGauss d) 0 t
  rw [ClassA_conj_zero, ClassA_conj_zero] at h
  rw [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Z6c_charFun_stdGauss,
    Z6c_charFun_pi_gauss, ← Complex.exp_nat_mul, Z6c_vN_coe]
  congr 1
  push_cast
  ring

theorem Z6c_PhiS_cdf {σ : ℝ} (hσ : 0 < σ) : ZQ_IsCDF (PhiS σ) ∧ Continuous (PhiS σ) := by
  have e : PhiS σ = fun t => ∫ x in Iic t, phiS σ x := funext (Z3_PhiS_eq hσ)
  rw [e]
  exact Z6c_cdf_of_density (Z3_phiS_int σ) (Z3_phiS_nonneg σ) (Z3_phiS_total hσ)

theorem Z6c_pi_indep_trunc {d : ℕ} (γ : Fin d → Measure ℝ) [∀ l, IsProbabilityMeasure (γ l)]
    (i : Fin d) {A : Set (Vec d)} (hA : MeasurableSet A) {C : Set ℝ} (hC : MeasurableSet C) :
    Measure.pi γ ({v | truncBelow i v ∈ A} ∩ {v | v i ∈ C}) =
      Measure.pi γ {v | truncBelow i v ∈ A} * γ i C := by
  classical
  have hind := iIndepFun_pi (μ := γ) (X := fun _ => id) (fun _ => aemeasurable_id)
  set S : Finset (Fin d) := Finset.univ.filter (· < i)
  set T : Finset (Fin d) := {i}
  have hST : Disjoint S T := by
    rw [Finset.disjoint_singleton_right]; simp [S]
  have h2 := hind.indepFun_finset S T hST (fun l => measurable_id.comp (measurable_pi_apply l))
  set Φ₁ : (S → ℝ) → Vec d := fun w l => if h : l ∈ S then w ⟨l, h⟩ else 0
  set Φ₂ : (T → ℝ) → ℝ := fun w => w ⟨i, Finset.mem_singleton_self i⟩
  have hΦ₁ : Measurable Φ₁ := by
    refine measurable_pi_iff.2 fun l => ?_
    by_cases h : l ∈ S
    · simp only [Φ₁, h, ↓reduceDIte]; exact measurable_pi_apply _
    · simp only [Φ₁, h, ↓reduceDIte]; exact measurable_const
  have hΦ₂ : Measurable Φ₂ := measurable_pi_apply _
  have h3 := h2.comp hΦ₁ hΦ₂
  have e1 : (Φ₁ ∘ fun (v : Vec d) (l : S) => id (v l)) = truncBelow i := by
    funext v l
    simp only [Function.comp_apply, Φ₁, truncBelow, S, Finset.mem_filter, Finset.mem_univ,
      true_and, id]
    split_ifs <;> rfl
  have e2 : (Φ₂ ∘ fun (v : Vec d) (l : T) => id (v l)) = fun v => v i := rfl
  rw [e1, e2] at h3
  have := h3.measure_inter_preimage_eq_mul A C hA hC
  have hp := (measurePreserving_eval γ i).measure_preimage hC.nullMeasurableSet
  refine this.trans ?_
  congr 1

/-- the Gaussian source: the constant `Φ_σ` is a version of the conditional d.f. -/
theorem Z6c_gauss_cond (d N : ℕ) (i : Fin d) :
    IsCondCDF (topLaw N (piLaws N fun _ => stdGauss d)) i
      (fun _ _ t => PhiS (Real.sqrt (2 ^ N)) t) := by
  have hσ : 0 < Real.sqrt (2 ^ N) := Real.sqrt_pos.2 (by positivity)
  obtain ⟨hcdf, -⟩ := Z6c_PhiS_cdf hσ
  refine ⟨fun _ _ => hcdf, fun _ _ => rfl, fun t => measurable_const, fun t B hB => ?_⟩
  set γ : Fin d → Measure ℝ := fun _ => gaussianReal 0 (Z6c_vN N)
  have hQ : topLaw N (piLaws N fun _ => stdGauss d) =
      (Measure.pi γ).map (fun v => ((0 : Vec d), v)) := by
    rw [← Z6c_gauss_sum, topLaw, Measure.map_map (by fun_prop) (ZQ_measurable_blockSum N 0)]
    rfl
  have hmeas : Measurable (fun v : Vec d => ((0 : Vec d), v)) := by fun_prop
  have hB' : MeasurableSet {q : Vec d × Vec d | (q.1, truncBelow i q.2) ∈ B} :=
    (measurable_fst.prodMk ((ZQ_measurable_trunc i).comp measurable_snd)) hB
  have hA : MeasurableSet {x : Vec d | ((0 : Vec d), x) ∈ B} := (by fun_prop : Measurable
    (fun x : Vec d => ((0 : Vec d), x))) hB
  have hIio : MeasurableSet {q : Vec d × Vec d | q.2 i < t} :=
    measurableSet_lt ((measurable_pi_apply i).comp measurable_snd) measurable_const
  have e1 : (fun v : Vec d => ((0 : Vec d), v)) ⁻¹'
      ({q : Vec d × Vec d | (q.1, truncBelow i q.2) ∈ B} ∩ {q | q.2 i < t}) =
      {v | truncBelow i v ∈ {x | ((0:Vec d), x) ∈ B}} ∩ {v | v i ∈ Iio t} := rfl
  have e2 : (fun v : Vec d => ((0 : Vec d), v)) ⁻¹' {q : Vec d × Vec d | (q.1, truncBelow i q.2) ∈ B}
      = {v | truncBelow i v ∈ {x | ((0:Vec d), x) ∈ B}} := rfl
  rw [hQ, show {q : Vec d × Vec d | (q.1, truncBelow i q.2) ∈ B ∧ q.2 i < t} =
      {q : Vec d × Vec d | (q.1, truncBelow i q.2) ∈ B} ∩ {q | q.2 i < t} from rfl,
    Measure.map_apply hmeas (hB'.inter hIio), setLIntegral_const, Measure.map_apply hmeas hB', e1, e2,
    Z6c_pi_indep_trunc γ i hA measurableSet_Iio, mul_comm]
  congr 1
  -- `γ (Iio t) = Φ(t)`
  have hna : (gaussianReal 0 (Z6c_vN N)) {t} = 0 := by
    have hv : Z6c_vN N ≠ 0 := by
      intro h; have := Z6c_vN_coe N; rw [h] at this; norm_num at this
      exact absurd this (by positivity)
    rw [gaussianReal_of_var_ne_zero _ hv]
    exact withDensity_absolutelyContinuous _ _ (Real.volume_singleton)
  rw [show γ i = gaussianReal 0 (Z6c_vN N) from rfl, measure_congr (Iio_ae_eq_Iic' hna), PhiS,
    cdf_eq_real, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rfl

/-- **Gap 1, source half**: a.e. the Gaussian d.f.s at `V_{N,0}` are `Φ_σ`. -/
theorem Z6c_SG_ae {d N : ℕ} (SG : CDFSystem d)
    (hSG : IsCDFSystem N (piLaws N fun _ => stdGauss d) SG) :
    ∀ᵐ y ∂(piLaws N fun _ => stdGauss d), ∀ i : Fin d,
      SG.top i (truncBelow i (blockSum (ext0 y) N 0)) (blockSum (ext0 y) N 0 i) =
        PhiS (Real.sqrt (2 ^ N)) (blockSum (ext0 y) N 0 i) := by
  have hP : IsProbabilityMeasure (piLaws N fun _ => stdGauss d) := by
    unfold piLaws; infer_instance
  have hQ : IsProbabilityMeasure (topLaw N (piLaws N fun _ => stdGauss d)) := by
    unfold topLaw; exact (Measure.isProbabilityMeasure_map_iff
      (measurable_const.prodMk (ZQ_measurable_blockSum N 0)).aemeasurable).2 inferInstance
  refine ae_all_iff.2 fun i => ?_
  have hu := Z6c_cond_unique _ i (hSG.1 i) (Z6c_gauss_cond d N i)
  have hm : Measurable fun y : Fin (2 ^ N) → Vec d => ((0 : Vec d), blockSum (ext0 y) N 0) :=
    measurable_const.prodMk (ZQ_measurable_blockSum N 0)
  have := ae_of_ae_map hm.aemeasurable hu
  filter_upwards [this] with y hy
  have e := (hSG.1 i).2.1 0 (blockSum (ext0 y) N 0)
  simp only at e hy
  rw [← e, hy]

/-! ## Part I: the target side of Gap 1 -/

theorem Z6c_meas_snoc (n : ℕ) :
    Measurable (fun q : Vec n × ℝ => (Fin.snoc (α := fun _ => ℝ) q.1 q.2 : Vec (n + 1))) := by
  have h := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)).symm.measurable
  have e : (fun q : Vec n × ℝ => (Fin.snoc (α := fun _ => ℝ) q.1 q.2 : Vec (n + 1))) =
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)).symm ∘
        (fun q => (q.2, q.1)) := by
    funext q
    simp only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
    simp [Fin.insertNth_last']
  rw [e]; exact h.comp (measurable_snd.prodMk measurable_fst)

/-- Tonelli along the last coordinate. -/
theorem Z6c_lint_snoc {n : ℕ} (g : Vec (n + 1) → ENNReal) (hg : Measurable g) :
    ∫⁻ z, g z = ∫⁻ x' : Vec n, ∫⁻ w : ℝ, g (Fin.snoc (α := fun _ => ℝ) x' w) := by
  have mp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => (volume : Measure ℝ))
    (Fin.last n)
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)
  have h1 : ∫⁻ z, g z = ∫⁻ q, g (e.symm q) ∂((volume : Measure ℝ).prod
      (Measure.pi fun _ : Fin n => (volume : Measure ℝ))) :=
    (mp.symm.lintegral_comp hg).symm
  rw [h1, lintegral_prod_symm (fun q => g (e.symm q)) (hg.comp e.symm.measurable).aemeasurable]
  refine lintegral_congr fun x' => lintegral_congr fun w => ?_
  congr 1
  simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
  simp [Fin.insertNth_last']

theorem Z6c_cd_cdf {n : ℕ} {p : Vec (n + 1) → ℝ} (hp : Continuous p) (hp0 : ∀ z, 0 ≤ p z)
    (x' : Vec n) : ZQ_IsCDF (Z6c_cd p x') := by
  unfold Z6c_cd
  by_cases hm : 0 < margDens p x'
  · simp only [hm, ↓reduceIte]
    have hi : Integrable (fun w => p (Fin.snoc (α := fun _ => ℝ) x' w)) := by
      by_contra h; unfold margDens at hm; rw [integral_undef h] at hm; exact lt_irrefl 0 hm
    have e : (fun t => (∫ w in Iic t, p (Fin.snoc (α := fun _ => ℝ) x' w)) / margDens p x') =
        fun t => ∫ w in Iic t, p (Fin.snoc (α := fun _ => ℝ) x' w) / margDens p x' := by
      funext t; rw [integral_div]
    rw [e]
    refine (Z6c_cdf_of_density (hi.div_const _) (fun w => div_nonneg (hp0 _) hm.le) ?_).1
    rw [integral_div]; exact div_self hm.ne'
  · simp only [hm, ↓reduceIte]; exact (Z6c_PhiS_cdf one_pos).1

theorem Z6c_cd_meas {n : ℕ} {p : Vec (n + 1) → ℝ} (hp : Continuous p) (t : ℝ) :
    Measurable (fun x' : Vec n => Z6c_cd p x' t) := by
  have hf : StronglyMeasurable (fun q : Vec n × ℝ => p (Fin.snoc (α := fun _ => ℝ) q.1 q.2)) :=
    (hp.measurable.comp (Z6c_meas_snoc n)).stronglyMeasurable
  have hM : Measurable (fun x' : Vec n => margDens p x') :=
    (hf.integral_prod_right' (ν := volume)).measurable
  have hfI : StronglyMeasurable (fun q : Vec n × ℝ =>
      (Iic t).indicator (fun w => p (Fin.snoc (α := fun _ => ℝ) q.1 w)) q.2) := by
    refine Measurable.stronglyMeasurable ?_
    exact (hp.measurable.comp (Z6c_meas_snoc n)).indicator (measurableSet_Iic.preimage measurable_snd)
  have hI : Measurable (fun x' : Vec n => ∫ w in Iic t, p (Fin.snoc (α := fun _ => ℝ) x' w)) := by
    have := (hfI.integral_prod_right' (ν := volume)).measurable
    simp_rw [← integral_indicator measurableSet_Iic]
    exact this
  unfold Z6c_cd
  exact Measurable.ite (measurableSet_lt measurable_const hM) (hI.div hM) measurable_const

/-- for a law with continuous density `p` on `Vec (n+1)`, `Z6c_cd p` is the conditional d.f. of the
last coordinate given the first `n`. -/
theorem Z6c_density_cond {n : ℕ} {G : Measure (Vec (n + 1))} [IsProbabilityMeasure G]
    {p : Vec (n + 1) → ℝ} (hp : IsContDensity G p) {A : Set (Vec n)} (hA : MeasurableSet A)
    (t : ℝ) :
    G {z | Fin.init z ∈ A ∧ z (Fin.last n) < t} =
      ∫⁻ z in {z | Fin.init z ∈ A}, ENNReal.ofReal (Z6c_cd p (Fin.init z) t) ∂G := by
  classical
  obtain ⟨hpc, hp0, hG⟩ := hp
  have hpm : Measurable fun z => ENNReal.ofReal (p z) := ENNReal.measurable_ofReal.comp hpc.measurable
  have hinit : Measurable (Fin.init : Vec (n + 1) → Vec n) :=
    measurable_pi_iff.2 fun a => measurable_pi_apply _
  have hS : MeasurableSet {z : Vec (n + 1) | Fin.init z ∈ A ∧ z (Fin.last n) < t} :=
    (hinit hA).inter (measurableSet_lt (measurable_pi_apply _) measurable_const)
  have hS' : MeasurableSet {z : Vec (n + 1) | Fin.init z ∈ A} := hinit hA
  have hcdm : Measurable fun z : Vec (n + 1) => ENNReal.ofReal (Z6c_cd p (Fin.init z) t) :=
    ENNReal.measurable_ofReal.comp ((Z6c_cd_meas hpc t).comp hinit)
  set Mx : Vec n → ENNReal := fun x' => ∫⁻ w, ENNReal.ofReal (p (Fin.snoc (α := fun _ => ℝ) x' w))
  have hMm : Measurable Mx :=
    Measurable.lintegral_prod_right' (hpm.comp (Z6c_meas_snoc n))
  have hMfin : ∀ᵐ x' : Vec n, Mx x' < ⊤ := by
    refine ae_lt_top hMm ?_
    have : ∫⁻ x', Mx x' = G univ := by
      rw [hG, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, Z6c_lint_snoc _ hpm]
    rw [this, measure_univ]; exact ENNReal.one_ne_top
  rw [hG, withDensity_apply _ hS, setLIntegral_withDensity_eq_setLIntegral_mul _ hpm hcdm hS',
    ← lintegral_indicator hS, ← lintegral_indicator hS',
    Z6c_lint_snoc _ (hpm.indicator hS), Z6c_lint_snoc _ ((hpm.mul hcdm).indicator hS')]
  refine lintegral_congr_ae ?_
  filter_upwards [hMfin] with x' hx'
  have e1 : ∀ w, {z : Vec (n + 1) | Fin.init z ∈ A ∧ z (Fin.last n) < t}.indicator
      (fun z => ENNReal.ofReal (p z)) (Fin.snoc (α := fun _ => ℝ) x' w) =
      if x' ∈ A ∧ w < t then ENNReal.ofReal (p (Fin.snoc (α := fun _ => ℝ) x' w)) else 0 := by
    intro w; rw [Set.indicator_apply]; simp only [Set.mem_setOf_eq, Fin.init_snoc, Fin.snoc_last]
  have e2 : ∀ w, {z : Vec (n + 1) | Fin.init z ∈ A}.indicator
      ((fun z => ENNReal.ofReal (p z)) * fun z => ENNReal.ofReal (Z6c_cd p (Fin.init z) t))
        (Fin.snoc (α := fun _ => ℝ) x' w) =
      if x' ∈ A then ENNReal.ofReal (p (Fin.snoc (α := fun _ => ℝ) x' w)) *
        ENNReal.ofReal (Z6c_cd p x' t) else 0 := by
    intro w; rw [Set.indicator_apply]; simp only [Set.mem_setOf_eq, Fin.init_snoc, Pi.mul_apply]
  simp_rw [e1, e2]
  by_cases hxA : x' ∈ A
  · simp only [hxA, true_and, ↓reduceIte]
    -- inner identity
    set f : ℝ → ℝ := fun w => p (Fin.snoc (α := fun _ => ℝ) x' w)
    have hfc : Continuous f := hpc.comp (by fun_prop)
    have hfi : Integrable f := Z6c_int_of_lint (fun w => hp0 _) hfc.measurable hx'.ne
    have hMe : Mx x' = ENNReal.ofReal (margDens p x') := by
      unfold margDens; rw [ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ fun w => hp0 _)]
    have hL : (∫⁻ w, if w < t then ENNReal.ofReal (f w) else 0) = ∫⁻ w in Iic t, ENNReal.ofReal (f w) := by
      rw [← lintegral_indicator measurableSet_Iic]
      refine lintegral_congr_ae ?_
      filter_upwards [(Iio_ae_eq_Iic (a := t) (μ := (volume : Measure ℝ))).mem_iff] with w hw
      by_cases h : w < t
      · have h' : w ∈ Iic t := hw.1 h
        simp only [h, ↓reduceIte, Set.indicator_apply, h']
      · have h' : w ∉ Iic t := fun h2 => h (hw.2 h2)
        simp only [h, ↓reduceIte, Set.indicator_apply, h']
    rw [show (fun w => if w < t then ENNReal.ofReal (p (Fin.snoc (α := fun _ => ℝ) x' w)) else 0) =
      (fun w => if w < t then ENNReal.ofReal (f w) else 0) from rfl, hL]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    · show _ = Mx x' * ENNReal.ofReal (Z6c_cd p x' t)
      rw [hMe]
      unfold Z6c_cd
      by_cases hm : 0 < margDens p x'
      · simp only [hm, ↓reduceIte]
        rw [← ENNReal.ofReal_mul hm.le, mul_div_cancel₀ _ hm.ne',
          ofReal_integral_eq_lintegral_ofReal hfi.integrableOn (ae_of_all _ fun w => hp0 _)]
      · have h0 : margDens p x' = 0 := le_antisymm (not_lt.1 hm) (integral_nonneg fun w => hp0 _)
        rw [h0, ENNReal.ofReal_zero, zero_mul]
        have hle : ∫⁻ w in Iic t, ENNReal.ofReal (f w) ≤ Mx x' := setLIntegral_le_lintegral _ _
        rw [hMe, h0, ENNReal.ofReal_zero] at hle
        exact le_antisymm hle bot_le
  · simp [hxA]

theorem Z6c_contDensity_unique {n : ℕ} {G : Measure (Vec n)} {p q : Vec n → ℝ}
    (hp : IsContDensity G p) (hq : IsContDensity G q) : p = q := by
  have hm : ∀ {r : Vec n → ℝ}, Continuous r →
      AEMeasurable (fun x => ENNReal.ofReal (r x)) volume :=
    fun hr => (ENNReal.measurable_ofReal.comp hr.measurable).aemeasurable
  have h := (withDensity_eq_iff_of_sigmaFinite (hm hp.1) (hm hq.1)).1 (hp.2.2.symm.trans hq.2.2)
  have h2 : p =ᵐ[volume] q := by
    filter_upwards [h] with x hx
    exact (ENNReal.ofReal_eq_ofReal_iff (hp.2.1 x) (hq.2.1 x)).1 hx
  exact (Continuous.ae_eq_iff_eq volume hp.1 hq.1).1 h2

/-- the density conditional d.f. is a version for the top law. -/
theorem Z6c_target_cond {d : ℕ} (μ : Measure (Vec d)) [IsProbabilityMeasure μ] (i : Fin d)
    {p : Vec ((i : ℕ) + 1) → ℝ} (hp : IsContDensity (μ.map (fun x => x ∘ Fin.castLE i.isLt)) p) :
    IsCondCDF (μ.map (fun x => ((0 : Vec d), x))) i
      (fun _ x => Z6c_cd p (x ∘ Fin.castLE (Nat.le_of_lt i.isLt))) := by
  have hπ := Z6c_meas_proj (d := d) i.isLt
  have hG : IsProbabilityMeasure (μ.map (fun x => x ∘ Fin.castLE i.isLt)) :=
    (Measure.isProbabilityMeasure_map_iff hπ.aemeasurable).2 inferInstance
  have hproj : Measurable (fun x : Vec d => x ∘ Fin.castLE (Nat.le_of_lt i.isLt)) :=
    Z6c_meas_proj _
  have htr : ∀ x : Vec d, (truncBelow i x) ∘ Fin.castLE (Nat.le_of_lt i.isLt) =
      x ∘ Fin.castLE (Nat.le_of_lt i.isLt) := by
    intro x; funext a
    simp only [Function.comp_apply, truncBelow]
    rw [if_pos]; exact Fin.lt_def.2 a.isLt
  refine ⟨fun _ x => Z6c_cd_cdf hp.1 hp.2.1 _, fun _ x => by simp only [htr],
    fun t => (Z6c_cd_meas hp.1 t).comp (hproj.comp measurable_snd), fun t B hB => ?_⟩
  have hmeas : Measurable (fun x : Vec d => ((0 : Vec d), x)) := by fun_prop
  have hB' : MeasurableSet {q : Vec d × Vec d | (q.1, truncBelow i q.2) ∈ B} :=
    (measurable_fst.prodMk ((ZQ_measurable_trunc i).comp measurable_snd)) hB
  have hIio : MeasurableSet {q : Vec d × Vec d | q.2 i < t} :=
    measurableSet_lt ((measurable_pi_apply i).comp measurable_snd) measurable_const
  have hcdm : Measurable fun q : Vec d × Vec d =>
      ENNReal.ofReal (Z6c_cd p (q.2 ∘ Fin.castLE (Nat.le_of_lt i.isLt)) t) :=
    ENNReal.measurable_ofReal.comp ((Z6c_cd_meas hp.1 t).comp (hproj.comp measurable_snd))
  rw [show {q : Vec d × Vec d | (q.1, truncBelow i q.2) ∈ B ∧ q.2 i < t} =
      {q : Vec d × Vec d | (q.1, truncBelow i q.2) ∈ B} ∩ {q | q.2 i < t} from rfl,
    Measure.map_apply hmeas (hB'.inter hIio), setLIntegral_map hB' hcdm hmeas]
  -- pass to `z = x ∘ castLE`
  set A : Set (Vec (i : ℕ)) := {x' | ((0 : Vec d), Z6c_pad (Nat.le_of_lt i.isLt) x') ∈ B}
  have hA : MeasurableSet A := by
    have : Measurable (fun x' : Vec (i : ℕ) => ((0 : Vec d), Z6c_pad (Nat.le_of_lt i.isLt) x')) := by
      refine measurable_const.prodMk (measurable_pi_iff.2 fun l => ?_)
      unfold Z6c_pad
      by_cases h : (l : ℕ) < i
      · simp only [h, ↓reduceDIte]; exact measurable_pi_apply _
      · simp only [h, ↓reduceDIte]; exact measurable_const
    exact this hB
  have hpad : ∀ x : Vec d, Z6c_pad (Nat.le_of_lt i.isLt) (Fin.init (x ∘ Fin.castLE i.isLt)) =
      truncBelow i x := by
    intro x; funext l
    simp only [Z6c_pad, truncBelow, Fin.lt_def]
    split_ifs with h
    · rfl
    · rfl
  have hinit : ∀ x : Vec d, Fin.init (x ∘ Fin.castLE i.isLt) = x ∘ Fin.castLE (Nat.le_of_lt i.isLt) :=
    fun x => rfl
  have hlast : ∀ x : Vec d, (x ∘ Fin.castLE i.isLt) (Fin.last i) = x i := fun x => rfl
  have h1 := Z6c_density_cond (G := μ.map (fun x => x ∘ Fin.castLE i.isLt)) hp hA t
  have hinitm : Measurable (Fin.init : Vec ((i : ℕ) + 1) → Vec i) :=
    measurable_pi_iff.2 fun a => measurable_pi_apply _
  rw [show {z : Vec ((i : ℕ) + 1) | Fin.init z ∈ A ∧ z (Fin.last (i : ℕ)) < t} =
      Fin.init ⁻¹' A ∩ {z | z (Fin.last (i : ℕ)) < t} from rfl,
    show {z : Vec ((i : ℕ) + 1) | Fin.init z ∈ A} = Fin.init ⁻¹' A from rfl,
    Measure.map_apply hπ ((hinitm hA).inter (measurableSet_lt (measurable_pi_apply _)
      measurable_const)), setLIntegral_map (hinitm hA)
      (f := fun z : Vec ((i : ℕ) + 1) => ENNReal.ofReal (Z6c_cd p (Fin.init z) t))
      (ENNReal.measurable_ofReal.comp ((Z6c_cd_meas hp.1 t).comp hinitm)) hπ] at h1
  have hs1 : (fun x : Vec d => ((0 : Vec d), x)) ⁻¹'
      ({q : Vec d × Vec d | (q.1, truncBelow i q.2) ∈ B} ∩ {q | q.2 i < t}) =
      (fun x : Vec d => x ∘ Fin.castLE i.isLt) ⁻¹'
        (Fin.init ⁻¹' A ∩ {z | z (Fin.last (i : ℕ)) < t}) := by
    ext x; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_setOf_eq, A, hpad, hlast]
  have hs2 : (fun x : Vec d => ((0 : Vec d), x)) ⁻¹' {q : Vec d × Vec d | (q.1, truncBelow i q.2) ∈ B} =
      (fun x : Vec d => x ∘ Fin.castLE i.isLt) ⁻¹' (Fin.init ⁻¹' A) := by
    ext x; simp only [Set.mem_preimage, Set.mem_setOf_eq, A, hpad]
  rw [hs1, hs2]
  exact h1

theorem Z6c_ac_pi : ∀ (n : ℕ) (μ ν : Fin n → Measure ℝ) [∀ i, SigmaFinite (μ i)]
    [∀ i, SigmaFinite (ν i)], (∀ i, μ i ≪ ν i) → Measure.pi μ ≪ Measure.pi ν := by
  intro n
  induction n with
  | zero => intro μ ν _ _ _; rw [Measure.pi_of_empty μ, Measure.pi_of_empty ν]
  | succ n ih =>
    intro μ ν _ _ h
    have mμ := measurePreserving_piFinSuccAbove μ 0
    have mν := measurePreserving_piFinSuccAbove ν 0
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    rw [← MeasurableEquiv.map_symm_map e (μ := Measure.pi μ),
      ← MeasurableEquiv.map_symm_map e (μ := Measure.pi ν), mμ.map_eq, mν.map_eq]
    exact ((h 0).prod (ih _ _ fun j => h _)).map e.symm.measurable

theorem Z6c_stdGauss_ac (d : ℕ) : stdGauss d ≪ volume := by
  unfold stdGauss
  exact Z6c_ac_pi d _ _ fun _ => gaussianReal_absolutelyContinuous 0 one_ne_zero

theorem Z6c_blockSum_restr {d : ℕ} (N : ℕ) (x : ℕ → Vec d) :
    blockSum (ext0 (restr N x)) N 0 = blockSum x N 0 := by
  unfold blockSum
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [Finset.mem_Ico, zero_mul, zero_add, one_mul] at hi
  simp [ext0, restr, hi.2]

/-- **Gap 1, target half.** -/
theorem Z6c_SF_ae (H : SmoothH) {d N : ℕ} {τ : ℝ} {F : ℕ → Measure (Vec d)}
    (hF : ∀ k, StdSummand d τ (F k)) (SF SG : CDFSystem d)
    (hSF : IsCDFSystem N (piLaws N fun k => Psi H (F k)) SF)
    (hSG : IsCDFSystem N (piLaws N fun _ => stdGauss d) SG) :
    ∀ᵐ y ∂(piLaws N fun _ => stdGauss d), ∀ (i : Fin d) (p : Vec ((i : ℕ) + 1) → ℝ),
      IsContDensity (Z6c_UL H N F i.isLt) p →
      SF.top i (truncBelow i (rosenblatt SG.top SF.top (blockSum (ext0 y) N 0))) =
        Z6c_cd p ((rosenblatt SG.top SF.top (blockSum (ext0 y) N 0)) ∘
          Fin.castLE (Nat.le_of_lt i.isLt)) := by
  have hPF : ∀ k, IsProbabilityMeasure (Psi H (F k)) := fun k =>
    @Z6c_psi_prob H d (F k) (hF k).1.2.1
  have hPFm : IsProbabilityMeasure (piLaws N fun k => Psi H (F k)) := by
    unfold piLaws; infer_instance
  have hPG : IsProbabilityMeasure (piLaws N fun _ => stdGauss d) := by
    unfold piLaws; infer_instance
  have h50 := claim_5_0 d N (fun k => Psi H (F k)) (fun _ => stdGauss d) hPF
    (fun _ => inferInstance) (fun _ => Z6c_stdGauss_ac d) SF SG hSF hSG
  have hsm : AEMeasurable (schemeMap SG SF N) (piLaws N fun _ => stdGauss d) := by
    refine Measurable.aemeasurable (measurable_pi_iff.2 fun k => ?_)
    exact ZQ_measurable_schemeU (ZQ_good_of hSG) (ZQ_good_of hSF) (fun y => ext0 y)
      (fun i => ZQ_measurable_ext0 i) N le_rfl k k.isLt
  have hbs : Measurable fun x : Fin (2 ^ N) → Vec d => blockSum (ext0 x) N 0 :=
    ZQ_measurable_blockSum N 0
  set μ := (piLaws N fun k => Psi H (F k)).map (fun x => blockSum (ext0 x) N 0) with hμ
  have hμP : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hbs.aemeasurable).2 hPFm
  have htop : topLaw N (piLaws N fun k => Psi H (F k)) = μ.map (fun x => ((0 : Vec d), x)) := by
    rw [hμ, Measure.map_map (by fun_prop) hbs]; rfl
  refine ae_all_iff.2 fun i => ?_
  by_cases hex : ∃ p₀, IsContDensity (Z6c_UL H N F i.isLt) p₀
  · obtain ⟨p₀, hp₀⟩ := hex
    have hcond := Z6c_target_cond μ i (p := p₀) hp₀
    rw [← htop] at hcond
    have hu := Z6c_cond_unique _ i (hSF.1 i) hcond
    rw [htop] at hu
    have hu2 := ae_of_ae_map (measurable_const.prodMk measurable_id).aemeasurable hu
    rw [hμ] at hu2
    have hu3 := ae_of_ae_map hbs.aemeasurable hu2
    rw [← h50] at hu3
    have hu4 := ae_of_ae_map hsm hu3
    filter_upwards [hu4] with y hy
    intro p hp
    rw [Z6c_contDensity_unique hp hp₀]
    simp only [schemeMap, Z6c_blockSum_restr, Z6c_blockSum_scheme_top] at hy
    have e := (hSF.1 i).2.1 0 (rosenblatt SG.top SF.top (blockSum (ext0 y) N 0))
    simp only at e
    rw [← e]
    exact hy
  · exact Eventually.of_forall fun y p hp => absurd ⟨p, hp⟩ hex

/-- **Gap 1 closed**: `Z6c_IdentTop` holds almost everywhere. -/
theorem Z6c_IdentTop_ae (H : SmoothH) {d N : ℕ} {τ : ℝ} {F : ℕ → Measure (Vec d)}
    (hF : ∀ k, StdSummand d τ (F k)) (SF SG : CDFSystem d)
    (hSF : IsCDFSystem N (piLaws N fun k => Psi H (F k)) SF)
    (hSG : IsCDFSystem N (piLaws N fun _ => stdGauss d) SG) :
    ∀ᵐ y ∂(piLaws N fun _ => stdGauss d), Z6c_IdentTop H N F SG SF y := by
  filter_upwards [Z6c_SG_ae SG hSG, Z6c_SF_ae H hF SF SG hSF hSG] with y h1 h2
  exact ⟨h1, h2⟩

/-- **(6.17) of Lemma 6.5**, exactly the first clause of `Zaitsev.lemma_6_5`. -/
theorem Z6c_6_17 (h214 : Imported.Lemma214) (H : SmoothH) :
    ∃ c18 c19 c20 : ℝ, 0 < c18 ∧ 0 < c19 ∧ 0 < c20 ∧
      ∀ (d N : ℕ) (τ : ℝ) (F : ℕ → Measure (Vec d)), 1 ≤ d → 1 ≤ N → 1 ≤ τ →
        (∀ k, StdSummand d τ (F k)) →
        ∀ SF SG : CDFSystem d,
          IsCDFSystem N (piLaws N fun k => Psi H (F k)) SF →
          IsCDFSystem N (piLaws N fun _ => stdGauss d) SG →
          ∀ᵐ y ∂(piLaws N fun _ => stdGauss d),
            let X := schemeX SG SF N (ext0 y)
            let Y := ext0 y
            let dt := (d : ℝ) ^ ((3 : ℝ) / 2) * τ
            (dt ≤ c18 * (2 : ℝ) ^ ((N : ℝ) / 2) → ‖blockSum X N 0‖ ≤ c20 * 2 ^ N / dt →
              ‖blockSum X N 0 - blockSum Y N 0‖ ≤
                c19 * dt * (1 + (2 : ℝ) ^ (-(N : ℝ)) * ‖blockSum X N 0‖ ^ 2)) := by
  obtain ⟨c18, c19, c20, h18, h19, h20, h⟩ := Z6c_6_17_ae h214 H
  exact ⟨c18, c19, c20, h18, h19, h20, fun d N τ F hd hN hτ hF SF SG hSF hSG =>
    h d N τ F hd hN hτ hF SF SG (Z6c_IdentTop_ae H hF SF SG hSF hSG)⟩

/-! ## Part J (Gap 2, first brick): the paired change of variables `(s, r) ↦ (s + r, s − r)` -/

end Zaitsev.Proved
