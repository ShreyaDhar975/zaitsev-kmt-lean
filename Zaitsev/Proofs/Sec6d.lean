import Zaitsev.Proofs.Sec6c

/-!
# Zaitsev (1998), Section 6 (part d): Lemma 6.5 b), (6.18)

Gap 2 of `Sec6c_notes.md`.  Helpers are prefixed `Z6d_`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

namespace Zaitsev.Proved

/-! ## Step 2: the paired generic lemma -/

/-- change of variables by a linear map with `|det| ≥ 1`. -/
theorem Z6d_chain {j : ℕ} (Rm : Vec j →ₗ[ℝ] Vec j) (hRdet : 1 ≤ |LinearMap.det Rm|)
    {S T : Set (Vec j)} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hTS : ∀ t ∈ T, Rm t ∈ S) (F g : Vec j → ENNReal) (hg : Measurable g)
    (hFg : ∀ t ∈ T, F t ≤ g (Rm t)) :
    ∫⁻ t in T, F t ≤ ∫⁻ u in S, g u := by
  have hdet : LinearMap.det Rm ≠ 0 := by
    intro h; rw [h, abs_zero] at hRdet; linarith
  have hmap := MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar
    (μ := (volume : Measure (Vec j))) hdet
  have hRm : Measurable Rm := Rm.continuous_of_finiteDimensional.measurable
  have hgi : Measurable (S.indicator g) := hg.indicator hS
  calc ∫⁻ t in T, F t ≤ ∫⁻ t in T, S.indicator g (Rm t) := by
        refine setLIntegral_mono' hT fun t ht => ?_
        rw [Set.indicator_of_mem (hTS t ht)]; exact hFg t ht
    _ ≤ ∫⁻ t, S.indicator g (Rm t) := lintegral_mono' Measure.restrict_le_self le_rfl
    _ = ENNReal.ofReal |(LinearMap.det Rm)⁻¹| * ∫⁻ u, S.indicator g u := by
        rw [← lintegral_map hgi hRm, hmap, lintegral_smul_measure]; rfl
    _ ≤ 1 * ∫⁻ u, S.indicator g u := by
        gcongr
        rw [← ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        rw [abs_inv]
        exact inv_le_one_of_one_le₀ hRdet
    _ = ∫⁻ u in S, g u := by rw [one_mul, lintegral_indicator hS]

/-- (6.29)/(6.36) in the coordinates `R t`. -/
theorem Z6d_T_boundR {j : ℕ} (Rm : Vec j →ₗ[ℝ] Vec j) (hR1 : ∀ t, enorm2 t ≤ enorm2 (Rm t))
    (hRdet : 1 ≤ |LinearMap.det Rm|)
    {φ : Fin j → ℝ → ℝ} {c2 c3 c4 c5 C r : ℝ} (hc3 : 0 ≤ c3)
    (hC : ∀ n : ℕ, ((n:ℝ) + 1) ^ 2 * c3 ^ n ≤ C) (hC1 : 1 ≤ C) (hc4 : 0 ≤ c4) (hc5 : 0 ≤ c5)
    (hφm : ∀ i, Measurable (φ i)) (h0 : ∀ i t, 0 ≤ φ i t) (h1 : ∀ i t, φ i t ≤ 1)
    (hs : ∀ i t, |t| ≤ c2 → φ i t ≤ Real.exp (-(t ^ 2 / 6))) (hl : ∀ i t, c2 ≤ |t| → φ i t ≤ c3)
    (i4 : ∀ i, ∫⁻ t, ENNReal.ofReal (φ i t) ≤ ENNReal.ofReal c4)
    (i5 : ∀ i, ∫⁻ t, ENNReal.ofReal (t ^ 2 * φ i t) ≤ ENNReal.ofReal c5) {L : ℕ} (hL : 1 ≤ L)
    (hr : 0 ≤ r) (T : Set (Vec j)) (hTm : MeasurableSet T) (hT : ∀ t ∈ T, r ≤ enorm2 t) :
    (∫⁻ t in T, ENNReal.ofReal (∏ i, φ i (Rm t i) ^ (2 * L))) ≤
        ENNReal.ofReal (max (Real.exp (-(r ^ 2 / 6))) c3 ^ L *
          ((Real.sqrt (6 * Real.pi) + C * c4) / Real.sqrt L) ^ j) ∧
      (∫⁻ t in T, ENNReal.ofReal (enorm2 t ^ 2 * ∏ i, φ i (Rm t i) ^ (2 * L))) ≤
        ENNReal.ofReal (max (Real.exp (-(r ^ 2 / 6))) c3 ^ L * (j *
          ((12 * Real.sqrt (12 * Real.pi) + C * c5) / (L * Real.sqrt L) *
            ((Real.sqrt (6 * Real.pi) + C * c4) / Real.sqrt L) ^ (j - 1)))) := by
  set S := {u : Vec j | r ≤ enorm2 u}
  have hS : MeasurableSet S := measurableSet_le measurable_const ClassA_enorm2_cont.measurable
  have hTS : ∀ t ∈ T, Rm t ∈ S := fun t ht => (hT t ht).trans (hR1 t)
  obtain ⟨B1, B2⟩ := Z6c_T_bound hc3 hC hC1 hc4 hc5 hφm h0 h1 hs hl i4 i5 hL hr S hS
    (fun u hu => hu)
  have hpm : Measurable fun u : Vec j => ∏ i, φ i (u i) ^ (2 * L) :=
    Finset.measurable_prod _ fun i _ => ((hφm i).pow_const _).comp (measurable_pi_apply i)
  have hp0 : ∀ u : Vec j, 0 ≤ ∏ i, φ i (u i) ^ (2 * L) :=
    fun u => Finset.prod_nonneg fun i _ => pow_nonneg (h0 i _) _
  constructor
  · refine le_trans (Z6d_chain Rm hRdet hS hTm hTS _ _
      (ENNReal.measurable_ofReal.comp hpm) fun t _ => le_rfl) B1
  · refine le_trans (Z6d_chain Rm hRdet hS hTm hTS _ _
      (ENNReal.measurable_ofReal.comp ((ClassA_enorm2_cont.measurable.pow_const 2).mul hpm))
      fun t _ => ?_) B2
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (ClassA_enorm2_nonneg _) (hR1 t) 2) (hp0 _)

set_option maxHeartbeats 1000000 in
/-- **Paired generic WP8 lemma** ((6.43)–(6.44)): as `Z6c_astar_gen`, but the product bound is
in the coordinates `R t` for a linear map `R` with `‖t‖ ≤ ‖R t‖` and `|det R| ≥ 1`, and the
covariance is `4L·I` (`σ = √(4L)`). -/
theorem Z6d_astar_genR {c2 c3 c4 c5 : ℝ} (hc3 : 0 ≤ c3) (hc31 : c3 < 1) (hc4 : 0 ≤ c4)
    (hc5 : 0 ≤ c5) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (j : ℕ) (Rm : Vec j →ₗ[ℝ] Vec j), (∀ t, enorm2 t ≤ enorm2 (Rm t)) →
      1 ≤ |LinearMap.det Rm| → ∀ (τ' : ℝ) (L : ℕ) (G : Measure (Vec j))
      (φ : Vec j → Fin j → ℝ → ℝ),
      1 ≤ j → 1 ≤ τ' → 1 ≤ L → τ' ^ 2 * (j:ℝ) ^ 3 ≤ ε * L →
      ClassA j τ' G → HasCovScalar G (4 * L) →
      (∀ h : Vec j, enorm2 h * τ' < 1 → ∀ i, Measurable (φ h i) ∧ (∀ t, 0 ≤ φ h i t) ∧
        (∀ t, φ h i t ≤ 1) ∧ (∀ t, |t| ≤ c2 → φ h i t ≤ Real.exp (-(t ^ 2 / 6))) ∧
        (∀ t, c2 ≤ |t| → φ h i t ≤ c3) ∧
        (∫⁻ t, ENNReal.ofReal (φ h i t)) ≤ ENNReal.ofReal c4 ∧
        (∫⁻ t, ENNReal.ofReal (t ^ 2 * φ h i t)) ≤ ENNReal.ofReal c5) →
      (∀ h : Vec j, enorm2 h * τ' < 1 → ∀ t,
        ‖charFunV (conj G h) t‖ ≤ ∏ i, φ h i (Rm t i) ^ (2 * L)) →
      ClassAstar j τ' 4 4 (Real.sqrt (4 * L)) G := by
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
  have hεle : κ ^ 2 / (36 * M) ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  refine ⟨κ ^ 2 / (36 * M), by positivity, ?_⟩
  intro j Rm hR1 hRdet τ' L G φ hj hτ' hL hsmall hA hcov hφ hprod
  have hj1 : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hL0 : (0:ℝ) < L := by exact_mod_cast hL
  set s := Real.sqrt L with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hL0
  have hss : s * s = L := Real.mul_self_sqrt hL0.le
  set σ := Real.sqrt (4 * L) with hσ
  have hσs : σ = 2 * s := by
    rw [hσ, hs, Real.sqrt_mul (by norm_num), show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hσ0 : 0 < σ := by rw [hσs]; positivity
  have hσsq : σ ^ 2 = 4 * L := Real.sq_sqrt (by positivity)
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
  obtain ⟨-, hE2, hF2⟩ := Z6c_facts hκ0 hκ1 hM1 ha0 haM (by positivity : (0:ℝ) ≤ 8 * B0)
    hbM hj hjx hq0 hqL
  have hE1 : q ^ L * a ^ j * (4 * x) ≤ 1 := by
    have hnum := Z6c_num hκ0 hκ1 hM1 hj hjx
    have haj : a ^ j ≤ M ^ j := pow_le_pow_left₀ ha0 haM j
    calc q ^ L * a ^ j * (4 * x) ≤ Real.exp (-(κ * x)) * M ^ j * (8 * x + j) := by
          gcongr; linarith
      _ ≤ 1 := hnum
  -- the product bounds
  have hAe : (A0 / s) = a / σ := by rw [hσs, ha]; field_simp
  have hBe : B0 / (L * s) = 8 * B0 / σ ^ 3 := by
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
      _ ≤ ENNReal.ofReal (enorm2 v / (2 * σ)) * ENNReal.ofReal (q ^ L * (a / σ) ^ j) +
          ENNReal.ofReal (enorm2 v * σ / 2) *
            ENNReal.ofReal (q ^ L * (j * (8 * B0 / σ ^ 3 * (a / σ) ^ (j - 1)))) := by
          gcongr
      _ = ENNReal.ofReal (enorm2 v / (2 * σ) * (q ^ L * (a / σ) ^ j) +
          enorm2 v * σ / 2 * (q ^ L * (j * (8 * B0 / σ ^ 3 * (a / σ) ^ (j - 1))))) := by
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
              (8 * B0 / σ ^ 3 * (a / σ) ^ j'))) =
              enorm2 v / (2 * σ ^ (j' + 2)) *
                (q ^ L * (((j' + 1 : ℕ) : ℝ) * (8 * B0 * a ^ j'))) := by
            rw [div_pow, div_mul_div_comm, mul_div_assoc', mul_div_assoc', div_mul_div_comm,
              div_mul_eq_mul_div]
            rw [div_eq_div_iff (by positivity) (by positivity)]
            ring
          rw [e1, e2, hπ]
          have hc : 0 ≤ enorm2 v / (2 * σ ^ (j' + 2)) := by positivity
          calc enorm2 v / (2 * σ ^ (j' + 2)) * (q ^ L * a ^ (j' + 1)) +
                enorm2 v / (2 * σ ^ (j' + 2)) *
                  (q ^ L * (((j' + 1 : ℕ) : ℝ) * (8 * B0 * a ^ j')))
              ≤ enorm2 v / (2 * σ ^ (j' + 2)) * (1 / 4) +
                enorm2 v / (2 * σ ^ (j' + 2)) * (1 / 4) := by gcongr
            _ = enorm2 v / σ / (4 * σ ^ (j' + 1)) := by ring
            _ ≤ P * (enorm2 v / σ / (4 * σ ^ (j' + 1))) :=
                le_mul_of_one_le_left (div_nonneg (div_nonneg hev hσ0.le) (by positivity)) hP
            _ = P * P * (enorm2 v / σ / (4 * P * σ ^ (j' + 1))) := by
                rw [div_div, div_div, mul_div_assoc', mul_div_assoc',
                  div_eq_div_iff (by positivity) (by positivity)]
                ring

end Zaitsev.Proved
