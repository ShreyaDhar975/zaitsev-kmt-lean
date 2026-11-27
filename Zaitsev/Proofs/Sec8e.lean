import Zaitsev.Proofs.Sec8d
import Zaitsev.Proofs.Sec6h

/-!
# Zaitsev (1998), Section 8, part e: Theorem 1.5

Helper lemmas are prefixed `Z8e_`.  See `Sec8_plan.md`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

namespace Zaitsev.Proved

variable {d : ℕ}

/-! ## The functional `Δ` -/

theorem Z8e_delta_cont (n : ℕ) :
    Continuous fun q : (Fin n → Vec d) × (Fin n → Vec d) => Delta q.1 q.2 := by
  unfold Delta
  refine Continuous.finset_sup'_apply _ fun k _ => ?_
  unfold partialSumFin
  fun_prop

theorem Z8e_delta_nonneg {n : ℕ} (x y : Fin n → Vec d) : 0 ≤ Delta x y := by
  unfold Delta
  exact (norm_nonneg _).trans (Finset.le_sup' (fun k : Fin (n + 1) =>
    ‖partialSumFin x k - partialSumFin y k‖) (Finset.mem_univ 0))

theorem Z8e_delta_tri {n : ℕ} (x y z : Fin n → Vec d) : Delta x z ≤ Delta x y + Delta y z := by
  unfold Delta
  refine Finset.sup'_le _ _ fun k _ => ?_
  calc ‖partialSumFin x k - partialSumFin z k‖
      ≤ ‖partialSumFin x k - partialSumFin y k‖ + ‖partialSumFin y k - partialSumFin z k‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := add_le_add
        (Finset.le_sup' (fun k : Fin (n + 1) => ‖partialSumFin x k - partialSumFin y k‖)
          (Finset.mem_univ k))
        (Finset.le_sup' (fun k : Fin (n + 1) => ‖partialSumFin y k - partialSumFin z k‖)
          (Finset.mem_univ k))

theorem Z8e_meas_exp {m : ℕ} (Φ : (Fin m → Vec d) → (Fin m → Vec d)) (hΦ : Measurable Φ)
    (c : ℝ) : Measurable fun z => ENNReal.ofReal (Real.exp (c * Delta (Φ z) z)) :=
  (((Z8e_delta_cont m).measurable.comp (hΦ.prodMk measurable_id)).const_mul c).exp.ennreal_ofReal

/-- extension by zero of a finite family. -/
def Z8e_e {m : ℕ} (x : Fin m → Vec d) (j : ℕ) : Vec d := if h : j < m then x ⟨j, h⟩ else 0

theorem Z8e_psf {m : ℕ} (x : Fin m → Vec d) (k : ℕ) :
    partialSumFin x k = ∑ j ∈ Finset.range k, Z8e_e x j := by
  unfold partialSumFin
  rw [Finset.sum_filter]
  have h1 : ∀ i : Fin m, (if (i : ℕ) < k then x i else 0) =
      (fun j : ℕ => if j < k then Z8e_e x j else 0) i := by
    intro i; simp only [Z8e_e, dif_pos i.2, Fin.eta]
  rw [Finset.sum_congr rfl fun i _ => h1 i, Fin.sum_univ_eq_sum_range
    (fun j : ℕ => if j < k then Z8e_e x j else 0) m, ← Finset.sum_filter]
  have h2 : ∀ j ∈ Finset.range k, Z8e_e x j = if j < m then Z8e_e x j else 0 := by
    intro j _; by_cases hj : j < m
    · simp [hj]
    · simp [hj, Z8e_e]
  rw [Finset.sum_congr rfl h2, ← Finset.sum_filter]
  congr 1; ext j; simp; omega

/-- restriction to the first `n` coordinates. -/
def Z8e_r {n m : ℕ} (hnm : n ≤ m) (x : Fin m → Vec d) : Fin n → Vec d :=
  fun i => x ⟨i, lt_of_lt_of_le i.2 hnm⟩

theorem Z8e_measurable_r {n m : ℕ} (hnm : n ≤ m) : Measurable (Z8e_r (d := d) hnm) :=
  measurable_pi_iff.2 fun i => measurable_pi_apply _

theorem Z8e_delta_r {n m : ℕ} (hnm : n ≤ m) (x y : Fin m → Vec d) :
    Delta (Z8e_r hnm x) (Z8e_r hnm y) ≤ Delta x y := by
  have hk : ∀ (z : Fin m → Vec d) (k : ℕ), k ≤ n →
      partialSumFin (Z8e_r hnm z) k = partialSumFin z k := by
    intro z k hkn
    rw [Z8e_psf, Z8e_psf]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < n := lt_of_lt_of_le (Finset.mem_range.1 hj) hkn
    simp [Z8e_e, Z8e_r, hj', lt_of_lt_of_le hj' hnm]
  unfold Delta
  refine Finset.sup'_le _ _ fun k _ => ?_
  have hkn : (k : ℕ) ≤ n := Nat.lt_succ_iff.1 k.2
  rw [hk x k hkn, hk y k hkn]
  have hkm : (k : ℕ) < m + 1 := by omega
  exact Finset.le_sup' (f := fun k : Fin (m + 1) => ‖partialSumFin x k - partialSumFin y k‖)
    (Finset.mem_univ (⟨k, hkm⟩ : Fin (m + 1)))

theorem Z8e_pi_restrict {m n : ℕ} {E : Type*} [MeasurableSpace E] (μ : Fin m → Measure E)
    [∀ i, IsProbabilityMeasure (μ i)] (ι : Fin n → Fin m) (hι : Function.Injective ι) :
    (Measure.pi μ).map (fun x i => x (ι i)) = Measure.pi (fun i => μ (ι i)) := by
  have h : iIndepFun (fun i (z : Fin m → E) => z i) (Measure.pi μ) :=
    iIndepFun_pi (μ := μ) (X := fun _ => id) (fun _ => aemeasurable_id)
  have h' := h.precomp hι
  rw [(iIndepFun_iff_map_fun_eq_pi_map (fun i => (measurable_pi_apply (ι i)).aemeasurable)).1 h']
  congr 1; funext i; exact (measurePreserving_eval μ (ι i)).map_eq

/-! ## Parameter bounds -/

theorem Z8e_p_bound {v a₁ lam τ : ℝ} (hv : 1 / 2 ≤ v) (ha : 0 < a₁) (hd : 1 ≤ d) (hτ : 1 ≤ τ)
    (hl : 1 ≤ lam) :
    4 ≤ sec8p v a₁ lam τ d ∧
      sec8p v a₁ lam τ d ≤ 6 + 2 * Nat.log 2 ⌈4 * (lam * (d : ℝ) ^ ((3 : ℝ) / 2) * τ) / a₁⌉₊ := by
  set X := lam * (d : ℝ) ^ ((3 : ℝ) / 2) * τ
  set m := ⌈4 * X / a₁⌉₊
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hD : 0 < (d : ℝ) ^ ((3 : ℝ) / 2) * τ := by positivity
  have hmem : 6 + 2 * Nat.log 2 m ∈
      {p : ℕ | 4 ≤ p ∧ 4 * lam ≤ a₁ * (2 : ℝ) ^ (v * p) / ((d : ℝ) ^ ((3 : ℝ) / 2) * τ)} := by
    refine ⟨by omega, ?_⟩
    rw [le_div_iff₀ hD]
    have h1 : 4 * X / a₁ ≤ (m : ℝ) := Nat.le_ceil _
    have h2 : (m : ℝ) < (2 : ℝ) ^ (Nat.log 2 m + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) m
    have h3 : (2 : ℝ) ^ (Nat.log 2 m + 1) ≤ (2 : ℝ) ^ (v * ((6 + 2 * Nat.log 2 m : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      push_cast
      have : (0 : ℝ) ≤ Nat.log 2 m := Nat.cast_nonneg _
      nlinarith
    have h4 : 4 * X ≤ a₁ * (2 : ℝ) ^ (v * ((6 + 2 * Nat.log 2 m : ℕ) : ℝ)) := by
      rw [div_le_iff₀ ha] at h1; nlinarith
    calc 4 * lam * ((d : ℝ) ^ ((3 : ℝ) / 2) * τ) = 4 * X := by simp only [X]; ring
      _ ≤ _ := h4
  exact ⟨(Nat.sInf_mem ⟨_, hmem⟩).1, Nat.sInf_le hmem⟩

theorem Z8e_two_p {v a₁ lam τ : ℝ} (hv : 1 / 2 ≤ v) (ha : 0 < a₁) (hd : 1 ≤ d) (hτ : 1 ≤ τ)
    (hl : 1 ≤ lam) :
    (2 : ℝ) ^ sec8p v a₁ lam τ d ≤
      64 * (4 / a₁ + 1) ^ 2 * (lam * (d : ℝ) ^ ((3 : ℝ) / 2) * τ) ^ 2 := by
  obtain ⟨-, hp⟩ := Z8e_p_bound hv ha hd hτ hl
  set X := lam * (d : ℝ) ^ ((3 : ℝ) / 2) * τ
  set m := ⌈4 * X / a₁⌉₊
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hX : 1 ≤ X := by
    have : (1 : ℝ) ≤ (d : ℝ) ^ ((3 : ℝ) / 2) := Real.one_le_rpow hd' (by norm_num)
    have := one_le_mul_of_one_le_of_one_le hl this
    exact one_le_mul_of_one_le_of_one_le this hτ
  have hm0 : m ≠ 0 := by
    have : 0 < 4 * X / a₁ := by positivity
    exact (Nat.ceil_pos.2 this).ne'
  have h1 : (2 : ℝ) ^ Nat.log 2 m ≤ m := by exact_mod_cast Nat.pow_log_le_self 2 hm0
  have h2 : (m : ℝ) ≤ (4 / a₁ + 1) * X := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 4 * X / a₁ by positivity)
    have e : 4 * X / a₁ = 4 / a₁ * X := by ring
    linarith
  calc (2 : ℝ) ^ sec8p v a₁ lam τ d ≤ (2 : ℝ) ^ (6 + 2 * Nat.log 2 m) :=
        pow_le_pow_right₀ (by norm_num) hp
    _ = 64 * ((2 : ℝ) ^ Nat.log 2 m) ^ 2 := by rw [pow_add, pow_mul']; norm_num
    _ ≤ 64 * ((4 / a₁ + 1) * X) ^ 2 := by gcongr; exact h1.trans h2
    _ = _ := by ring

theorem Z8e_two_M {a₂ τ : ℝ} {p : ℕ} (ha : 0 < a₂) (ha1 : a₂ ≤ 1) (hd : 1 ≤ d) (hτ : 1 ≤ τ)
    (hp : 1 ≤ p) :
    (2 : ℝ) ^ sec8M a₂ τ d p ≤ 2 ^ p * (τ ^ 2 * (d : ℝ) ^ 3 * p / a₂) := by
  set B := (2 : ℝ) ^ p * (τ ^ 2 * (d : ℝ) ^ 3 * p / a₂)
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hB1 : 1 ≤ B := by
    have h1 : 1 ≤ (2 : ℝ) ^ p := one_le_pow₀ (by norm_num)
    have h2 : 1 ≤ τ ^ 2 * (d : ℝ) ^ 3 * p := by
      have := one_le_pow₀ (n := 2) hτ; have := one_le_pow₀ (n := 3) hd'
      have : 1 ≤ τ ^ 2 * (d : ℝ) ^ 3 := by nlinarith
      nlinarith
    have h3 : 1 ≤ τ ^ 2 * (d : ℝ) ^ 3 * p / a₂ := by
      rw [le_div_iff₀ ha]; linarith
    simp only [B]; nlinarith
  have hS : ∀ m ∈ {m : ℕ | a₂ ≤ τ ^ 2 * (d : ℝ) ^ 3 * p / (2 : ℝ) ^ ((m : ℝ) - p)},
      (2 : ℝ) ^ m ≤ B := by
    intro m hm
    simp only [Set.mem_setOf_eq] at hm
    have hpos : 0 < (2 : ℝ) ^ ((m : ℝ) - p) := by positivity
    rw [le_div_iff₀ hpos] at hm
    have e : (2 : ℝ) ^ m = 2 ^ p * (2 : ℝ) ^ ((m : ℝ) - p) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]; ring_nf
    rw [e]; simp only [B]
    gcongr
    rw [le_div_iff₀ ha]; linarith
  by_cases hne : {m : ℕ | a₂ ≤ τ ^ 2 * (d : ℝ) ^ 3 * p / (2 : ℝ) ^ ((m : ℝ) - p)}.Nonempty
  · have hbdd : BddAbove {m : ℕ | a₂ ≤ τ ^ 2 * (d : ℝ) ^ 3 * p / (2 : ℝ) ^ ((m : ℝ) - p)} := by
      refine ⟨⌈B⌉₊, fun m hm => ?_⟩
      have h1 := hS m hm
      have h2 : (m : ℝ) < 2 ^ m := by exact_mod_cast Nat.lt_two_pow_self
      exact_mod_cast (h2.le.trans h1).trans (Nat.le_ceil B)
    exact hS _ (Nat.sSup_mem hne hbdd)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    unfold sec8M; rw [hne, csSup_empty]
    simpa using hB1

theorem Z8e_X_ge {lam τ : ℝ} (hd : 1 ≤ d) (hτ : 1 ≤ τ) (hl : 1 ≤ lam) :
    1 ≤ lam * (d : ℝ) ^ ((3 : ℝ) / 2) * τ := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have : (1 : ℝ) ≤ (d : ℝ) ^ ((3 : ℝ) / 2) := Real.one_le_rpow hd' (by norm_num)
  have := one_le_mul_of_one_le_of_one_le hl this
  exact one_le_mul_of_one_le_of_one_le this hτ

theorem Z8e_sq_X {lam τ : ℝ} (hd : 1 ≤ d) (hτ : 1 ≤ τ) (hl : 1 ≤ lam) :
    τ ^ 2 * (d : ℝ) ^ 3 ≤ (lam * (d : ℝ) ^ ((3 : ℝ) / 2) * τ) ^ 2 := by
  have e : ((d : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = (d : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h3 : 0 ≤ (d : ℝ) ^ 3 := by positivity
  have hl2 : 1 ≤ lam ^ 2 := one_le_pow₀ hl
  calc τ ^ 2 * (d : ℝ) ^ 3 ≤ lam ^ 2 * ((d : ℝ) ^ 3 * τ ^ 2) := by
        have := mul_le_mul_of_nonneg_right hl2 (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ 3 * τ ^ 2)
        linarith
    _ = _ := by rw [← e]; ring

/-- `2^N ≤ C X^8 n` for `N = M + K p`, `K = ⌊log₂ n⌋ / p + 1`. -/
theorem Z8e_two_N {v a₁ a₂ lam τ : ℝ} {n : ℕ} (hv : 1 / 2 ≤ v) (ha : 0 < a₁) (ha2 : 0 < a₂)
    (ha21 : a₂ ≤ 1) (hd : 1 ≤ d) (hτ : 1 ≤ τ) (hl : 1 ≤ lam) (hn : 1 ≤ n) :
    (2 : ℝ) ^ (sec8M a₂ τ d (sec8p v a₁ lam τ d) +
        (Nat.log 2 n / sec8p v a₁ lam τ d + 1) * sec8p v a₁ lam τ d) ≤
      (64 * (4 / a₁ + 1) ^ 2) ^ 3 / a₂ * (lam * (d : ℝ) ^ ((3 : ℝ) / 2) * τ) ^ 8 * n := by
  set p := sec8p v a₁ lam τ d
  set X := lam * (d : ℝ) ^ ((3 : ℝ) / 2) * τ
  set A := 64 * (4 / a₁ + 1) ^ 2
  have hp4 := (Z8e_p_bound hv ha hd hτ hl).1
  have h2p : (2 : ℝ) ^ p ≤ A * X ^ 2 := Z8e_two_p hv ha hd hτ hl
  have hM := Z8e_two_M (p := p) ha2 ha21 hd hτ (by omega)
  have hpp : (p : ℝ) ≤ 2 ^ p := by exact_mod_cast Nat.lt_two_pow_self.le
  have hsq := Z8e_sq_X hd hτ hl
  have hX := Z8e_X_ge hd hτ hl
  have hA : 0 ≤ A := by positivity
  have hK : (Nat.log 2 n / p + 1) * p ≤ Nat.log 2 n + p := by
    rw [add_mul, one_mul]; have := Nat.div_mul_le_self (Nat.log 2 n) p; omega
  have hn2 : (2 : ℝ) ^ Nat.log 2 n ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have h1 : (2 : ℝ) ^ ((Nat.log 2 n / p + 1) * p) ≤ n * (A * X ^ 2) := by
    calc (2 : ℝ) ^ ((Nat.log 2 n / p + 1) * p) ≤ 2 ^ (Nat.log 2 n + p) :=
          pow_le_pow_right₀ (by norm_num) hK
      _ = 2 ^ Nat.log 2 n * 2 ^ p := pow_add _ _ _
      _ ≤ n * (A * X ^ 2) := by gcongr
  have h2 : (2 : ℝ) ^ sec8M a₂ τ d p ≤ A * X ^ 2 * (X ^ 2 * (A * X ^ 2) / a₂) := by
    have h3 : τ ^ 2 * (d : ℝ) ^ 3 * p ≤ X ^ 2 * (A * X ^ 2) :=
      calc τ ^ 2 * (d : ℝ) ^ 3 * p ≤ X ^ 2 * 2 ^ p := by gcongr
        _ ≤ X ^ 2 * (A * X ^ 2) := by gcongr
    refine hM.trans ?_
    have h4 : τ ^ 2 * (d : ℝ) ^ 3 * p / a₂ ≤ X ^ 2 * (A * X ^ 2) / a₂ :=
      div_le_div_of_nonneg_right h3 ha2.le
    exact mul_le_mul h2p h4 (by positivity) (by positivity)
  rw [pow_add]
  calc (2 : ℝ) ^ sec8M a₂ τ d p * 2 ^ ((Nat.log 2 n / p + 1) * p)
      ≤ (A * X ^ 2 * (X ^ 2 * (A * X ^ 2) / a₂)) * (n * (A * X ^ 2)) := by gcongr
    _ = _ := by field_simp

/-- `N ≤ C X^β Lg n` from `2^N ≤ C X^8 n`. -/
theorem Z8e_N_le {N n : ℕ} {C X β : ℝ} (hC : 1 ≤ C) (hX : 1 ≤ X) (hn : 1 ≤ n) (hβ : 0 < β)
    (h : (2 : ℝ) ^ N ≤ C * X ^ 8 * n) :
    (N : ℝ) ≤ (Real.log C + 8 / β + 1) / Real.log 2 * X ^ β * Lg n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : (N : ℝ) * Real.log 2 ≤ Real.log C + 8 * Real.log X + Real.log n := by
    have := Real.log_le_log (by positivity) h
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow] at this
    push_cast at this; linarith
  have hlX : Real.log X ≤ X ^ β / β := Real.log_le_rpow_div (by linarith) hβ
  have hXb : 1 ≤ X ^ β := Real.one_le_rpow hX hβ.le
  have hLg : 1 ≤ Lg n := le_max_left _ _
  have hlogn : Real.log n ≤ Lg n := le_max_right _ _
  have hlC : 0 ≤ Real.log C := Real.log_nonneg hC
  have key : Real.log C + 8 * Real.log X + Real.log n ≤
      (Real.log C + 8 / β + 1) * (X ^ β * Lg n) := by
    have e1 : Real.log C ≤ Real.log C * (X ^ β * Lg n) :=
      le_mul_of_one_le_right hlC (one_le_mul_of_one_le_of_one_le hXb hLg)
    have e2 : 8 * Real.log X ≤ 8 / β * (X ^ β * Lg n) := by
      have : X ^ β ≤ X ^ β * Lg n := le_mul_of_one_le_right (by linarith) hLg
      calc 8 * Real.log X ≤ 8 * (X ^ β / β) := by linarith
        _ = 8 / β * X ^ β := by ring
        _ ≤ _ := by gcongr
    have e3 : Real.log n ≤ X ^ β * Lg n := hlogn.trans (le_mul_of_one_le_left (by linarith) hXb)
    nlinarith
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hl2]
  nlinarith

/-- `exp(u + w) ≤ (exp 2u + exp 2w)/2`. -/
theorem Z8e_exp_add (u w : ℝ) :
    Real.exp (u + w) ≤ Real.exp (2 * u) / 2 + Real.exp (2 * w) / 2 := by
  have h1 : Real.exp (2 * u) = Real.exp u ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  have h2 : Real.exp (2 * w) = Real.exp w ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [Real.exp_add, h1, h2]
  nlinarith [sq_nonneg (Real.exp u - Real.exp w)]

/-- the case `n = 0`. -/
theorem Z8e_n0 (c₃ c₄ : ℝ) (τ lam : ℝ) (F : Fin 0 → Measure (Vec d)) (hc₄ : 0 < c₄)
    (hX : 0 ≤ lam * (d : ℝ) ^ ((3 : ℝ) / 2) * τ) :
    ∃ μ : Measure ((Fin 0 → Vec d) × (Fin 0 → Vec d)), IsProbabilityMeasure μ ∧
      μ.map Prod.fst = Measure.pi F ∧ μ.map Prod.snd = Measure.pi (fun _ => stdGauss d) ∧
      ∫⁻ q, ENNReal.ofReal
          (Real.exp (c₃ * Delta q.1 q.2 / (lam * (d : ℝ) ^ 3 * τ ^ 2))) ∂μ ≤
        ENNReal.ofReal (Real.exp
          (c₄ * (lam * (d : ℝ) ^ ((3 : ℝ) / 2) * τ) ^ ((3 : ℝ) / 2 + α) * Lg (0 : ℕ))) := by
  let z : Fin 0 → Vec d := fun i => i.elim0
  refine ⟨Measure.dirac (z, z), inferInstance, ?_, ?_, ?_⟩
  · rw [Measure.map_dirac' measurable_fst, Measure.pi_of_empty F z]
  · rw [Measure.map_dirac' measurable_snd, Measure.pi_of_empty _ z]
  · have hD : ∀ q : (Fin 0 → Vec d) × (Fin 0 → Vec d), Delta q.1 q.2 = 0 := by
      intro q
      refine le_antisymm (Finset.sup'_le _ _ fun k _ => ?_) (Z8e_delta_nonneg _ _)
      simp [partialSumFin]
    simp only [hD, mul_zero, zero_div, Real.exp_zero, ENNReal.ofReal_one, lintegral_const,
      measure_univ, mul_one]
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal (Real.one_le_exp ?_)
    have : 0 ≤ Lg ((0 : ℕ) : ℝ) := le_trans zero_le_one (le_max_left _ _)
    exact mul_nonneg (mul_nonneg hc₄.le (Real.rpow_nonneg hX _)) this

/-! ## Theorem 1.5 -/

set_option maxHeartbeats 2000000 in
/-- **Theorem 1.5** (p. 44).

FAITHFULNESS NOTE: `1 ≤ d` added. -/
theorem _root_.Zaitsev.thm_1_5 :
    ∀ α : ℝ, 0 < α → ∃ c₃ c₄ : ℝ, 0 < c₃ ∧ 0 < c₄ ∧
      ∀ (d n : ℕ) (τ lam : ℝ) (F E : Fin n → Measure (Vec d)), 1 ≤ d → 1 ≤ τ → 1 ≤ lam →
        (∀ k, StdSummand d τ (F k)) →
        (∀ k, ClassA d τ (E k) ∧ SameMom123 (F k) (E k) ∧ ∀ᵐ x ∂(E k), ‖x‖ ≤ lam) →
        ∃ μ : Measure ((Fin n → Vec d) × (Fin n → Vec d)), IsProbabilityMeasure μ ∧
          μ.map Prod.fst = Measure.pi F ∧ μ.map Prod.snd = Measure.pi (fun _ => stdGauss d) ∧
          ∫⁻ q, ENNReal.ofReal
              (Real.exp (c₃ * Delta q.1 q.2 / (lam * (d : ℝ) ^ 3 * τ ^ 2))) ∂μ ≤
            ENNReal.ofReal (Real.exp
              (c₄ * (lam * (d : ℝ) ^ ((3 : ℝ) / 2) * τ) ^ ((3 : ℝ) / 2 + α) * Lg n)) := by
  have h214 : Imported.Lemma214 := Zaitsev.Z96.lemma214
  have h215 : Imported.Lemma215 := Zaitsev.Z96.lemma215
  intro α hα
  set α' := min α (1 / 5) with hα'def
  have hα'0 : 0 < α' := lt_min hα (by norm_num)
  have hα'1 : α' ≤ 1 / 5 := min_le_right _ _
  have hα'α : α' ≤ α := min_le_left _ _
  set v := 2 / (3 + α') with hvdef
  have hv1 : 5 / 8 ≤ v := by rw [hvdef, le_div_iff₀ (by linarith)]; linarith
  have hv2 : v < 2 / 3 := div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith)
  have hvh : 1 / 2 ≤ v := by linarith
  have hvinv : 1 / v = (3 + α') / 2 := by rw [hvdef, one_div_div]
  obtain ⟨H⟩ := Z6a_smoothH_nonempty
  obtain ⟨c₁₆, c₁₇, h16, h17, h64⟩ := Zaitsev.thm_6_4 H
  obtain ⟨ab, hab, h898⟩ := Zaitsev.eq_8_98_8_100 H v hv1 hv2
  set a₁ := min ab 1 with ha₁def
  have ha₁0 : 0 < a₁ := lt_min hab one_pos
  have ha₁1 : a₁ ≤ 1 := min_le_right _ _
  set a₂ := a₁ ^ 2 with ha₂def
  have ha₂0 : 0 < a₂ := by positivity
  have ha₂1 : a₂ ≤ a₁ := by rw [ha₂def, sq]; exact mul_le_of_le_one_left ha₁0.le ha₁1
  obtain ⟨a, ha, h8⟩ := h898 a₁ a₂ ha₁0 (min_le_left _ _) ha₂0 (ha₂1.trans (min_le_left _ _))
    le_rfl
  set C := (64 * (4 / a₁ + 1) ^ 2) ^ 3 / a₂ with hCdef
  have hC : 1 ≤ C := by
    have h1 : (1 : ℝ) ≤ 64 * (4 / a₁ + 1) ^ 2 := by
      have : (1 : ℝ) ≤ (4 / a₁ + 1) ^ 2 := one_le_pow₀ (by have := div_pos four_pos ha₁0; linarith)
      linarith
    rw [hCdef, le_div_iff₀ ha₂0]
    have := one_le_pow₀ (n := 3) h1
    nlinarith
  set β := α' / 2 with hβdef
  have hβ : 0 < β := by positivity
  set Cn := (Real.log C + 8 / β + 1) / Real.log 2 with hCndef
  have hCn : 0 < Cn := by
    have := Real.log_nonneg hC
    have : 0 < 8 / β := by positivity
    exact div_pos (by linarith) (Real.log_pos (by norm_num))
  refine ⟨min (a₁ ^ 2 / 512) c₁₆ / 2, (a + 3 * c₁₇) * Cn, by positivity, by positivity, ?_⟩
  intro d n τ lam F E hd hτ hl hF hE
  have hX := Z8e_X_ge hd hτ hl
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Z8e_n0 (α := α) _ _ τ lam F (by positivity) (by linarith)
  -- extended families
  let F' : ℕ → Measure (Vec d) := fun k => F ⟨min k (n - 1), by omega⟩
  let E' : ℕ → Measure (Vec d) := fun k => E ⟨min k (n - 1), by omega⟩
  have hF'p : ∀ k, IsProbabilityMeasure (F' k) := fun k => (hF _).1.2.1
  have hE'p : ∀ k, IsProbabilityMeasure (E' k) := fun k => (hE _).1.2.1
  have hHyp : Sec8Hyp d τ lam F' E' :=
    ⟨hd, hτ, hl, fun k => ⟨hF _, (hE _).1, (hE _).2.1, (hE _).2.2⟩⟩
  have hstdE : ∀ k, StdSummand d τ (E' k) := fun k => Z7_std_E (hF _) ⟨(hE _).1, (hE _).2.1⟩
  -- parameters
  set p := sec8p v a₁ lam τ d with hpdef
  have hp4 : 4 ≤ p := (Z8e_p_bound hvh ha₁0 hd hτ hl).1
  set M := sec8M a₂ τ d p with hMdef
  set K := Nat.log 2 n / p + 1 with hKdef
  obtain ⟨N, hNdef⟩ : ∃ N' : ℕ, N' = M + K * p := ⟨_, rfl⟩
  have hKp : Nat.log 2 n < K * p := by
    rw [hKdef, add_mul, one_mul]; exact Nat.lt_div_mul_add (by omega)
  have hN1 : 1 ≤ N := by
    have : p ≤ K * p := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    omega
  have hnN : n ≤ 2 ^ N :=
    ((Nat.lt_pow_succ_log_self (by norm_num) n).le.trans
      (Nat.pow_le_pow_right (by norm_num) (show Nat.log 2 n + 1 ≤ N by omega)))
  -- conditional d.f. systems
  let src : ℕ → ℕ → Measure (Vec d) := fun l k => Psi H (E' (k * 2 ^ (l * p)))
  let tgt : ℕ → ℕ → Measure (Vec d) := fun l k =>
    if l < K ∧ k % 2 ^ p = 0 then Psi H (E' (k * 2 ^ (l * p))) else F' (k * 2 ^ (l * p))
  have hsrcP : ∀ l, IsProbabilityMeasure (piLaws (N - l * p) (src l)) := fun l => by
    unfold piLaws; infer_instance
  have htgtP : ∀ l, IsProbabilityMeasure (piLaws (N - l * p) (tgt l)) := fun l => by
    have : ∀ k, IsProbabilityMeasure (tgt l k) := fun k => by
      simp only [tgt]; split_ifs <;> infer_instance
    unfold piLaws; infer_instance
  let D : S8Data d :=
    ⟨fun l => Classical.choose (@Z8d_cdfSystem_exists d (N - l * p) _ (hsrcP l)),
     fun l => Classical.choose (@Z8d_cdfSystem_exists d (N - l * p) _ (htgtP l)), N, p, K⟩
  have hV : D.Valid H F' E' := fun l _ =>
    ⟨Classical.choose_spec (@Z8d_cdfSystem_exists d (N - l * p) _ (hsrcP l)),
     Classical.choose_spec (@Z8d_cdfSystem_exists d (N - l * p) _ (htgtP l))⟩
  obtain ⟨hDm, hDlaw⟩ := Z8a_main H K D F' E' rfl (show 1 ≤ p by omega)
    (show K * p ≤ N by omega) hF'p hE'p hV
  haveI : IsProbabilityMeasure (piLaws N fun k => Psi H (E' k)) := by
    unfold piLaws; infer_instance
  haveI hGP : IsProbabilityMeasure (piLaws N fun _ => stdGauss d) := by
    unfold piLaws; infer_instance
  obtain ⟨SF, hSF⟩ := Z8d_cdfSystem_exists N (piLaws N fun k => Psi H (E' k))
  obtain ⟨SG, hSG⟩ := Z8d_cdfSystem_exists N (piLaws N fun _ => stdGauss d)
  set T := schemeMap SG SF N with hTdef
  have hTm : Measurable T := Z8a_measurable_schemeMap (ZQ_good_of hSG) (ZQ_good_of hSF)
  have hTlaw : (piLaws N fun _ => stdGauss d).map T = piLaws N fun k => Psi H (E' k) :=
    Zaitsev.claim_5_0 d N (fun k => Psi H (E' k)) (fun _ => stdGauss d)
      (fun k => inferInstance) (fun _ => inferInstance) (fun _ => Z6c_stdGauss_ac d) SF SG hSF hSG
  -- the coupling
  set G := piLaws N fun _ => stdGauss d with hGdef
  let r := Z8e_r (d := d) hnN
  have hr : Measurable r := Z8e_measurable_r hnN
  let Φ : (Fin (2 ^ N) → Vec d) → (Fin n → Vec d) × (Fin n → Vec d) :=
    fun y => (r (D.map (T y)), r y)
  have hDm' : Measurable (fun z : Fin (2 ^ N) → Vec d => D.map z) := hDm
  have hΦ : Measurable Φ := (hr.comp (hDm'.comp hTm)).prodMk hr
  have hι : Function.Injective (fun i : Fin n => (⟨i, lt_of_lt_of_le i.2 hnN⟩ : Fin (2 ^ N))) := by
    intro i j h; ext; simpa using congrArg Fin.val h
  refine ⟨G.map Φ, inferInstance, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hΦ]
    have e : Prod.fst ∘ Φ = r ∘ (fun z => D.map z) ∘ T := rfl
    rw [e, ← Measure.map_map hr (hDm'.comp hTm), ← Measure.map_map hDm' hTm, hTlaw]
    have e2 : (piLaws N fun k => Psi H (E' k)).map (fun z => D.map z) = piLaws N F' := hDlaw
    rw [e2]
    unfold piLaws
    refine Eq.trans (Z8e_pi_restrict (fun k : Fin (2 ^ N) => F' k) _ hι) ?_
    congr 1; funext i
    show F ⟨min (i : ℕ) (n - 1), _⟩ = F i
    congr 1; ext; simp; omega
  · rw [Measure.map_map measurable_snd hΦ]
    have e : Prod.snd ∘ Φ = r := rfl
    rw [e, hGdef]; unfold piLaws
    exact Z8e_pi_restrict (fun _ : Fin (2 ^ N) => stdGauss d) _ hι
  · have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hd32 : (1 : ℝ) ≤ (d : ℝ) ^ ((3 : ℝ) / 2) := Real.one_le_rpow hd' (by norm_num)
    have hd3 : (d : ℝ) ^ ((3 : ℝ) / 2) ≤ (d : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hd' (by norm_num)
    have hdt : (d : ℝ) ^ ((3 : ℝ) / 2) * τ ≤ lam * (d : ℝ) ^ 3 * τ ^ 2 := by
      have h1 : τ ≤ τ ^ 2 := by nlinarith
      have h2 : (1 : ℝ) ≤ (d : ℝ) ^ 3 := one_le_pow₀ hd'
      have h3 : (d : ℝ) ^ ((3 : ℝ) / 2) * τ ≤ (d : ℝ) ^ 3 * τ ^ 2 :=
        mul_le_mul hd3 h1 (by linarith) (by linarith)
      have h4 : (d : ℝ) ^ 3 * τ ^ 2 ≤ lam * ((d : ℝ) ^ 3 * τ ^ 2) :=
        le_mul_of_one_le_left (by positivity) hl
      linarith
    have hL : 0 < lam * (d : ℝ) ^ 3 * τ ^ 2 := by positivity
    have hdtp : 0 < (d : ℝ) ^ ((3 : ℝ) / 2) * τ := by positivity
    set c₃ := min (a₁ ^ 2 / 512) c₁₆ / 2 with hc₃def
    have hc₃ : 0 ≤ c₃ := by positivity
    have h2c1 : 2 * c₃ ≤ a₁ ^ 2 / 512 := by rw [hc₃def]; linarith [min_le_left (a₁ ^ 2 / 512) c₁₆]
    have h2c2 : 2 * c₃ ≤ c₁₆ := by rw [hc₃def]; linarith [min_le_right (a₁ ^ 2 / 512) c₁₆]
    let f : (Fin (2 ^ N) → Vec d) → ENNReal := fun z => ENNReal.ofReal (Real.exp
      (a₁ ^ 2 / (512 * lam * (d : ℝ) ^ 3 * τ ^ 2) * Delta (D.map z) z))
    let g : (Fin (2 ^ N) → Vec d) → ENNReal := fun y => ENNReal.ofReal (Real.exp
      (c₁₆ * Delta (T y) y / ((d : ℝ) ^ ((3 : ℝ) / 2) * τ)))
    have hf : Measurable f := Z8e_meas_exp (m := 2 ^ N) (fun z => D.map z) hDm' _
    have hpt : ∀ y, ENNReal.ofReal (Real.exp (c₃ * Delta (r (D.map (T y))) (r y) /
        (lam * (d : ℝ) ^ 3 * τ ^ 2))) ≤ 2⁻¹ * f (T y) + 2⁻¹ * g y := by
      intro y
      have h1a := Z8e_delta_tri (r (D.map (T y))) (r (T y)) (r y)
      have h1b : Delta (r (D.map (T y))) (r (T y)) ≤ Delta (D.map (T y)) (T y) :=
        Z8e_delta_r hnN (D.map (T y)) (T y)
      have h1c : Delta (r (T y)) (r y) ≤ Delta (T y) y := Z8e_delta_r hnN (T y) y
      have h1 : Delta (r (D.map (T y))) (r y) ≤ Delta (D.map (T y)) (T y) + Delta (T y) y := by
        linarith
      set Δ₁ := Delta (D.map (T y)) (T y)
      set Δ₂ := Delta (T y) y
      have hΔ₁ : 0 ≤ Δ₁ := Z8e_delta_nonneg _ _
      have hΔ₂ : 0 ≤ Δ₂ := Z8e_delta_nonneg _ _
      set L := lam * (d : ℝ) ^ 3 * τ ^ 2 with hLdef
      have hu : 2 * (c₃ * Δ₁ / L) ≤ a₁ ^ 2 / (512 * lam * (d : ℝ) ^ 3 * τ ^ 2) * Δ₁ := by
        have e : a₁ ^ 2 / (512 * lam * (d : ℝ) ^ 3 * τ ^ 2) * Δ₁ = (a₁ ^ 2 / 512) * Δ₁ / L := by
          rw [hLdef]; field_simp
        rw [e, show 2 * (c₃ * Δ₁ / L) = (2 * c₃) * Δ₁ / L by ring]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h2c1 hΔ₁) hL.le
      have hw : 2 * (c₃ * Δ₂ / L) ≤ c₁₆ * Δ₂ / ((d : ℝ) ^ ((3 : ℝ) / 2) * τ) := by
        rw [show 2 * (c₃ * Δ₂ / L) = (2 * c₃) * Δ₂ / L by ring]
        calc (2 * c₃) * Δ₂ / L ≤ c₁₆ * Δ₂ / L :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h2c2 hΔ₂) hL.le
          _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hdtp hdt
      have hE2 := Z8e_exp_add (c₃ * Δ₁ / L) (c₃ * Δ₂ / L)
      calc ENNReal.ofReal (Real.exp (c₃ * Delta (r (D.map (T y))) (r y) / L))
          ≤ ENNReal.ofReal (Real.exp (c₃ * Δ₁ / L + c₃ * Δ₂ / L)) := by
            refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
            rw [← add_div, ← mul_add]
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hc₃) hL.le
        _ ≤ ENNReal.ofReal (Real.exp (a₁ ^ 2 / (512 * lam * (d : ℝ) ^ 3 * τ ^ 2) * Δ₁) / 2 +
              Real.exp (c₁₆ * Δ₂ / ((d : ℝ) ^ ((3 : ℝ) / 2) * τ)) / 2) := by
            refine ENNReal.ofReal_le_ofReal (hE2.trans (add_le_add ?_ ?_))
            · exact div_le_div_of_nonneg_right (Real.exp_le_exp.2 hu) two_pos.le
            · exact div_le_div_of_nonneg_right (Real.exp_le_exp.2 hw) two_pos.le
        _ = 2⁻¹ * f (T y) + 2⁻¹ * g y := by
            rw [ENNReal.ofReal_add (by positivity) (by positivity),
              ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_div_of_pos two_pos,
              ENNReal.ofReal_ofNat, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
    -- the two exponential moments
    have hb1 : ∫⁻ z, f z ∂(piLaws N fun k => Psi H (E' k)) ≤
        ENNReal.ofReal (Real.exp (a * N * (lam * (d : ℝ) ^ ((3 : ℝ) / 2) * τ) ^ (1 / v))) :=
      (h8 d τ lam F' E' hHyp D rfl hV).1 hNdef
    have hb2 : ∫⁻ y, g y ∂G ≤ ENNReal.ofReal (Real.exp (c₁₇ * N * Lg d)) :=
      h64 d N τ E' hd hN1 hτ hstdE SF SG hSF hSG
    -- arithmetic
    set X := lam * (d : ℝ) ^ ((3 : ℝ) / 2) * τ with hXdef
    have hXp : 0 < X := by linarith
    have hNle : (N : ℝ) ≤ Cn * X ^ β * Lg n :=
      Z8e_N_le hC hX hn hβ (by rw [hNdef]; exact Z8e_two_N hvh ha₁0 ha₂0 (ha₂1.trans ha₁1) hd hτ hl hn)
    have hLgn : 1 ≤ Lg n := le_max_left _ _
    have hXβ : 0 ≤ X ^ β := by positivity
    have hY : 0 ≤ X ^ ((3 : ℝ) / 2 + α) * Lg n := by positivity
    have E1 : a * N * X ^ (1 / v) ≤ a * Cn * (X ^ ((3 : ℝ) / 2 + α) * Lg n) := by
      have hp : X ^ β * X ^ (1 / v) ≤ X ^ ((3 : ℝ) / 2 + α) := by
        rw [← Real.rpow_add hXp]
        exact Real.rpow_le_rpow_of_exponent_le hX (by rw [hvinv, hβdef]; linarith)
      calc a * N * X ^ (1 / v) ≤ a * (Cn * X ^ β * Lg n) * X ^ (1 / v) := by gcongr
        _ = a * Cn * ((X ^ β * X ^ (1 / v)) * Lg n) := by ring
        _ ≤ _ := by gcongr
    have E2 : c₁₇ * N * Lg d ≤ 3 * c₁₇ * Cn * (X ^ ((3 : ℝ) / 2 + α) * Lg n) := by
      have hdX : (d : ℝ) ≤ X := by
        have : (d : ℝ) ≤ (d : ℝ) ^ ((3 : ℝ) / 2) := by
          conv_lhs => rw [← Real.rpow_one (d : ℝ)]
          exact Real.rpow_le_rpow_of_exponent_le hd' (by norm_num)
        have h' : (d : ℝ) ^ ((3 : ℝ) / 2) ≤ X := by
          rw [hXdef]
          have := le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ ((3 : ℝ) / 2)) hl
          nlinarith
        linarith
      have hLgd : Lg d ≤ 3 * X ^ ((1 : ℝ) / 2) := by
        have h1 : Real.log d ≤ Real.log X := Real.log_le_log (by linarith) hdX
        have h2 : Real.log X ≤ X ^ ((1 : ℝ) / 2) / (1 / 2) := Real.log_le_rpow_div hXp.le (by norm_num)
        have h3 : 1 ≤ X ^ ((1 : ℝ) / 2) := Real.one_le_rpow hX (by norm_num)
        unfold Lg; refine max_le (by linarith) (by linarith)
      have hp : X ^ β * X ^ ((1 : ℝ) / 2) ≤ X ^ ((3 : ℝ) / 2 + α) := by
        rw [← Real.rpow_add hXp]
        exact Real.rpow_le_rpow_of_exponent_le hX (by rw [hβdef]; linarith)
      have hLgd0 : 0 ≤ Lg d := le_trans zero_le_one (le_max_left _ _)
      calc c₁₇ * N * Lg d ≤ c₁₇ * (Cn * X ^ β * Lg n) * (3 * X ^ ((1 : ℝ) / 2)) := by gcongr
        _ = 3 * c₁₇ * Cn * ((X ^ β * X ^ ((1 : ℝ) / 2)) * Lg n) := by ring
        _ ≤ _ := by gcongr
    have hT : (a + 3 * c₁₇) * Cn * X ^ ((3 : ℝ) / 2 + α) * Lg n =
        a * Cn * (X ^ ((3 : ℝ) / 2 + α) * Lg n) +
          3 * c₁₇ * Cn * (X ^ ((3 : ℝ) / 2 + α) * Lg n) := by ring
    have hA0 : 0 ≤ a * Cn * (X ^ ((3 : ℝ) / 2 + α) * Lg n) := by positivity
    have hB0 : 0 ≤ 3 * c₁₇ * Cn * (X ^ ((3 : ℝ) / 2 + α) * Lg n) := by positivity
    have hb1' : ∫⁻ z, f z ∂(piLaws N fun k => Psi H (E' k)) ≤
        ENNReal.ofReal (Real.exp ((a + 3 * c₁₇) * Cn * X ^ ((3 : ℝ) / 2 + α) * Lg n)) :=
      hb1.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by rw [hT]; linarith)))
    have hb2' : ∫⁻ y, g y ∂G ≤
        ENNReal.ofReal (Real.exp ((a + 3 * c₁₇) * Cn * X ^ ((3 : ℝ) / 2 + α) * Lg n)) :=
      hb2.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by rw [hT]; linarith)))
    calc ∫⁻ q, ENNReal.ofReal (Real.exp (c₃ * Delta q.1 q.2 / (lam * (d : ℝ) ^ 3 * τ ^ 2)))
          ∂(G.map Φ)
        ≤ ∫⁻ y, ENNReal.ofReal (Real.exp (c₃ * Delta (r (D.map (T y))) (r y) /
            (lam * (d : ℝ) ^ 3 * τ ^ 2))) ∂G := lintegral_map_le _ hΦ.aemeasurable
      _ ≤ ∫⁻ y, (2⁻¹ * f (T y) + 2⁻¹ * g y) ∂G := lintegral_mono hpt
      _ = 2⁻¹ * ∫⁻ z, f z ∂(piLaws N fun k => Psi H (E' k)) + 2⁻¹ * ∫⁻ y, g y ∂G := by
          have hm : Measurable fun y => 2⁻¹ * f (T y) := (hf.comp hTm).const_mul _
          rw [lintegral_add_left hm, lintegral_const_mul (2⁻¹) (f := fun y => f (T y)) (hf.comp hTm),
            lintegral_const_mul' _ _ (by simp), ← hTlaw, lintegral_map hf hTm]
      _ ≤ 2⁻¹ * ENNReal.ofReal (Real.exp ((a + 3 * c₁₇) * Cn * X ^ ((3 : ℝ) / 2 + α) * Lg n)) +
          2⁻¹ * ENNReal.ofReal (Real.exp ((a + 3 * c₁₇) * Cn * X ^ ((3 : ℝ) / 2 + α) * Lg n)) := by
          gcongr
      _ = _ := by rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]

end Zaitsev.Proved
