import Zaitsev.Proofs.Sec8a

/-!
# Zaitsev (1998), Section 8, part b: Lemma 8.1 (conditional on Lemma 7.2)

* index arithmetic and block splitting (`Z8b_split`, `Z8b_count`, …);
* the deterministic core of (8.40) (`Z8b_core`);
* measurability of the random indices and the independence argument for (8.41);
* `lemma_8_1_of_lemma_7_2`.

Helper lemmas are prefixed `Z8b_`.  See `Sec8_plan.md`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

namespace Zaitsev.Proved

variable {d : ℕ}

/-! ## Index arithmetic -/

theorem Z8b_blockSum_succ (x : ℕ → Vec d) (t k : ℕ) :
    blockSum x (t + 1) k = blockSum x t (2 * k) + blockSum x t (2 * k + 1) := by
  unfold blockSum
  rw [Finset.sum_Ico_consecutive _ (Nat.mul_le_mul_right _ (by omega))
    (Nat.mul_le_mul_right _ (by omega))]
  congr 1 <;> ring

theorem Z8b_lIdx_succ (t j : ℕ) : lIdx t j = 2 * lIdx (t + 1) j + lIdx t j % 2 := by
  unfold lIdx
  rw [pow_succ, ← Nat.div_div_eq_div_mul]
  exact (Nat.div_add_mod _ 2).symm

/-- (8.49): `U^{(t)} = (U^{(t+1)} ± Ũ^{(t+1)})/2`, with a sign independent of the sequence. -/
theorem Z8b_split (x : ℕ → Vec d) (t j : ℕ) :
    blockSum x t (lIdx t j) = (1 / 2 : ℝ) • (blockSum x (t + 1) (lIdx (t + 1) j) +
      (if lIdx t j % 2 = 0 then (1 : ℝ) else -1) • blockDiff x (t + 1) (lIdx (t + 1) j)) := by
  have h := Z8b_lIdx_succ t j
  rw [Z8b_blockSum_succ]
  unfold blockDiff
  simp only [Nat.add_sub_cancel]
  rcases Nat.mod_two_eq_zero_or_one (lIdx t j) with h2 | h2
  · rw [if_pos h2]; rw [h2, add_zero] at h; rw [h]; module
  · rw [if_neg (by omega)]; rw [h2] at h; rw [h]; module

theorem Z8b_lIdx_lt {N n j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ 2 ^ N) (hn : n ≤ N) :
    lIdx n j < 2 ^ (N - n) := by
  unfold lIdx
  rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hn]
  omega

theorem Z8b_kIdx_eq (s j : ℕ) (hj : 1 ≤ j) : S8Data.kIdx s j = (j - 1) / 2 ^ s + 1 := by
  unfold S8Data.kIdx
  rw [show j + 2 ^ s - 1 = (j - 1) + 1 * 2 ^ s by omega, Nat.add_mul_div_right _ _ (by positivity)]

theorem Z8b_kIdx_ge (s j : ℕ) (hj : 1 ≤ j) : j ≤ S8Data.kIdx s j * 2 ^ s := by
  rw [Z8b_kIdx_eq s j hj, add_mul, one_mul]
  have := Nat.lt_div_mul_add (a := j - 1) (b := 2 ^ s) (by positivity)
  omega

theorem Z8b_kIdx_lt (s j : ℕ) (hj : 1 ≤ j) : S8Data.kIdx s j * 2 ^ s < j + 2 ^ s := by
  rw [Z8b_kIdx_eq s j hj, add_mul, one_mul]
  have := Nat.div_mul_le_self (j - 1) (2 ^ s)
  omega

theorem Z8b_kIdx_le {N s j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ 2 ^ N) (hs : s ≤ N) :
    S8Data.kIdx s j * 2 ^ s ≤ 2 ^ N := by
  rw [Z8b_kIdx_eq s j hj1]
  have h1 : (j - 1) / 2 ^ s < 2 ^ (N - s) := Z8b_lIdx_lt hj1 hj hs
  calc ((j - 1) / 2 ^ s + 1) * 2 ^ s ≤ 2 ^ (N - s) * 2 ^ s := Nat.mul_le_mul_right _ h1
    _ = 2 ^ N := by rw [← pow_add, Nat.sub_add_cancel hs]

theorem Z8b_div_split (a p s : ℕ) (hps : p ≤ s) :
    a / 2 ^ p = a / 2 ^ s * 2 ^ (s - p) + a % 2 ^ s / 2 ^ p ∧
      a % 2 ^ s / 2 ^ p < 2 ^ (s - p) := by
  have hs : (2 : ℕ) ^ s = 2 ^ p * 2 ^ (s - p) := by rw [← pow_add, Nat.add_sub_cancel' hps]
  constructor
  · conv_lhs => rw [← Nat.div_add_mod a (2 ^ s)]
    rw [hs, mul_assoc, Nat.mul_add_div (by positivity), mul_comm]
  · rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm, ← hs]
    exact Nat.mod_lt _ (by positivity)

/-- (8.25), second half: `i ≤ k_s 2^{s-p} < i + 2^{s-p}`. -/
theorem Z8b_kIdx_iIdx (D : S8Data d) {s j : ℕ} (hj : 1 ≤ j) (hps : D.p ≤ s) :
    D.iIdx j ≤ S8Data.kIdx s j * 2 ^ (s - D.p) ∧
      S8Data.kIdx s j * 2 ^ (s - D.p) < D.iIdx j + 2 ^ (s - D.p) := by
  obtain ⟨h1, h2⟩ := Z8b_div_split (j - 1) D.p s hps
  rw [Z8b_kIdx_eq s j hj]
  unfold S8Data.iIdx
  rw [add_mul, one_mul]
  generalize (j - 1) / 2 ^ s * 2 ^ (s - D.p) = P at *
  generalize (j - 1) % 2 ^ s / 2 ^ D.p = R at *
  generalize (j - 1) / 2 ^ D.p = X at *
  omega

theorem Z8b_kIdx_le' (D : S8Data d) {N s j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ 2 ^ N) (hs : s ≤ N)
    (hps : D.p ≤ s) : S8Data.kIdx s j * 2 ^ (s - D.p) ≤ 2 ^ (N - D.p) := by
  have h := Z8b_kIdx_le hj1 hj hs
  have e1 : (2 : ℕ) ^ s = 2 ^ (s - D.p) * 2 ^ D.p := by rw [← pow_add, Nat.sub_add_cancel hps]
  have e2 : (2 : ℕ) ^ N = 2 ^ (N - D.p) * 2 ^ D.p := by
    rw [← pow_add, Nat.sub_add_cancel (hps.trans hs)]
  rw [e1, e2, ← mul_assoc] at h
  exact Nat.le_of_mul_le_mul_right h (by positivity)

theorem Z8b_iIdx_le (D : S8Data d) {N j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ 2 ^ N) (hp : D.p ≤ N) :
    D.iIdx j ≤ 2 ^ (N - D.p) := by
  unfold S8Data.iIdx
  have := Z8b_lIdx_lt hj1 hj hp
  unfold lIdx at this
  omega

theorem Z8b_lIdx_iIdx (D : S8Data d) {n j : ℕ} (hj : 1 ≤ j) (hpn : D.p ≤ n) :
    lIdx (n - D.p) (D.iIdx j) = lIdx n j := by
  unfold lIdx S8Data.iIdx
  rw [Nat.add_sub_cancel, Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_cancel' hpn]

/-- counting block starts: `Σ_{r<j} g r = Σ_{k<i(j)} g(k 2^p)` when `g` vanishes off block
starts. -/
theorem Z8b_count (q : ℕ) (hq : 0 < q) (g : ℕ → Vec d) (hg : ∀ r, ¬ q ∣ r → g r = 0) (a : ℕ) :
    ∑ r ∈ Finset.range (a + 1), g r = ∑ k ∈ Finset.range (a / q + 1), g (k * q) := by
  induction a with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.zero_div, zero_mul]
  | succ a ih =>
    rw [Finset.sum_range_succ, ih, Nat.succ_div]
    by_cases h : q ∣ a + 1
    · rw [if_pos h, Finset.sum_range_succ (n := a / q + 1)]
      congr 2
      obtain ⟨c, hc⟩ := h
      have : a / q + 1 = c := by
        have h1 : (a + 1) / q = a / q + 1 := by rw [Nat.succ_div, if_pos ⟨c, hc⟩]
        rw [← h1, hc, Nat.mul_div_cancel_left _ hq]
      rw [this, hc, mul_comm]
    · rw [if_neg h, hg _ h, add_zero, add_zero]

/-! ## Norm bounds for sums -/

theorem Z8b_norm_Ico (x : ℕ → Vec d) (C : ℝ) (a b : ℕ)
    (hx : ∀ i, a ≤ i → i < b → ‖x i‖ ≤ C) : ‖∑ i ∈ Finset.Ico a b, x i‖ ≤ C * ((b - a : ℕ) : ℝ) := by
  calc _ ≤ ∑ i ∈ Finset.Ico a b, ‖x i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.Ico a b, C :=
        Finset.sum_le_sum fun i hi => by rw [Finset.mem_Ico] at hi; exact hx i hi.1 hi.2
    _ = C * ((b - a : ℕ) : ℝ) := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_comm]

theorem Z8b_norm_ps (x : ℕ → Vec d) (C : ℝ) {a b : ℕ} (hab : a ≤ b) (hx : ∀ i < b, ‖x i‖ ≤ C) :
    ‖partialSum x b - partialSum x a‖ ≤ C * ((b - a : ℕ) : ℝ) := by
  unfold partialSum
  rw [← Finset.sum_Ico_eq_sub _ hab]
  exact Z8b_norm_Ico x C a b fun i _ hi => hx i hi

theorem Z8b_norm_block (x : ℕ → Vec d) (C : ℝ) (n l : ℕ) (hx : ∀ i < (l + 1) * 2 ^ n, ‖x i‖ ≤ C) :
    ‖blockSum x n l‖ ≤ C * 2 ^ n := by
  unfold blockSum
  have h := Z8b_norm_Ico x C (l * 2 ^ n) ((l + 1) * 2 ^ n) fun i _ hi => hx i hi
  rwa [show (l + 1) * 2 ^ n - l * 2 ^ n = 2 ^ n by rw [add_mul, one_mul, Nat.add_sub_cancel_left],
    Nat.cast_pow, Nat.cast_ofNat] at h

/-! ## (8.30) -/

theorem Z8b_830 (D : S8Data d) (y : ℕ → Vec d) {j : ℕ} (hj : 1 ≤ j) :
    D.deltaN y j ≤ ‖partialSum y j - partialSum (D.Zlev y 0) j‖ + D.deltaNp y j := by
  have hg : partialSum (D.Xt y) j - partialSum (D.Zlev y 0) j =
      partialSum (D.Xstar y) (D.iIdx j) - partialSum (D.Ystar y) (D.iIdx j) := by
    unfold partialSum
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    obtain ⟨a, rfl⟩ : ∃ a, j = a + 1 := ⟨j - 1, by omega⟩
    have := Z8b_count (2 ^ D.p) (by positivity) (fun r => D.Xt y r - D.Zlev y 0 r)
      (fun r hr => by
        rw [sub_eq_zero]; unfold S8Data.Xt; rw [Z8a_level_zero D (Or.inr hr)]; simp) a
    rw [this]
    simp only [S8Data.iIdx, Nat.add_sub_cancel, S8Data.Xstar, S8Data.Ystar]
  unfold S8Data.deltaN S8Data.deltaNp
  calc ‖partialSum y j - partialSum (D.Xt y) j‖ =
        ‖(partialSum y j - partialSum (D.Zlev y 0) j) -
          (partialSum (D.Xt y) j - partialSum (D.Zlev y 0) j)‖ := by congr 1; abel
    _ ≤ _ := norm_sub_le _ _
    _ = _ := by rw [hg, norm_sub_rev (partialSum (D.Xstar y) _)]

/-! ## Real-number lemmas -/

theorem Z8b_rp_le {a b : ℝ} (h : a ≤ b) : (2 : ℝ) ^ a ≤ 2 ^ b :=
  Real.rpow_le_rpow_of_exponent_le one_le_two h

theorem Z8b_rp_add (a b : ℝ) : (2 : ℝ) ^ a * 2 ^ b = 2 ^ (a + b) :=
  (Real.rpow_add two_pos a b).symm

theorem Z8b_rp_pow (a : ℝ) (k : ℕ) : ((2 : ℝ) ^ a) ^ k = 2 ^ (k * a) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm]

theorem Z8b_pow_rp (n : ℕ) : (2 : ℝ) ^ n = (2 : ℝ) ^ (n : ℝ) := (Real.rpow_natCast 2 n).symm

theorem Z8b_dt_sq (P : S8Par) (d : ℕ) :
    S8Data.dt P d ^ 2 = P.τ ^ 2 * (d : ℝ) ^ 3 := by
  unfold S8Data.dt
  rw [mul_pow, ← Real.rpow_natCast ((d : ℝ) ^ ((3 : ℝ) / 2)), ← Real.rpow_mul (Nat.cast_nonneg d)]
  norm_num
  ring

/-- the algebraic core of the application of Lemma 7.2 in (8.54), (8.58). -/
theorem Z8b_alg (c a₁ dt dd A G H h k Q : ℝ) (hc : 0 ≤ c) (ha : 0 < a₁) (hdt : 0 < dt)
    (hdd : 1 ≤ dd) (hH : 0 < H) (hh : 0 < h) (hk : 0 ≤ k)
    (hQ : Q ≤ (6 * a₁ * G / dt) ^ 3) (hAH : A ^ 3 = H * h) (hGH : G ^ 3 * k = H * h)
    (hdA : dt ≤ a₁ * A) (hca : 217 * c * a₁ ^ 2 ≤ 1) :
    c * (dt ^ 2 / dd) / h * (1 + k * Q) ≤ a₁ * H / (dt * dd) := by
  have hdd0 : 0 < dd := by linarith
  have t1 : dt ^ 3 ≤ a₁ ^ 3 * (H * h) := by
    rw [← hAH, ← mul_pow]; exact pow_le_pow_left₀ hdt.le hdA 3
  have t2 : k * Q ≤ 216 * a₁ ^ 3 * (H * h) / dt ^ 3 := by
    calc k * Q ≤ k * (6 * a₁ * G / dt) ^ 3 := mul_le_mul_of_nonneg_left hQ hk
      _ = 216 * a₁ ^ 3 * (G ^ 3 * k) / dt ^ 3 := by field_simp; ring
      _ = _ := by rw [hGH]
  have hX : 0 ≤ c * (dt ^ 2 / dd) / h := by positivity
  calc c * (dt ^ 2 / dd) / h * (1 + k * Q)
      ≤ c * (dt ^ 2 / dd) / h * (1 + 216 * a₁ ^ 3 * (H * h) / dt ^ 3) := by gcongr
    _ = c * dt ^ 3 / (dt * dd * h) + 216 * c * a₁ ^ 3 * H / (dt * dd) := by
        field_simp
    _ ≤ c * (a₁ ^ 3 * (H * h)) / (dt * dd * h) + 216 * c * a₁ ^ 3 * H / (dt * dd) := by gcongr
    _ = (217 * c * a₁ ^ 2) * (a₁ * H / (dt * dd)) := by field_simp; ring
    _ ≤ 1 * (a₁ * H / (dt * dd)) := by gcongr
    _ = _ := one_mul _

/-- the downward induction (8.58)–(8.60), abstractly. -/
theorem Z8b_down (a b E : ℕ → ℝ) (m N : ℕ) (htop : a N ≤ 2 * E N)
    (hE0 : ∀ n, 0 ≤ E n) (hE : ∀ t, m ≤ t → t < N → E (t + 1) ≤ E t)
    (hsplit : ∀ t, m ≤ t → t < N → a t ≤ (a (t + 1) + b (t + 1)) / 2)
    (hstep : ∀ n, m < n → n ≤ N → a n ≤ 2 * E n → b n ≤ E n + a n / 8) :
    ∀ n, m ≤ n → n ≤ N → a n ≤ 2 * E n := by
  suffices h : ∀ k, k ≤ N - m → a (N - k) ≤ 2 * E (N - k) by
    intro n hmn hnN
    have := h (N - n) (by omega)
    rwa [Nat.sub_sub_self hnN] at this
  intro k
  induction k with
  | zero => intro _; simpa using htop
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have e : N - k = N - (k + 1) + 1 := by omega
    rw [e] at h1
    have h2 := hstep _ (by omega) (by omega) h1
    have h3 := hsplit (N - (k + 1)) (by omega) (by omega)
    have h4 := hE (N - (k + 1)) (by omega) (by omega)
    have h5 := hE0 (N - (k + 1) + 1)
    linarith

/-! ## The random indices `β`, `ν` and the parameters `p`, `M` -/

theorem Z8b_ratio_anti (P : S8Par) (d p : ℕ) {m n : ℕ} (hmn : m ≤ n) :
    S8Data.ratio P d p n ≤ S8Data.ratio P d p m := by
  unfold S8Data.ratio
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (Z8b_rp_le (by have : (m : ℝ) ≤ n := by exact_mod_cast hmn
                   linarith))

theorem Z8b_betaNp (D : S8Data d) (P : S8Par) (y : ℕ → Vec d) (j : ℕ) (hpN : D.p ≤ D.N - D.p) :
    D.betaNp P y j ≤ D.N - D.p + 1 ∧ ∀ n, D.betaNp P y j ≤ n → n ≤ D.N - D.p →
      ‖D.Vstar y j n‖ ≤
        4 * P.a₁ * (2 : ℝ) ^ ((1 - P.v) * (D.betaNp P y j : ℝ) + P.v * n) / S8Data.dt P d := by
  unfold S8Data.betaNp
  split_ifs with h
  · exact ⟨le_rfl, fun n h1 h2 => by omega⟩
  · push_neg at h
    have hmem : D.N - D.p ∈ {m : ℕ | D.p ≤ m ∧ m ≤ D.N - D.p ∧ S8Data.ratio P d D.p m ≤ P.a₂ ∧
        ∀ n, m ≤ n → n ≤ D.N - D.p →
          ‖D.Vstar y j n‖ ≤ 4 * P.a₁ * (2 : ℝ) ^ ((1 - P.v) * m + P.v * n) / S8Data.dt P d} := by
      refine ⟨hpN, le_rfl, h.1, fun n h1 h2 => ?_⟩
      obtain rfl : n = D.N - D.p := le_antisymm h2 h1
      convert h.2 using 3
      rw [Z8b_pow_rp]; congr 1; ring
    obtain ⟨_, h2, _, h4⟩ := Nat.sInf_mem ⟨_, hmem⟩
    exact ⟨h2.trans (Nat.le_succ _), h4⟩

theorem Z8b_nuN (D : S8Data d) (P : S8Par) (y : ℕ → Vec d) (j : ℕ) (hpN : D.p ≤ D.N)
    (hν : D.nuN P y j ≤ D.N) :
    D.p ≤ D.nuN P y j ∧ D.nuN P y j ≤ D.N ∧ S8Data.ratio P d D.p (D.nuN P y j) ≤ P.a₂ ∧
      ∀ n, D.nuN P y j ≤ n → n ≤ D.N →
        ‖D.S0brace y j n‖ ≤ P.a₁ * 2 ^ n / S8Data.dt P d ∧
        ‖D.U0 y j n‖ ≤
          P.a₁ * (2 : ℝ) ^ ((1 - P.v) * (D.nuN P y j : ℝ) + P.v * n) / S8Data.dt P d := by
  unfold S8Data.nuN at hν ⊢
  split_ifs at hν ⊢ with h
  · omega
  · push_neg at h
    have hmem : D.N ∈ {m : ℕ | D.p ≤ m ∧ m ≤ D.N ∧ S8Data.ratio P d D.p m ≤ P.a₂ ∧
        ∀ n, m ≤ n → n ≤ D.N →
          ‖D.S0brace y j n‖ ≤ P.a₁ * 2 ^ n / S8Data.dt P d ∧
          ‖D.U0 y j n‖ ≤ P.a₁ * (2 : ℝ) ^ ((1 - P.v) * m + P.v * n) / S8Data.dt P d} := by
      refine ⟨hpN, le_rfl, h.1, fun n h1 h2 => ?_⟩
      obtain rfl : n = D.N := le_antisymm h2 h1
      refine ⟨h.2.2, ?_⟩
      convert h.2.1 using 3
      rw [Z8b_pow_rp]; congr 1; ring
    exact Nat.sInf_mem ⟨_, hmem⟩

theorem Z8b_betaN_le (D : S8Data d) (P : S8Par) (y : ℕ → Vec d) (j m : ℕ) (hpm : D.p ≤ m)
    (hmN : m ≤ D.N) (hr : S8Data.ratio P d D.p m ≤ P.a₂) (ha : 0 ≤ P.a₁) (hdt : 0 < S8Data.dt P d)
    (hv : P.v ≤ 1)
    (hV : ∀ n, m ≤ n → n ≤ D.N →
      ‖D.Vn y j n‖ ≤ 4 * P.a₁ * (2 : ℝ) ^ ((1 - P.v) * m + P.v * n) / S8Data.dt P d) :
    D.betaN P y j ≤ m := by
  unfold S8Data.betaN
  rw [if_neg]
  · exact Nat.sInf_le ⟨hpm, hmN, hr, hV⟩
  · push_neg
    refine ⟨(Z8b_ratio_anti P d D.p hmN).trans hr, (hV D.N hmN le_rfl).trans ?_⟩
    rw [Z8b_pow_rp]
    gcongr
    · norm_num
    · have : (m : ℝ) ≤ D.N := by exact_mod_cast hmN
      nlinarith

theorem Z8b_betaN_le' (D : S8Data d) (P : S8Par) (y : ℕ → Vec d) (j : ℕ) :
    D.betaN P y j ≤ D.N + 1 := by
  unfold S8Data.betaN
  split_ifs
  · exact le_rfl
  · rcases Set.eq_empty_or_nonempty {m : ℕ | D.p ≤ m ∧ m ≤ D.N ∧ S8Data.ratio P d D.p m ≤ P.a₂ ∧
      ∀ n, m ≤ n → n ≤ D.N →
        ‖D.Vn y j n‖ ≤ 4 * P.a₁ * (2 : ℝ) ^ ((1 - P.v) * m + P.v * n) / S8Data.dt P d} with h | h
    · rw [h, Nat.sInf_empty]; omega
    · exact (Nat.sInf_mem h).2.1.trans (Nat.le_succ _)

theorem Z8b_sec8p (v a₁ lam τ : ℝ) (d : ℕ) (hv : 0 < v) (ha : 0 < a₁)
    (hdt : 0 < (d : ℝ) ^ ((3 : ℝ) / 2) * τ) :
    4 ≤ sec8p v a₁ lam τ d ∧
      4 * lam ≤ a₁ * (2 : ℝ) ^ (v * sec8p v a₁ lam τ d) / ((d : ℝ) ^ ((3 : ℝ) / 2) * τ) := by
  have hne : {p : ℕ | 4 ≤ p ∧
      4 * lam ≤ a₁ * (2 : ℝ) ^ (v * p) / ((d : ℝ) ^ ((3 : ℝ) / 2) * τ)}.Nonempty := by
    have h1 : (1 : ℝ) < 2 ^ v := Real.one_lt_rpow (by norm_num) hv
    have ht := (tendsto_pow_atTop_atTop_of_one_lt h1).eventually_ge_atTop
      (4 * lam * ((d : ℝ) ^ ((3 : ℝ) / 2) * τ) / a₁)
    obtain ⟨N0, hN0⟩ := eventually_atTop.1 ht
    refine ⟨max N0 4, le_max_right _ _, ?_⟩
    have h2 := hN0 (max N0 4) (le_max_left _ _)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h2
    rw [div_le_iff₀ ha] at h2
    rw [le_div_iff₀ hdt]
    linarith
  exact Nat.sInf_mem hne

theorem Z8b_sec8M (a₂ τ : ℝ) (d p : ℕ) (ha : 0 < a₂) (h : a₂ ≤ τ ^ 2 * (d : ℝ) ^ 3 * p) :
    p ≤ sec8M a₂ τ d p := by
  unfold sec8M
  apply le_csSup
  · have ht : Tendsto (fun k : ℕ => (2 : ℝ) ^ k * 2 ^ (-(p : ℝ))) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const (by positivity)
    obtain ⟨K0, hK0⟩ := eventually_atTop.1
      (ht.eventually_gt_atTop (τ ^ 2 * (d : ℝ) ^ 3 * p / a₂))
    refine ⟨K0, fun m hm => ?_⟩
    by_contra hlt
    push_neg at hlt
    have h1 := hK0 m hlt.le
    rw [Z8b_pow_rp, Z8b_rp_add, ← sub_eq_add_neg] at h1
    have hpos : 0 < (2 : ℝ) ^ ((m : ℝ) - p) := by positivity
    rw [Set.mem_setOf_eq, le_div_iff₀ hpos] at hm
    rw [div_lt_iff₀ ha] at h1
    nlinarith
  · show a₂ ≤ τ ^ 2 * (d : ℝ) ^ 3 * p / (2 : ℝ) ^ ((p : ℝ) - p)
    rw [sub_self, Real.rpow_zero, div_one]
    exact h

/-! ## The downward induction (8.50)–(8.60) via Lemma 7.2 -/

theorem Z8b_norm_sign (b : Prop) [Decidable b] : ‖(if b then (1 : ℝ) else -1)‖ = 1 := by
  split_ifs <;> simp

theorem Z8b_DU (x y : ℕ → Vec d) (P : S8Par) (N m j p : ℕ) (c43 c44 c45 c46 c47 c48 : ℝ)
    (hj1 : 1 ≤ j) (hj : j ≤ 2 ^ N) (hmN : m ≤ N) (hp1 : 1 ≤ p) (hv1 : 5 / 8 ≤ P.v)
    (hv2 : P.v < 2 / 3) (hd : 1 ≤ d) (hτ : 1 ≤ P.τ) (ha1 : 0 < P.a₁)
    (hrm : S8Data.ratio P d p m ≤ P.a₂) (ha12 : P.a₂ ≤ P.a₁ ^ 2)
    (hc44 : 0 ≤ c44) (hc47 : 0 ≤ c47) (h45 : 6 * P.a₁ ≤ c45) (h48 : 2 * P.a₁ ≤ c48)
    (h44 : 217 * c44 * P.a₁ ^ 2 ≤ 1) (h47 : 217 * c47 * P.a₁ ^ 2 ≤ 1) (h43 : P.a₂ ≤ c43)
    (h46 : P.a₂ ≤ c46)
    (h72 : ∀ n k : ℕ, 1 ≤ n → n ≤ N → k < 2 ^ (N - n) →
      S8Data.ratio P d p n ≤ c43 →
      max (max ‖blockSum x n k‖ ‖blockSum y n k‖) ‖blockDiff x n k‖ ≤
        c45 * 2 ^ n / S8Data.dt P d →
      ‖blockDiff x n k - blockDiff y n k‖ ≤
        c44 * (d : ℝ) ^ 2 * P.τ ^ 2 / (2 : ℝ) ^ ((n : ℝ) / 2) *
          (1 + (2 : ℝ) ^ (-(3 * (n : ℝ) / 2)) *
            max (‖blockSum x n k‖ ^ 3) (‖blockDiff x n k‖ ^ 3)) +
        ‖blockSum x n k - blockSum y n k‖ / 8)
    (h73 : S8Data.ratio P d p N ≤ c46 → ‖blockSum x N 0‖ ≤ c48 * 2 ^ N / S8Data.dt P d →
      ‖blockSum x N 0 - blockSum y N 0‖ ≤
        c47 * (d : ℝ) ^ 2 * P.τ ^ 2 * (2 : ℝ) ^ (-((N : ℝ) / 2)) *
          (1 + (2 : ℝ) ^ (-(3 * (N : ℝ) / 2)) * ‖blockSum x N 0‖ ^ 3))
    (hU : ∀ n, m ≤ n → n ≤ N → ‖blockSum x n (lIdx n j)‖ ≤
      2 * P.a₁ * (2 : ℝ) ^ ((1 - P.v) * m + P.v * n) / S8Data.dt P d) :
    let E : ℕ → ℝ := fun n => P.a₁ * (2 : ℝ) ^ (3 * (1 - P.v) * m - (2 - 3 * P.v) * n) /
      (S8Data.dt P d * d)
    (∀ n, m ≤ n → n ≤ N → ‖blockSum x n (lIdx n j) - blockSum y n (lIdx n j)‖ ≤ 2 * E n) ∧
    (∀ n, m < n → n ≤ N → ‖blockDiff x n (lIdx n j) - blockDiff y n (lIdx n j)‖ ≤ 2 * E n) ∧
    (∀ n, m ≤ n → n ≤ N → ‖blockSum y n (lIdx n j)‖ ≤
      4 * P.a₁ * (2 : ℝ) ^ ((1 - P.v) * m + P.v * n) / S8Data.dt P d) := by
  intro E
  set dt := S8Data.dt P d with hdt_def
  set a₁ := P.a₁
  set v := P.v
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdt1 : 1 ≤ dt := by
    rw [hdt_def]; unfold S8Data.dt
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hd' (by norm_num)) hτ
  have hdt0 : 0 < dt := by linarith
  have hm' : (m : ℝ) ≤ N := by exact_mod_cast hmN
  -- (8.52): `dt² ≤ a₁² 2^m`
  have hdt2 : dt ^ 2 ≤ a₁ ^ 2 * (2 : ℝ) ^ (m : ℝ) := by
    rw [hdt_def, Z8b_dt_sq]
    unfold S8Data.ratio at hrm
    have hpos : 0 < (2 : ℝ) ^ ((m : ℝ) - p) := by positivity
    rw [div_le_iff₀ hpos] at hrm
    have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp1
    have h2 : (2 : ℝ) ^ ((m : ℝ) - p) ≤ 2 ^ (m : ℝ) := Z8b_rp_le (by linarith)
    have hX : 0 ≤ P.τ ^ 2 * (d : ℝ) ^ 3 := by positivity
    calc P.τ ^ 2 * (d : ℝ) ^ 3 ≤ P.τ ^ 2 * (d : ℝ) ^ 3 * p := le_mul_of_one_le_right hX hp'
      _ ≤ P.a₂ * 2 ^ ((m : ℝ) - p) := hrm
      _ ≤ a₁ ^ 2 * 2 ^ (m : ℝ) := by
        gcongr
  have hv0 : 0 < v := by linarith
  have hv1' : v ≤ 1 := by linarith
  have hdtA : ∀ n, m ≤ n → dt ≤ a₁ * (2 : ℝ) ^ ((1 - v) * m + (v - 1 / 2) * n) := by
    intro n hn
    have hn' : (m : ℝ) ≤ n := by exact_mod_cast hn
    have hX : 0 ≤ a₁ * (2 : ℝ) ^ ((1 - v) * m + (v - 1 / 2) * n) := by positivity
    rw [← pow_le_pow_iff_left₀ hdt0.le hX two_ne_zero]
    refine hdt2.trans ?_
    rw [mul_pow, Z8b_rp_pow]
    exact mul_le_mul_of_nonneg_left (Z8b_rp_le (by push_cast; nlinarith)) (sq_nonneg _)
  have hE0 : ∀ n, 0 ≤ E n := fun n => by positivity
  have hEG : ∀ n, m ≤ n → E n ≤ a₁ * (2 : ℝ) ^ ((1 - v) * m + v * n) / dt := by
    intro n hn
    have hn' : (m : ℝ) ≤ n := by exact_mod_cast hn
    show a₁ * (2 : ℝ) ^ (3 * (1 - v) * m - (2 - 3 * v) * n) / (dt * d) ≤ _
    have h1 : (2 : ℝ) ^ (3 * (1 - v) * m - (2 - 3 * v) * n) ≤ 2 ^ ((1 - v) * m + v * n) :=
      Z8b_rp_le (by nlinarith)
    calc a₁ * (2 : ℝ) ^ (3 * (1 - v) * m - (2 - 3 * v) * n) / (dt * d)
        ≤ a₁ * (2 : ℝ) ^ (3 * (1 - v) * m - (2 - 3 * v) * n) / dt :=
          div_le_div_of_nonneg_left (by positivity) hdt0 (le_mul_of_one_le_right hdt0.le hd')
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 ha1.le) hdt0.le
  have hGle : ∀ n, m ≤ n → (2 : ℝ) ^ ((1 - v) * m + v * n) ≤ 2 ^ n := by
    intro n hn
    have hn' : (m : ℝ) ≤ n := by exact_mod_cast hn
    rw [Z8b_pow_rp]; exact Z8b_rp_le (by nlinarith)
  have hEanti : ∀ t, E (t + 1) ≤ E t := by
    intro t
    show a₁ * (2 : ℝ) ^ (3 * (1 - v) * m - (2 - 3 * v) * ((t + 1 : ℕ) : ℝ)) / (dt * d) ≤
      a₁ * (2 : ℝ) ^ (3 * (1 - v) * m - (2 - 3 * v) * (t : ℝ)) / (dt * d)
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Z8b_rp_le ?_) ha1.le)
      (by positivity)
    push_cast; nlinarith
  have hl : ∀ n ≤ N, lIdx n j < 2 ^ (N - n) := fun n hn => Z8b_lIdx_lt hj1 hj hn
  have hrat : ∀ n, m ≤ n → S8Data.ratio P d p n ≤ P.a₂ := fun n hn =>
    (Z8b_ratio_anti P d p hn).trans hrm
  have hdd : (d : ℝ) ^ 2 * P.τ ^ 2 = dt ^ 2 / d := by
    rw [hdt_def, Z8b_dt_sq]; field_simp
  have hUt : ∀ n, m < n → n ≤ N → ‖blockDiff x n (lIdx n j)‖ ≤
      6 * a₁ * (2 : ℝ) ^ ((1 - v) * m + v * n) / dt := by
    intro n hmn hnN
    obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
    have hs := Z8b_split x t j
    have e : blockDiff x (t + 1) (lIdx (t + 1) j) =
        (if lIdx t j % 2 = 0 then (1 : ℝ) else -1) •
          ((2 : ℝ) • blockSum x t (lIdx t j) - blockSum x (t + 1) (lIdx (t + 1) j)) := by
      rw [hs]; split_ifs <;> module
    have h1 := hU t (by omega) (by omega)
    have h2 := hU (t + 1) hmn.le hnN
    have h3 : (2 : ℝ) ^ ((1 - v) * m + v * t) ≤ 2 ^ ((1 - v) * m + v * ((t + 1 : ℕ) : ℝ)) :=
      Z8b_rp_le (by push_cast; nlinarith)
    rw [e, norm_smul, Z8b_norm_sign, one_mul]
    calc _ ≤ ‖(2 : ℝ) • blockSum x t (lIdx t j)‖ + ‖blockSum x (t + 1) (lIdx (t + 1) j)‖ :=
          norm_sub_le _ _
      _ = 2 * ‖blockSum x t (lIdx t j)‖ + ‖blockSum x (t + 1) (lIdx (t + 1) j)‖ := by
          rw [norm_smul]; norm_num
      _ ≤ 2 * (2 * a₁ * (2 : ℝ) ^ ((1 - v) * m + v * ((t + 1 : ℕ) : ℝ)) / dt) +
            2 * a₁ * (2 : ℝ) ^ ((1 - v) * m + v * ((t + 1 : ℕ) : ℝ)) / dt := by
          gcongr
          exact h1.trans (by gcongr)
      _ = _ := by ring
  have hstep : ∀ n, m < n → n ≤ N →
      ‖blockSum x n (lIdx n j) - blockSum y n (lIdx n j)‖ ≤ 2 * E n →
      ‖blockDiff x n (lIdx n j) - blockDiff y n (lIdx n j)‖ ≤
        E n + ‖blockSum x n (lIdx n j) - blockSum y n (lIdx n j)‖ / 8 := by
    intro n hmn hnN hD
    have hn1 : 1 ≤ n := by omega
    have hUn := hU n hmn.le hnN
    have hUtn := hUt n hmn hnN
    have hG0 : 0 ≤ a₁ * (2 : ℝ) ^ ((1 - v) * m + v * n) / dt := by positivity
    have hEn := hEG n hmn.le
    have hVn : ‖blockSum y n (lIdx n j)‖ ≤ 6 * a₁ * (2 : ℝ) ^ ((1 - v) * m + v * n) / dt := by
      calc ‖blockSum y n (lIdx n j)‖ = ‖blockSum x n (lIdx n j) -
            (blockSum x n (lIdx n j) - blockSum y n (lIdx n j))‖ := by congr 1; abel
        _ ≤ _ := norm_sub_le _ _
        _ ≤ _ := by
          have : 6 * a₁ * (2 : ℝ) ^ ((1 - v) * m + v * n) / dt =
            2 * a₁ * (2 : ℝ) ^ ((1 - v) * m + v * n) / dt +
              4 * (a₁ * (2 : ℝ) ^ ((1 - v) * m + v * n) / dt) := by ring
          rw [this]; linarith
    have hc6 : 6 * a₁ * (2 : ℝ) ^ ((1 - v) * m + v * n) / dt ≤ c45 * 2 ^ n / dt := by
      gcongr
      · linarith
      · exact hGle n hmn.le
    have hU6 : ‖blockSum x n (lIdx n j)‖ ≤ 6 * a₁ * (2 : ℝ) ^ ((1 - v) * m + v * n) / dt :=
      hUn.trans (by gcongr; norm_num)
    have hmax : max (max ‖blockSum x n (lIdx n j)‖ ‖blockSum y n (lIdx n j)‖)
        ‖blockDiff x n (lIdx n j)‖ ≤ c45 * 2 ^ n / dt :=
      max_le (max_le (hU6.trans hc6) (hVn.trans hc6)) (hUtn.trans hc6)
    have h := h72 n (lIdx n j) hn1 hnN (hl n hnN) ((hrat n hmn.le).trans h43) hmax
    refine h.trans (add_le_add ?_ le_rfl)
    rw [mul_assoc c44, hdd]
    exact Z8b_alg c44 a₁ dt d (2 ^ ((1 - v) * m + (v - 1 / 2) * n))
      (2 ^ ((1 - v) * m + v * n)) (2 ^ (3 * (1 - v) * m - (2 - 3 * v) * n)) (2 ^ ((n : ℝ) / 2))
      (2 ^ (-(3 * (n : ℝ) / 2))) _ hc44 ha1 hdt0 hd' (by positivity) (by positivity)
      (by positivity)
      (max_le (pow_le_pow_left₀ (norm_nonneg _) hU6 3) (pow_le_pow_left₀ (norm_nonneg _) hUtn 3))
      (by rw [Z8b_rp_pow, Z8b_rp_add]; congr 1; push_cast; ring)
      (by rw [Z8b_rp_pow, Z8b_rp_add, Z8b_rp_add]; congr 1; push_cast; ring)
      (hdtA n hmn.le) h44
  have htop : ‖blockSum x N (lIdx N j) - blockSum y N (lIdx N j)‖ ≤ 2 * E N := by
    have hl0 : lIdx N j = 0 := Nat.div_eq_of_lt (by omega)
    have hUN := hU N hmN le_rfl
    rw [hl0] at hUN ⊢
    have hc48 : 2 * a₁ * (2 : ℝ) ^ ((1 - v) * m + v * N) / dt ≤ c48 * 2 ^ N / dt :=
      div_le_div_of_nonneg_right (mul_le_mul h48 (hGle N hmN) (by positivity) (by linarith))
        hdt0.le
    have h := h73 ((hrat N hmN).trans h46) (hUN.trans hc48)
    refine h.trans ?_
    have e : c47 * (d : ℝ) ^ 2 * P.τ ^ 2 * (2 : ℝ) ^ (-((N : ℝ) / 2)) *
        (1 + (2 : ℝ) ^ (-(3 * (N : ℝ) / 2)) * ‖blockSum x N 0‖ ^ 3) =
        c47 * (dt ^ 2 / d) / (2 : ℝ) ^ ((N : ℝ) / 2) *
        (1 + (2 : ℝ) ^ (-(3 * (N : ℝ) / 2)) * ‖blockSum x N 0‖ ^ 3) := by
      rw [Real.rpow_neg (by norm_num), mul_assoc c47, hdd]; ring
    rw [e]
    refine (Z8b_alg c47 a₁ dt d (2 ^ ((1 - v) * m + (v - 1 / 2) * N))
      (2 ^ ((1 - v) * m + v * N)) (2 ^ (3 * (1 - v) * m - (2 - 3 * v) * N)) (2 ^ ((N : ℝ) / 2))
      (2 ^ (-(3 * (N : ℝ) / 2))) _ hc47 ha1 hdt0 hd' (by positivity) (by positivity)
      (by positivity)
      (pow_le_pow_left₀ (norm_nonneg _) (hUN.trans (by gcongr; norm_num)) 3)
      (by rw [Z8b_rp_pow, Z8b_rp_add]; congr 1; push_cast; ring)
      (by rw [Z8b_rp_pow, Z8b_rp_add, Z8b_rp_add]; congr 1; push_cast; ring)
      (hdtA N hmN) h47).trans ?_
    linarith [hE0 N]
  have hsplit : ∀ t, m ≤ t → t < N →
      ‖blockSum x t (lIdx t j) - blockSum y t (lIdx t j)‖ ≤
        (‖blockSum x (t + 1) (lIdx (t + 1) j) - blockSum y (t + 1) (lIdx (t + 1) j)‖ +
          ‖blockDiff x (t + 1) (lIdx (t + 1) j) - blockDiff y (t + 1) (lIdx (t + 1) j)‖) / 2 := by
    intro t _ _
    rw [Z8b_split x t j, Z8b_split y t j, ← smul_sub, norm_smul]
    have e : ∀ (a b c e : Vec d) (σ : ℝ), (a + σ • b) - (c + σ • e) = (a - c) + σ • (b - e) := by
      intro a b c e σ; rw [smul_sub]; abel
    rw [e]
    calc _ ≤ ‖(1 / 2 : ℝ)‖ * (‖blockSum x (t + 1) (lIdx (t + 1) j) -
          blockSum y (t + 1) (lIdx (t + 1) j)‖ + ‖(if lIdx t j % 2 = 0 then (1 : ℝ) else -1) •
          (blockDiff x (t + 1) (lIdx (t + 1) j) - blockDiff y (t + 1) (lIdx (t + 1) j))‖) := by
          gcongr; exact norm_add_le _ _
      _ = _ := by rw [norm_smul, Z8b_norm_sign]; norm_num; ring
  have hD := Z8b_down (fun n => ‖blockSum x n (lIdx n j) - blockSum y n (lIdx n j)‖)
    (fun n => ‖blockDiff x n (lIdx n j) - blockDiff y n (lIdx n j)‖) E m N htop hE0
    (fun t _ _ => hEanti t) hsplit hstep
  refine ⟨hD, fun n hmn hnN => ?_, fun n hmn hnN => ?_⟩
  · have h1 := hstep n hmn hnN (hD n hmn.le hnN)
    have h2 := hD n hmn.le hnN
    have h3 := hE0 n
    linarith
  · calc ‖blockSum y n (lIdx n j)‖ = ‖blockSum x n (lIdx n j) -
          (blockSum x n (lIdx n j) - blockSum y n (lIdx n j))‖ := by congr 1; abel
      _ ≤ _ := norm_sub_le _ _
      _ ≤ _ := by
        have := hEG n hmn
        have := hD n hmn hnN
        have := hU n hmn hnN
        have e : 4 * a₁ * (2 : ℝ) ^ ((1 - v) * m + v * n) / dt =
          2 * a₁ * (2 : ℝ) ^ ((1 - v) * m + v * n) / dt +
            2 * (a₁ * (2 : ℝ) ^ ((1 - v) * m + v * n) / dt) := by ring
        rw [e]; linarith

theorem Z8b_geom (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (m N : ℕ) :
    ∑ n ∈ Finset.Ioc m N, r ^ (n - m) ≤ 1 / (1 - r) := by
  have hI : Finset.Ioc m N = Finset.Ico (m + 1) (N + 1) := by
    ext; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
  rw [hI, Finset.sum_Ico_eq_sum_range]
  calc ∑ k ∈ Finset.range (N + 1 - (m + 1)), r ^ (m + 1 + k - m)
      ≤ ∑ k ∈ Finset.range (N + 1 - (m + 1)), r ^ k := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [show m + 1 + k - m = k + 1 by omega, pow_succ]
        exact mul_le_of_le_one_right (pow_nonneg hr0 _) hr1.le
    _ ≤ r ^ 0 / (1 - r) := by
        rw [Finset.range_eq_Ico]; exact geom_sum_Ico_le_of_lt_one hr0 hr1
    _ = 1 / (1 - r) := by rw [pow_zero]

/-! ## Lemma 8.1, case `ν ≤ N` -/

set_option maxHeartbeats 1000000 in
theorem Z8b_case1 (D : S8Data d) (P : S8Par) (y : ℕ → Vec d) (j : ℕ)
    (c43 c44 c45 c46 c47 c48 : ℝ) (hv1 : 5 / 8 ≤ P.v) (hv2 : P.v < 2 / 3) (hd : 1 ≤ d)
    (hτ : 1 ≤ P.τ) (hlam : 1 ≤ P.lam) (ha1 : 0 < P.a₁)
    (ha1w : P.a₁ * (4 + 2 / (1 - (2 : ℝ) ^ (-(2 - 3 * P.v)))) ≤ 1) (ha12 : P.a₂ ≤ P.a₁ ^ 2)
    (hp4 : 4 ≤ D.p) (hpv : 4 * P.lam ≤ P.a₁ * (2 : ℝ) ^ (P.v * D.p) / S8Data.dt P d)
    (hpN : D.p ≤ D.N - D.p) (hj1 : 1 ≤ j) (hj : j ≤ 2 ^ D.N)
    (hY : ∀ k < 2 ^ D.N, ‖y k‖ ≤ 4 * P.lam)
    (hYs : ∀ k < 2 ^ (D.N - D.p), ‖D.Ystar y k‖ ≤ 4 * P.lam)
    (hc44 : 0 ≤ c44) (hc47 : 0 ≤ c47) (h45 : 6 * P.a₁ ≤ c45) (h48 : 2 * P.a₁ ≤ c48)
    (h44 : 217 * c44 * P.a₁ ^ 2 ≤ 1) (h47 : 217 * c47 * P.a₁ ^ 2 ≤ 1) (h43 : P.a₂ ≤ c43)
    (h46 : P.a₂ ≤ c46)
    (h72 : ∀ n k : ℕ, 1 ≤ n → n ≤ D.N → k < 2 ^ (D.N - n) →
      S8Data.ratio P d D.p n ≤ c43 →
      max (max ‖blockSum (D.Zlev y 0) n k‖ ‖blockSum y n k‖) ‖blockDiff (D.Zlev y 0) n k‖ ≤
        c45 * 2 ^ n / S8Data.dt P d →
      ‖blockDiff (D.Zlev y 0) n k - blockDiff y n k‖ ≤
        c44 * (d : ℝ) ^ 2 * P.τ ^ 2 / (2 : ℝ) ^ ((n : ℝ) / 2) *
          (1 + (2 : ℝ) ^ (-(3 * (n : ℝ) / 2)) *
            max (‖blockSum (D.Zlev y 0) n k‖ ^ 3) (‖blockDiff (D.Zlev y 0) n k‖ ^ 3)) +
        ‖blockSum (D.Zlev y 0) n k - blockSum y n k‖ / 8)
    (h73 : S8Data.ratio P d D.p D.N ≤ c46 →
      ‖blockSum (D.Zlev y 0) D.N 0‖ ≤ c48 * 2 ^ D.N / S8Data.dt P d →
      ‖blockSum (D.Zlev y 0) D.N 0 - blockSum y D.N 0‖ ≤
        c47 * (d : ℝ) ^ 2 * P.τ ^ 2 * (2 : ℝ) ^ (-((D.N : ℝ) / 2)) *
          (1 + (2 : ℝ) ^ (-(3 * (D.N : ℝ) / 2)) * ‖blockSum (D.Zlev y 0) D.N 0‖ ^ 3))
    (hν : D.nuN P y j ≤ D.N) :
    ‖partialSum y j - partialSum (D.Zlev y 0) j‖ + D.rhoN P y j ≤
      D.rhoNp P y j + 10 * P.lam * 2 ^ D.nuN P y j := by
  obtain ⟨hpν, hνN, hrν, hνS⟩ := Z8b_nuN D P y j (by omega) hν
  obtain ⟨hβ1, hβ2⟩ := Z8b_betaNp D P y j hpN
  set ν := D.nuN P y j with hν_def
  set β := D.betaNp P y j with hβ_def
  set Z := D.Zlev y 0 with hZ
  set dt := S8Data.dt P d with hdt_def
  set a₁ := P.a₁
  set v := P.v
  set lam := P.lam
  set m := max ν (β - 1) with hm_def
  have hνm : ν ≤ m := le_max_left _ _
  have hβm : β ≤ m + 1 := by have := le_max_right ν (β - 1); omega
  have hmN : m ≤ D.N := max_le hνN (by omega)
  have hpm : D.p ≤ m := hpν.trans hνm
  have hrm : S8Data.ratio P d D.p m ≤ P.a₂ := (Z8b_ratio_anti P d D.p hνm).trans hrν
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdt1 : 1 ≤ dt := by
    rw [hdt_def]; unfold S8Data.dt
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hd' (by norm_num)) hτ
  have hdt0 : 0 < dt := by linarith
  have hv0 : 0 < v := by linarith
  have hp' : (4 : ℝ) ≤ D.p := by exact_mod_cast hp4
  -- `4λ 2^{n-p} ≤ a₁ 2^e / dt` whenever `v p + (n - p) ≤ e`
  have hR : ∀ (n : ℕ) (e : ℝ), D.p ≤ n → v * D.p + ((n : ℝ) - D.p) ≤ e →
      4 * lam * (2 : ℝ) ^ (n - D.p) ≤ a₁ * (2 : ℝ) ^ e / dt := by
    intro n e hpn he
    rw [Z8b_pow_rp, Nat.cast_sub hpn]
    calc 4 * lam * (2 : ℝ) ^ ((n : ℝ) - D.p)
        ≤ a₁ * (2 : ℝ) ^ (v * D.p) / dt * (2 : ℝ) ^ ((n : ℝ) - D.p) := by gcongr
      _ = a₁ * (2 : ℝ) ^ (v * D.p + ((n : ℝ) - D.p)) / dt := by rw [← Z8b_rp_add]; ring
      _ ≤ a₁ * (2 : ℝ) ^ e / dt := by gcongr; norm_num
  -- (8.43)–(8.44)
  have hS : ∀ n, m ≤ n → n ≤ D.N →
      ‖partialSum Z (S8Data.kIdx n j * 2 ^ n) - partialSum Z j‖ ≤ 2 * a₁ * 2 ^ n / dt := by
    intro n hmn hnN
    have hpn : D.p ≤ n := hpm.trans hmn
    have e : partialSum Z (S8Data.kIdx n j * 2 ^ n) - partialSum Z j = D.S0brace y j n +
        (partialSum (D.Ystar y) (S8Data.kIdx n j * 2 ^ (n - D.p)) -
          partialSum (D.Ystar y) (D.iIdx j)) := by
      unfold S8Data.S0brace; rw [← hZ]; abel
    obtain ⟨hk1, hk2⟩ := Z8b_kIdx_iIdx D hj1 hpn
    have hT := Z8b_norm_ps (D.Ystar y) (4 * lam) hk1
      (fun i hi => hYs i (lt_of_lt_of_le hi (Z8b_kIdx_le' D hj1 hj hnN hpn)))
    have hc : ((S8Data.kIdx n j * 2 ^ (n - D.p) - D.iIdx j : ℕ) : ℝ) ≤ 2 ^ (n - D.p) := by
      have : S8Data.kIdx n j * 2 ^ (n - D.p) - D.iIdx j ≤ 2 ^ (n - D.p) := by omega
      exact_mod_cast this
    have hT' : 4 * lam * (2 : ℝ) ^ (n - D.p) ≤ a₁ * 2 ^ n / dt := by
      rw [Z8b_pow_rp n]
      refine hR n n hpn ?_
      have : (D.p : ℝ) ≤ n := by exact_mod_cast hpn
      nlinarith
    have h0 := (hνS n (hνm.trans hmn) hnN).1
    rw [e]
    calc _ ≤ ‖D.S0brace y j n‖ + ‖partialSum (D.Ystar y) (S8Data.kIdx n j * 2 ^ (n - D.p)) -
          partialSum (D.Ystar y) (D.iIdx j)‖ := norm_add_le _ _
      _ ≤ a₁ * 2 ^ n / dt + a₁ * 2 ^ n / dt := by
          gcongr
          exact hT.trans ((mul_le_mul_of_nonneg_left hc (by positivity)).trans hT')
      _ = _ := by ring
  -- (8.45)–(8.47)
  have hU : ∀ n, m ≤ n → n ≤ D.N → ‖blockSum Z n (lIdx n j)‖ ≤
      2 * a₁ * (2 : ℝ) ^ ((1 - v) * m + v * n) / dt := by
    intro n hmn hnN
    have hpn : D.p ≤ n := hpm.trans hmn
    have hn' : (D.p : ℝ) ≤ n := by exact_mod_cast hpn
    have e : blockSum Z n (lIdx n j) = D.U0 y j n + D.Vstar y j (n - D.p) := by
      unfold S8Data.U0 S8Data.Un; rw [← hZ]; abel
    have h0 : ‖D.U0 y j n‖ ≤ a₁ * (2 : ℝ) ^ ((1 - v) * m + v * n) / dt := by
      refine (hνS n (hνm.trans hmn) hnN).2.trans ?_
      have : (ν : ℝ) ≤ m := by exact_mod_cast hνm
      gcongr
      · norm_num
      · nlinarith
    have h1 : ‖D.Vstar y j (n - D.p)‖ ≤ a₁ * (2 : ℝ) ^ ((1 - v) * m + v * n) / dt := by
      by_cases hc : n - D.p < β
      · have hl := Z8b_lIdx_lt hj1 hj hnN
        have hB : ‖D.Vstar y j (n - D.p)‖ ≤ 4 * lam * 2 ^ (n - D.p) := by
          unfold S8Data.Vstar
          rw [Z8b_lIdx_iIdx D hj1 hpn]
          refine Z8b_norm_block _ _ _ _ fun i hi => hYs i (lt_of_lt_of_le hi ?_)
          calc (lIdx n j + 1) * 2 ^ (n - D.p) ≤ 2 ^ (D.N - n) * 2 ^ (n - D.p) :=
                Nat.mul_le_mul_right _ hl
            _ = 2 ^ (D.N - D.p) := by rw [← pow_add]; congr 1; omega
        refine hB.trans (hR n _ hpn ?_)
        have : ((n : ℝ) - D.p) ≤ m := by
          have : n - D.p ≤ m := by omega
          have h' : ((n - D.p : ℕ) : ℝ) ≤ m := by exact_mod_cast this
          rwa [Nat.cast_sub hpn] at h'
        nlinarith
      · push_neg at hc
        refine (hβ2 (n - D.p) hc (by omega)).trans ?_
        rw [Nat.cast_sub hpn]
        have hb : (β : ℝ) ≤ m + 1 := by exact_mod_cast hβm
        have hvp : 5 / 2 ≤ v * D.p := by nlinarith
        have hub : (1 - v) * β ≤ (1 - v) * (m + 1) :=
          mul_le_mul_of_nonneg_left hb (by linarith)
        have h4 : 4 * (2 : ℝ) ^ ((1 - v) * β + v * ((n : ℝ) - D.p)) ≤
            2 ^ ((1 - v) * m + v * n) := by
          rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, Z8b_rp_add]
          exact Z8b_rp_le (by nlinarith)
        calc 4 * a₁ * (2 : ℝ) ^ ((1 - v) * β + v * ((n : ℝ) - D.p)) / dt
            = a₁ * (4 * (2 : ℝ) ^ ((1 - v) * β + v * ((n : ℝ) - D.p))) / dt := by ring
          _ ≤ _ := by gcongr
    rw [e]
    calc _ ≤ ‖D.U0 y j n‖ + ‖D.Vstar y j (n - D.p)‖ := norm_add_le _ _
      _ ≤ _ := add_le_add h0 h1
      _ = _ := by ring
  have hDU := Z8b_DU Z y P D.N m j D.p c43 c44 c45 c46 c47 c48 hj1 hj hmN (by omega) hv1 hv2 hd
    hτ ha1 hrm ha12 hc44 hc47 h45 h48 h44 h47 h43 h46 h72 h73 hU
  dsimp only at hDU
  obtain ⟨hD, hDt, hV⟩ := hDU
  have hβj : D.betaN P y j ≤ m :=
    Z8b_betaN_le D P y j m hpm hmN hrm ha1.le hdt0 (by linarith) fun n h1 h2 => hV n h1 h2
  have hr1 : (2 : ℝ) ^ (-(2 - 3 * v)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hr0 : 0 ≤ (2 : ℝ) ^ (-(2 - 3 * v)) := by positivity
  have hEr : ∀ n, m ≤ n → a₁ * (2 : ℝ) ^ (3 * (1 - v) * m - (2 - 3 * v) * n) / (dt * d) ≤
      a₁ * 2 ^ m * ((2 : ℝ) ^ (-(2 - 3 * v))) ^ (n - m) := by
    intro n hmn
    have e : (2 : ℝ) ^ (3 * (1 - v) * m - (2 - 3 * v) * n) =
        2 ^ m * ((2 : ℝ) ^ (-(2 - 3 * v))) ^ (n - m) := by
      rw [Z8b_rp_pow, Z8b_pow_rp, Z8b_rp_add, Nat.cast_sub hmn]; congr 1; ring
    rw [e, ← mul_assoc]
    exact div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le hdt1 hd')
  have h814 := eq_8_14 d D.N y Z j m hj1 hj hmN
  have hl0 : lIdx D.N j = 0 := Nat.div_eq_of_lt (by omega)
  have t1 : ‖blockSum y D.N 0 - blockSum Z D.N 0‖ ≤ 2 * (a₁ * 2 ^ m) := by
    have h := hD D.N hmN le_rfl
    rw [hl0, norm_sub_rev] at h
    refine h.trans ?_
    have h1 := hEr D.N hmN
    have h2 := mul_le_of_le_one_right (by positivity : 0 ≤ a₁ * (2 : ℝ) ^ m)
      (pow_le_one₀ hr0 hr1.le : ((2 : ℝ) ^ (-(2 - 3 * v))) ^ (D.N - m) ≤ 1)
    linarith
  have t2 : ∑ n ∈ Finset.Ioc m D.N, ‖blockDiff y n (lIdx n j) - blockDiff Z n (lIdx n j)‖ ≤
      2 * (a₁ * 2 ^ m) * (1 / (1 - (2 : ℝ) ^ (-(2 - 3 * v)))) := by
    calc _ ≤ ∑ n ∈ Finset.Ioc m D.N, 2 * (a₁ * 2 ^ m) * ((2 : ℝ) ^ (-(2 - 3 * v))) ^ (n - m) := by
          refine Finset.sum_le_sum fun n hn => ?_
          rw [Finset.mem_Ioc] at hn
          rw [norm_sub_rev]
          refine (hDt n hn.1 hn.2).trans ?_
          have := hEr n hn.1.le
          linarith
      _ = 2 * (a₁ * 2 ^ m) * ∑ n ∈ Finset.Ioc m D.N, ((2 : ℝ) ^ (-(2 - 3 * v))) ^ (n - m) := by
          rw [Finset.mul_sum]
      _ ≤ _ := by gcongr; exact Z8b_geom _ hr0 hr1 m D.N
  have t3 : ‖partialSum y (S8Data.kIdx m j * 2 ^ m) - partialSum y j‖ ≤ 4 * lam * 2 ^ m := by
    have hk1 := Z8b_kIdx_ge m j hj1
    have hk2 := Z8b_kIdx_lt m j hj1
    have hk3 := Z8b_kIdx_le hj1 hj hmN
    refine (Z8b_norm_ps y (4 * lam) hk1 fun i hi => hY i (lt_of_lt_of_le hi hk3)).trans ?_
    have : ((S8Data.kIdx m j * 2 ^ m - j : ℕ) : ℝ) ≤ 2 ^ m := by
      have : S8Data.kIdx m j * 2 ^ m - j ≤ 2 ^ m := by omega
      exact_mod_cast this
    gcongr
  have t4 : ‖partialSum Z (S8Data.kIdx m j * 2 ^ m) - partialSum Z j‖ ≤ 2 * (a₁ * 2 ^ m) := by
    refine (hS m le_rfl hmN).trans ?_
    rw [mul_assoc]
    exact div_le_self (by positivity) hdt1
  have hδ : ‖partialSum y j - partialSum Z j‖ ≤ 5 * lam * 2 ^ m := by
    have hw : a₁ * (4 + 2 / (1 - (2 : ℝ) ^ (-(2 - 3 * v)))) ≤ 1 := ha1w
    have h2m : (0 : ℝ) < 2 ^ m := by positivity
    have : a₁ * 2 ^ m * (4 + 2 / (1 - (2 : ℝ) ^ (-(2 - 3 * v)))) ≤ lam * 2 ^ m := by
      calc a₁ * 2 ^ m * (4 + 2 / (1 - (2 : ℝ) ^ (-(2 - 3 * v))))
          = a₁ * (4 + 2 / (1 - (2 : ℝ) ^ (-(2 - 3 * v)))) * 2 ^ m := by ring
        _ ≤ 1 * 2 ^ m := by gcongr
        _ ≤ lam * 2 ^ m := by gcongr
    have e : 2 * (a₁ * 2 ^ m) * (1 / (1 - (2 : ℝ) ^ (-(2 - 3 * v)))) =
        a₁ * 2 ^ m * (2 / (1 - (2 : ℝ) ^ (-(2 - 3 * v)))) := by ring
    rw [e] at t2
    rw [mul_add] at this
    linarith
  have hρ : D.rhoN P y j ≤ 5 * lam * 2 ^ m := by
    unfold S8Data.rhoN
    gcongr
    · norm_num
  have h2m : 2 * (2 : ℝ) ^ m ≤ 2 ^ β + 2 * 2 ^ ν := by
    rcases le_total ν (β - 1) with h | h
    · have hm : m = β - 1 := max_eq_right h
      have hβ1' : β = (β - 1) + 1 := by omega
      rw [hm]
      have : (2 : ℝ) ^ β = 2 * 2 ^ (β - 1) := by rw [hβ1', pow_succ]; simp; ring
      rw [this]; have : (0 : ℝ) ≤ 2 ^ ν := by positivity
      linarith
    · have hm : m = ν := max_eq_left h
      rw [hm]; have : (0 : ℝ) ≤ 2 ^ β := by positivity
      linarith
  have hρp : D.rhoNp P y j = 5 * lam * 2 ^ β := rfl
  rw [hρp]
  have := mul_le_mul_of_nonneg_left h2m (by linarith : (0 : ℝ) ≤ 5 * lam)
  linarith

theorem Z8b_case2 (D : S8Data d) (P : S8Par) (y : ℕ → Vec d) (j : ℕ) (hlam : 0 ≤ P.lam)
    (hpN : D.p ≤ D.N) (hj1 : 1 ≤ j) (hj : j ≤ 2 ^ D.N)
    (hY : ∀ k < 2 ^ D.N, ‖y k‖ ≤ 4 * P.lam)
    (hYs : ∀ k < 2 ^ (D.N - D.p), ‖D.Ystar y k‖ ≤ 4 * P.lam) :
    ‖partialSum y j - partialSum (D.Zlev y 0) j‖ + D.rhoN P y j ≤
      ‖D.U0 y j D.N‖ + ‖D.S0brace y j D.N‖ + 22 * P.lam * 2 ^ D.N := by
  have hl0 : lIdx D.N j = 0 := Nat.div_eq_of_lt (by omega)
  have hk : S8Data.kIdx D.N j = 1 := by rw [Z8b_kIdx_eq D.N j hj1]; unfold lIdx at hl0; omega
  have hli : lIdx (D.N - D.p) (D.iIdx j) = 0 := by rw [Z8b_lIdx_iIdx D hj1 hpN, hl0]
  have hb : ∀ (x : ℕ → Vec d) (n : ℕ), blockSum x n 0 = partialSum x (2 ^ n) := by
    intro x n; simp only [blockSum, partialSum, zero_mul, zero_add, one_mul, Finset.range_eq_Ico]
  have e : partialSum (D.Zlev y 0) j =
      D.U0 y j D.N + partialSum (D.Ystar y) (D.iIdx j) - D.S0brace y j D.N := by
    unfold S8Data.S0brace S8Data.U0 S8Data.Un S8Data.Vstar
    rw [hk, hl0, hli, one_mul, one_mul, hb, hb]
    abel
  have hiN := Z8b_iIdx_le D hj1 hj hpN
  have h1 : ‖partialSum y j‖ ≤ 4 * P.lam * 2 ^ D.N := by
    have := Z8b_norm_ps y (4 * P.lam) (Nat.zero_le j) fun i hi => hY i (lt_of_lt_of_le hi hj)
    simp only [partialSum, Finset.range_zero, Finset.sum_empty, sub_zero, Nat.sub_zero] at this
    refine this.trans ?_
    gcongr
    exact_mod_cast hj
  have h2 : ‖partialSum (D.Ystar y) (D.iIdx j)‖ ≤ 4 * P.lam * 2 ^ D.N := by
    have := Z8b_norm_ps (D.Ystar y) (4 * P.lam) (Nat.zero_le (D.iIdx j))
      fun i hi => hYs i (lt_of_lt_of_le hi hiN)
    simp only [partialSum, Finset.range_zero, Finset.sum_empty, sub_zero, Nat.sub_zero] at this
    refine this.trans ?_
    gcongr
    have : D.iIdx j ≤ 2 ^ D.N := hiN.trans (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))
    exact_mod_cast this
  have h3 : D.rhoN P y j ≤ 10 * P.lam * 2 ^ D.N := by
    unfold S8Data.rhoN
    calc 5 * P.lam * (2 : ℝ) ^ D.betaN P y j ≤ 5 * P.lam * 2 ^ (D.N + 1) := by
          gcongr
          · norm_num
          · exact Z8b_betaN_le' D P y j
      _ = _ := by rw [pow_succ]; ring
  rw [e]
  calc _ ≤ (‖partialSum y j‖ + (‖D.U0 y j D.N‖ + ‖partialSum (D.Ystar y) (D.iIdx j)‖ +
        ‖D.S0brace y j D.N‖)) + D.rhoN P y j := by
        gcongr
        refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
        exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := by
        have : 0 ≤ P.lam * 2 ^ D.N := by positivity
        linarith

/-! ## (8.40), deterministic form -/

set_option maxHeartbeats 1000000 in
theorem Z8b_core (D : S8Data d) (P : S8Par) (y : ℕ → Vec d) (j : ℕ)
    (c43 c44 c45 c46 c47 c48 : ℝ) (hv1 : 5 / 8 ≤ P.v) (hv2 : P.v < 2 / 3) (hd : 1 ≤ d)
    (hτ : 1 ≤ P.τ) (hlam : 1 ≤ P.lam) (ha1 : 0 < P.a₁)
    (ha1w : P.a₁ * (4 + 2 / (1 - (2 : ℝ) ^ (-(2 - 3 * P.v)))) ≤ 1) (ha12 : P.a₂ ≤ P.a₁ ^ 2)
    (hp4 : 4 ≤ D.p) (hpv : 4 * P.lam ≤ P.a₁ * (2 : ℝ) ^ (P.v * D.p) / S8Data.dt P d)
    (hpN : D.p ≤ D.N - D.p) (hj1 : 1 ≤ j) (hj : j ≤ 2 ^ D.N)
    (hY : ∀ k < 2 ^ D.N, ‖y k‖ ≤ 4 * P.lam)
    (hYs : ∀ k < 2 ^ (D.N - D.p), ‖D.Ystar y k‖ ≤ 4 * P.lam)
    (hc44 : 0 ≤ c44) (hc47 : 0 ≤ c47) (h45 : 6 * P.a₁ ≤ c45) (h48 : 2 * P.a₁ ≤ c48)
    (h44 : 217 * c44 * P.a₁ ^ 2 ≤ 1) (h47 : 217 * c47 * P.a₁ ^ 2 ≤ 1) (h43 : P.a₂ ≤ c43)
    (h46 : P.a₂ ≤ c46)
    (h72 : ∀ n k : ℕ, 1 ≤ n → n ≤ D.N → k < 2 ^ (D.N - n) →
      S8Data.ratio P d D.p n ≤ c43 →
      max (max ‖blockSum (D.Zlev y 0) n k‖ ‖blockSum y n k‖) ‖blockDiff (D.Zlev y 0) n k‖ ≤
        c45 * 2 ^ n / S8Data.dt P d →
      ‖blockDiff (D.Zlev y 0) n k - blockDiff y n k‖ ≤
        c44 * (d : ℝ) ^ 2 * P.τ ^ 2 / (2 : ℝ) ^ ((n : ℝ) / 2) *
          (1 + (2 : ℝ) ^ (-(3 * (n : ℝ) / 2)) *
            max (‖blockSum (D.Zlev y 0) n k‖ ^ 3) (‖blockDiff (D.Zlev y 0) n k‖ ^ 3)) +
        ‖blockSum (D.Zlev y 0) n k - blockSum y n k‖ / 8)
    (h73 : S8Data.ratio P d D.p D.N ≤ c46 →
      ‖blockSum (D.Zlev y 0) D.N 0‖ ≤ c48 * 2 ^ D.N / S8Data.dt P d →
      ‖blockSum (D.Zlev y 0) D.N 0 - blockSum y D.N 0‖ ≤
        c47 * (d : ℝ) ^ 2 * P.τ ^ 2 * (2 : ℝ) ^ (-((D.N : ℝ) / 2)) *
          (1 + (2 : ℝ) ^ (-(3 * (D.N : ℝ) / 2)) * ‖blockSum (D.Zlev y 0) D.N 0‖ ^ 3)) :
    D.deltaN y j + D.rhoN P y j ≤ D.deltaNp y j + D.rhoNp P y j + D.gammaN P y j := by
  have h830 := Z8b_830 D y hj1
  unfold S8Data.gammaN
  by_cases hν : D.nuN P y j ≤ D.N
  · rw [if_pos hν]
    have := Z8b_case1 D P y j c43 c44 c45 c46 c47 c48 hv1 hv2 hd hτ hlam ha1 ha1w ha12 hp4 hpv
      hpN hj1 hj hY hYs hc44 hc47 h45 h48 h44 h47 h43 h46 h72 h73 hν
    linarith
  · rw [if_neg hν]
    have := Z8b_case2 D P y j (by linarith) (by omega) hj1 hj hY hYs
    have : 0 ≤ D.rhoNp P y j := by unfold S8Data.rhoNp; have := P.lam; positivity
    linarith

/-! ## Measurability of the random indices -/

theorem Z8b_meas_sInf {α : Type*} [MeasurableSpace α] (Q : ℕ → α → Prop)
    (hQ : ∀ m, Measurable (Q m)) : Measurable fun a => sInf {m | Q m a} := by
  refine measurable_to_countable' fun k => ?_
  have e : (fun a => sInf {m | Q m a}) ⁻¹' {k} =
      {a | (Q k a ∧ ∀ i, i < k → ¬ Q i a) ∨ ((∀ i, ¬ Q i a) ∧ k = 0)} := by
    ext a
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_setOf_eq]
    constructor
    · intro h
      rcases Set.eq_empty_or_nonempty {m | Q m a} with he | he
      · right
        refine ⟨fun i hi => ?_, by rw [← h, he, Nat.sInf_empty]⟩
        have : i ∈ {m | Q m a} := hi
        rw [he] at this; exact this
      · left
        rw [← h]
        exact ⟨Nat.sInf_mem he, fun i hi => Nat.notMem_of_lt_sInf hi⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, rfl⟩)
      · refine le_antisymm (Nat.sInf_le h1) ?_
        by_contra hlt
        push_neg at hlt
        exact h2 _ hlt (Nat.sInf_mem (s := {m | Q m a}) ⟨k, h1⟩)
      · have : {m | Q m a} = ∅ := Set.eq_empty_of_forall_notMem fun i hi => h1 i hi
        rw [this, Nat.sInf_empty]
  rw [e]
  refine measurableSet_setOfPred.2 (Measurable.or ((hQ k).and (Measurable.forall fun i =>
    measurable_const.imp (hQ i).not)) ((Measurable.forall fun i => (hQ i).not).and
      measurable_const))

theorem Z8b_meas_le {α : Type*} [MeasurableSpace α] {f : α → ℝ} (hf : Measurable f) (c : ℝ) :
    Measurable fun a => f a ≤ c :=
  measurableSet_setOfPred.1 (measurableSet_le hf measurable_const)

theorem Z8b_meas_gt {α : Type*} [MeasurableSpace α] {f : α → ℝ} (hf : Measurable f) (c : ℝ) :
    Measurable fun a => f a > c :=
  measurableSet_setOfPred.1 (measurableSet_lt measurable_const hf)

theorem Z8b_meas_betaN {α : Type*} [MeasurableSpace α] (D : S8Data d) (P : S8Par) (j : ℕ)
    (Y : α → ℕ → Vec d) (hY : ∀ i, Measurable fun a => Y a i) :
    Measurable fun a => D.betaN P (Y a) j := by
  have hV : ∀ n, Measurable fun a => ‖D.Vn (Y a) j n‖ := fun n => by
    unfold S8Data.Vn blockSum
    exact (Finset.measurable_sum _ fun i _ => hY i).norm
  unfold S8Data.betaN
  refine Measurable.ite (measurableSet_setOfPred.2 (measurable_const.or (Z8b_meas_gt (hV _) _)))
    measurable_const (Z8b_meas_sInf _ fun m => ?_)
  exact measurable_const.and (measurable_const.and (measurable_const.and (Measurable.forall
    fun n => measurable_const.imp (measurable_const.imp (Z8b_meas_le (hV n) _)))))

/-! ## `γ_j(N)` as a function of the non-block-start summands -/

/-- `ν` (8.35)–(8.36) as a function of the sequences `n ↦ U_0^{(n)}`, `n ↦ S_0^{{n}}`. -/
def Z8b_nuG (D : S8Data d) (P : S8Par) (u s : ℕ → Vec d) : ℕ :=
  if S8Data.ratio P d D.p D.N > P.a₂ ∨ ‖u D.N‖ > P.a₁ * 2 ^ D.N / S8Data.dt P d ∨
      ‖s D.N‖ > P.a₁ * 2 ^ D.N / S8Data.dt P d then D.N + 1
  else sInf {m : ℕ | D.p ≤ m ∧ m ≤ D.N ∧ S8Data.ratio P d D.p m ≤ P.a₂ ∧
    ∀ n, m ≤ n → n ≤ D.N →
      ‖s n‖ ≤ P.a₁ * 2 ^ n / S8Data.dt P d ∧
      ‖u n‖ ≤ P.a₁ * (2 : ℝ) ^ ((1 - P.v) * m + P.v * n) / S8Data.dt P d}

/-- `γ` (8.38) as a function of the sequences `n ↦ U_0^{(n)}`, `n ↦ S_0^{{n}}`. -/
def Z8b_gammaG (D : S8Data d) (P : S8Par) (u s : ℕ → Vec d) : ℝ :=
  if Z8b_nuG D P u s ≤ D.N then 10 * P.lam * 2 ^ Z8b_nuG D P u s
  else ‖u D.N‖ + ‖s D.N‖ + 22 * P.lam * 2 ^ D.N

theorem Z8b_gammaN_eq (D : S8Data d) (P : S8Par) (y : ℕ → Vec d) (j : ℕ) :
    D.gammaN P y j = Z8b_gammaG D P (fun n => D.U0 y j n) (fun n => D.S0brace y j n) := rfl

theorem Z8b_gammaG_congr (D : S8Data d) (P : S8Par) {u s u' s' : ℕ → Vec d} (hpN : D.p ≤ D.N)
    (h : ∀ n, D.p ≤ n → n ≤ D.N → u n = u' n ∧ s n = s' n) :
    Z8b_gammaG D P u s = Z8b_gammaG D P u' s' := by
  have hN := h D.N hpN le_rfl
  have hs : {m : ℕ | D.p ≤ m ∧ m ≤ D.N ∧ S8Data.ratio P d D.p m ≤ P.a₂ ∧
      ∀ n, m ≤ n → n ≤ D.N →
        ‖s n‖ ≤ P.a₁ * 2 ^ n / S8Data.dt P d ∧
        ‖u n‖ ≤ P.a₁ * (2 : ℝ) ^ ((1 - P.v) * m + P.v * n) / S8Data.dt P d} =
      {m : ℕ | D.p ≤ m ∧ m ≤ D.N ∧ S8Data.ratio P d D.p m ≤ P.a₂ ∧
      ∀ n, m ≤ n → n ≤ D.N →
        ‖s' n‖ ≤ P.a₁ * 2 ^ n / S8Data.dt P d ∧
        ‖u' n‖ ≤ P.a₁ * (2 : ℝ) ^ ((1 - P.v) * m + P.v * n) / S8Data.dt P d} := by
    ext m
    simp only [Set.mem_setOf_eq]
    refine and_congr_right fun h1 => and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun n => imp_congr_right fun hn1 => imp_congr_right fun hn2 => ?_
    rw [(h n (h1.trans hn1) hn2).1, (h n (h1.trans hn1) hn2).2]
  have hnu : Z8b_nuG D P u s = Z8b_nuG D P u' s' := by
    unfold Z8b_nuG; rw [hN.1, hN.2, hs]
  unfold Z8b_gammaG; rw [hnu, hN.1, hN.2]

theorem Z8b_meas_gammaG {α : Type*} [MeasurableSpace α] (D : S8Data d) (P : S8Par)
    (u s : α → ℕ → Vec d) (hu : ∀ n, Measurable fun a => u a n)
    (hs : ∀ n, Measurable fun a => s a n) :
    Measurable fun a => Z8b_gammaG D P (u a) (s a) := by
  have hnu : Measurable fun a => Z8b_nuG D P (u a) (s a) := by
    unfold Z8b_nuG
    refine Measurable.ite (measurableSet_setOfPred.2 (measurable_const.or
      ((Z8b_meas_gt (hu _).norm _).or (Z8b_meas_gt (hs _).norm _))))
      measurable_const (Z8b_meas_sInf _ fun m => ?_)
    exact measurable_const.and (measurable_const.and (measurable_const.and (Measurable.forall
      fun n => measurable_const.imp (measurable_const.imp
        ((Z8b_meas_le (hs n).norm _).and (Z8b_meas_le (hu n).norm _))))))
  unfold Z8b_gammaG
  refine Measurable.ite (hnu (MeasurableSet.of_discrete (s := {k : ℕ | k ≤ D.N})))
    ((Measurable.of_discrete (f := fun k : ℕ => 10 * P.lam * (2 : ℝ) ^ k)).comp hnu)
    ((((hu _).norm.add (hs _).norm)).add measurable_const)

/-- the non-block-start part of a family (block starts replaced by `0`). -/
def Z8b_Wm (p N : ℕ) (b : Fin (2 ^ N) → Vec d) : ℕ → Vec d :=
  fun r => if 2 ^ p ∣ r then 0 else ext0 b r

theorem Z8b_meas_Wm (p N r : ℕ) : Measurable fun b : Fin (2 ^ N) → Vec d => Z8b_Wm p N b r := by
  unfold Z8b_Wm
  by_cases h : 2 ^ p ∣ r
  · simp only [h, if_true]; exact measurable_const
  · simp only [h, if_false]; exact ZQ_measurable_ext0 r

theorem Z8b_ps_split (Z : ℕ → Vec d) (q : ℕ) (hq : 0 < q) {j : ℕ} (hj : 1 ≤ j) :
    partialSum Z j = partialSum (fun r => if q ∣ r then 0 else Z r) j +
      partialSum (fun k => Z (k * q)) ((j - 1) / q + 1) := by
  have h1 : partialSum Z j = partialSum (fun r => if q ∣ r then 0 else Z r) j +
      partialSum (fun r => if q ∣ r then Z r else 0) j := by
    unfold partialSum; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> simp
  rw [h1]
  congr 1
  obtain ⟨a, rfl⟩ : ∃ a, j = a + 1 := ⟨j - 1, by omega⟩
  unfold partialSum
  rw [Z8b_count q hq _ (fun r hr => by simp [hr]) a, Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp

theorem Z8b_ps_split' (Z : ℕ → Vec d) (q : ℕ) (hq : 0 < q) (c : ℕ) :
    partialSum Z (c * q) = partialSum (fun r => if q ∣ r then 0 else Z r) (c * q) +
      partialSum (fun k => Z (k * q)) c := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp [partialSum]
  · rw [Z8b_ps_split Z q hq (Nat.one_le_iff_ne_zero.2 (by positivity))]
    congr 2
    have hA : q ≤ c * q := Nat.le_mul_of_pos_left q hc
    have e1 : (c - 1) * q = c * q - q := by rw [Nat.sub_mul, one_mul]
    have e2 : (c - 1 + 1) * q = c * q := by rw [Nat.sub_add_cancel hc]
    have : (c * q - 1) / q = c - 1 :=
      Nat.div_eq_of_lt_le (by rw [e1]; omega) (by rw [e2]; omega)
    omega

theorem Z8b_block_ps (x : ℕ → Vec d) (n l : ℕ) :
    blockSum x n l = partialSum x ((l + 1) * 2 ^ n) - partialSum x (l * 2 ^ n) := by
  unfold blockSum partialSum
  rw [Finset.sum_Ico_eq_sub _ (Nat.mul_le_mul_right _ (Nat.le_succ l))]

theorem Z8b_ps_congr {x x' : ℕ → Vec d} {A N : ℕ} (h : ∀ i < 2 ^ N, x i = x' i)
    (hA : A ≤ 2 ^ N) : partialSum x A = partialSum x' A :=
  Finset.sum_congr rfl fun i hi => h i (lt_of_lt_of_le (Finset.mem_range.1 hi) hA)

/-- `U_0^{(n)}` and `S_0^{{n}}` are sums of non-block-start outputs of the level-0 scheme. -/
theorem Z8b_mask (D : S8Data d) (y : Fin (2 ^ D.N) → Vec d) {j : ℕ} (hj1 : 1 ≤ j)
    (hj : j ≤ 2 ^ D.N) :
    ∀ n, D.p ≤ n → n ≤ D.N →
      D.U0 (ext0 y) j n =
        blockSum (Z8b_Wm D.p D.N (schemeMap (D.SG 0) (D.SF 0) D.N y)) n (lIdx n j) ∧
      D.S0brace (ext0 y) j n =
        partialSum (Z8b_Wm D.p D.N (schemeMap (D.SG 0) (D.SF 0) D.N y))
            (S8Data.kIdx n j * 2 ^ n) -
          partialSum (Z8b_Wm D.p D.N (schemeMap (D.SG 0) (D.SF 0) D.N y)) j := by
  set Zs := D.Zlev (ext0 y) 0 with hZs
  set W : ℕ → Vec d := fun r => if 2 ^ D.p ∣ r then 0 else Zs r with hW
  have hWm : ∀ r < 2 ^ D.N, W r = Z8b_Wm D.p D.N (schemeMap (D.SG 0) (D.SF 0) D.N y) r := by
    intro r hr
    simp only [hW, Z8b_Wm]
    split_ifs
    · rfl
    · rw [hZs, Z8a_Zlev_zero]
      simp only [ext0, hr, dite_true, schemeMap, restr]
  have hYs : D.Ystar (ext0 y) = fun k => Zs (k * 2 ^ D.p) := rfl
  intro n hpn hnN
  have hq : 0 < 2 ^ D.p := by positivity
  have e2 : ∀ c, c * 2 ^ n = (c * 2 ^ (n - D.p)) * 2 ^ D.p := by
    intro c; rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hpn]
  have hl := Z8b_lIdx_lt hj1 hj hnN
  have hU : D.U0 (ext0 y) j n = blockSum W n (lIdx n j) := by
    unfold S8Data.U0 S8Data.Un S8Data.Vstar
    rw [Z8b_lIdx_iIdx D hj1 hpn, ← hZs, hYs, Z8b_block_ps Zs, Z8b_block_ps _ (n - D.p),
      Z8b_block_ps W, e2 (lIdx n j + 1), e2 (lIdx n j), Z8b_ps_split' Zs _ hq,
      Z8b_ps_split' Zs _ hq]
    abel
  have hS : D.S0brace (ext0 y) j n = partialSum W (S8Data.kIdx n j * 2 ^ n) - partialSum W j := by
    unfold S8Data.S0brace S8Data.iIdx
    rw [← hZs, hYs, e2 (S8Data.kIdx n j), Z8b_ps_split' Zs _ hq, Z8b_ps_split Zs _ hq hj1]
    abel
  refine ⟨?_, ?_⟩
  · rw [hU]
    refine Z8a_blockSum_congr hWm ?_
    calc (lIdx n j + 1) * 2 ^ n ≤ 2 ^ (D.N - n) * 2 ^ n := Nat.mul_le_mul_right _ hl
      _ = 2 ^ D.N := by rw [← pow_add, Nat.sub_add_cancel hnN]
  · rw [hS, Z8b_ps_congr hWm (Z8b_kIdx_le hj1 hj hnN), Z8b_ps_congr hWm hj]

theorem Z8b_gamma_eq (D : S8Data d) (P : S8Par) (y : Fin (2 ^ D.N) → Vec d) {j : ℕ}
    (hj1 : 1 ≤ j) (hj : j ≤ 2 ^ D.N) (hpN : D.p ≤ D.N) :
    D.gammaN P (ext0 y) j = Z8b_gammaG D P
      (fun n => blockSum (Z8b_Wm D.p D.N (schemeMap (D.SG 0) (D.SF 0) D.N y)) n (lIdx n j))
      (fun n => partialSum (Z8b_Wm D.p D.N (schemeMap (D.SG 0) (D.SF 0) D.N y))
          (S8Data.kIdx n j * 2 ^ n) -
        partialSum (Z8b_Wm D.p D.N (schemeMap (D.SG 0) (D.SF 0) D.N y)) j) := by
  rw [Z8b_gammaN_eq]
  exact Z8b_gammaG_congr D P hpN fun n h1 h2 => Z8b_mask D y hj1 hj n h1 h2

/-! ## Locality of `δ_j(N)`, `β_j(N)` -/

theorem Z8b_betaN_congr (D : S8Data d) (P : S8Par) {y y' : ℕ → Vec d}
    (h : ∀ i < 2 ^ D.N, y i = y' i) {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ 2 ^ D.N) :
    D.betaN P y j = D.betaN P y' j := by
  have hV : ∀ n ≤ D.N, D.Vn y j n = D.Vn y' j n := by
    intro n hn
    unfold S8Data.Vn
    refine Z8a_blockSum_congr h ?_
    calc (lIdx n j + 1) * 2 ^ n ≤ 2 ^ (D.N - n) * 2 ^ n :=
          Nat.mul_le_mul_right _ (Z8b_lIdx_lt hj1 hj hn)
      _ = 2 ^ D.N := by rw [← pow_add, Nat.sub_add_cancel hn]
  have hs : {m : ℕ | D.p ≤ m ∧ m ≤ D.N ∧ S8Data.ratio P d D.p m ≤ P.a₂ ∧
      ∀ n, m ≤ n → n ≤ D.N →
        ‖D.Vn y j n‖ ≤ 4 * P.a₁ * (2 : ℝ) ^ ((1 - P.v) * m + P.v * n) / S8Data.dt P d} =
      {m : ℕ | D.p ≤ m ∧ m ≤ D.N ∧ S8Data.ratio P d D.p m ≤ P.a₂ ∧
      ∀ n, m ≤ n → n ≤ D.N →
        ‖D.Vn y' j n‖ ≤ 4 * P.a₁ * (2 : ℝ) ^ ((1 - P.v) * m + P.v * n) / S8Data.dt P d} := by
    ext m
    simp only [Set.mem_setOf_eq]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun n => imp_congr_right fun _ => imp_congr_right fun hn2 => ?_
    rw [hV n hn2]
  unfold S8Data.betaN
  rw [hV D.N le_rfl, hs]

theorem Z8b_deltaN_congr (D : S8Data d) (hKN : D.K * D.p ≤ D.N) {y y' : ℕ → Vec d}
    (h : ∀ i < 2 ^ D.N, y i = y' i) {j : ℕ} (hj : j ≤ 2 ^ D.N) :
    D.deltaN y j = D.deltaN y' j := by
  unfold S8Data.deltaN
  rw [Z8b_ps_congr h hj, Z8b_ps_congr (Z8a_Xt_congr D.K D rfl hKN y y' h) hj]

theorem Z8b_shift_valid (H : SmoothH) (D : S8Data d) (F E : ℕ → Measure (Vec d))
    (hK1 : 1 ≤ D.K) (hV : D.Valid H F E) :
    (Z8a_shift D).Valid H (fun k => F (k * 2 ^ D.p)) (fun k => E (k * 2 ^ D.p)) := by
  intro l hl
  have hl' : l + 1 ≤ D.K := by simp only [Z8a_shift] at hl; omega
  obtain ⟨h1, h2⟩ := hV (l + 1) hl'
  rw [Z8a_sub_eq] at h1 h2
  have e : ∀ k, k * 2 ^ ((l + 1) * D.p) = k * 2 ^ (l * D.p) * 2 ^ D.p := by
    intro k; rw [mul_assoc, ← pow_add]; congr 2; ring
  have es : D.srcLaw H E (l + 1) =
      (Z8a_shift D).srcLaw H (fun k => E (k * 2 ^ D.p)) l := by
    funext k; simp only [S8Data.srcLaw, Z8a_shift, e]
  have hc : (l + 1 < D.K) ↔ (l < D.K - 1) := by omega
  have et : D.tgtLaw H F E (l + 1) =
      (Z8a_shift D).tgtLaw H (fun k => F (k * 2 ^ D.p)) (fun k => E (k * 2 ^ D.p)) l := by
    funext k; simp only [S8Data.tgtLaw, e, hc]
  rw [es] at h1
  rw [et] at h2
  exact ⟨h1, h2⟩

/-! ## Independence of the block-start part and the rest (8.71)–(8.72) -/

open scoped ENNReal in
theorem Z8b_indep {N p : ℕ} (hp : p ≤ N) (μ : Measure (Fin (2 ^ N) → Vec d))
    (T : (Fin (2 ^ N) → Vec d) → (Fin (2 ^ N) → Vec d)) (hT : Measurable T)
    (A B : ℕ → Measure (Vec d)) [∀ k, IsProbabilityMeasure (A k)]
    [∀ k, IsProbabilityMeasure (B k)]
    (hlaw : μ.map T = Measure.pi fun r : Fin (2 ^ N) =>
      if 2 ^ p ∣ (r : ℕ) then A (r / 2 ^ p) else B r)
    (G₁ : (Fin (2 ^ (N - p)) → Vec d) → ℝ≥0∞) (G₂ : (Fin (2 ^ N) → Vec d) → ℝ≥0∞)
    (hG₁ : Measurable G₁) (hG₂ : Measurable G₂)
    (hG₂u : ∀ a b, G₂ (Z8a_unblk hp (a, b)) = G₂ b) :
    ∫⁻ y, G₁ (Z8a_sub hp (T y)) * G₂ (T y) ∂μ =
      (∫⁻ y, G₁ (Z8a_sub hp (T y)) ∂μ) * ∫⁻ y, G₂ (T y) ∂μ := by
  set ν := Measure.pi fun k : Fin (2 ^ (N - p)) => A k
  set ρ := Measure.pi fun r : Fin (2 ^ N) => B r
  have hL : μ.map T = (ν.prod ρ).map (Z8a_unblk hp) := by
    rw [hlaw, Z8a_unblk_law hp A B]
  have key : ∀ g : (Fin (2 ^ N) → Vec d) → ℝ≥0∞, Measurable g →
      ∫⁻ y, g (T y) ∂μ = ∫⁻ q, g (Z8a_unblk hp q) ∂(ν.prod ρ) := by
    intro g hg
    rw [← lintegral_map hg hT, hL, lintegral_map hg (Z8a_measurable_unblk hp)]
  have hs : ∀ q : (Fin (2 ^ (N - p)) → Vec d) × (Fin (2 ^ N) → Vec d),
      Z8a_sub hp (Z8a_unblk hp q) = q.1 := fun q => Z8a_sub_unblk hp q.1 q.2
  have hu : ∀ q : (Fin (2 ^ (N - p)) → Vec d) × (Fin (2 ^ N) → Vec d),
      G₂ (Z8a_unblk hp q) = G₂ q.2 := fun q => hG₂u q.1 q.2
  have m1 : Measurable fun z => G₁ (Z8a_sub hp z) := hG₁.comp (Z8a_measurable_sub hp)
  rw [key (fun z => G₁ (Z8a_sub hp z) * G₂ z) (m1.mul hG₂), key _ m1, key _ hG₂]
  simp only [hs, hu]
  have h1 := lintegral_prod_mul (μ := ν) (ν := ρ) hG₁.aemeasurable hG₂.aemeasurable
  have h2 := lintegral_prod_mul (μ := ν) (ν := ρ) hG₁.aemeasurable
    (aemeasurable_const (b := (1 : ℝ≥0∞)))
  have h3 := lintegral_prod_mul (μ := ν) (ν := ρ) (aemeasurable_const (b := (1 : ℝ≥0∞)))
    hG₂.aemeasurable
  simp only [mul_one, one_mul, lintegral_const, measure_univ] at h1 h2 h3
  rw [h1, h2, h3]

/-! ## Lemma 8.1, conditional on Lemma 7.2 -/

theorem Z8b_coord {N : ℕ} (μ : ℕ → Measure (Vec d)) [∀ i, IsProbabilityMeasure (μ i)]
    (k : Fin (2 ^ N)) (c : ℝ) (h : ∀ᵐ x ∂μ k, ‖x‖ ≤ c) : ∀ᵐ z ∂piLaws N μ, ‖z k‖ ≤ c :=
  ae_iff.2 (Measure.pi_eval_preimage_null (μ := fun k : Fin (2 ^ N) => μ k) (ae_iff.1 h))

set_option maxHeartbeats 1000000 in
theorem lemma_8_1_of_lemma_7_2 (H72 : (Imported.Lemma214 → Imported.Lemma215 → ∀ H : SmoothH, ∃ c₄₃ c₄₄ c₄₅ c₄₆ c₄₇ c₄₈ : ℝ, 0 < c₄₃ ∧ 0 < c₄₄ ∧ 0 < c₄₅ ∧ 0 < c₄₆ ∧
      0 < c₄₇ ∧ 0 < c₄₈ ∧
      ∀ (d N p : ℕ) (τ : ℝ) (F E : ℕ → Measure (Vec d)), 1 ≤ d → 1 ≤ p → p ≤ N → 1 ≤ τ →
        (∀ k, StdSummand d τ (F k)) → (∀ k, ClassA d τ (E k) ∧ SameMom123 (F k) (E k)) →
        let src : ℕ → Measure (Vec d) := fun k => Psi H (E k)
        let tgt : ℕ → Measure (Vec d) := fun k => if k % 2 ^ p = 0 then Psi H (E k) else F k
        ∀ SF SG : CDFSystem d, IsCDFSystem N (piLaws N tgt) SF → IsCDFSystem N (piLaws N src) SG →
          ∀ᵐ y ∂(piLaws N src),
            let X := schemeX SG SF N (ext0 y)
            let Y := ext0 y
            let dt := (d : ℝ) ^ ((3 : ℝ) / 2) * τ
            -- (7.2)
            (∀ n k : ℕ, 1 ≤ n → n ≤ N → k < 2 ^ (N - n) →
              τ ^ 2 * (d : ℝ) ^ 3 * p / (2 : ℝ) ^ ((n : ℝ) - p) ≤ c₄₃ →
              max (max ‖blockSum X n k‖ ‖blockSum Y n k‖) ‖blockDiff X n k‖ ≤ c₄₅ * 2 ^ n / dt →
              ‖blockDiff X n k - blockDiff Y n k‖ ≤
                c₄₄ * (d : ℝ) ^ 2 * τ ^ 2 / (2 : ℝ) ^ ((n : ℝ) / 2) *
                  (1 + (2 : ℝ) ^ (-(3 * (n : ℝ) / 2)) *
                    max (‖blockSum X n k‖ ^ 3) (‖blockDiff X n k‖ ^ 3)) +
                ‖blockSum X n k - blockSum Y n k‖ / 8) ∧
            -- (7.3)
            (τ ^ 2 * (d : ℝ) ^ 3 * p / (2 : ℝ) ^ ((N : ℝ) - p) ≤ c₄₆ →
              ‖blockSum X N 0‖ ≤ c₄₈ * 2 ^ N / dt →
              ‖blockSum X N 0 - blockSum Y N 0‖ ≤
                c₄₇ * (d : ℝ) ^ 2 * τ ^ 2 * (2 : ℝ) ^ (-((N : ℝ) / 2)) *
                  (1 + (2 : ℝ) ^ (-(3 * (N : ℝ) / 2)) * ‖blockSum X N 0‖ ^ 3)))) :
    (Imported.Lemma214 → Imported.Lemma215 → ∀ (H : SmoothH) (v : ℝ), 5 / 8 ≤ v → v < 2 / 3 →
      ∃ ab : ℝ, 0 < ab ∧ ∀ a₁ a₂ : ℝ, 0 < a₁ → a₁ ≤ ab → 0 < a₂ → a₂ ≤ ab → a₂ ≤ a₁ ^ 2 →
        ∀ (d : ℕ) (τ lam : ℝ) (F E : ℕ → Measure (Vec d)), Sec8Hyp d τ lam F E →
        ∀ D : S8Data d, D.p = sec8p v a₁ lam τ d →
          D.N = sec8M a₂ τ d D.p + D.K * D.p → 1 ≤ D.K → D.Valid H F E →
          let P : S8Par := ⟨v, a₁, a₂, lam, τ⟩
          let src := piLaws D.N fun k => Psi H (E k)
          ∀ j : ℕ, 1 ≤ j → j ≤ 2 ^ D.N →
            (∀ᵐ y ∂src, D.deltaN (ext0 y) j + D.rhoN P (ext0 y) j ≤
              D.deltaNp (ext0 y) j + D.rhoNp P (ext0 y) j + D.gammaN P (ext0 y) j) ∧
            ∀ ε : ℝ, 0 < ε →
              ∫⁻ y, ENNReal.ofReal (Real.exp (ε * (D.deltaN (ext0 y) j + D.rhoN P (ext0 y) j)))
                  ∂src ≤
                (∫⁻ y, ENNReal.ofReal
                    (Real.exp (ε * (D.deltaNp (ext0 y) j + D.rhoNp P (ext0 y) j))) ∂src) *
                  ∫⁻ y, ENNReal.ofReal (Real.exp (ε * D.gammaN P (ext0 y) j)) ∂src) := by
  intro h214 h215 H v hv1 hv2
  obtain ⟨c43, c44, c45, c46, c47, c48, hc43, hc44, hc45, hc46, hc47, hc48, h72⟩ :=
    H72 h214 h215 H
  have hr1 : (2 : ℝ) ^ (-(2 - 3 * v)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hr0 : 0 < (2 : ℝ) ^ (-(2 - 3 * v)) := by positivity
  have hW : 0 < 4 + 2 / (1 - (2 : ℝ) ^ (-(2 - 3 * v))) := by
    have : 0 < 1 - (2 : ℝ) ^ (-(2 - 3 * v)) := by linarith
    positivity
  refine ⟨min (min (min (c45 / 6) (c48 / 2)) (min (1 / (217 * c44 + 1)) (1 / (217 * c47 + 1))))
    (min (min c43 c46) (min 1 (1 / (4 + 2 / (1 - (2 : ℝ) ^ (-(2 - 3 * v))))))),
    lt_min (lt_min (lt_min (by positivity) (by positivity))
      (lt_min (by positivity) (by positivity))) (lt_min (lt_min hc43 hc46)
        (lt_min one_pos (by positivity))), ?_⟩
  intro a₁ a₂ ha1 ha1b ha2 ha2b ha12 d τ lam F E hS8 D hpD hND hK hV
  simp only [le_min_iff] at ha1b ha2b
  obtain ⟨⟨⟨b1, b2⟩, b3, b4⟩, ⟨_, _⟩, b7, b8⟩ := ha1b
  obtain ⟨_, ⟨b5', b6'⟩, b7', _⟩ := ha2b
  intro P src j hj1 hj
  obtain ⟨hd, hτ, hlam, hFE⟩ := hS8
  have hFp : ∀ k, IsProbabilityMeasure (F k) := fun k => (hFE k).1.1.2.1
  have hEp : ∀ k, IsProbabilityMeasure (E k) := fun k => (hFE k).2.1.2.1
  have hPs : ∀ k, IsProbabilityMeasure (Psi H (E k)) := fun k => by
    haveI := hEp k; infer_instance
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdt0 : 0 < (d : ℝ) ^ ((3 : ℝ) / 2) * τ :=
    mul_pos (Real.rpow_pos_of_pos (by linarith) _) (by linarith)
  obtain ⟨hp4, hpv⟩ := Z8b_sec8p v a₁ lam τ d (by linarith) ha1 hdt0
  rw [← hpD] at hp4 hpv
  have hM := Z8b_sec8M a₂ τ d D.p ha2 (by
    have h1 : (1 : ℝ) ≤ τ ^ 2 := one_le_pow₀ hτ
    have h2 : (1 : ℝ) ≤ (d : ℝ) ^ 3 := one_le_pow₀ hd'
    have h3 : (1 : ℝ) ≤ D.p := by exact_mod_cast (show 1 ≤ D.p by omega)
    have := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
    linarith)
  have hKp : D.p ≤ D.K * D.p := Nat.le_mul_of_pos_left _ hK
  have hpN2 : D.p ≤ D.N - D.p := by omega
  have hpN : D.p ≤ D.N := by omega
  have hKN : D.K * D.p ≤ D.N := by omega
  have hp1 : 1 ≤ D.p := by omega
  -- constants
  have k1 : 6 * a₁ ≤ c45 := by linarith
  have k2 : 2 * a₁ ≤ c48 := by linarith
  have k3 : ∀ c : ℝ, 0 < c → a₁ ≤ 1 / (217 * c + 1) → 217 * c * a₁ ^ 2 ≤ 1 := by
    intro c hc h
    have h' : a₁ * (217 * c + 1) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at h
    nlinarith
  have k5 : a₁ * (4 + 2 / (1 - (2 : ℝ) ^ (-(2 - 3 * v)))) ≤ 1 := by
    rwa [le_div_iff₀ hW] at b8
  -- level-0 validity
  obtain ⟨hSG, hSF⟩ := hV 0 (Nat.zero_le _)
  have hsrc : D.srcLaw H E 0 = fun k => Psi H (E k) := by funext k; simp [S8Data.srcLaw]
  have htgt : D.tgtLaw H F E 0 = fun k => if k % 2 ^ D.p = 0 then Psi H (E k) else F k := by
    funext k; simp [S8Data.tgtLaw, show 0 < D.K by omega]
  rw [Z8a_e0, hsrc] at hSG
  rw [Z8a_e0, htgt] at hSF
  have h7 := h72 d D.N D.p τ F E hd hp1 hpN hτ (fun k => (hFE k).1)
    (fun k => ⟨(hFE k).2.1, (hFE k).2.2.1⟩) (D.SF 0) (D.SG 0) hSF hSG
  set T := schemeMap (D.SG 0) (D.SF 0) D.N with hT
  have hTlaw : src.map T =
      piLaws D.N (fun k => if k % 2 ^ D.p = 0 then Psi H (E k) else F k) :=
    claim_5_0 d D.N _ (fun k => Psi H (E k)) (fun k => by split_ifs; exact hPs k; exact hFp k)
      hPs (fun k => by haveI := hEp k; exact Z8a_psi_ac H (E k)) (D.SF 0) (D.SG 0) hSF hSG
  have hTm : Measurable T := Z8a_measurable_schemeMap (ZQ_good_of hSG) (ZQ_good_of hSF)
  have hΨ : ∀ k, ∀ᵐ x ∂Psi H (E k), ‖x‖ ≤ 4 * lam := fun k =>
    eq_8_9 H d (E k) lam hlam (hEp k) (hFE k).2.2.2
  have hYae : ∀ᵐ y ∂src, ∀ k < 2 ^ D.N, ‖ext0 y k‖ ≤ 4 * lam := by
    have : ∀ᵐ y ∂src, ∀ k : Fin (2 ^ D.N), ‖y k‖ ≤ 4 * lam :=
      ae_all_iff.2 fun k => Z8b_coord _ k _ (hΨ k)
    filter_upwards [this] with y hy k hk
    simp only [ext0, hk, dite_true]
    exact hy _
  have hYsae : ∀ᵐ y ∂src, ∀ k < 2 ^ (D.N - D.p), ‖D.Ystar (ext0 y) k‖ ≤ 4 * lam := by
    haveI : ∀ k, IsProbabilityMeasure
        ((fun k => if k % 2 ^ D.p = 0 then Psi H (E k) else F k) k) := fun k => by
      dsimp only; split_ifs; exact hPs k; exact hFp k
    have h1 : ∀ᵐ z ∂(src.map T), ∀ k : Fin (2 ^ (D.N - D.p)),
        ‖z ⟨k * 2 ^ D.p, Z8a_mul_lt hpN k.2⟩‖ ≤ 4 * lam := by
      rw [hTlaw]
      refine ae_all_iff.2 fun k => Z8b_coord _ _ _ ?_
      simp only [Nat.mul_mod_left, if_true]
      exact hΨ _
    have h2 := ae_of_ae_map hTm.aemeasurable h1
    filter_upwards [h2] with y hy k hk
    rw [Z8a_Ystar_eq D y hpN k hk]
    simp only [ext0, hk, dite_true, Z8a_sub]
    exact hy ⟨k, hk⟩
  have h840 : ∀ᵐ y ∂src, D.deltaN (ext0 y) j + D.rhoN P (ext0 y) j ≤
      D.deltaNp (ext0 y) j + D.rhoNp P (ext0 y) j + D.gammaN P (ext0 y) j := by
    filter_upwards [h7, hYae, hYsae] with y h7y hy hys
    dsimp only at h7y
    rw [← Z8a_Zlev_zero] at h7y
    obtain ⟨h7a, h7b⟩ := h7y
    exact Z8b_core D P (ext0 y) j c43 c44 c45 c46 c47 c48 hv1 hv2 hd hτ hlam ha1 k5 ha12 hp4 hpv
      hpN2 hj1 hj hy hys hc44.le hc47.le k1 k2 (k3 c44 hc44 b3) (k3 c47 hc47 b4) b5' b6' h7a h7b
  refine ⟨h840, fun ε hε => ?_⟩
  -- the block-start part: `δ_i(N-p) + ρ_i(N-p)` as a measurable function of `Y_*`
  set D' := Z8a_shift D with hD'
  have hKN' := Z8a_shift_KN D hKN
  have hV' := Z8b_shift_valid H D F E hK hV
  have hmap : Measurable D'.map :=
    (Z8a_main H (D.K - 1) D' (fun k => F (k * 2 ^ D.p)) (fun k => E (k * 2 ^ D.p)) rfl hp1 hKN'
      (fun k => hFp _) (fun k => hEp _) hV').1
  have hi1 : 1 ≤ D.iIdx j := Nat.le_add_left _ _
  have hiN : D.iIdx j ≤ 2 ^ (D.N - D.p) := Z8b_iIdx_le D hj1 hj hpN
  let Φ₁ : (Fin (2 ^ (D.N - D.p)) → Vec d) → ℝ := fun a =>
    D'.deltaN (ext0 a) (D.iIdx j) + D'.rhoN P (ext0 a) (D.iIdx j)
  have hΦ₁ : Measurable Φ₁ := by
    have hXt : ∀ r < 2 ^ (D.N - D.p),
        Measurable fun a : Fin (2 ^ (D.N - D.p)) → Vec d => D'.Xt (ext0 a) r := fun r hr =>
      (measurable_pi_apply (⟨r, hr⟩ : Fin (2 ^ D'.N))).comp hmap
    show Measurable fun a => D'.deltaN (ext0 a) (D.iIdx j) + D'.rhoN P (ext0 a) (D.iIdx j)
    refine Measurable.add ?_ ?_
    · show Measurable fun a : Fin (2 ^ (D.N - D.p)) → Vec d =>
        ‖∑ r ∈ Finset.range (D.iIdx j), ext0 a r - ∑ r ∈ Finset.range (D.iIdx j), D'.Xt (ext0 a) r‖
      exact ((Finset.measurable_sum _ fun r _ => ZQ_measurable_ext0 r).sub
        (Finset.measurable_sum _ fun r hr =>
          hXt r (lt_of_lt_of_le (Finset.mem_range.1 hr) hiN))).norm
    · show Measurable fun a : Fin (2 ^ (D.N - D.p)) → Vec d =>
        5 * P.lam * (2 : ℝ) ^ D'.betaN P (ext0 a) (D.iIdx j)
      exact (Measurable.of_discrete (f := fun k : ℕ => 5 * P.lam * (2 : ℝ) ^ k)).comp
        (Z8b_meas_betaN D' P (D.iIdx j) (fun a => ext0 a) fun r => ZQ_measurable_ext0 r)
  have hΦ₁eq : ∀ y, D.deltaNp (ext0 y) j + D.rhoNp P (ext0 y) j = Φ₁ (Z8a_sub hpN (T y)) := by
    intro y
    have hag : ∀ k < 2 ^ D'.N, D.Ystar (ext0 y) k = ext0 (Z8a_sub hpN (T y)) k :=
      Z8a_Ystar_eq D y hpN
    rw [Z8a_deltaNp_shift D hK, Z8a_rhoNp_shift]
    show D'.deltaN _ (D.iIdx j) + 5 * P.lam * 2 ^ D'.betaN P _ (D.iIdx j) =
      D'.deltaN _ (D.iIdx j) + 5 * P.lam * 2 ^ D'.betaN P _ (D.iIdx j)
    rw [Z8b_deltaN_congr D' hKN' hag hiN, Z8b_betaN_congr D' P hag hi1 hiN]
  -- the rest: `γ_j(N)` as a measurable function of the non-block-start outputs
  let Γ : (Fin (2 ^ D.N) → Vec d) → ℝ := fun z => Z8b_gammaG D P
    (fun n => blockSum (Z8b_Wm D.p D.N z) n (lIdx n j))
    (fun n => partialSum (Z8b_Wm D.p D.N z) (S8Data.kIdx n j * 2 ^ n) -
      partialSum (Z8b_Wm D.p D.N z) j)
  have hΓ : Measurable Γ := by
    refine Z8b_meas_gammaG D P _ _ (fun n => ?_) (fun n => ?_)
    · unfold blockSum
      exact Finset.measurable_sum _ fun r _ => Z8b_meas_Wm D.p D.N r
    · unfold partialSum
      exact (Finset.measurable_sum _ fun r _ => Z8b_meas_Wm D.p D.N r).sub
        (Finset.measurable_sum _ fun r _ => Z8b_meas_Wm D.p D.N r)
  have hΓeq : ∀ y, D.gammaN P (ext0 y) j = Γ (T y) := fun y => Z8b_gamma_eq D P y hj1 hj hpN
  have hWu : ∀ (a : Fin (2 ^ (D.N - D.p)) → Vec d) (b : Fin (2 ^ D.N) → Vec d), Z8b_Wm D.p D.N (Z8a_unblk hpN (a, b)) = Z8b_Wm D.p D.N b := by
    intro a b
    funext r
    unfold Z8b_Wm ext0
    by_cases h : 2 ^ D.p ∣ r
    · simp only [h, if_true]
    · simp only [h, if_false]
      split_ifs with hr
      · simp only [Z8a_unblk, h, if_false]
      · rfl
  have hΓu : ∀ (a : Fin (2 ^ (D.N - D.p)) → Vec d) (b : Fin (2 ^ D.N) → Vec d), Γ (Z8a_unblk hpN (a, b)) = Γ b := by
    intro a b; simp only [Γ, hWu]
  -- the law of the level-0 output
  have hlaw : src.map T = Measure.pi fun r : Fin (2 ^ D.N) =>
      if 2 ^ D.p ∣ (r : ℕ) then (fun k => Psi H (E (k * 2 ^ D.p))) (r / 2 ^ D.p) else F r := by
    rw [hTlaw]
    unfold piLaws
    congr 1
    funext r
    dsimp only
    by_cases h : 2 ^ D.p ∣ (r : ℕ)
    · rw [if_pos (Nat.mod_eq_zero_of_dvd h), if_pos h, Nat.div_mul_cancel h]
    · rw [if_neg (fun h' => h (Nat.dvd_of_mod_eq_zero h')), if_neg h]
  haveI : ∀ k, IsProbabilityMeasure ((fun k => Psi H (E (k * 2 ^ D.p))) k) := fun k => hPs _
  have hmain := Z8b_indep hpN src T hTm (fun k => Psi H (E (k * 2 ^ D.p))) F hlaw
    (fun a => ENNReal.ofReal (Real.exp (ε * Φ₁ a))) (fun z => ENNReal.ofReal (Real.exp (ε * Γ z)))
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul hΦ₁)))
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul hΓ)))
    (fun a b => by simp only [hΓu])
  calc ∫⁻ y, ENNReal.ofReal (Real.exp (ε * (D.deltaN (ext0 y) j + D.rhoN P (ext0 y) j))) ∂src
      ≤ ∫⁻ y, ENNReal.ofReal (Real.exp (ε * Φ₁ (Z8a_sub hpN (T y)))) *
          ENNReal.ofReal (Real.exp (ε * Γ (T y))) ∂src := by
        refine lintegral_mono_ae ?_
        filter_upwards [h840] with y hy
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← hΦ₁eq, ← hΓeq]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left hy hε.le
    _ = (∫⁻ y, ENNReal.ofReal (Real.exp (ε * Φ₁ (Z8a_sub hpN (T y)))) ∂src) *
          ∫⁻ y, ENNReal.ofReal (Real.exp (ε * Γ (T y))) ∂src := hmain
    _ = _ := by
        have e1 : ∫⁻ y, ENNReal.ofReal (Real.exp (ε * Φ₁ (Z8a_sub hpN (T y)))) ∂src =
            ∫⁻ y, ENNReal.ofReal
              (Real.exp (ε * (D.deltaNp (ext0 y) j + D.rhoNp P (ext0 y) j))) ∂src :=
          lintegral_congr fun y => by rw [hΦ₁eq]
        have e2 : ∫⁻ y, ENNReal.ofReal (Real.exp (ε * Γ (T y))) ∂src =
            ∫⁻ y, ENNReal.ofReal (Real.exp (ε * D.gammaN P (ext0 y) j)) ∂src :=
          lintegral_congr fun y => by rw [hΓeq]
        rw [e1, e2]

end Zaitsev.Proved
