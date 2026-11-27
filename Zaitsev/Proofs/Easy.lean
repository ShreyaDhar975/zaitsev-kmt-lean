import Zaitsev.Imported

/-!
# Zaitsev (1998): elementary statements (WP7c, WP2-helpers, easy items)

Proofs of the statements that need no `ClassA` foundations and neither Lemma 2.14 nor 2.15.
-/

open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

namespace Zaitsev.Proved

/-! ## WP7c: combinatorics of the dyadic scheme -/

/-- **Remark 5.4** (p. 69): `U_{n, l_{n,m}}` is the block of `2^n` summands containing `X_m`
(i.e. `l_{n,m}` is characterised by (5.13)).  Elementary. -/
theorem _root_.Zaitsev.remark_5_4 :
    ∀ n m : ℕ, 1 ≤ m → lIdx n m * 2 ^ n < m ∧ m ≤ (lIdx n m + 1) * 2 ^ n := by
  intro n m hm
  unfold lIdx
  have hp : 0 < 2 ^ n := Nat.pow_pos (by norm_num : 0 < 2)
  have h1 := Nat.div_mul_le_self (m - 1) (2 ^ n)
  have h2 := Nat.lt_mul_div_succ (m - 1) hp
  rw [Nat.mul_comm] at h2
  constructor <;> omega

theorem ZEasy_partialSum_sub {d : ℕ} (x : ℕ → Vec d) {a b : ℕ} (h : a ≤ b) :
    partialSum x b - partialSum x a = ∑ i ∈ Finset.Ico a b, x i := by
  unfold partialSum
  rw [Finset.sum_Ico_eq_sub _ h]

theorem ZEasy_blockSum_eq {d : ℕ} (x : ℕ → Vec d) (n l : ℕ) :
    blockSum x n l = partialSum x ((l + 1) * 2 ^ n) - partialSum x (l * 2 ^ n) := by
  unfold blockSum
  rw [ZEasy_partialSum_sub]
  exact Nat.mul_le_mul_right _ (Nat.le_succ l)

theorem ZEasy_blockSum_top {d : ℕ} (x : ℕ → Vec d) (N : ℕ) :
    blockSum x N 0 = partialSum x (2 ^ N) := by
  rw [ZEasy_blockSum_eq]; simp [partialSum]

/-- the coefficients `γ_n(m)` of Lemma 5.1. -/
def ZEasy_gam (m : ℕ) : ℕ → ℝ
  | 0 => 0
  | n + 1 =>
    if lIdx n m % 2 = 0 then ((m : ℝ) - (lIdx n m : ℝ) * 2 ^ n) / 2 ^ (n + 1)
    else ((2 : ℝ) ^ n - ((m : ℝ) - (lIdx n m : ℝ) * 2 ^ n)) / 2 ^ (n + 1)

theorem ZEasy_t_bounds (n m : ℕ) (hm : 1 ≤ m) :
    0 ≤ (m : ℝ) - (lIdx n m : ℝ) * 2 ^ n ∧ (m : ℝ) - (lIdx n m : ℝ) * 2 ^ n ≤ 2 ^ n := by
  obtain ⟨h1, h2⟩ := remark_5_4 n m hm
  have h1' : ((lIdx n m * 2 ^ n : ℕ) : ℝ) ≤ m := by exact_mod_cast h1.le
  have h2' : (m : ℝ) ≤ ((lIdx n m + 1) * 2 ^ n : ℕ) := by exact_mod_cast h2
  push_cast at h1' h2'
  constructor <;> nlinarith

theorem ZEasy_gam_bounds (m : ℕ) (hm : 1 ≤ m) (n : ℕ) : 0 ≤ ZEasy_gam m n ∧ ZEasy_gam m n ≤ 1 := by
  cases n with
  | zero => simp [ZEasy_gam]
  | succ n =>
    obtain ⟨h1, h2⟩ := ZEasy_t_bounds n m hm
    have hp : (0 : ℝ) < 2 ^ n := by positivity
    have hp' : (2 : ℝ) ^ (n + 1) = 2 * 2 ^ n := by ring
    simp only [ZEasy_gam]
    split_ifs
    · rw [hp']
      constructor
      · positivity
      · rw [div_le_one (by positivity)]; linarith
    · rw [hp']
      constructor
      · apply div_nonneg <;> linarith
      · rw [div_le_one (by positivity)]; linarith

theorem ZEasy_lIdx_succ (n m : ℕ) : lIdx (n + 1) m = lIdx n m / 2 := by
  unfold lIdx
  rw [Nat.div_div_eq_div_mul, pow_succ]

/-- the key identity behind Lemma 5.1, for any `m` divisible by `2^n₀`, at every level
`n ≥ n₀`. -/
theorem ZEasy_key {d : ℕ} (x : ℕ → Vec d) (m n₀ : ℕ) (hm : 1 ≤ m) (hdvd : 2 ^ n₀ ∣ m) :
    ∀ j : ℕ,
      partialSum x m - partialSum x (lIdx (n₀ + j) m * 2 ^ (n₀ + j)) =
        (((m : ℝ) - (lIdx (n₀ + j) m : ℝ) * 2 ^ (n₀ + j)) / 2 ^ (n₀ + j)) •
            blockSum x (n₀ + j) (lIdx (n₀ + j) m) +
          ∑ k ∈ Finset.Ioc n₀ (n₀ + j), ZEasy_gam m k • blockDiff x k (lIdx k m) := by
  intro j
  induction j with
  | zero =>
    obtain ⟨q, rfl⟩ := hdvd
    have hp : 0 < 2 ^ n₀ := Nat.pow_pos (by norm_num : 0 < 2)
    have hq : 1 ≤ q := by
      rcases Nat.eq_zero_or_pos q with h | h
      · subst h; simp at hm
      · exact h
    have hl : lIdx n₀ (2 ^ n₀ * q) = q - 1 := by
      unfold lIdx
      have : 2 ^ n₀ * q - 1 = (2 ^ n₀ - 1) + 2 ^ n₀ * (q - 1) := by
        obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
        rw [Nat.mul_succ]; simp only [Nat.add_sub_cancel]; omega
      rw [this, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (by omega)]
      simp
    simp only [Finset.Ioc_self, Finset.sum_empty, add_zero, hl]
    rw [ZEasy_blockSum_eq, Nat.sub_add_cancel hq]
    have hc : ((((2 ^ n₀ * q : ℕ) : ℝ) - ((q - 1 : ℕ) : ℝ) * 2 ^ n₀) / 2 ^ n₀) = 1 := by
      rw [Nat.cast_sub hq]; push_cast
      field_simp; ring
    rw [hc, one_smul, Nat.mul_comm]
  | succ j ih =>
    rw [← Nat.add_assoc, Finset.sum_Ioc_succ_top (by omega), ZEasy_lIdx_succ]
    set n := n₀ + j with hn
    set l := lIdx n m with hl
    have hb := ZEasy_blockSum_eq x
    have hdiff : blockDiff x (n + 1) (l / 2) =
        blockSum x n (2 * (l / 2)) - blockSum x n (2 * (l / 2) + 1) := by
      simp [blockDiff]
    have hgam : ZEasy_gam m (n + 1) = if l % 2 = 0 then ((m : ℝ) - (l : ℝ) * 2 ^ n) / 2 ^ (n + 1)
        else ((2 : ℝ) ^ n - ((m : ℝ) - (l : ℝ) * 2 ^ n)) / 2 ^ (n + 1) := rfl
    rw [hdiff, hgam]
    have hp : (0 : ℝ) < 2 ^ n := by positivity
    rcases Nat.mod_two_eq_zero_or_one l with h2 | h2
    · -- `l = 2L`
      have hlL : l = 2 * (l / 2) := by omega
      set L := l / 2
      simp only [h2, ↓reduceIte]
      rw [hlL] at ih
      have e1 : (L + 1) * 2 ^ (n + 1) = (2 * L + 1 + 1) * 2 ^ n := by ring
      have e2 : L * 2 ^ (n + 1) = 2 * L * 2 ^ n := by ring
      have hLr : ((l : ℕ) : ℝ) = 2 * (L : ℝ) := by rw [hlL]; push_cast; ring
      rw [hb, hb, hb, e1, e2, hLr]
      rw [hb] at ih
      push_cast at ih ⊢
      have hne : (2 : ℝ) ^ n ≠ 0 := hp.ne'
      linear_combination (norm := skip) ih
      match_scalars <;> field_simp <;> ring
    · -- `l = 2L + 1`
      have hlL : l = 2 * (l / 2) + 1 := by omega
      set L := l / 2
      simp only [show ¬ l % 2 = 0 by omega, ↓reduceIte]
      rw [hlL] at ih
      have e1 : (L + 1) * 2 ^ (n + 1) = (2 * L + 1 + 1) * 2 ^ n := by ring
      have e2 : L * 2 ^ (n + 1) = 2 * L * 2 ^ n := by ring
      have hLr : ((l : ℕ) : ℝ) = 2 * (L : ℝ) + 1 := by rw [hlL]; push_cast; ring
      rw [hb, hb, hb, e1, e2, hLr]
      rw [hb] at ih
      push_cast at ih ⊢
      have hne : (2 : ℝ) ^ n ≠ 0 := hp.ne'
      linear_combination (norm := skip) ih
      match_scalars <;> field_simp <;> ring

theorem ZEasy_lIdx_add (s i m : ℕ) : lIdx (s + i) m = lIdx s m / 2 ^ i := by
  induction i with
  | zero => simp
  | succ i ih => rw [← Nat.add_assoc, ZEasy_lIdx_succ, ih, Nat.div_div_eq_div_mul, pow_succ]

/-- Lemma 5.1 at an arbitrary starting level `n₀` with `2^n₀ ∣ m`. -/
theorem ZEasy_repr {d : ℕ} (x : ℕ → Vec d) (N m n₀ : ℕ) (hm : 1 ≤ m) (hdvd : 2 ^ n₀ ∣ m)
    (hn₀ : n₀ ≤ N) (hmN : m ≤ 2 ^ N) :
    partialSum x m = ((m : ℝ) / 2 ^ N) • partialSum x (2 ^ N) +
      ∑ n ∈ Finset.Ioc n₀ N, ZEasy_gam m n • blockDiff x n (lIdx n m) := by
  have hk := ZEasy_key x m n₀ hm hdvd (N - n₀)
  rw [Nat.add_sub_cancel' hn₀] at hk
  have hl0 : lIdx N m = 0 := by
    unfold lIdx; apply Nat.div_eq_of_lt; omega
  rw [hl0] at hk
  simp only [Nat.cast_zero, zero_mul, sub_zero] at hk
  rw [ZEasy_blockSum_top] at hk
  have h0 : partialSum x 0 = 0 := by simp [partialSum]
  rw [h0, sub_zero] at hk
  exact hk

theorem ZEasy_diff_bound {d : ℕ} (x y : ℕ → Vec d) (N m n₀ : ℕ) (hm : 1 ≤ m)
    (hdvd : 2 ^ n₀ ∣ m) (hn₀ : n₀ ≤ N) (hmN : m ≤ 2 ^ N) :
    ‖partialSum x m - partialSum y m‖ ≤ ‖blockSum x N 0 - blockSum y N 0‖ +
      ∑ n ∈ Finset.Ioc n₀ N, ‖blockDiff x n (lIdx n m) - blockDiff y n (lIdx n m)‖ := by
  rw [ZEasy_repr x N m n₀ hm hdvd hn₀ hmN, ZEasy_repr y N m n₀ hm hdvd hn₀ hmN,
    ZEasy_blockSum_top, ZEasy_blockSum_top]
  have hγ := ZEasy_gam_bounds m hm
  have hc0 : (0 : ℝ) ≤ (m : ℝ) / 2 ^ N := by positivity
  have hc1 : (m : ℝ) / 2 ^ N ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast hmN
  have e : ((m : ℝ) / 2 ^ N) • partialSum x (2 ^ N) +
        ∑ n ∈ Finset.Ioc n₀ N, ZEasy_gam m n • blockDiff x n (lIdx n m) -
      (((m : ℝ) / 2 ^ N) • partialSum y (2 ^ N) +
        ∑ n ∈ Finset.Ioc n₀ N, ZEasy_gam m n • blockDiff y n (lIdx n m)) =
      ((m : ℝ) / 2 ^ N) • (partialSum x (2 ^ N) - partialSum y (2 ^ N)) +
        ∑ n ∈ Finset.Ioc n₀ N,
          ZEasy_gam m n • (blockDiff x n (lIdx n m) - blockDiff y n (lIdx n m)) := by
    simp only [smul_sub, Finset.sum_sub_distrib]
    abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_of_nonneg hc0]
    exact mul_le_of_le_one_left (norm_nonneg _) hc1
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
    rw [norm_smul, Real.norm_of_nonneg (hγ n).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hγ n).2

theorem ZEasy_r_le (N m r s : ℕ) (hmrs : m = (2 * s + 1) * 2 ^ r) (hmN : m ≤ 2 ^ N) : r ≤ N := by
  have : 2 ^ r ≤ 2 ^ N := le_trans (by rw [hmrs]; exact Nat.le_mul_of_pos_left _ (by omega)) hmN
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp this

/-- **Lemma 5.1** (p. 68; Einmahl 1986, Lemma 5), (5.13): for `1 ≤ m = (2s+1)2^r ≤ 2^N`,
`S_m = (m/2^N) S_{2^N} + Σ_{n=r+1}^N γ_n Ũ_{n, l_{n,m}}` with `γ_n = γ_n(m) ∈ [0,1]`.

FAITHFULNESS NOTE: the coefficients `γ_n` depend only on `m` (and `N`), not on the sequence
(this is what Corollary 5.3 needs), so `γ` is quantified before `d` and `x`. -/
theorem _root_.Zaitsev.lemma_5_1 :
    ∀ (N m r s : ℕ), 1 ≤ m → m = (2 * s + 1) * 2 ^ r → m ≤ 2 ^ N →
      ∃ γ : ℕ → ℝ, (∀ n, 0 ≤ γ n ∧ γ n ≤ 1) ∧
        ∀ (d : ℕ) (x : ℕ → Vec d),
          partialSum x m = ((m : ℝ) / 2 ^ N) • partialSum x (2 ^ N) +
            ∑ n ∈ Finset.Ioc r N, γ n • blockDiff x n (lIdx n m) := by
  intro N m r s hm hmrs hmN
  exact ⟨ZEasy_gam m, ZEasy_gam_bounds m hm, fun d x => ZEasy_repr x N m r hm
    ⟨2 * s + 1, by rw [hmrs, Nat.mul_comm]⟩ (ZEasy_r_le N m r s hmrs hmN) hmN⟩

/-- **Corollary 5.3** (p. 68). -/
theorem _root_.Zaitsev.cor_5_3 :
    ∀ (N m r s : ℕ), 1 ≤ m → m = (2 * s + 1) * 2 ^ r → m ≤ 2 ^ N →
      ∀ (d : ℕ) (x y : ℕ → Vec d),
        ‖partialSum x m - partialSum y m‖ ≤ ‖blockSum x N 0 - blockSum y N 0‖ +
          ∑ n ∈ Finset.Ioc r N, ‖blockDiff x n (lIdx n m) - blockDiff y n (lIdx n m)‖ := by
  intro N m r s hm hmrs hmN d x y
  exact ZEasy_diff_bound x y N m r hm ⟨2 * s + 1, by rw [hmrs, Nat.mul_comm]⟩
    (ZEasy_r_le N m r s hmrs hmN) hmN

/-- **(8.11)–(8.14)** (pp. 88–89), deterministic: with `k_s = ⌈j/2^s⌉`,
`|S_j - T_j| ≤ |U^{(N)} - V^{(N)}| + Σ_{n>s} |Ũ^{(n)} - Ṽ^{(n)}| + |S^{{s}}| + |T^{{s}}|`. -/
theorem _root_.Zaitsev.eq_8_14 :
    ∀ (d N : ℕ) (x y : ℕ → Vec d) (j s : ℕ), 1 ≤ j → j ≤ 2 ^ N → s ≤ N →
      ‖partialSum x j - partialSum y j‖ ≤ ‖blockSum x N 0 - blockSum y N 0‖ +
        ∑ n ∈ Finset.Ioc s N, ‖blockDiff x n (lIdx n j) - blockDiff y n (lIdx n j)‖ +
        ‖partialSum x (S8Data.kIdx s j * 2 ^ s) - partialSum x j‖ +
        ‖partialSum y (S8Data.kIdx s j * 2 ^ s) - partialSum y j‖ := by
  intro d N x y j s hj hjN hsN
  have hp : 0 < 2 ^ s := Nat.pow_pos (by norm_num : 0 < 2)
  have hk : S8Data.kIdx s j = lIdx s j + 1 := by
    unfold S8Data.kIdx lIdx
    have : j + 2 ^ s - 1 = (j - 1) + 2 ^ s := by omega
    rw [this, Nat.add_div_right _ hp]
  set m' := S8Data.kIdx s j * 2 ^ s with hm'
  obtain ⟨h1, h2⟩ := remark_5_4 s j hj
  have hm'1 : 1 ≤ m' := by rw [hm', hk]; exact Nat.le_mul_of_pos_left _ (by omega) |>.trans' hp
  have hm'N : m' ≤ 2 ^ N := by
    rw [hm', hk]
    have hsplit : 2 ^ N = 2 ^ (N - s) * 2 ^ s := by rw [← pow_add, Nat.sub_add_cancel hsN]
    have : lIdx s j < 2 ^ (N - s) :=
      Nat.lt_of_mul_lt_mul_right (a := 2 ^ s) (lt_of_lt_of_le h1 (hjN.trans hsplit.le))
    rw [hsplit]
    exact Nat.mul_le_mul_right _ this
  have hdvd : 2 ^ s ∣ m' := ⟨S8Data.kIdx s j, by rw [hm', Nat.mul_comm]⟩
  have hls : lIdx s m' = lIdx s j := by
    have : (lIdx s j + 1) * 2 ^ s - 1 = (2 ^ s - 1) + 2 ^ s * lIdx s j := by
      rw [Nat.add_mul, one_mul]; rw [Nat.mul_comm]; omega
    rw [hm', hk]
    show ((lIdx s j + 1) * 2 ^ s - 1) / 2 ^ s = lIdx s j
    rw [this, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (by omega), zero_add]
  have hsum : ∑ n ∈ Finset.Ioc s N, ‖blockDiff x n (lIdx n m') - blockDiff y n (lIdx n m')‖ =
      ∑ n ∈ Finset.Ioc s N, ‖blockDiff x n (lIdx n j) - blockDiff y n (lIdx n j)‖ := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hsn : s ≤ n := (Finset.mem_Ioc.mp hn).1.le
    have e1 := ZEasy_lIdx_add s (n - s) m'
    have e2 := ZEasy_lIdx_add s (n - s) j
    rw [Nat.add_sub_cancel' hsn] at e1 e2
    rw [e1, e2, hls]
  have hb := ZEasy_diff_bound x y N m' s hm'1 hdvd hsN hm'N
  rw [hsum] at hb
  have e : partialSum x j - partialSum y j = (partialSum x m' - partialSum y m') -
      (partialSum x m' - partialSum x j) + (partialSum y m' - partialSum y j) := by abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  refine add_le_add ((norm_sub_le _ _).trans ?_) le_rfl
  linarith

theorem ZEasy_blockSum_split {d : ℕ} (x : ℕ → Vec d) (n k : ℕ) :
    blockSum x (n + 1) k = blockSum x n (2 * k) + blockSum x n (2 * k + 1) := by
  unfold blockSum
  have e1 : k * 2 ^ (n + 1) = 2 * k * 2 ^ n := by ring
  have e2 : (k + 1) * 2 ^ (n + 1) = (2 * k + 1 + 1) * 2 ^ n := by ring
  rw [e1, e2, Finset.sum_Ico_consecutive _ (Nat.mul_le_mul_right _ (by omega))
    (Nat.mul_le_mul_right _ (by omega))]

theorem ZEasy_schemeU_pair {d : ℕ} (SG SF : CDFSystem d) (N : ℕ) (y : ℕ → Vec d) (t k : ℕ) :
    schemeU SG SF N y (t + 1) (2 * k) + schemeU SG SF N y (t + 1) (2 * k + 1) =
        schemeU SG SF N y t k ∧
      schemeU SG SF N y (t + 1) (2 * k) - schemeU SG SF N y (t + 1) (2 * k + 1) =
        rosenblatt (fun j v => SG.diff (N - t) k j (blockSum y (N - t) k) v)
          (fun j x => SF.diff (N - t) k j (schemeU SG SF N y t k) x)
          (blockDiff y (N - t) k) := by
  have h1 : 2 * k / 2 = k := by omega
  have h2 : (2 * k + 1) / 2 = k := by omega
  have h3 : 2 * k % 2 = 0 := by omega
  have h4 : (2 * k + 1) % 2 = 1 := by omega
  simp only [schemeU, h1, h2, h3, h4, ↓reduceIte, one_ne_zero]
  constructor <;> module

/-- **(5.12)** (p. 68): block sums of the constructed `X` are the `U_{n,k}`, and block
differences are the `Ũ_{n,k}` (deterministic consequence of (5.10), (5.11)). -/
theorem _root_.Zaitsev.eq_5_12 :
    ∀ (d : ℕ) (SG SF : CDFSystem d) (N : ℕ) (y : ℕ → Vec d) (n k : ℕ), n ≤ N →
      blockSum (schemeX SG SF N y) n k = schemeU SG SF N y (N - n) k ∧
      (1 ≤ n → blockDiff (schemeX SG SF N y) n k = schemeUt SG SF N y n k) := by
  intro d SG SF N y
  have hsum : ∀ n, n ≤ N → ∀ k, blockSum (schemeX SG SF N y) n k = schemeU SG SF N y (N - n) k := by
    intro n
    induction n with
    | zero => intro _ k; simp [blockSum, schemeX]
    | succ n ih =>
      intro hn k
      rw [ZEasy_blockSum_split, ih (by omega), ih (by omega)]
      have e : N - n = (N - (n + 1)) + 1 := by omega
      rw [e]
      exact (ZEasy_schemeU_pair SG SF N y _ k).1
  intro n k hn
  refine ⟨hsum n hn k, fun h1 => ?_⟩
  unfold blockDiff
  rw [hsum _ (by omega), hsum _ (by omega)]
  have e : N - (n - 1) = (N - n) + 1 := by omega
  rw [e, (ZEasy_schemeU_pair SG SF N y _ k).2]
  have e2 : N - (N - n) = n := by omega
  rw [e2]
  rfl

/-! ## Elementary items -/

/-- **Remark 1.7** (p. 44): symmetric laws satisfy (1.6). -/
theorem _root_.Zaitsev.remark_1_7 :
    ∀ (d : ℕ) (F : Measure (Vec d)), IsProbabilityMeasure F → Mom3Finite F →
      F.map (fun x => -x) = F → ∀ i j l, ∫ x, x i * x j * x l ∂F = 0 := by
  intro d F _ _ hsym i j l
  have h : ∫ x, x i * x j * x l ∂(F.map fun x => -x) = ∫ x, x i * x j * x l ∂F := by rw [hsym]
  rw [integral_map (measurable_neg.aemeasurable)
    (by fun_prop : Continuous fun x : Vec d => x i * x j * x l).aestronglyMeasurable] at h
  simp only [Pi.neg_apply, neg_mul, mul_neg, neg_neg, integral_neg] at h
  linarith

theorem ZEasy_integral_two_dirac (p q a b : ℝ) (f : ℝ → ℝ) :
    ∫ x, f x ∂(ENNReal.ofReal p • Measure.dirac a + ENNReal.ofReal q • Measure.dirac b) =
      (ENNReal.ofReal p).toReal * f a + (ENNReal.ofReal q).toReal * f b := by
  rw [integral_add_measure, integral_smul_measure, integral_smul_measure, integral_dirac,
    integral_dirac]
  · rfl
  · exact (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  · exact (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top

/-- **Lemma 9.3** (p. 102; Yurinskii): `Eμ = 0`, `Eμ² = γ`, `Eμ³ = 1`. -/
theorem _root_.Zaitsev.lemma_9_3 :
    ∀ γ : ℝ, 0 < γ → γ < 1 →
      IsProbabilityMeasure (yurinskiiLaw γ) ∧ ∫ x, x ∂(yurinskiiLaw γ) = 0 ∧
        ∫ x, x ^ 2 ∂(yurinskiiLaw γ) = γ ∧ ∫ x, x ^ 3 ∂(yurinskiiLaw γ) = 1 := by
  intro γ hγ _
  set r := Real.sqrt (1 + 4 * γ ^ 3) with hr
  have hr2 : r ^ 2 = 1 + 4 * γ ^ 3 := Real.sq_sqrt (by positivity)
  have hr1 : 1 ≤ r := by rw [hr]; exact Real.one_le_sqrt.mpr (by nlinarith [pow_pos hγ 3])
  have hr0 : 0 < r := by linarith
  set u := 1 / (2 * r) with hu
  set v := 1 / (2 * γ) with hv
  have hu1 : 2 * r * u = 1 := by rw [hu]; field_simp
  have hv1 : 2 * γ * v = 1 := by rw [hv]; field_simp
  have hu0 : u ≤ 1 / 2 := by
    rw [hu, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hp : 0 ≤ 1 / 2 - u := by linarith
  have hq : 0 ≤ 1 / 2 + u := by rw [hu]; positivity
  have ha : (1 + r) / (2 * γ) = (1 + r) * v := by rw [hv]; ring
  have hb : (1 - r) / (2 * γ) = (1 - r) * v := by rw [hv]; ring
  have hI : ∀ f : ℝ → ℝ, ∫ x, f x ∂(yurinskiiLaw γ) =
      (1 / 2 - u) * f ((1 + r) * v) + (1 / 2 + u) * f ((1 - r) * v) := by
    intro f
    rw [yurinskiiLaw, ← hr, ← hu, ZEasy_integral_two_dirac, ENNReal.toReal_ofReal hp,
      ENNReal.toReal_ofReal hq, ha, hb]
  refine ⟨⟨?_⟩, ?_, ?_, ?_⟩
  · rw [yurinskiiLaw, ← hr, ← hu]
    rw [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, FunLike.coe_smul, Pi.smul_apply,
      Pi.smul_apply, measure_univ, measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      ← ENNReal.ofReal_add hp hq]
    norm_num
  · rw [hI (fun x => x)]
    linear_combination (-v) * hu1
  · rw [hI (fun x => x ^ 2)]
    linear_combination (-2 * v ^ 2) * hu1 + v ^ 2 * hr2 + γ * (2 * γ * v + 1) * hv1
  · rw [hI (fun x => x ^ 3)]
    linear_combination (-(v ^ 3) * (3 + r ^ 2)) * hu1 + 2 * v ^ 3 * hr2 +
      (4 * γ ^ 2 * v ^ 2 + 2 * γ * v + 1) * hv1

end Zaitsev.Proved

/-! ## WP2: maximal inequality, product formula, tail ⇒ moment lemmas -/

section EasyDoob

open Set

namespace Zaitsev.Proved

/-- partial sums `Σ_{i < k} g(x_i)` (same filter form as `partialSumFin`). -/
def ZEasyD_ps {d n : ℕ} (g : Vec d → ℝ) (x : Fin n → Vec d) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k), g (x i)

theorem ZEasyD_ps_zero {d n : ℕ} (g : Vec d → ℝ) (x : Fin n → Vec d) : ZEasyD_ps g x 0 = 0 := by
  simp [ZEasyD_ps]

theorem ZEasyD_ps_succ {d n : ℕ} (g : Vec d → ℝ) (x : Fin (n + 1) → Vec d) (k : ℕ) :
    ZEasyD_ps g x (k + 1) = g (x 0) + ZEasyD_ps g (fun j => x j.succ) k := by
  simp only [ZEasyD_ps, Finset.sum_filter, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ]
  simp

theorem ZEasyD_measurable_ps {d n : ℕ} (g : Vec d → ℝ) (hg : Measurable g) (k : ℕ) :
    Measurable fun x : Fin n → Vec d => ZEasyD_ps g x k := by
  unfold ZEasyD_ps
  exact Finset.measurable_sum _ fun i _ => hg.comp (measurable_pi_apply i)

/-- Fubini along the first coordinate. -/
theorem ZEasyD_transfer {d n : ℕ} (F : Fin (n + 1) → Measure (Vec d))
    [∀ i, IsProbabilityMeasure (F i)] (f : (Fin (n + 1) → Vec d) → ENNReal) (hf : Measurable f) :
    ∫⁻ x, f x ∂(Measure.pi F) =
      ∫⁻ a, ∫⁻ y, f (Fin.cons a y) ∂(Measure.pi fun j => F j.succ) ∂(F 0) := by
  have hep := (measurePreserving_piFinSuccAbove F 0).symm
  rw [← hep.lintegral_comp hf]
  refine (lintegral_prod _ (hf.comp (MeasurableEquiv.measurable _)).aemeasurable).trans ?_
  simp only [Fin.zero_succAbove]
  congr 1; ext a; congr 1; ext y
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]

/-- product formula for `∫⁻`. -/
theorem ZEasyD_lintegral_prod {d : ℕ} :
    ∀ (n : ℕ) (F : Fin n → Measure (Vec d)) [∀ i, IsProbabilityMeasure (F i)]
      (f : Fin n → Vec d → ENNReal), (∀ i, Measurable (f i)) →
      ∫⁻ x, ∏ i, f i (x i) ∂(Measure.pi F) = ∏ i, ∫⁻ v, f i v ∂(F i) := by
  intro n
  induction n with
  | zero => intro F _ f _; simp
  | succ n ih =>
    intro F _ f hf
    have hm : Measurable fun x : Fin (n + 1) → Vec d => ∏ i, f i (x i) :=
      Finset.measurable_prod _ fun i _ => (hf i).comp (measurable_pi_apply i)
    rw [ZEasyD_transfer F _ hm, Fin.prod_univ_succ]
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have hm' : Measurable fun y : Fin n → Vec d => ∏ i : Fin n, f i.succ (y i) :=
      Finset.measurable_prod _ fun i _ => (hf i.succ).comp (measurable_pi_apply i)
    simp_rw [lintegral_const_mul _ hm']
    rw [lintegral_mul_const _ (hf 0), ih (fun j => F j.succ) (fun j => f j.succ) (fun j => hf j.succ)]

theorem ZEasyD_lintegral_exp_sum {d n : ℕ} (F : Fin n → Measure (Vec d))
    [∀ i, IsProbabilityMeasure (F i)] (g : Vec d → ℝ) (hg : Measurable g) (c : ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (c + ∑ i, g (x i))) ∂(Measure.pi F) =
      ENNReal.ofReal (Real.exp c) * ∏ i, ∫⁻ v, ENNReal.ofReal (Real.exp (g v)) ∂(F i) := by
  have : ∀ x : Fin n → Vec d, ENNReal.ofReal (Real.exp (c + ∑ i, g (x i))) =
      ENNReal.ofReal (Real.exp c) * ∏ i, ENNReal.ofReal (Real.exp (g (x i))) := by
    intro x
    rw [Real.exp_add, Real.exp_sum, ENNReal.ofReal_mul (Real.exp_pos _).le,
      ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le)]
  simp_rw [this]
  have hm : Measurable fun x : Fin n → Vec d => ∏ i, ENNReal.ofReal (Real.exp (g (x i))) :=
    Finset.measurable_prod _ fun i _ => (hg.exp.ennreal_ofReal).comp (measurable_pi_apply i)
  rw [lintegral_const_mul _ hm]
  rw [ZEasyD_lintegral_prod n F (fun _ v => ENNReal.ofReal (Real.exp (g v)))
    (fun _ => hg.exp.ennreal_ofReal)]

/-- **Maximal inequality** (Doob-type, via first-coordinate induction), lintegral form. -/
theorem ZEasyD_maximal_aux {d : ℕ} (g : Vec d → ℝ) (hg : Measurable g) (lam : ℝ) :
    ∀ (n : ℕ) (F : Fin n → Measure (Vec d)) [∀ i, IsProbabilityMeasure (F i)],
      (∀ i, 1 ≤ ∫⁻ v, ENNReal.ofReal (Real.exp (g v)) ∂(F i)) →
      ∀ c : ℝ, ENNReal.ofReal lam *
          (Measure.pi F) {x | ∃ k ≤ n, lam ≤ Real.exp (c + ZEasyD_ps g x k)} ≤
        ∫⁻ x, ENNReal.ofReal (Real.exp (c + ∑ i, g (x i))) ∂(Measure.pi F) := by
  intro n
  induction n with
  | zero =>
    intro F _ h1 c
    by_cases h : lam ≤ Real.exp c
    · calc ENNReal.ofReal lam * (Measure.pi F) _ ≤ ENNReal.ofReal lam * 1 := by
            gcongr; exact prob_le_one
        _ ≤ ENNReal.ofReal (Real.exp c) := by rw [mul_one]; exact ENNReal.ofReal_le_ofReal h
        _ = _ := by rw [ZEasyD_lintegral_exp_sum F g hg c]; simp
    · have : {x : Fin 0 → Vec d | ∃ k ≤ 0, lam ≤ Real.exp (c + ZEasyD_ps g x k)} = ∅ := by
        ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
        intro k hk; rw [Nat.le_zero.mp hk, ZEasyD_ps_zero, add_zero]; exact h
      rw [this]; simp
  | succ n ih =>
    intro F _ h1 c
    by_cases h : lam ≤ Real.exp c
    · calc ENNReal.ofReal lam * (Measure.pi F) _ ≤ ENNReal.ofReal lam * 1 := by
            gcongr; exact prob_le_one
        _ ≤ ENNReal.ofReal (Real.exp c) := by rw [mul_one]; exact ENNReal.ofReal_le_ofReal h
        _ ≤ ENNReal.ofReal (Real.exp c) * ∏ i, ∫⁻ v, ENNReal.ofReal (Real.exp (g v)) ∂(F i) := by
            conv_lhs => rw [← mul_one (ENNReal.ofReal (Real.exp c))]
            gcongr
            exact Finset.one_le_prod fun i _ => h1 i
        _ = _ := by rw [ZEasyD_lintegral_exp_sum F g hg c]
    · set A := {x : Fin (n + 1) → Vec d | ∃ k ≤ n + 1, lam ≤ Real.exp (c + ZEasyD_ps g x k)}
      have hA : MeasurableSet A := by
        have : A = ⋃ k ∈ Finset.range (n + 2),
            {x | lam ≤ Real.exp (c + ZEasyD_ps g x k)} := by
          ext x; simp [A, Nat.lt_succ_iff]
        rw [this]
        exact Finset.measurableSet_biUnion _ fun k _ =>
          measurableSet_le measurable_const
            ((measurable_const.add (ZEasyD_measurable_ps g hg k)).exp)
      have hslice : ∀ a : Vec d, {y : Fin n → Vec d | (Fin.cons a y : Fin (n + 1) → Vec d) ∈ A} =
          {y | ∃ k ≤ n, lam ≤ Real.exp ((c + g a) + ZEasyD_ps g y k)} := by
        intro a; ext y
        simp only [A, mem_ofPred_eq]
        constructor
        · rintro ⟨k, hk, hl⟩
          rcases k with _ | k
          · rw [ZEasyD_ps_zero, add_zero] at hl; exact absurd hl h
          · refine ⟨k, by omega, ?_⟩
            rw [ZEasyD_ps_succ] at hl; simpa [add_assoc] using hl
        · rintro ⟨k, hk, hl⟩
          refine ⟨k + 1, by omega, ?_⟩
          rw [ZEasyD_ps_succ]; simpa [add_assoc] using hl
      rw [← lintegral_indicator_one hA,
        ZEasyD_transfer F _ ((measurable_one.indicator hA))]
      have hsum : Measurable fun x : Fin (n + 1) → Vec d =>
          ENNReal.ofReal (Real.exp (c + ∑ i, g (x i))) :=
        ((measurable_const.add (Finset.measurable_sum _ fun i _ =>
          hg.comp (measurable_pi_apply i))).exp).ennreal_ofReal
      rw [ZEasyD_transfer F _ hsum]
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun a => ?_
      have e1 : ∫⁻ y, A.indicator 1 (Fin.cons a y : Fin (n + 1) → Vec d)
          ∂(Measure.pi fun j => F j.succ) =
          (Measure.pi fun j => F j.succ)
            {y | ∃ k ≤ n, lam ≤ Real.exp ((c + g a) + ZEasyD_ps g y k)} := by
        rw [← hslice a, ← lintegral_indicator_one]
        · rfl
        · rw [hslice a]
          have : {y : Fin n → Vec d | ∃ k ≤ n, lam ≤ Real.exp ((c + g a) + ZEasyD_ps g y k)} =
              ⋃ k ∈ Finset.range (n + 1),
                {y | lam ≤ Real.exp ((c + g a) + ZEasyD_ps g y k)} := by
            ext x; simp
          rw [this]
          exact Finset.measurableSet_biUnion _ fun k _ =>
            measurableSet_le measurable_const
              ((measurable_const.add (ZEasyD_measurable_ps g hg k)).exp)
      rw [e1]
      refine (ih (fun j => F j.succ) (fun j => h1 j.succ) (c + g a)).trans (le_of_eq ?_)
      congr 1; ext y
      rw [Fin.sum_univ_succ]
      simp [add_assoc]

/-- **(2) Product formula** (Bochner). -/
theorem ZEasyD_integral_exp_sum {d n : ℕ} (F : Fin n → Measure (Vec d))
    [∀ i, IsProbabilityMeasure (F i)] (g : Vec d → ℝ)
    (hint : ∀ i, Integrable (fun v => Real.exp (g v)) (F i)) :
    Integrable (fun x : Fin n → Vec d => Real.exp (∑ i, g (x i))) (Measure.pi F) ∧
      ∫ x, Real.exp (∑ i, g (x i)) ∂(Measure.pi F) = ∏ i, ∫ v, Real.exp (g v) ∂(F i) := by
  simp_rw [Real.exp_sum]
  exact ⟨Integrable.fintype_prod (f := fun i v => Real.exp (g v)) hint,
    integral_fintype_prod_eq_prod (fun i v => Real.exp (g v))⟩

/-- **(1) Maximal inequality for products**. -/
theorem ZEasyD_maximal {d n : ℕ} (F : Fin n → Measure (Vec d)) [∀ i, IsProbabilityMeasure (F i)]
    (g : Vec d → ℝ) (hg : Measurable g)
    (hint : ∀ i, Integrable (fun v => Real.exp (g v)) (F i))
    (h1 : ∀ i, 1 ≤ ∫ v, Real.exp (g v) ∂(F i)) (lam : ℝ) :
    ENNReal.ofReal lam * (Measure.pi F) {x | ∃ k : Fin (n + 1),
        lam ≤ Real.exp (∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k), g (x i))} ≤
      ENNReal.ofReal (∫ x, Real.exp (∑ i, g (x i)) ∂(Measure.pi F)) := by
  have h1' : ∀ i, 1 ≤ ∫⁻ v, ENNReal.ofReal (Real.exp (g v)) ∂(F i) := by
    intro i
    rw [← ofReal_integral_eq_lintegral_ofReal (hint i)
      (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (h1 i)
  have key := ZEasyD_maximal_aux g hg lam n F h1' 0
  have hset : {x : Fin n → Vec d | ∃ k : Fin (n + 1),
        lam ≤ Real.exp (∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k), g (x i))} =
      {x | ∃ k ≤ n, lam ≤ Real.exp (0 + ZEasyD_ps g x k)} := by
    ext x; simp only [mem_ofPred_eq, zero_add, ZEasyD_ps]
    constructor
    · rintro ⟨k, hk⟩; exact ⟨k, Nat.lt_succ_iff.mp k.2, hk⟩
    · rintro ⟨k, hk, hl⟩; exact ⟨⟨k, Nat.lt_succ_iff.mpr hk⟩, hl⟩
  rw [hset]
  refine key.trans (le_of_eq ?_)
  simp only [zero_add]
  rw [ofReal_integral_eq_lintegral_ofReal (ZEasyD_integral_exp_sum F g hint).1
    (Eventually.of_forall fun _ => (Real.exp_pos _).le)]

/-- **(3a) Tail ⇒ first moment**: `P(Y ≥ u) ≤ A/u²` gives `E Y ≤ 2 √A`. -/
theorem ZEasyD_tail_sq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (hY0 : ∀ ω, 0 ≤ Y ω) (hYm : AEMeasurable Y μ) (A : ℝ) (hA : 0 ≤ A)
    (htail : ∀ u : ℝ, 0 < u → μ {ω | u ≤ Y ω} ≤ ENNReal.ofReal (A / u ^ 2)) :
    ∫⁻ ω, ENNReal.ofReal (Y ω) ∂μ ≤ ENNReal.ofReal (2 * Real.sqrt A) := by
  rw [lintegral_eq_lintegral_meas_le μ (ae_of_all _ hY0) hYm]
  rcases hA.eq_or_lt with hA0 | hApos
  · subst hA0
    calc ∫⁻ t in Ioi (0 : ℝ), μ {a | t ≤ Y a} ≤ ∫⁻ t in Ioi (0 : ℝ), 0 :=
          setLIntegral_mono' measurableSet_Ioi fun t ht => by
            simpa using htail t ht
      _ ≤ _ := by simp
  set s := Real.sqrt A with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr hApos
  have hsA : s ^ 2 = A := Real.sq_sqrt hA
  rw [← Ioc_union_Ioi_eq_Ioi hs0.le]
  refine (lintegral_union_le _ _ _).trans ?_
  have h1 : ∫⁻ t in Ioc (0 : ℝ) s, μ {a | t ≤ Y a} ≤ ENNReal.ofReal s := by
    calc ∫⁻ t in Ioc (0 : ℝ) s, μ {a | t ≤ Y a} ≤ ∫⁻ t in Ioc (0 : ℝ) s, 1 :=
          setLIntegral_mono' measurableSet_Ioc fun t _ => prob_le_one
      _ = ENNReal.ofReal s := by rw [setLIntegral_const, one_mul, Real.volume_Ioc, sub_zero]
  have h2 : ∫⁻ t in Ioi s, μ {a | t ≤ Y a} ≤ ENNReal.ofReal s := by
    have hint : IntegrableOn (fun t : ℝ => A * t ^ (-2 : ℝ)) (Ioi s) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) hs0).const_mul A
    calc ∫⁻ t in Ioi s, μ {a | t ≤ Y a} ≤ ∫⁻ t in Ioi s, ENNReal.ofReal (A * t ^ (-2 : ℝ)) :=
          setLIntegral_mono' measurableSet_Ioi fun t ht => by
            have ht0 : 0 < t := hs0.trans ht
            refine (htail t ht0).trans (le_of_eq ?_)
            congr 1
            rw [Real.rpow_neg ht0.le, Real.rpow_two, div_eq_mul_inv]
      _ = ENNReal.ofReal (∫ t in Ioi s, A * t ^ (-2 : ℝ)) := by
          rw [ofReal_integral_eq_lintegral_ofReal hint]
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have ht0 : 0 < t := hs0.trans ht
          positivity
      _ = ENNReal.ofReal s := by
          congr 1
          rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hs0]
          norm_num
          rw [Real.rpow_neg_one, ← hsA]
          field_simp
  calc _ ≤ ENNReal.ofReal s + ENNReal.ofReal s := add_le_add h1 h2
    _ = ENNReal.ofReal (2 * s) := by rw [← ENNReal.ofReal_add hs0.le hs0.le]; ring_nf

end Zaitsev.Proved

end EasyDoob

/-! ## WP2: the exponential-moment bound (2.5) from the definition of `A_d(τ)` -/

namespace Zaitsev.Proved

theorem ZEasy_cnorm2_smul {d : ℕ} (w : ℂ) (h : Vec d) :
    cnorm2 (w • ofReal h) = ‖w‖ * enorm2 h := by
  unfold cnorm2 enorm2 ofReal
  simp only [Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, Complex.normSq_ofReal]
  rw [← Finset.mul_sum, Real.sqrt_mul (Complex.normSq_nonneg w), Complex.norm_def]
  congr 2
  exact Finset.sum_congr rfl fun i _ => by ring

theorem ZEasy_sum_smul {d : ℕ} (t : ℝ) (v x : Vec d) :
    (∑ i, ((t : ℂ) • ofReal v) i * (x i : ℂ)) = ((t * dot v x : ℝ) : ℂ) := by
  simp only [ofReal, dot, Pi.smul_apply, smul_eq_mul]
  push_cast
  rw [Finset.mul_sum]
  congr 1; funext i; ring

theorem ZEasy_expInt {d : ℕ} {τ : ℝ} {F : Measure (Vec d)} {φ : (Fin d → ℂ) → ℂ}
    (hφ : IsLogLaplace τ F φ) (v : Vec d) (t : ℝ) (ht : |t| * enorm2 v * τ < 1) :
    Integrable (fun x => Real.exp (t * dot v x)) F ∧
      Complex.exp (φ ((t : ℂ) • ofReal v)) = ((∫ x, Real.exp (t * dot v x) ∂F : ℝ) : ℂ) := by
  have hz : cnorm2 ((t : ℂ) • ofReal v) * τ < 1 := by
    rw [ZEasy_cnorm2_smul, Complex.norm_real, Real.norm_eq_abs]; exact ht
  obtain ⟨hi, he⟩ := hφ.2.2 _ hz
  have hfun : (fun x : Vec d => Complex.exp (∑ i, ((t : ℂ) • ofReal v) i * (x i : ℂ))) =
      fun x => ((Real.exp (t * dot v x) : ℝ) : ℂ) := by
    funext x; rw [ZEasy_sum_smul, Complex.ofReal_exp]
  rw [hfun] at hi
  refine ⟨?_, ?_⟩
  · refine hi.norm.congr (Eventually.of_forall fun x => ?_)
    show ‖((Real.exp (t * dot v x) : ℝ) : ℂ)‖ = Real.exp (t * dot v x)
    rw [Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
  · rw [he, cLaplace, hfun, integral_complex_ofReal]

theorem ZEasy_D_hasDerivAt {d : ℕ} {τ : ℝ} {φ : (Fin d → ℂ) → ℂ}
    (han : AnalyticOnNhd ℂ φ {z | cnorm2 z * τ < 1}) (a : Fin d → ℂ) (k : ℕ) (t : ℝ)
    (ht : cnorm2 ((t : ℂ) • a) * τ < 1) :
    HasDerivAt (fun s : ℝ => (iteratedFDeriv ℂ k φ ((s : ℂ) • a) (fun _ => a)).re)
      (iteratedFDeriv ℂ (k + 1) φ ((t : ℂ) • a) (fun _ => a)).re t := by
  have h1 : AnalyticAt ℂ (iteratedFDeriv ℂ k φ) ((t : ℂ) • a) := han.iteratedFDeriv k _ ht
  have h2 := h1.differentiableAt.hasFDerivAt
  have h3 := ((ContinuousMultilinearMap.apply ℂ (fun _ : Fin k => Fin d → ℂ) ℂ
    (fun _ => a)).hasFDerivAt.comp _ h2).restrictScalars ℝ
  have hp : HasDerivAt (fun s : ℝ => (s : ℂ) • a) a t := by
    have := (Complex.ofRealCLM.hasDerivAt (x := t)).smul_const a
    simpa using this
  have h4 := h3.comp_hasDerivAt t hp
  have h5 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h4
  convert h5 using 1
  · rfl
  · rw [iteratedFDeriv_succ_apply_left]; rfl

theorem ZEasy_antitone01 (f f' : ℝ → ℝ) (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Set.Icc (0 : ℝ) 1, f' t ≤ 0) : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≤ f 0 := by
  have hA : AntitoneOn f (Set.Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    · exact fun t ht => (hf t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hf t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hf t (interior_subset ht)).deriv]
      exact hf' t (interior_subset ht)
  intro t ht
  exact hA ⟨le_rfl, zero_le_one⟩ ht ht.1

theorem ZEasy_zero_mem_interior {d : ℕ} {τ : ℝ} {F : Measure (Vec d)} {φ : (Fin d → ℂ) → ℂ}
    (hφ : IsLogLaplace τ F φ) (v : Vec d) :
    (0 : ℝ) ∈ interior (integrableExpSet (fun x => dot v x) F) := by
  set V : Set ℝ := {t | |t| * enorm2 v * τ < 1}
  have hVo : IsOpen V := isOpen_lt (by fun_prop) continuous_const
  have h0V : (0 : ℝ) ∈ V := by show |(0 : ℝ)| * _ * _ < 1; simp
  have hsub : V ⊆ integrableExpSet (fun x => dot v x) F := fun t ht => (ZEasy_expInt hφ v t ht).1
  exact interior_mono hsub (hVo.interior_eq.symm ▸ h0V)

theorem ZEasy_integrable_dot {d : ℕ} {τ : ℝ} {F : Measure (Vec d)} {φ : (Fin d → ℂ) → ℂ}
    (hφ : IsLogLaplace τ F φ) (v : Vec d) : Integrable (fun x => dot v x) F :=
  integrable_of_mem_interior_integrableExpSet (ZEasy_zero_mem_interior hφ v)

theorem ZEasy_dot_single {d : ℕ} (i : Fin d) (x : Vec d) : dot (Pi.single i 1) x = x i := by
  simp [dot, Pi.single_apply]

theorem ZEasy_integral_dot_zero {d : ℕ} {τ : ℝ} {F : Measure (Vec d)} {φ : (Fin d → ℂ) → ℂ}
    (hφ : IsLogLaplace τ F φ) (h0 : HasMeanZero F) (v : Vec d) : ∫ x, dot v x ∂F = 0 := by
  have hi : ∀ i, Integrable (fun x : Vec d => x i) F := fun i => by
    have := ZEasy_integrable_dot hφ (Pi.single i 1)
    simpa only [ZEasy_dot_single] using this
  unfold dot
  rw [integral_finsetSum _ (fun i _ => (hi i).const_mul (v i))]
  simp only [integral_const_mul]
  exact Finset.sum_eq_zero fun i _ => by rw [h0 i, mul_zero]

/-- `(2.5)` (upper half), from the definition of `A_d(τ)` by a third-order Taylor expansion:
`E e^{⟨h,ξ⟩} ≤ exp(⟨Dh,h⟩/2 · (1 + ‖h‖τ/3))`. -/
theorem ZEasy_mgf_bound {d : ℕ} {τ : ℝ} {F : Measure (Vec d)} (hA : ClassA d τ F)
    (h0 : HasMeanZero F) (h : Vec d) (hh : enorm2 h * τ < 1) :
    Integrable (fun x => Real.exp (dot h x)) F ∧
      ∫ x, Real.exp (dot h x) ∂F ≤ Real.exp (covQuad F h / 2 * (1 + enorm2 h * τ / 3)) := by
  obtain ⟨hτ, hP, φ, hφ, hbd⟩ := hA
  set a : Fin d → ℂ := ofReal h with ha
  set X : Vec d → ℝ := fun x => dot h x with hX
  have hen : 0 ≤ enorm2 h := Real.sqrt_nonneg _
  set V : Set ℝ := {t | |t| * enorm2 h * τ < 1} with hVdef
  have hVo : IsOpen V := isOpen_lt (by fun_prop) continuous_const
  have hV : ∀ t ∈ V, cnorm2 ((t : ℂ) • a) * τ < 1 := fun t ht => by
    rw [ZEasy_cnorm2_smul, Complex.norm_real, Real.norm_eq_abs]; exact ht
  have hI01 : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∈ V := fun t ht => by
    show |t| * enorm2 h * τ < 1
    rw [abs_of_nonneg ht.1, mul_assoc]
    calc t * (enorm2 h * τ) ≤ 1 * (enorm2 h * τ) :=
          mul_le_mul_of_nonneg_right ht.2 (mul_nonneg hen hτ)
      _ < 1 := by simpa using hh
  have h0V : (0 : ℝ) ∈ V := hI01 0 ⟨le_rfl, zero_le_one⟩
  have h1V : (1 : ℝ) ∈ V := hI01 1 ⟨zero_le_one, le_rfl⟩
  have hint : ∀ t ∈ V, Integrable (fun x => Real.exp (t * X x)) F := fun t ht =>
    (ZEasy_expInt hφ h t ht).1
  have h0int : (0 : ℝ) ∈ interior (integrableExpSet X F) :=
    interior_mono (fun t ht => hint t ht) (hVo.interior_eq.symm ▸ h0V)
  have hEX : ∫ x, X x ∂F = 0 := ZEasy_integral_dot_zero hφ h0 h
  -- the real parts of the iterated derivatives along the segment
  set g : ℕ → ℝ → ℝ := fun k s => (iteratedFDeriv ℂ k φ ((s : ℂ) • a) (fun _ => a)).re with hgdef
  have hg : ∀ k, ∀ t ∈ V, HasDerivAt (g k) (g (k + 1) t) t := fun k t ht =>
    ZEasy_D_hasDerivAt hφ.1 a k t (hV t ht)
  have hg0 : ∀ t ∈ V, g 0 t = cgf X F t := by
    intro t ht
    have he := (ZEasy_expInt hφ h t ht).2
    have hpos : 0 < mgf X F t := mgf_pos (hint t ht)
    have hn := congrArg (fun z : ℂ => ‖z‖) he
    simp only [Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs] at hn
    have hmgf : mgf X F t = ∫ x, Real.exp (t * dot h x) ∂F := rfl
    rw [← hmgf, abs_of_pos hpos] at hn
    show (iteratedFDeriv ℂ 0 φ ((t : ℂ) • a) (fun _ => a)).re = Real.log (mgf X F t)
    rw [iteratedFDeriv_zero_apply, ← hn, Real.log_exp]
  have hev0 : ∀ t ∈ V, g 0 =ᶠ[𝓝 t] cgf X F := fun t ht =>
    Filter.eventually_of_mem (hVo.mem_nhds ht) hg0
  have hgg0 : g 0 0 = 0 := by
    show (iteratedFDeriv ℂ 0 φ (((0 : ℝ) : ℂ) • a) (fun _ => a)).re = 0
    rw [iteratedFDeriv_zero_apply]; simp [hφ.2.1]
  have hgg1 : g 1 0 = 0 := by
    rw [← (hg 0 0 h0V).deriv, (hev0 0 h0V).deriv_eq, deriv_cgf_zero h0int, hEX, zero_div]
  have hgg2 : g 2 0 = covQuad F h := by
    have e1 : g 1 =ᶠ[𝓝 0] deriv (cgf X F) := by
      filter_upwards [hVo.mem_nhds h0V] with t ht
      rw [← (hg 0 t ht).deriv, (hev0 t ht).deriv_eq]
    have e2 : deriv (deriv (cgf X F)) 0 = iteratedDeriv 2 (cgf X F) 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [← (hg 1 0 h0V).deriv, e1.deriv_eq, e2, iteratedDeriv_two_cgf h0int, deriv_cgf_zero h0int]
    rw [hEX]
    have hc : covQuad F h = ∫ x, X x ^ 2 ∂F := by
      unfold covQuad; rw [show (∫ y, dot h y ∂F) = 0 from hEX]; simp [hX]
    rw [hc]; simp
  -- third derivative bound
  set C := enorm2 h * τ * covQuad F h with hC
  have hg3 : ∀ t ∈ Set.Icc (0 : ℝ) 1, g 3 t ≤ C := by
    intro t ht
    have hb := hbd _ (hV t (hI01 t ht)) h h
    have hm : (![ofReal h, ofReal h, ofReal h] : Fin 3 → Fin d → ℂ) = fun _ => a := by
      funext i; fin_cases i <;> rfl
    rw [hm] at hb
    exact (Complex.re_le_norm _).trans hb
  -- Taylor by three monotonicity steps
  have s2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, g 2 t - g 2 0 - C * t ≤ 0 := by
    have := ZEasy_antitone01 (fun t => g 2 t - g 2 0 - C * t) (fun t => g 3 t - C)
      (fun t ht => by
        have := ((hg 2 t (hI01 t ht)).sub_const (g 2 0)).sub ((hasDerivAt_id t).const_mul C)
        exact (this.congr_deriv (by norm_num)).congr_of_eventuallyEq
          (Eventually.of_forall fun x => by simp only [Pi.sub_apply, id_eq]))
      (fun t ht => by linarith [hg3 t ht])
    intro t ht; have := this t ht; simpa using this
  have s1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, g 1 t - g 1 0 - g 2 0 * t - C * t ^ 2 / 2 ≤ 0 := by
    have := ZEasy_antitone01 (fun t => g 1 t - g 1 0 - g 2 0 * t - C * t ^ 2 / 2)
      (fun t => g 2 t - g 2 0 - C * t)
      (fun t ht => by
        have := ((((hg 1 t (hI01 t ht)).sub_const (g 1 0)).sub
          ((hasDerivAt_id t).const_mul (g 2 0))).sub
          (((hasDerivAt_pow 2 t).const_mul C).div_const 2))
        exact (this.congr_deriv (by norm_num; ring)).congr_of_eventuallyEq
          (Eventually.of_forall fun x => by simp only [Pi.sub_apply, id_eq]))
      s2
    intro t ht; have := this t ht; simpa using this
  have s0 : g 0 1 - g 0 0 - g 1 0 * 1 - g 2 0 * 1 ^ 2 / 2 - C * 1 ^ 3 / 6 ≤ 0 := by
    have := ZEasy_antitone01
      (fun t => g 0 t - g 0 0 - g 1 0 * t - g 2 0 * t ^ 2 / 2 - C * t ^ 3 / 6)
      (fun t => g 1 t - g 1 0 - g 2 0 * t - C * t ^ 2 / 2)
      (fun t ht => by
        have := (((((hg 0 t (hI01 t ht)).sub_const (g 0 0)).sub
          ((hasDerivAt_id t).const_mul (g 1 0))).sub
          (((hasDerivAt_pow 2 t).const_mul (g 2 0)).div_const 2)).sub
          (((hasDerivAt_pow 3 t).const_mul C).div_const 6))
        exact (this.congr_deriv (by norm_num; ring)).congr_of_eventuallyEq
          (Eventually.of_forall fun x => by simp only [Pi.sub_apply, id_eq]))
      s1 1 ⟨zero_le_one, le_rfl⟩
    simpa using this
  rw [hgg0, hgg1, hgg2] at s0
  have hmgf1 : ∫ x, Real.exp (dot h x) ∂F = mgf X F 1 := by
    simp [mgf, hX]
  refine ⟨by simpa using hint 1 h1V, ?_⟩
  rw [hmgf1, ← Real.exp_log (mgf_pos (hint 1 h1V)), Real.exp_le_exp]
  have : Real.log (mgf X F 1) = g 0 1 := (hg0 1 h1V).symm
  rw [this, hC] at *
  nlinarith

end Zaitsev.Proved

/-! ## WP2: Lemma 2.11 -/

namespace Zaitsev.Proved

theorem ZEasy_enorm2_single {d : ℕ} (c : ℝ) (j : Fin d) :
    enorm2 (c • (Pi.single j 1 : Vec d)) = |c| := by
  unfold enorm2
  have : ∑ i, (c • (Pi.single j 1 : Vec d)) i ^ 2 = c ^ 2 := by
    simp [Pi.single_apply]
  rw [this, Real.sqrt_sq_eq_abs]

theorem ZEasy_dot_smul {d : ℕ} (c : ℝ) (v x : Vec d) : dot (c • v) x = c * dot v x := by
  simp [dot, Finset.mul_sum, mul_assoc]

theorem ZEasy_covQuad_smul {d : ℕ} (F : Measure (Vec d)) (c : ℝ) (v : Vec d) :
    covQuad F (c • v) = c ^ 2 * covQuad F v := by
  unfold covQuad
  simp only [ZEasy_dot_smul]
  have e : ∫ a, c * dot v a ∂F = c * ∫ a, dot v a ∂F := integral_const_mul _ _
  rw [e]
  have : (fun x => (c * dot v x - c * ∫ a, dot v a ∂F) ^ 2) =
      fun x => c ^ 2 * (dot v x - ∫ a, dot v a ∂F) ^ 2 := by funext x; ring
  rw [this, integral_const_mul]

theorem ZEasy_covQuad_nonneg {d : ℕ} (F : Measure (Vec d)) (v : Vec d) : 0 ≤ covQuad F v :=
  integral_nonneg fun _ => sq_nonneg _

/-- one-dimensional exponential moments of a coordinate. -/
theorem ZEasy_coord_mgf {d : ℕ} {τ : ℝ} {F : Measure (Vec d)} (hA : ClassA d τ F)
    (hM : HasMeanZero F) (j : Fin d) (c : ℝ) (hc : |c| * τ < 1) :
    Integrable (fun v : Vec d => Real.exp (c * v j)) F ∧
      1 ≤ ∫ v, Real.exp (c * v j) ∂F ∧
      ∫ v, Real.exp (c * v j) ∂F ≤ Real.exp (c ^ 2 * covQuad F (Pi.single j 1)) := by
  obtain ⟨hτ, hP, φ, hφ, _⟩ := id hA
  have hdot : ∀ x : Vec d, dot (c • (Pi.single j 1 : Vec d)) x = c * x j := fun x => by
    rw [ZEasy_dot_smul, ZEasy_dot_single]
  have hen := ZEasy_enorm2_single c j
  obtain ⟨hi, hb⟩ := ZEasy_mgf_bound hA hM (c • Pi.single j 1) (by rw [hen]; exact hc)
  simp only [hdot, hen, ZEasy_covQuad_smul] at hi hb
  refine ⟨hi, ?_, hb.trans ?_⟩
  · have hxj : Integrable (fun x : Vec d => x j) F := by
      have := ZEasy_integrable_dot hφ (Pi.single j 1)
      simpa only [ZEasy_dot_single] using this
    calc (1 : ℝ) = ∫ v, (1 + c * v j) ∂F := by
          rw [integral_add (integrable_const _) (hxj.const_mul c), integral_const_mul, hM j]
          simp
      _ ≤ ∫ v, Real.exp (c * v j) ∂F :=
          integral_mono ((integrable_const _).add (hxj.const_mul c)) hi
            fun v => by linarith [Real.add_one_le_exp (c * v j)]
  · rw [Real.exp_le_exp]
    have h0 := ZEasy_covQuad_nonneg F (Pi.single j 1)
    have : |c| * τ ≤ 1 := hc.le
    have hc2 : 0 ≤ c ^ 2 * covQuad F (Pi.single j 1) := mul_nonneg (sq_nonneg _) h0
    nlinarith

theorem ZEasy_lamMax_ge {d n : ℕ} {τ : ℝ} (F : Fin n → Measure (Vec d))
    (hA : ∀ i, ClassA d τ (F i)) (hM : ∀ i, HasMeanZero (F i)) (j : Fin d) :
    ∑ i, covQuad (F i) (Pi.single j 1) ≤ lamMax d (fun v => ∑ i, covQuad (F i) v) := by
  unfold lamMax
  apply le_csSup
  · refine ⟨∑ i, ∫ x, ∑ a, x a ^ 2 ∂(F i), ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    refine Finset.sum_le_sum fun i _ => ?_
    obtain ⟨hτ, hP, φ, hφ, _⟩ := hA i
    have hv1 : ∑ a, v a ^ 2 = 1 := by
      have : Real.sqrt (∑ a, v a ^ 2) = 1 := hv
      rwa [Real.sqrt_eq_one] at this
    unfold covQuad
    rw [ZEasy_integral_dot_zero hφ (hM i) v]
    simp only [sub_zero]
    have hsq : Integrable (fun x => dot v x ^ 2) (F i) :=
      integrable_pow_of_mem_interior_integrableExpSet (ZEasy_zero_mem_interior hφ v) 2
    have hcoord : ∀ a, Integrable (fun x : Vec d => x a ^ 2) (F i) := fun a => by
      have := integrable_pow_of_mem_interior_integrableExpSet
        (ZEasy_zero_mem_interior hφ (Pi.single a 1)) 2
      simpa only [ZEasy_dot_single] using this
    refine integral_mono hsq (integrable_finsetSum _ fun a _ => hcoord a) fun x => ?_
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v x
    calc dot v x ^ 2 = (∑ a, v a * x a) ^ 2 := rfl
      _ ≤ (∑ a, v a ^ 2) * ∑ a, x a ^ 2 := this
      _ = ∑ a, x a ^ 2 := by rw [hv1, one_mul]
  · refine ⟨Pi.single j 1, ?_, rfl⟩
    show enorm2 _ = 1
    have := ZEasy_enorm2_single (1 : ℝ) j
    simpa using this

theorem ZEasy_prod_mgf {d n : ℕ} {τ : ℝ} (F : Fin n → Measure (Vec d))
    [∀ i, IsProbabilityMeasure (F i)]
    (hA : ∀ i, ClassA d τ (F i)) (hM : ∀ i, HasMeanZero (F i)) (j : Fin d) (c : ℝ)
    (hc : |c| * τ < 1) :
    ∫ x, Real.exp (∑ i, c * x i j) ∂(Measure.pi F) ≤
      Real.exp (c ^ 2 * lamMax d (fun v => ∑ i, covQuad (F i) v)) := by
  obtain ⟨_, heq⟩ := ZEasyD_integral_exp_sum F (fun v => c * v j)
    (fun i => (ZEasy_coord_mgf (hA i) (hM i) j c hc).1)
  rw [heq]
  calc ∏ i, ∫ v, Real.exp (c * v j) ∂(F i)
      ≤ ∏ i, Real.exp (c ^ 2 * covQuad (F i) (Pi.single j 1)) :=
        Finset.prod_le_prod₀ (fun i _ => integral_nonneg fun _ => (Real.exp_pos _).le)
          (fun i _ => (ZEasy_coord_mgf (hA i) (hM i) j c hc).2.2)
    _ = Real.exp (c ^ 2 * ∑ i, covQuad (F i) (Pi.single j 1)) := by
        rw [← Real.exp_sum, Finset.mul_sum]
    _ ≤ _ := Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (ZEasy_lamMax_ge F hA hM j) (sq_nonneg c))

theorem ZEasy_maximal_bound {d n : ℕ} {τ : ℝ} (F : Fin n → Measure (Vec d))
    [∀ i, IsProbabilityMeasure (F i)]
    (hA : ∀ i, ClassA d τ (F i)) (hM : ∀ i, HasMeanZero (F i)) (j : Fin d) (c : ℝ)
    (hc : |c| * τ < 1) (lam : ℝ) (hlam : 0 < lam) :
    (Measure.pi F) {x | ∃ k : Fin (n + 1), lam ≤ Real.exp
        (∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k), c * x i j)} ≤
      ENNReal.ofReal (Real.exp (c ^ 2 * lamMax d (fun v => ∑ i, covQuad (F i) v)) / lam) := by
  have h := ZEasyD_maximal F (fun v => c * v j) (by fun_prop)
    (fun i => (ZEasy_coord_mgf (hA i) (hM i) j c hc).1)
    (fun i => (ZEasy_coord_mgf (hA i) (hM i) j c hc).2.1) lam
  have h2 := h.trans (ENNReal.ofReal_le_ofReal (ZEasy_prod_mgf F hA hM j c hc))
  rw [ENNReal.ofReal_div_of_pos hlam, ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hlam))
    (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact h2

theorem ZEasy_exists_norm_eq {d : ℕ} (hd : 1 ≤ d) (v : Vec d) : ∃ j, ‖v‖ = |v j| := by
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun j => |v j|) hne
  refine ⟨j, le_antisymm ?_ ?_⟩
  · exact (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i => by
      rw [Real.norm_eq_abs]; exact hj i (Finset.mem_univ _)
  · have := norm_le_pi_norm v j; rwa [Real.norm_eq_abs] at this

/-- the sign attached to a boolean. -/
def ZEasy_sg (b : Bool) : ℝ := if b then 1 else -1

theorem ZEasy_sg_sq (b : Bool) : ZEasy_sg b ^ 2 = 1 := by cases b <;> simp [ZEasy_sg]

theorem ZEasy_abs_sg (b : Bool) : |ZEasy_sg b| = 1 := by cases b <;> simp [ZEasy_sg]

theorem ZEasy_exists_sg (a : ℝ) : ∃ b, |a| = ZEasy_sg b * a := by
  rcases le_total 0 a with h | h
  · exact ⟨true, by simp [ZEasy_sg, abs_of_nonneg h]⟩
  · exact ⟨false, by simp [ZEasy_sg, abs_of_nonpos h]⟩

theorem ZEasy_psf_apply {d n : ℕ} (x : Fin n → Vec d) (k : ℕ) (j : Fin d) (c : ℝ) :
    c * partialSumFin x k j =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k), c * x i j := by
  simp [partialSumFin, Finset.sum_apply, Finset.mul_sum]

theorem ZEasy_Delta_zero {d n : ℕ} (x : Fin n → Vec d) :
    ∃ k : Fin (n + 1), Delta x 0 = ‖partialSumFin x k‖ := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin (n + 1)))
    (fun k : Fin (n + 1) => ‖partialSumFin x k - partialSumFin (0 : Fin n → Vec d) k‖)
  refine ⟨k, ?_⟩
  rw [Delta, hk]
  simp [partialSumFin]

theorem ZEasy_measurable_psf {d n : ℕ} (k : ℕ) (j : Fin d) :
    Measurable fun x : Fin n → Vec d => partialSumFin x k j := by
  unfold partialSumFin
  simp only [Finset.sum_apply]
  fun_prop

theorem ZEasy_exp_norm_le {d : ℕ} (hd : 1 ≤ d) (h : ℝ) (y : Vec d) :
    Real.exp (h * ‖y‖) ≤ ∑ p : Fin d × Bool, Real.exp (ZEasy_sg p.2 * h * y p.1) := by
  obtain ⟨j, hj⟩ := ZEasy_exists_norm_eq hd y
  obtain ⟨b, hb⟩ := ZEasy_exists_sg (y j)
  have e : h * ‖y‖ = ZEasy_sg b * h * y j := by rw [hj, hb]; ring
  rw [e]
  have key := Finset.single_le_sum (s := (Finset.univ : Finset (Fin d × Bool)))
    (f := fun p : Fin d × Bool => Real.exp (ZEasy_sg p.2 * h * y p.1))
    (fun p _ => (Real.exp_pos (ZEasy_sg p.2 * h * y p.1)).le) (Finset.mem_univ (j, b))
  exact key

theorem ZEasy_meas_lin {d n : ℕ} (j : Fin d) (c : ℝ) :
    Measurable fun x : Fin n → Vec d => ENNReal.ofReal (Real.exp (c * (∑ i, x i) j)) := by
  have h1 : Measurable fun x : Fin n → Vec d => ∑ i, x i :=
    Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  exact (Real.measurable_exp.comp (measurable_const.mul ((measurable_pi_apply j).comp h1))).ennreal_ofReal

/-- **Lemma 2.11** (p. 49), (2.9).  `B² = λ_max(cov S_n)`, `ξ = max_i |S_i|` (= `Delta x 0`).

FAITHFULNESS NOTE: `0 < τ` and `1 ≤ d` assumed (paper: `τ ≥ 0`, `d` implicit); in the tail
bound the degenerate case `B = 0` makes the Lean expression `x²/(4B²)` equal `0`
(paper: `+∞`), so for `B = 0` the Lean bound is weaker (trivial). -/
theorem _root_.Zaitsev.lemma_2_11 :
    ∀ (d n : ℕ) (τ : ℝ) (F : Fin n → Measure (Vec d)), 1 ≤ d → 0 < τ →
      (∀ i, ClassA d τ (F i)) → (∀ i, HasMeanZero (F i)) →
      let B2 := lamMax d (fun v => ∑ i, covQuad (F i) v)
      (∀ h : ℝ, 0 ≤ h → h * τ < 1 →
        ∫⁻ x, ENNReal.ofReal (Real.exp (h * ‖∑ i, x i‖)) ∂(Measure.pi F) ≤
          ENNReal.ofReal (2 * d * Real.exp (h ^ 2 * B2))) ∧
      (∀ t : ℝ, 0 ≤ t → t * τ < 1 / 2 →
        ∫⁻ x, ENNReal.ofReal (Real.exp (t * Delta x 0)) ∂(Measure.pi F) ≤
          ENNReal.ofReal (3 * d * Real.exp (4 * t ^ 2 * B2))) ∧
      (∀ x₀ : ℝ, (Measure.pi F) {x | x₀ ≤ Delta x 0} ≤
        ENNReal.ofReal (2 * d *
          max (Real.exp (-(x₀ ^ 2 / (4 * B2)))) (Real.exp (-(x₀ / (4 * τ)))))) := by
  intro d n τ F hd hτ hA hM B2
  have : ∀ i, IsProbabilityMeasure (F i) := fun i => (hA i).2.1
  set μ := Measure.pi F with hμ
  have hj0 : ∃ j : Fin d, True := ⟨⟨0, hd⟩, trivial⟩
  have hB2 : 0 ≤ B2 := by
    obtain ⟨j, -⟩ := hj0
    exact le_trans (Finset.sum_nonneg fun i _ => ZEasy_covQuad_nonneg _ _)
      (ZEasy_lamMax_ge F hA hM j)
  have hcard : ∀ E : ℝ, ∑ _p : Fin d × Bool, E = 2 * d * E := fun E => by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul]; push_cast; ring
  -- exponential moments of `± c S_n^j`
  have hlin : ∀ (j : Fin d) (c : ℝ), |c| * τ < 1 →
      ∫⁻ x, ENNReal.ofReal (Real.exp (∑ i, c * x i j)) ∂μ ≤
        ENNReal.ofReal (Real.exp (c ^ 2 * B2)) := by
    intro j c hc
    obtain ⟨hint, -⟩ := ZEasyD_integral_exp_sum F (fun v => c * v j)
      (fun i => (ZEasy_coord_mgf (hA i) (hM i) j c hc).1)
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal (ZEasy_prod_mgf F hA hM j c hc)
  refine ⟨?_, ?_, ?_⟩
  have hlin' : ∀ (j : Fin d) (c : ℝ), |c| * τ < 1 →
      ∫⁻ x, ENNReal.ofReal (Real.exp (c * (∑ i, x i) j)) ∂μ ≤
        ENNReal.ofReal (Real.exp (c ^ 2 * B2)) := by
    intro j c hc
    have e : ∀ x : Fin n → Vec d, c * (∑ i, x i) j = ∑ i, c * x i j := fun x => by
      rw [Finset.sum_apply, Finset.mul_sum]
    simp_rw [e]
    exact hlin j c hc
  · -- first claim
    intro h hh0 hhτ
    calc ∫⁻ x, ENNReal.ofReal (Real.exp (h * ‖∑ i, x i‖)) ∂μ
        ≤ ∫⁻ x, ∑ p : Fin d × Bool,
            ENNReal.ofReal (Real.exp (ZEasy_sg p.2 * h * (∑ i, x i) p.1)) ∂μ := by
          refine lintegral_mono fun x => ?_
          rw [← ENNReal.ofReal_sum_of_nonneg fun p _ => (Real.exp_pos _).le]
          exact ENNReal.ofReal_le_ofReal (ZEasy_exp_norm_le hd h _)
      _ = ∑ p : Fin d × Bool,
            ∫⁻ x, ENNReal.ofReal (Real.exp (ZEasy_sg p.2 * h * (∑ i, x i) p.1)) ∂μ :=
          lintegral_finsetSum' _ fun p _ => (ZEasy_meas_lin _ _).aemeasurable
      _ ≤ ∑ _p : Fin d × Bool, ENNReal.ofReal (Real.exp (h ^ 2 * B2)) := by
          refine Finset.sum_le_sum fun p _ => ?_
          have := hlin' p.1 (ZEasy_sg p.2 * h)
            (by rw [abs_mul, ZEasy_abs_sg, one_mul, abs_of_nonneg hh0]; exact hhτ)
          rwa [mul_pow, ZEasy_sg_sq, one_mul] at this
      _ = ENNReal.ofReal (2 * d * Real.exp (h ^ 2 * B2)) := by
          rw [← ENNReal.ofReal_sum_of_nonneg fun p _ => (Real.exp_pos _).le, hcard]
  · -- second claim
    intro t ht0 htτ
    set E := Real.exp (2 * t ^ 2 * B2) with hE
    have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
    obtain ⟨Y, hYdef⟩ : ∃ Y : Fin d × Bool → (Fin n → Vec d) → ℝ, Y = fun p x =>
        Finset.univ.sup' Finset.univ_nonempty
          (fun k : Fin (n + 1) => Real.exp (ZEasy_sg p.2 * t * partialSumFin x k p.1)) :=
      ⟨_, rfl⟩
    have hYm : ∀ p, Measurable (Y p) := fun p => by
      have hm := Finset.measurable_sup' (Finset.univ_nonempty (α := Fin (n + 1)))
        (f := fun k (x : Fin n → Vec d) => Real.exp (ZEasy_sg p.2 * t * partialSumFin x k p.1))
        (fun k _ => by
          have := ZEasy_measurable_psf (n := n) k p.1
          exact Real.measurable_exp.comp (measurable_const.mul this))
      convert hm using 1
      funext x
      rw [hYdef, Finset.sup'_apply]
    have hY1 : ∀ p x, 1 ≤ Y p x := by
      intro p x
      rw [hYdef]
      refine le_trans ?_ (Finset.le_sup' (fun k : Fin (n + 1) =>
        Real.exp (ZEasy_sg p.2 * t * partialSumFin x k p.1)) (Finset.mem_univ 0))
      simp [partialSumFin]
    have hpt : ∀ x, Real.exp (t * Delta x 0) ≤ 1 + ∑ p, (Y p x - 1) := by
      intro x
      obtain ⟨k, hk⟩ := ZEasy_Delta_zero x
      obtain ⟨j, hj⟩ := ZEasy_exists_norm_eq hd (partialSumFin x k)
      obtain ⟨b, hb⟩ := ZEasy_exists_sg (partialSumFin x k j)
      have h1 : Real.exp (t * Delta x 0) ≤ Y (j, b) x := by
        rw [hk, hj, hb, hYdef]
        refine le_trans (le_of_eq ?_) (Finset.le_sup' (fun k : Fin (n + 1) =>
          Real.exp (ZEasy_sg b * t * partialSumFin x k j)) (Finset.mem_univ k))
        congr 1; ring
      have h2 := Finset.single_le_sum (s := (Finset.univ : Finset (Fin d × Bool)))
        (f := fun p => Y p x - 1) (fun p _ => by linarith [hY1 p x]) (Finset.mem_univ (j, b))
      linarith
    have hYint : ∀ p, ∫⁻ x, ENNReal.ofReal (Y p x) ∂μ ≤ ENNReal.ofReal (2 * E) := by
      intro p
      set c := 2 * ZEasy_sg p.2 * t with hcdef
      have hc : |c| * τ < 1 := by
        rw [hcdef, abs_mul, abs_mul, ZEasy_abs_sg, abs_of_nonneg ht0]; norm_num; linarith
      have hsq : Real.sqrt (Real.exp (c ^ 2 * B2)) = E := by
        have e1 : c ^ 2 * B2 = 2 * t ^ 2 * B2 + 2 * t ^ 2 * B2 := by
          rw [hcdef, mul_pow, mul_pow, ZEasy_sg_sq]; ring
        rw [hE, e1, Real.exp_add]
        exact Real.sqrt_mul_self (Real.exp_pos _).le
      rw [← hsq]
      refine ZEasyD_tail_sq μ (Y p) (fun x => by linarith [hY1 p x]) (hYm p).aemeasurable _
        (Real.exp_pos _).le fun u hu => ?_
      refine le_trans (measure_mono ?_)
        (ZEasy_maximal_bound F hA hM p.1 c hc (u ^ 2) (by positivity))
      intro x hx
      show ∃ k : Fin (n + 1), _
      have hx' : u ≤ Y p x := hx
      rw [hYdef] at hx'
      obtain ⟨k, -, hk'⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin (n + 1)))
        (fun k : Fin (n + 1) => Real.exp (ZEasy_sg p.2 * t * partialSumFin x k p.1))
      have hk : u ≤ Real.exp (ZEasy_sg p.2 * t * partialSumFin x k p.1) := by
        simp only at hx'; rw [hk'] at hx'; exact hx'
      refine ⟨k, ?_⟩
      rw [← ZEasy_psf_apply]
      have e2 : Real.exp (c * partialSumFin x k p.1) =
          Real.exp (ZEasy_sg p.2 * t * partialSumFin x k p.1) ^ 2 := by
        rw [← Real.exp_nat_mul]; congr 1; rw [hcdef]; push_cast; ring
      rw [e2]
      exact pow_le_pow_left₀ hu.le hk 2
    have hYint' : ∀ p, ∫⁻ x, ENNReal.ofReal (Y p x - 1) ∂μ ≤ ENNReal.ofReal (2 * E - 1) := by
      intro p
      have e1 : ∫⁻ x, ENNReal.ofReal (Y p x - 1) ∂μ + 1 = ∫⁻ x, ENNReal.ofReal (Y p x) ∂μ := by
        calc ∫⁻ x, ENNReal.ofReal (Y p x - 1) ∂μ + 1
            = ∫⁻ x, ENNReal.ofReal (Y p x - 1) ∂μ + ∫⁻ _x, (1 : ENNReal) ∂μ := by
              rw [lintegral_const, measure_univ, mul_one]
          _ = ∫⁻ x, (ENNReal.ofReal (Y p x - 1) + 1) ∂μ :=
              (lintegral_add_right _ measurable_const).symm
          _ = ∫⁻ x, ENNReal.ofReal (Y p x) ∂μ := lintegral_congr fun x => by
              rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by linarith [hY1 p x]) zero_le_one]
              congr 1; ring
      have h2E : ENNReal.ofReal (2 * E) = ENNReal.ofReal (2 * E - 1) + 1 := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by linarith) zero_le_one]
        congr 1; ring
      exact ENNReal.le_of_add_le_add_right ENNReal.one_ne_top (by rw [e1, ← h2E]; exact hYint p)
    have hE2 : Real.exp (4 * t ^ 2 * B2) = E ^ 2 := by
      rw [hE, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    calc ∫⁻ x, ENNReal.ofReal (Real.exp (t * Delta x 0)) ∂μ
        ≤ ∫⁻ x, (1 + ∑ p, ENNReal.ofReal (Y p x - 1)) ∂μ := by
          refine lintegral_mono fun x => ?_
          rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ => by linarith [hY1 p x]),
            ← ENNReal.ofReal_one,
            ← ENNReal.ofReal_add zero_le_one (Finset.sum_nonneg fun p _ => by linarith [hY1 p x])]
          exact ENNReal.ofReal_le_ofReal (hpt x)
      _ = 1 + ∑ p, ∫⁻ x, ENNReal.ofReal (Y p x - 1) ∂μ := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_finsetSum' _ (fun p _ => ((hYm p).sub_const 1).ennreal_ofReal.aemeasurable)]
      _ ≤ 1 + ∑ _p : Fin d × Bool, ENNReal.ofReal (2 * E - 1) :=
          add_le_add le_rfl (Finset.sum_le_sum fun p _ => hYint' p)
      _ = ENNReal.ofReal (1 + 2 * d * (2 * E - 1)) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by linarith), hcard, ← ENNReal.ofReal_one,
            ← ENNReal.ofReal_add zero_le_one (mul_nonneg (by positivity) (by linarith))]
      _ ≤ ENNReal.ofReal (3 * d * Real.exp (4 * t ^ 2 * B2)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hE2]
          have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
          nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ d)
            (mul_nonneg (by linarith : (0 : ℝ) ≤ 3 * E - 1) (by linarith : (0 : ℝ) ≤ E - 1))]
  · -- third claim
    intro x₀
    by_cases hx : x₀ ≤ 0 ∨ B2 = 0
    · refine le_trans prob_le_one ?_
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      have hm : 1 ≤ max (Real.exp (-(x₀ ^ 2 / (4 * B2)))) (Real.exp (-(x₀ / (4 * τ)))) := by
        rcases hx with hx | hx
        · refine le_max_of_le_right (Real.one_le_exp ?_)
          have : x₀ / (4 * τ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hx (by positivity)
          linarith
        · exact le_max_of_le_left (by rw [hx]; simp)
      have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
      nlinarith
    · simp only [not_or, not_le] at hx
      obtain ⟨hx0, hB⟩ := hx
      have hBpos : 0 < B2 := lt_of_le_of_ne hB2 (Ne.symm hB)
      set h := min (x₀ / (2 * B2)) (1 / (2 * τ)) with hhdef
      have hh0 : 0 < h := lt_min (by positivity) (by positivity)
      have hhτ : h * τ < 1 := by
        calc h * τ ≤ 1 / (2 * τ) * τ := mul_le_mul_of_nonneg_right (min_le_right _ _) hτ.le
          _ = 1 / 2 := by field_simp
          _ < 1 := by norm_num
      set M := max (Real.exp (-(x₀ ^ 2 / (4 * B2)))) (Real.exp (-(x₀ / (4 * τ)))) with hMdef
      have hexp : Real.exp (h ^ 2 * B2 - h * x₀) ≤ M := by
        rcases le_total (x₀ / (2 * B2)) (1 / (2 * τ)) with hc | hc
        · rw [hhdef, min_eq_left hc]
          refine le_max_of_le_left (Real.exp_le_exp.mpr (le_of_eq ?_))
          field_simp; ring
        · rw [hhdef, min_eq_right hc]
          refine le_max_of_le_right (Real.exp_le_exp.mpr ?_)
          have hBx : B2 ≤ x₀ * τ := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)] at hc; nlinarith
          rw [div_pow, one_pow, mul_pow]
          have e : 1 / (2 ^ 2 * τ ^ 2) * B2 - 1 / (2 * τ) * x₀ + x₀ / (4 * τ) =
              (B2 - x₀ * τ) / (4 * τ ^ 2) := by field_simp; ring
          have : (B2 - x₀ * τ) / (4 * τ ^ 2) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
          linarith
      have hsub : {x : Fin n → Vec d | x₀ ≤ Delta x 0} ⊆ ⋃ p : Fin d × Bool,
          {x | ∃ k : Fin (n + 1), Real.exp (h * x₀) ≤ Real.exp
            (∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k),
              (ZEasy_sg p.2 * h) * x i p.1)} := by
        intro x hx
        obtain ⟨k, hk⟩ := ZEasy_Delta_zero x
        obtain ⟨j, hj⟩ := ZEasy_exists_norm_eq hd (partialSumFin x k)
        obtain ⟨b, hb⟩ := ZEasy_exists_sg (partialSumFin x k j)
        have hx' : x₀ ≤ Delta x 0 := hx
        rw [hk, hj, hb] at hx'
        refine Set.mem_iUnion.mpr ⟨(j, b), k, ?_⟩
        rw [← ZEasy_psf_apply, Real.exp_le_exp]
        have := mul_le_mul_of_nonneg_left hx' hh0.le
        linarith
      calc μ {x | x₀ ≤ Delta x 0}
          ≤ μ (⋃ p : Fin d × Bool, {x | ∃ k : Fin (n + 1), Real.exp (h * x₀) ≤ Real.exp
            (∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k),
              (ZEasy_sg p.2 * h) * x i p.1)}) := measure_mono hsub
        _ ≤ ∑ p : Fin d × Bool, μ {x | ∃ k : Fin (n + 1), Real.exp (h * x₀) ≤ Real.exp
            (∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k),
              (ZEasy_sg p.2 * h) * x i p.1)} := measure_iUnion_fintype_le _ _
        _ ≤ ∑ _p : Fin d × Bool, ENNReal.ofReal M := by
          refine Finset.sum_le_sum fun p _ => ?_
          refine le_trans (ZEasy_maximal_bound F hA hM p.1 (ZEasy_sg p.2 * h)
            (by rw [abs_mul, ZEasy_abs_sg, one_mul, abs_of_pos hh0]; exact hhτ)
            (Real.exp (h * x₀)) (Real.exp_pos _)) (ENNReal.ofReal_le_ofReal ?_)
          rw [mul_pow, ZEasy_sg_sq, one_mul, ← Real.exp_sub]
          exact hexp
        _ = ENNReal.ofReal (2 * d * M) := by
          rw [← ENNReal.ofReal_sum_of_nonneg fun p _ => by positivity, hcard]

end Zaitsev.Proved

/-! ## The law `Ψ`: measurability of the mixture kernel, (8.9) -/

namespace Zaitsev.Proved

/-- measurability of the translation kernel `x ↦ L(b x + K)`. -/
theorem ZEasy_meas_transl {d : ℕ} (PK : Measure (Vec d)) [SFinite PK] (b : ℝ) :
    Measurable fun x : Vec d => PK.map (fun k => b • x + k) := by
  have hg : Measurable fun p : Vec d × Vec d => b • p.1 + p.2 := by fun_prop
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have e : (fun x : Vec d => PK.map (fun k => b • x + k) s) =
      fun x => PK (Prod.mk x ⁻¹' ((fun p : Vec d × Vec d => b • p.1 + p.2) ⁻¹' s)) := by
    funext x
    rw [Measure.map_apply (by fun_prop) hs]
    rfl
  rw [e]
  exact measurable_measure_prodMk_left (hg hs)

/-- measurability of `m ↦ L(m x + K)`. -/
theorem ZEasy_meas_scal {d : ℕ} (PK : Measure (Vec d)) [SFinite PK] (x : Vec d) :
    Measurable fun m : ℝ => PK.map (fun k => m • x + k) := by
  have hg : Measurable fun p : ℝ × Vec d => p.1 • x + p.2 := by fun_prop
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have e : (fun m : ℝ => PK.map (fun k => m • x + k) s) =
      fun m => PK (Prod.mk m ⁻¹' ((fun p : ℝ × Vec d => p.1 • x + p.2) ⁻¹' s)) := by
    funext m
    rw [Measure.map_apply (by fun_prop) hs]
    rfl
  rw [e]
  exact measurable_measure_prodMk_left (hg hs)

/-- `μ`-mixture: the inner kernel of `Wlaw` is a two-point mixture. -/
theorem ZEasy_muLaw_bind {d : ℕ} (a : ℝ) (PK : Measure (Vec d)) [SFinite PK] (x : Vec d) :
    (muLaw a).bind (fun m => PK.map fun k => m • x + k) =
      ENNReal.ofReal (1 - a ^ 3) • PK.map (fun k => (0 : ℝ) • x + k) +
        ENNReal.ofReal (a ^ 3) • PK.map (fun k => a⁻¹ • x + k) := by
  ext s hs
  rw [Measure.bind_apply hs (ZEasy_meas_scal PK x).aemeasurable, muLaw,
    lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac,
    lintegral_dirac]
  rfl

/-- `Wlaw` as a mixture kernel which is measurable. -/
theorem ZEasy_Wlaw_eq {d : ℕ} (a : ℝ) (PX PK : Measure (Vec d)) [SFinite PK] :
    Wlaw a PX PK = PX.bind (fun x => ENNReal.ofReal (1 - a ^ 3) • PK.map (fun k => (0 : ℝ) • x + k) +
        ENNReal.ofReal (a ^ 3) • PK.map (fun k => a⁻¹ • x + k)) := by
  unfold Wlaw
  congr 1
  funext x
  exact ZEasy_muLaw_bind a PK x

theorem ZEasy_meas_mix {d : ℕ} (a : ℝ) (PK : Measure (Vec d)) [SFinite PK] :
    Measurable fun x : Vec d => ENNReal.ofReal (1 - a ^ 3) • PK.map (fun k => (0 : ℝ) • x + k) +
        ENNReal.ofReal (a ^ 3) • PK.map (fun k => a⁻¹ • x + k) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact (((Measure.measurable_coe hs).comp (ZEasy_meas_transl PK 0)).const_mul _).add
    (((Measure.measurable_coe hs).comp (ZEasy_meas_transl PK a⁻¹)).const_mul _)

instance ZEasy_law_sigmaFinite (H : SmoothH) : SigmaFinite H.law := by
  unfold SmoothH.law; infer_instance

instance ZEasy_Klaw_sigmaFinite (H : SmoothH) (d : ℕ) : SigmaFinite (Klaw H d) := by
  unfold Klaw; infer_instance

theorem ZEasy_Klaw_null {d : ℕ} (H : SmoothH) : Klaw H d {k | 1 < ‖k‖} = 0 := by
  have hS : MeasurableSet {t : ℝ | 1 < |t|} := measurableSet_lt measurable_const measurable_abs
  have h1 : H.law {t : ℝ | 1 < |t|} = 0 := by
    rw [SmoothH.law, withDensity_apply _ hS]
    rw [setLIntegral_congr_fun hS (fun t ht => by rw [H.support t ht, ENNReal.ofReal_zero])]
    simp
  have hsub : {k : Vec d | 1 < ‖k‖} ⊆ ⋃ i, (fun k : Vec d => k i) ⁻¹' {t : ℝ | 1 < |t|} := by
    intro k hk
    by_contra hc
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_ofPred_eq, not_exists, not_lt] at hc
    have : ‖k‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by
      rw [Real.norm_eq_abs]; exact hc i
    exact absurd hk (not_lt.mpr this)
  refine measure_mono_null hsub (measure_iUnion_null fun i => ?_)
  exact Measure.pi_eval_preimage_null (fun _ => H.law) h1

/-- **(8.9)** (p. 88): `|Y_k| ≤ 4λ` a.s. when `|η̃_k| ≤ λ` a.s. (`λ ≥ 1`). -/
theorem _root_.Zaitsev.eq_8_9 :
    ∀ (H : SmoothH) (d : ℕ) (E : Measure (Vec d)) (lam : ℝ), 1 ≤ lam →
      IsProbabilityMeasure E → (∀ᵐ x ∂E, ‖x‖ ≤ lam) → ∀ᵐ x ∂(Psi H E), ‖x‖ ≤ 4 * lam := by
  intro H d E lam hlam _ hE
  have hS : MeasurableSet {w : Vec d | 4 * lam < ‖w‖} :=
    measurableSet_lt measurable_const measurable_norm
  rw [ae_iff]
  simp only [not_le]
  unfold Psi
  rw [ZEasy_Wlaw_eq, Measure.bind_apply hS (ZEasy_meas_mix _ _).aemeasurable]
  have hK := ZEasy_Klaw_null H (d := d)
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [hE] with x hx
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Measure.map_apply (by fun_prop) hS, Measure.map_apply (by fun_prop) hS]
  have h0 : Klaw H d ((fun k => (0 : ℝ) • x + k) ⁻¹' {w | 4 * lam < ‖w‖}) = 0 := by
    refine measure_mono_null (fun k hk => ?_) hK
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, zero_smul, zero_add] at hk ⊢
    by_contra hc; push Not at hc; linarith
  have h2 : Klaw H d ((fun k => (1 / 2 : ℝ)⁻¹ • x + k) ⁻¹' {w | 4 * lam < ‖w‖}) = 0 := by
    refine measure_mono_null (fun k hk => ?_) hK
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hk ⊢
    by_contra hc; push Not at hc
    have : ‖(1 / 2 : ℝ)⁻¹ • x + k‖ ≤ 2 * lam + 1 := by
      calc ‖(1 / 2 : ℝ)⁻¹ • x + k‖ ≤ ‖(1 / 2 : ℝ)⁻¹ • x‖ + ‖k‖ := norm_add_le _ _
        _ = 2 * ‖x‖ + ‖k‖ := by rw [norm_smul]; norm_num
        _ ≤ 2 * lam + 1 := by linarith
    linarith
  rw [h0, h2]
  simp

end Zaitsev.Proved

/-! ## Lemma 6.1 -/

namespace Zaitsev.Proved

theorem ZEasy_poly_bound (t : ℝ) (ht : 0 ≤ t) : t ≤ 1 + t ^ 3 ∧ t ^ 2 ≤ 1 + t ^ 3 := by
  constructor <;> nlinarith [sq_nonneg (t - 1), mul_nonneg ht (sq_nonneg (t - 1))]

theorem ZEasy_int_bound {d : ℕ} {μ : Measure (Vec d)} [IsProbabilityMeasure μ]
    (hm : Mom3Finite μ) (f : Vec d → ℝ) (hfc : Continuous f) (C : ℝ)
    (hb : ∀ x, |f x| ≤ C * (1 + ‖x‖ ^ 3)) : Integrable f μ := by
  refine Integrable.mono' (((integrable_const (1 : ℝ)).add hm).const_mul C)
    hfc.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]; exact hb x

theorem ZEasy_abs_coord {d : ℕ} (x : Vec d) (i : Fin d) : |x i| ≤ ‖x‖ := by
  have := norm_le_pi_norm x i; rwa [Real.norm_eq_abs] at this

theorem ZEasy_int1 {d : ℕ} {μ : Measure (Vec d)} [IsProbabilityMeasure μ] (hm : Mom3Finite μ)
    (i : Fin d) : Integrable (fun x : Vec d => x i) μ :=
  ZEasy_int_bound hm _ (by fun_prop) 1 fun x => by
    have := (ZEasy_poly_bound ‖x‖ (norm_nonneg _)).1
    linarith [ZEasy_abs_coord x i]

theorem ZEasy_int2 {d : ℕ} {μ : Measure (Vec d)} [IsProbabilityMeasure μ] (hm : Mom3Finite μ)
    (i j : Fin d) : Integrable (fun x : Vec d => x i * x j) μ :=
  ZEasy_int_bound hm _ (by fun_prop) 1 fun x => by
    have := (ZEasy_poly_bound ‖x‖ (norm_nonneg _)).2
    rw [abs_mul]
    have := mul_le_mul (ZEasy_abs_coord x i) (ZEasy_abs_coord x j) (abs_nonneg _) (norm_nonneg _)
    nlinarith

theorem ZEasy_int3 {d : ℕ} {μ : Measure (Vec d)} [IsProbabilityMeasure μ] (hm : Mom3Finite μ)
    (i j l : Fin d) : Integrable (fun x : Vec d => x i * x j * x l) μ :=
  ZEasy_int_bound hm _ (by fun_prop) 1 fun x => by
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul (ZEasy_abs_coord x i) (ZEasy_abs_coord x j) (abs_nonneg _)
      (norm_nonneg _)
    have h2 := mul_le_mul h1 (ZEasy_abs_coord x l) (abs_nonneg _)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    nlinarith [norm_nonneg x]

theorem ZEasy_int_sum_prod {d m : ℕ} (PX PK : Measure (Vec d)) [IsProbabilityMeasure PX]
    [IsProbabilityMeasure PK] (F G : Fin m → Vec d → ℝ) (hF : ∀ t, Integrable (F t) PX)
    (hG : ∀ t, Integrable (G t) PK) :
    ∫ z, ∑ t, F t z.1 * G t z.2 ∂(PX.prod PK) = ∑ t, (∫ x, F t x ∂PX) * (∫ k, G t k ∂PK) := by
  rw [integral_finsetSum _ (fun t _ => (hF t).mul_prod (hG t))]
  exact Finset.sum_congr rfl fun t _ => integral_prod_mul _ _

/-- `W = μX + K` as an explicit mixture. -/
theorem ZEasy_Wlaw_repr {d : ℕ} (a : ℝ) (PX PK : Measure (Vec d)) [IsProbabilityMeasure PX]
    [IsProbabilityMeasure PK] :
    Wlaw a PX PK = ENNReal.ofReal (1 - a ^ 3) • PK +
      ENNReal.ofReal (a ^ 3) • (PX.prod PK).map (fun p => a⁻¹ • p.1 + p.2) := by
  have hg : Measurable fun p : Vec d × Vec d => a⁻¹ • p.1 + p.2 := by fun_prop
  rw [ZEasy_Wlaw_eq]
  ext s hs
  rw [Measure.bind_apply hs (ZEasy_meas_mix a PK).aemeasurable]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Measure.map_apply hg hs, Measure.prod_apply (hg hs)]
  have h0 : ∀ x : Vec d, PK.map (fun k => (0 : ℝ) • x + k) s = PK s := by
    intro x; simp [Measure.map_id']
  have h1 : ∀ x : Vec d, PK.map (fun k => a⁻¹ • x + k) s =
      PK (Prod.mk x ⁻¹' ((fun p : Vec d × Vec d => a⁻¹ • p.1 + p.2) ⁻¹' s)) := by
    intro x; rw [Measure.map_apply (by fun_prop) hs]; rfl
  simp_rw [h0, h1]
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul _ (measurable_measure_prodMk_left (hg hs))]

theorem ZEasy_Wlaw_integral {d : ℕ} (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (PX PK : Measure (Vec d))
    [IsProbabilityMeasure PX] [IsProbabilityMeasure PK] (f : Vec d → ℝ) (hfc : Continuous f)
    (hfK : Integrable f PK)
    (hfP : Integrable (fun p : Vec d × Vec d => f (a⁻¹ • p.1 + p.2)) (PX.prod PK)) :
    ∫ w, f w ∂(Wlaw a PX PK) = (1 - a ^ 3) * ∫ k, f k ∂PK +
      a ^ 3 * ∫ p, f (a⁻¹ • p.1 + p.2) ∂(PX.prod PK) := by
  have hg : Measurable fun p : Vec d × Vec d => a⁻¹ • p.1 + p.2 := by fun_prop
  have hmap : Integrable f ((PX.prod PK).map (fun p => a⁻¹ • p.1 + p.2)) :=
    (integrable_map_measure hfc.aestronglyMeasurable hg.aemeasurable).mpr hfP
  have ha3 : a ^ 3 ≤ 1 := pow_le_one₀ ha0 ha1
  rw [ZEasy_Wlaw_repr, integral_add_measure (hfK.smul_measure ENNReal.ofReal_ne_top)
    (hmap.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    integral_map hg.aemeasurable hfc.aestronglyMeasurable,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by positivity)]
  simp only [smul_eq_mul]

/-- **Lemma 6.1** (p. 69) (the paper's `α` is renamed `a`): `W = μX + K` has mean zero,
covariance `D` and the same third moments as `X`.

FAITHFULNESS NOTE: "`cov X = D`, `cov K = (1-a) D`" is `E K_i K_j = (1-a) E X_i X_j`
(means are zero); the conclusion `SameMom123 W X` contains mean `0`, covariance `D` and
(6.1) coordinatewise; `E‖·‖³ < ∞` via `Mom3Finite` (max norm, equivalent). -/
theorem _root_.Zaitsev.lemma_6_1 :
    ∀ (d : ℕ) (a : ℝ) (PX PK : Measure (Vec d)), 0 < a → a < 1 →
      IsProbabilityMeasure PX → IsProbabilityMeasure PK →
      HasMeanZero PX → HasMeanZero PK → Mom3Finite PX → Mom3Finite PK →
      (∀ i j, ∫ x, x i * x j ∂PK = (1 - a) * ∫ x, x i * x j ∂PX) →
      PK.map (fun x => -x) = PK →
      SameMom123 (Wlaw a PX PK) PX := by
  intro d a PX PK ha0 ha1 _ _ hXm hKm hX3 hK3 hcov hsym
  have hb : a⁻¹ ^ 3 * a ^ 3 = 1 := by rw [← mul_pow, inv_mul_cancel₀ ha0.ne', one_pow]
  have hK3' : ∀ i j l, ∫ x, x i * x j * x l ∂PK = 0 := remark_1_7 d PK inferInstance hK3 hsym
  -- integrability on the product of `‖a⁻¹ x + k‖³`-dominated functions
  have hP3 : Integrable (fun p : Vec d × Vec d => ‖a⁻¹ • p.1 + p.2‖ ^ 3) (PX.prod PK) := by
    have hI : Integrable (fun p : Vec d × Vec d =>
        4 * a⁻¹ ^ 3 * (‖p.1‖ ^ 3 * 1) + 4 * (1 * ‖p.2‖ ^ 3)) (PX.prod PK) :=
      ((hX3.mul_prod (integrable_const (1 : ℝ))).const_mul _).add
        (((integrable_const (1 : ℝ)).mul_prod hK3).const_mul _)
    refine Integrable.mono' hI (by fun_prop) (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hu : 0 ≤ a⁻¹ * ‖p.1‖ := by positivity
    have hv : 0 ≤ ‖p.2‖ := norm_nonneg _
    have h1 : ‖a⁻¹ • p.1 + p.2‖ ≤ a⁻¹ * ‖p.1‖ + ‖p.2‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 3
    have h3 : (a⁻¹ * ‖p.1‖ + ‖p.2‖) ^ 3 ≤ 4 * ((a⁻¹ * ‖p.1‖) ^ 3 + ‖p.2‖ ^ 3) := by
      nlinarith [mul_nonneg (add_nonneg hu hv) (sq_nonneg (a⁻¹ * ‖p.1‖ - ‖p.2‖))]
    calc ‖a⁻¹ • p.1 + p.2‖ ^ 3 ≤ 4 * ((a⁻¹ * ‖p.1‖) ^ 3 + ‖p.2‖ ^ 3) := h2.trans h3
      _ = _ := by ring
  have hPint : ∀ f : Vec d → ℝ, Continuous f → (∀ x, |f x| ≤ 1 + ‖x‖ ^ 3) →
      Integrable (fun p : Vec d × Vec d => f (a⁻¹ • p.1 + p.2)) (PX.prod PK) := by
    intro f hfc hf
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add hP3) (by fun_prop)
      (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs]; exact hf _
  have hb1 : ∀ (i : Fin d) (x : Vec d), |x i| ≤ 1 + ‖x‖ ^ 3 := fun i x => by
    linarith [(ZEasy_poly_bound ‖x‖ (norm_nonneg _)).1, ZEasy_abs_coord x i]
  have hb2 : ∀ (i j : Fin d) (x : Vec d), |x i * x j| ≤ 1 + ‖x‖ ^ 3 := fun i j x => by
    have := (ZEasy_poly_bound ‖x‖ (norm_nonneg _)).2
    rw [abs_mul]
    have := mul_le_mul (ZEasy_abs_coord x i) (ZEasy_abs_coord x j) (abs_nonneg _) (norm_nonneg _)
    nlinarith
  have hb3 : ∀ (i j l : Fin d) (x : Vec d), |x i * x j * x l| ≤ 1 + ‖x‖ ^ 3 := fun i j l x => by
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul (ZEasy_abs_coord x i) (ZEasy_abs_coord x j) (abs_nonneg _)
      (norm_nonneg _)
    have h2 := mul_le_mul h1 (ZEasy_abs_coord x l) (abs_nonneg _)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    nlinarith [norm_nonneg x]
  have hW : ∀ f : Vec d → ℝ, Continuous f → (∀ x, |f x| ≤ 1 + ‖x‖ ^ 3) →
      ∫ w, f w ∂(Wlaw a PX PK) = (1 - a ^ 3) * ∫ k, f k ∂PK +
        a ^ 3 * ∫ p, f (a⁻¹ • p.1 + p.2) ∂(PX.prod PK) := fun f hfc hf =>
    ZEasy_Wlaw_integral a ha0.le ha1.le PX PK f hfc
      (ZEasy_int_bound hK3 f hfc 1 fun x => by linarith [hf x]) (hPint f hfc hf)
  refine ⟨?_, hX3, ?_, ?_, ?_⟩
  · -- `Mom3Finite W`
    have hg : Measurable fun p : Vec d × Vec d => a⁻¹ • p.1 + p.2 := by fun_prop
    unfold Mom3Finite
    rw [ZEasy_Wlaw_repr]
    refine (hK3.smul_measure ENNReal.ofReal_ne_top).add_measure
      (Integrable.smul_measure ?_ ENNReal.ofReal_ne_top)
    exact (integrable_map_measure (by fun_prop) hg.aemeasurable).mpr hP3
  · -- first moments
    intro i
    rw [hW _ (by fun_prop) (hb1 i), hXm i, hKm i]
    have e : (fun p : Vec d × Vec d => (a⁻¹ • p.1 + p.2) i) = fun p =>
        ∑ t : Fin 2, (![fun x : Vec d => a⁻¹ * x i, fun _ => 1] t) p.1 *
          (![fun _ : Vec d => (1 : ℝ), fun k : Vec d => k i] t) p.2 := by
      funext p; simp [Fin.sum_univ_succ]
    rw [e, ZEasy_int_sum_prod PX PK _ _ (fun t => by
        fin_cases t
        · exact (ZEasy_int1 hX3 i).const_mul _
        · exact integrable_const _)
      (fun t => by
        fin_cases t
        · exact integrable_const _
        · exact ZEasy_int1 hK3 i)]
    simp [Fin.sum_univ_succ, integral_const_mul, hXm i, hKm i]
  · -- second moments
    intro i j
    rw [hW _ (by fun_prop) (hb2 i j), hcov i j]
    have e : (fun p : Vec d × Vec d => (a⁻¹ • p.1 + p.2) i * (a⁻¹ • p.1 + p.2) j) = fun p =>
        ∑ t : Fin 4, (![fun x : Vec d => a⁻¹ ^ 2 * (x i * x j), fun x => a⁻¹ * x i,
            fun x => a⁻¹ * x j, fun _ => 1] t) p.1 *
          (![fun _ : Vec d => (1 : ℝ), fun k : Vec d => k j, fun k => k i,
            fun k => k i * k j] t) p.2 := by
      funext p; simp [Fin.sum_univ_succ]; ring
    rw [e, ZEasy_int_sum_prod PX PK _ _ (fun t => by
        fin_cases t
        · exact (ZEasy_int2 hX3 i j).const_mul _
        · exact (ZEasy_int1 hX3 i).const_mul _
        · exact (ZEasy_int1 hX3 j).const_mul _
        · exact integrable_const _)
      (fun t => by
        fin_cases t
        · exact integrable_const _
        · exact ZEasy_int1 hK3 j
        · exact ZEasy_int1 hK3 i
        · exact ZEasy_int2 hK3 i j)]
    simp [Fin.sum_univ_succ, integral_const_mul, hXm i, hXm j, hKm i, hKm j, hcov i j]
    field_simp
    ring
  · -- third moments
    intro i j l
    rw [hW _ (by fun_prop) (hb3 i j l), hK3' i j l]
    have e : (fun p : Vec d × Vec d =>
        (a⁻¹ • p.1 + p.2) i * (a⁻¹ • p.1 + p.2) j * (a⁻¹ • p.1 + p.2) l) = fun p =>
        ∑ t : Fin 8, (![fun x : Vec d => a⁻¹ ^ 3 * (x i * x j * x l),
            fun x => a⁻¹ ^ 2 * (x i * x j), fun x => a⁻¹ ^ 2 * (x i * x l),
            fun x => a⁻¹ ^ 2 * (x j * x l), fun x => a⁻¹ * x i, fun x => a⁻¹ * x j,
            fun x => a⁻¹ * x l, fun _ => 1] t) p.1 *
          (![fun _ : Vec d => (1 : ℝ), fun k : Vec d => k l, fun k => k j, fun k => k i,
            fun k => k j * k l, fun k => k i * k l, fun k => k i * k j,
            fun k => k i * k j * k l] t) p.2 := by
      funext p; simp [Fin.sum_univ_succ]; ring
    rw [e, ZEasy_int_sum_prod PX PK _ _ (fun t => by
        fin_cases t
        · exact (ZEasy_int3 hX3 i j l).const_mul _
        · exact (ZEasy_int2 hX3 i j).const_mul _
        · exact (ZEasy_int2 hX3 i l).const_mul _
        · exact (ZEasy_int2 hX3 j l).const_mul _
        · exact (ZEasy_int1 hX3 i).const_mul _
        · exact (ZEasy_int1 hX3 j).const_mul _
        · exact (ZEasy_int1 hX3 l).const_mul _
        · exact integrable_const _)
      (fun t => by
        fin_cases t
        · exact integrable_const _
        · exact ZEasy_int1 hK3 l
        · exact ZEasy_int1 hK3 j
        · exact ZEasy_int1 hK3 i
        · exact ZEasy_int2 hK3 j l
        · exact ZEasy_int2 hK3 i l
        · exact ZEasy_int2 hK3 i j
        · exact ZEasy_int3 hK3 i j l)]
    simp [Fin.sum_univ_succ, integral_const_mul, hXm i, hXm j, hXm l, hKm i, hKm j, hKm l,
      hK3' i j l]
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 3 ha0.ne'), one_mul]

end Zaitsev.Proved

/-! ## Moments of `K` and Remark 7.1 -/

namespace Zaitsev.Proved

theorem ZEasyK_cont (H : SmoothH) : Continuous H.w := H.smooth.continuous

theorem ZEasyK_supp (H : SmoothH) : HasCompactSupport H.w :=
  HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun x hx => by
    apply H.support
    simp only [Set.mem_Icc, not_and_or, not_le] at hx
    rcases hx with hx | hx
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; exact hx

/-- integrals against `H.law` are integrals against the density `w`. -/
theorem ZEasyK_integral_law (H : SmoothH) (g : ℝ → ℝ) :
    ∫ x, g x ∂H.law = ∫ x, H.w x * g x := by
  rw [SmoothH.law, integral_withDensity_eq_integral_toReal_smul
    (ZEasyK_cont H).measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp [ENNReal.toReal_ofReal (H.nonneg x)]

/-- (K1) -/
instance ZEasyK_law_prob (H : SmoothH) : IsProbabilityMeasure H.law := by
  constructor
  rw [SmoothH.law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal
      ((ZEasyK_cont H).integrable_of_hasCompactSupport (ZEasyK_supp H))
      (ae_of_all _ H.nonneg), H.integral_one, ENNReal.ofReal_one]

instance ZEasyK_Klaw_prob (H : SmoothH) (d : ℕ) : IsProbabilityMeasure (Klaw H d) := by
  unfold Klaw; infer_instance

theorem ZEasyK_law_mean (H : SmoothH) : ∫ x, x ∂H.law = 0 := by
  rw [ZEasyK_integral_law]
  have h := integral_neg_eq_self (fun x => H.w x * x) (volume : Measure ℝ)
  simp only [H.symm, mul_neg, integral_neg] at h
  linarith

theorem ZEasyK_law_var (H : SmoothH) : ∫ x, x * x ∂H.law = 1 / 2 := by
  rw [ZEasyK_integral_law, ← H.var_half]
  congr 1; funext x; ring

theorem ZEasyK_marg (H : SmoothH) (d : ℕ) (i : Fin d) (g : ℝ → ℝ) (hg : Continuous g) :
    ∫ k, g (k i) ∂(Klaw H d) = ∫ x, g x ∂H.law := by
  rw [← (measurePreserving_eval (fun _ : Fin d => H.law) i).map_eq,
    integral_map (measurable_pi_apply i).aemeasurable hg.aestronglyMeasurable]
  rfl

/-- (K2) -/
theorem ZEasyK_mean (H : SmoothH) (d : ℕ) : HasMeanZero (Klaw H d) := fun i => by
  rw [ZEasyK_marg H d i (fun x => x) continuous_id, ZEasyK_law_mean]

/-- (K3) -/
theorem ZEasyK_mom3 (H : SmoothH) (d : ℕ) : Mom3Finite (Klaw H d) := by
  have hK := ZEasy_Klaw_null H (d := d)
  refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
  have : ∀ᵐ k ∂(Klaw H d), ‖k‖ ≤ 1 := by
    rw [ae_iff]; simpa only [not_le] using hK
  filter_upwards [this] with k hk
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact pow_le_one₀ (norm_nonneg _) hk

/-- (K4) -/
theorem ZEasyK_cov (H : SmoothH) (d : ℕ) (i j : Fin d) :
    ∫ k, k i * k j ∂(Klaw H d) = if i = j then 1 / 2 else 0 := by
  split_ifs with hij
  · subst hij
    rw [ZEasyK_marg H d i (fun x => x * x) (by fun_prop), ZEasyK_law_var]
  · have hprod : ∀ k : Vec d, k i * k j =
        ∏ l, (fun (l : Fin d) (t : ℝ) => if l = i ∨ l = j then t else 1) l (k l) := by
      intro k
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
      have : Finset.univ.filter (fun l : Fin d => l = i ∨ l = j) = {i, j} := by
        ext l; simp
      rw [this, Finset.prod_pair hij]
    rw [show (fun k : Vec d => k i * k j) = fun k => ∏ l,
        (fun (l : Fin d) (t : ℝ) => if l = i ∨ l = j then t else 1) l (k l) from funext hprod]
    unfold Klaw
    rw [integral_fintype_prod_eq_prod (fun (l : Fin d) (t : ℝ) => if l = i ∨ l = j then t else 1)]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp only [true_or, ↓reduceIte]
    exact ZEasyK_law_mean H

theorem ZEasyK_law_symm (H : SmoothH) : H.law.map (fun x => -x) = H.law := by
  ext s hs
  rw [Measure.map_apply measurable_neg hs, SmoothH.law, withDensity_apply _ (measurable_neg hs),
    withDensity_apply _ hs]
  have := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage hs
    (f := fun x => ENNReal.ofReal (H.w x)) (ZEasyK_cont H).measurable.ennreal_ofReal
  simp only [H.symm] at this
  exact this

/-- (K5) -/
theorem ZEasyK_symm (H : SmoothH) (d : ℕ) : (Klaw H d).map (fun x => -x) = Klaw H d := by
  symm
  unfold Klaw
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply measurable_neg (MeasurableSet.univ_pi hs)]
  have : (fun x : Vec d => -x) ⁻¹' Set.univ.pi s = Set.univ.pi (fun i => (fun t : ℝ => -t) ⁻¹' s i) := by
    ext x; simp
  rw [this, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Measure.map_apply measurable_neg (hs i), ZEasyK_law_symm]

theorem ZEasyK_same_symm {d : ℕ} {F G : Measure (Vec d)} (h : SameMom123 F G) : SameMom123 G F :=
  ⟨h.2.1, h.1, fun i => (h.2.2.1 i).symm, fun i j => (h.2.2.2.1 i j).symm,
    fun i j k => (h.2.2.2.2 i j k).symm⟩

theorem ZEasyK_same_trans {d : ℕ} {F G K : Measure (Vec d)} (h1 : SameMom123 F G)
    (h2 : SameMom123 G K) : SameMom123 F K :=
  ⟨h1.1, h2.2.1, fun i => (h1.2.2.1 i).trans (h2.2.2.1 i),
    fun i j => (h1.2.2.2.1 i j).trans (h2.2.2.2.1 i j),
    fun i j k => (h1.2.2.2.2 i j k).trans (h2.2.2.2.2 i j k)⟩

/-- **Remark 7.1**, assuming Lemma 6.1. -/
theorem ZEasyK_remark_7_1_of (h61 : (∀ (d : ℕ) (a : ℝ) (PX PK : Measure (Vec d)), 0 < a → a < 1 →
      IsProbabilityMeasure PX → IsProbabilityMeasure PK →
      HasMeanZero PX → HasMeanZero PK → Mom3Finite PX → Mom3Finite PK →
      (∀ i j, ∫ x, x i * x j ∂PK = (1 - a) * ∫ x, x i * x j ∂PX) →
      PK.map (fun x => -x) = PK →
      SameMom123 (Wlaw a PX PK) PX)) :
    (∀ (H : SmoothH) (d : ℕ) (F E : Measure (Vec d)), IsProbabilityMeasure F →
      IsProbabilityMeasure E → HasMeanZero F → HasCovId F → SameMom123 F E →
      SameMom123 F (Psi H E)) := by
  intro H d F E hF hE h0 hcov hFE
  have hE0 : HasMeanZero E := fun i => by rw [← hFE.2.2.1 i]; exact h0 i
  have hW := h61 d (1 / 2) E (Klaw H d) (by norm_num) (by norm_num) hE inferInstance hE0
    (ZEasyK_mean H d) hFE.2.1 (ZEasyK_mom3 H d)
    (fun i j => by
      rw [ZEasyK_cov, ← hFE.2.2.2.1 i j, hcov i j]
      split_ifs <;> norm_num)
    (ZEasyK_symm H d)
  exact ZEasyK_same_trans hFE (ZEasyK_same_symm hW)

/-- **Remark 7.1** (p. 79): `Ψ(L(η̃))` has the same moments of orders 1–3 as `ξ̃` when `η̃`
does (from Lemma 6.1).  (Then `ξ_k`, `X_k`, `Y_k` of §7 share these moments.) -/
theorem _root_.Zaitsev.remark_7_1 :
    ∀ (H : SmoothH) (d : ℕ) (F E : Measure (Vec d)), IsProbabilityMeasure F →
      IsProbabilityMeasure E → HasMeanZero F → HasCovId F → SameMom123 F E →
      SameMom123 F (Psi H E) :=
  ZEasyK_remark_7_1_of lemma_6_1

end Zaitsev.Proved

/-! ## Type checks against the statement skeleton -/

