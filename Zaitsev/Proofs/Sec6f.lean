import Zaitsev.Proofs.Sec6e

/-!
# Zaitsev (1998), Section 6 (part f): Claim (6.61) and Theorem 6.4

Helpers are prefixed `Z6f_`.  See `Sec6f_notes.md`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace Zaitsev.Proved

/-! ## Part 1: dyadic bookkeeping -/

theorem Z6f_bs_split {d : ℕ} (x : ℕ → Vec d) (n l : ℕ) :
    blockSum x (n + 1) l = blockSum x n (2 * l) + blockSum x n (2 * l + 1) := by
  unfold blockSum
  have h1 : l * 2 ^ (n + 1) = 2 * l * 2 ^ n := by ring
  have h2 : (l + 1) * 2 ^ (n + 1) = (2 * l + 1 + 1) * 2 ^ n := by ring
  rw [h1, h2, Finset.sum_Ico_consecutive _ (Nat.mul_le_mul_right _ (by omega))
    (Nat.mul_le_mul_right _ (by omega))]

theorem Z6f_bd_eq {d : ℕ} (x : ℕ → Vec d) (n l : ℕ) :
    blockDiff x (n + 1) l = blockSum x n (2 * l) - blockSum x n (2 * l + 1) := by
  simp [blockDiff]

theorem Z6f_ps_split {d : ℕ} (x : ℕ → Vec d) (n p : ℕ) :
    partialSum x ((p + 1) * 2 ^ n) = partialSum x (p * 2 ^ n) + blockSum x n p := by
  unfold partialSum blockSum
  rw [Finset.sum_range_add_sum_Ico _ (Nat.mul_le_mul_right _ (by omega))]

theorem Z6f_ps_top {d : ℕ} (x : ℕ → Vec d) (N : ℕ) :
    partialSum x ((0 + 1) * 2 ^ N) = blockSum x N 0 := by
  rw [Z6f_ps_split]; simp [partialSum]

theorem Z6f_half {d : ℕ} (a b : Vec d) : ‖a‖ ≤ (‖a + b‖ + ‖a - b‖) / 2 ∧
    ‖b‖ ≤ (‖a + b‖ + ‖a - b‖) / 2 := by
  constructor
  · have h : (2 : ℝ) • a = (a + b) + (a - b) := by rw [two_smul]; abel
    have := norm_add_le (a + b) (a - b)
    rw [← h, norm_smul] at this; norm_num at this; linarith
  · have h : (2 : ℝ) • b = (a + b) - (a - b) := by rw [two_smul]; abel
    have := norm_sub_le (a + b) (a - b)
    rw [← h, norm_smul] at this; norm_num at this; linarith

theorem Z6f_sib_even (p : ℕ) : sibling (2 * p) = 2 * p + 1 := by
  unfold sibling; split_ifs <;> omega

theorem Z6f_sib_odd (p : ℕ) : sibling (2 * p + 1) = 2 * p := by
  unfold sibling; split_ifs <;> omega

/-- one step of the error recursion (KMT p. 120) -/
theorem Z6f_stepE {d : ℕ} (X Y : ℕ → Vec d) (n p r : ℕ) (hr : r = 2 * p ∨ r = 2 * p + 1) :
    ‖partialSum X ((r + 1) * 2 ^ n) - partialSum Y ((r + 1) * 2 ^ n)‖ +
        ‖blockSum X n r - blockSum Y n r‖ ≤
      ‖partialSum X ((p + 1) * 2 ^ (n + 1)) - partialSum Y ((p + 1) * 2 ^ (n + 1))‖ +
        ‖blockSum X (n + 1) p - blockSum Y (n + 1) p‖ +
        ‖blockDiff X (n + 1) p - blockDiff Y (n + 1) p‖ := by
  have hpe : (p + 1) * 2 ^ (n + 1) = (2 * p + 1 + 1) * 2 ^ n := by ring
  rw [hpe, Z6f_bs_split, Z6f_bs_split, Z6f_bd_eq, Z6f_bd_eq, Z6f_ps_split X n (2 * p + 1),
    Z6f_ps_split Y n (2 * p + 1)]
  set α := blockSum X n (2 * p) - blockSum Y n (2 * p)
  set β := blockSum X n (2 * p + 1) - blockSum Y n (2 * p + 1)
  have e1 : blockSum X n (2 * p) + blockSum X n (2 * p + 1) -
      (blockSum Y n (2 * p) + blockSum Y n (2 * p + 1)) = α + β := by
    simp only [α, β]; abel
  have e2 : blockSum X n (2 * p) - blockSum X n (2 * p + 1) -
      (blockSum Y n (2 * p) - blockSum Y n (2 * p + 1)) = α - β := by
    simp only [α, β]; abel
  rw [e1, e2]
  obtain ⟨ha, hb⟩ := Z6f_half α β
  rcases hr with rfl | rfl
  · have e3 : partialSum X ((2 * p + 1) * 2 ^ n) + blockSum X n (2 * p + 1) -
        (partialSum Y ((2 * p + 1) * 2 ^ n) + blockSum Y n (2 * p + 1)) =
        (partialSum X ((2 * p + 1) * 2 ^ n) - partialSum Y ((2 * p + 1) * 2 ^ n)) + β := by
      simp only [β]; abel
    rw [e3]
    have := norm_sub_le ((partialSum X ((2 * p + 1) * 2 ^ n) -
      partialSum Y ((2 * p + 1) * 2 ^ n)) + β) β
    simp only [add_sub_cancel_right] at this
    linarith
  · rw [Z6f_ps_split X n (2 * p + 1), Z6f_ps_split Y n (2 * p + 1)]
    have h0 := norm_nonneg α
    linarith

theorem Z6f_stepB {d : ℕ} (X : ℕ → Vec d) (n p r : ℕ) (hr : r = 2 * p ∨ r = 2 * p + 1) :
    ‖blockSum X (n + 1) p‖ ≤ ‖blockSum X n r‖ + ‖blockSum X n (sibling r)‖ ∧
    ‖blockDiff X (n + 1) p‖ ≤ ‖blockSum X n r‖ + ‖blockSum X n (sibling r)‖ := by
  rw [Z6f_bs_split, Z6f_bd_eq]
  rcases hr with rfl | rfl
  · rw [Z6f_sib_even]; exact ⟨norm_add_le _ _, norm_sub_le _ _⟩
  · rw [Z6f_sib_odd]
    exact ⟨(norm_add_le _ _).trans_eq (add_comm _ _), (norm_sub_le _ _).trans_eq (add_comm _ _)⟩

theorem Z6f_telescope (g h : ℕ → ℝ) (M : ℕ) :
    ∀ N, M ≤ N → (∀ n, M ≤ n → n < N → g n ≤ g (n + 1) + h n) →
      g M ≤ g N + ∑ n ∈ Finset.Ico M N, h n := by
  intro N hMN
  induction N, hMN using Nat.le_induction with
  | base => intro _; simp
  | succ N hMN ih =>
    intro hs
    have h1 := ih (fun n h1 h2 => hs n h1 (by omega))
    rw [Finset.sum_Ico_succ_top hMN]
    have h2 := hs N hMN (by omega)
    linarith

theorem Z6f_geom (P W : ℕ → ℝ) (M : ℕ) :
    ∀ N, M ≤ N → (∀ n, M ≤ n → n < N → P (n + 1) ≤ 3 / 4 * P n + 3 / 2 * W n) →
      ∑ n ∈ Finset.Icc M N, P n + 3 * P N ≤ 4 * P M + 6 * ∑ n ∈ Finset.Ico M N, W n := by
  intro N hMN
  induction N, hMN using Nat.le_induction with
  | base => intro _; simp; linarith
  | succ N hMN ih =>
    intro hs
    have h1 := ih (fun n h1 h2 => hs n h1 (by omega))
    rw [Finset.sum_Ico_succ_top hMN, Finset.sum_Icc_succ_top (by omega)]
    have h2 := hs N hMN (by omega)
    linarith

theorem Z6f_two_pow_sub {N n : ℕ} (h : n < N) : 2 ^ (N - n) = 2 * 2 ^ (N - (n + 1)) := by
  rw [← pow_succ']; congr 1; omega

theorem Z6f_lIdx_lt {N n j : ℕ} (hn : n ≤ N) (hj : j ≤ 2 ^ N) : lIdx n j < 2 ^ (N - n) := by
  unfold lIdx
  rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hn]
  have : 0 < 2 ^ N := by positivity
  omega

theorem Z6f_sib_lt {N n l : ℕ} (hn : n < N) (hl : l < 2 ^ (N - n)) : sibling l < 2 ^ (N - n) := by
  rw [Z6f_two_pow_sub hn] at *
  unfold sibling; split_ifs <;> omega

theorem Z6f_rpow_neg (n : ℕ) : (2 : ℝ) ^ (-(n : ℝ)) = ((2 : ℝ) ^ n)⁻¹ := by
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]

/-- deterministic core of (6.61): the KMT pp. 120–121 argument with the `(1+ε)`-squaring trick
(`ε = 1/2`). -/
theorem Z6f_det {d : ℕ} (X Y : ℕ → Vec d) (N M k : ℕ) (A : ℝ) (hA : 0 ≤ A)
    (hN : 1 ≤ N) (hMN : M < N) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 ^ (N - M))
    (hTop : ‖blockSum X N 0 - blockSum Y N 0‖ ≤
      A * (1 + (2 : ℝ) ^ (-(N : ℝ)) * ‖blockSum X N 0‖ ^ 2))
    (hDiff : ∀ n p, M < n → n ≤ N → p < 2 ^ (N - n) →
      ‖blockDiff X n p - blockDiff Y n p‖ ≤
        A * (1 + (2 : ℝ) ^ (-(n : ℝ)) * max (‖blockSum X n p‖ ^ 2) (‖blockDiff X n p‖ ^ 2))) :
    ‖partialSum X (k * 2 ^ M) - partialSum Y (k * 2 ^ M)‖ ≤
      13 * A * (N + (2 : ℝ) ^ (-(M : ℝ)) * ‖blockSum X M (lIdx M (k * 2 ^ M))‖ ^ 2 +
        ∑ n ∈ Finset.Ico M N, (2 : ℝ) ^ (-(n : ℝ)) *
          ‖blockSum X n (sibling (lIdx n (k * 2 ^ M)))‖ ^ 2) := by
  have hj : k * 2 ^ M ≤ 2 ^ N := by
    calc k * 2 ^ M ≤ 2 ^ (N - M) * 2 ^ M := Nat.mul_le_mul_right _ hk2
      _ = 2 ^ N := by rw [← pow_add, Nat.sub_add_cancel hMN.le]
  obtain ⟨j, hjdef⟩ : ∃ j, j = k * 2 ^ M := ⟨_, rfl⟩
  rw [← hjdef]; rw [← hjdef] at hj
  obtain ⟨l, hl⟩ : ∃ l : ℕ → ℕ, ∀ n, l n = lIdx n j := ⟨_, fun _ => rfl⟩
  have hlsucc : ∀ n, l (n + 1) = l n / 2 := by
    intro n; rw [hl, hl]; unfold lIdx; rw [Nat.div_div_eq_div_mul, pow_succ]
  have hpar : ∀ n, l n = 2 * l (n + 1) ∨ l n = 2 * l (n + 1) + 1 := by
    intro n; rw [hlsucc]; omega
  have hlt : ∀ n, n ≤ N → l n < 2 ^ (N - n) := fun n hn => by rw [hl]; exact Z6f_lIdx_lt hn hj
  have hlN : l N = 0 := by
    have := hlt N le_rfl; simpa using this
  have hlM : (l M + 1) * 2 ^ M = j := by
    have h2 : 1 ≤ 2 ^ M := Nat.one_le_two_pow
    have hk' : k * 2 ^ M = (k - 1) * 2 ^ M + 2 ^ M := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega]
      ring
    have : l M = k - 1 := by
      rw [hl]; unfold lIdx
      apply Nat.div_eq_of_lt_le
      · rw [hjdef]; omega
      · rw [hjdef, Nat.sub_add_cancel hk1]
        have : 0 < k * 2 ^ M := by positivity
        omega
    rw [this, Nat.sub_add_cancel hk1, hjdef]
  obtain ⟨e, he⟩ : ∃ e : ℕ → ℝ, ∀ n,
      e n = ‖partialSum X ((l n + 1) * 2 ^ n) - partialSum Y ((l n + 1) * 2 ^ n)‖ :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨dd, hdd⟩ : ∃ dd : ℕ → ℝ, ∀ n, dd n = ‖blockSum X n (l n) - blockSum Y n (l n)‖ :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨tt, htt⟩ : ∃ tt : ℕ → ℝ, ∀ n,
      tt n = ‖blockDiff X n (l n) - blockDiff Y n (l n)‖ := ⟨_, fun _ => rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℕ → ℝ, ∀ n,
      P n = (2 : ℝ) ^ (-(n : ℝ)) * ‖blockSum X n (l n)‖ ^ 2 := ⟨_, fun _ => rfl⟩
  obtain ⟨Ws, hWs⟩ : ∃ Ws : ℕ → ℝ, ∀ n,
      Ws n = (2 : ℝ) ^ (-(n : ℝ)) * ‖blockSum X n (sibling (l n))‖ ^ 2 := ⟨_, fun _ => rfl⟩
  have hP0 : ∀ n, 0 ≤ P n := fun n => by rw [hP]; positivity
  have hW0 : ∀ n, 0 ≤ Ws n := fun n => by rw [hWs]; positivity
  have hdd0 : ∀ n, 0 ≤ dd n := fun n => by rw [hdd]; positivity
  have step : ∀ n, M ≤ n → n < N →
      e n + dd n ≤ (e (n + 1) + dd (n + 1)) + tt (n + 1) ∧
      tt (n + 1) ≤ A * (1 + P n + Ws n) ∧ P (n + 1) ≤ 3 / 4 * P n + 3 / 2 * Ws n := by
    intro n hMn hnN
    have hr := hpar n
    have hq : (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ)) = (2 : ℝ) ^ (-(n : ℝ)) / 2 := by
      rw [Z6f_rpow_neg, Z6f_rpow_neg, pow_succ]; field_simp
    have hq0 : 0 ≤ (2 : ℝ) ^ (-(n : ℝ)) := by positivity
    obtain ⟨h1, h2⟩ := Z6f_stepB X n (l (n + 1)) (l n) hr
    set x := ‖blockSum X n (l n)‖
    set y := ‖blockSum X n (sibling (l n))‖
    have hx : 0 ≤ x := norm_nonneg _
    have hy : 0 ≤ y := norm_nonneg _
    have hu := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hv := pow_le_pow_left₀ (norm_nonneg _) h2 2
    refine ⟨?_, ?_, ?_⟩
    · rw [he, he, hdd, hdd, htt]; exact Z6f_stepE X Y n (l (n + 1)) (l n) hr
    · have hd := hDiff (n + 1) (l (n + 1)) (by omega) hnN (hlt (n + 1) hnN)
      rw [hq] at hd
      rw [htt, hP, hWs]
      have hmax : max (‖blockSum X (n + 1) (l (n + 1))‖ ^ 2)
          (‖blockDiff X (n + 1) (l (n + 1))‖ ^ 2) ≤ 2 * (x ^ 2 + y ^ 2) :=
        max_le (by nlinarith [sq_nonneg (x - y)]) (by nlinarith [sq_nonneg (x - y)])
      have := mul_le_mul_of_nonneg_left hmax (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-(n : ℝ)) / 2)
      refine hd.trans (mul_le_mul_of_nonneg_left ?_ hA)
      nlinarith
    · rw [hP, hP, hWs, hq]
      have h3 : ‖blockSum X (n + 1) (l (n + 1))‖ ^ 2 ≤ 3 / 2 * x ^ 2 + 3 * y ^ 2 := by
        nlinarith [sq_nonneg (x - 2 * y)]
      have := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-(n : ℝ)) / 2)
      nlinarith
  have tel := Z6f_telescope (fun n => e n + dd n) (fun n => tt (n + 1)) M N hMN.le
    (fun n h1 h2 => (step n h1 h2).1)
  have geo := Z6f_geom P Ws M N hMN.le (fun n h1 h2 => (step n h1 h2).2.2)
  have heN : e N = dd N := by rw [he, hdd, hlN, Z6f_ps_top, Z6f_ps_top]
  have hdN : dd N ≤ A * (1 + P N) := by rw [hdd, hP, hlN]; exact hTop
  have hsum : ∑ n ∈ Finset.Ico M N, tt (n + 1) ≤ ∑ n ∈ Finset.Ico M N, A * (1 + P n + Ws n) :=
    Finset.sum_le_sum (fun n hn =>
      (step n (Finset.mem_Ico.1 hn).1 (Finset.mem_Ico.1 hn).2).2.1)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one] at hsum
  have hIcc : ∑ n ∈ Finset.Icc M N, P n = ∑ n ∈ Finset.Ico M N, P n + P N := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_succ_top (by omega)]
  have hcast : ((N - M : ℕ) : ℝ) ≤ N := Nat.cast_le.mpr (Nat.sub_le N M)
  have hSP : 0 ≤ ∑ n ∈ Finset.Ico M N, P n := Finset.sum_nonneg (fun n _ => hP0 n)
  have hSW : 0 ≤ ∑ n ∈ Finset.Ico M N, Ws n := Finset.sum_nonneg (fun n _ => hW0 n)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hB : 2 * (1 + P N) + ((N - M : ℕ) : ℝ) + ∑ n ∈ Finset.Ico M N, P n +
      ∑ n ∈ Finset.Ico M N, Ws n ≤ 13 * (N + P M + ∑ n ∈ Finset.Ico M N, Ws n) := by
    have := hP0 M; have := hP0 N; linarith
  have key : e M ≤ A * (2 * (1 + P N) + ((N - M : ℕ) : ℝ) + ∑ n ∈ Finset.Ico M N, P n +
      ∑ n ∈ Finset.Ico M N, Ws n) := by
    have := hdd0 M; nlinarith
  have fin := key.trans (mul_le_mul_of_nonneg_left hB hA)
  rw [he, hlM, hP, hl] at fin
  have hWsum : ∑ n ∈ Finset.Ico M N, Ws n = ∑ n ∈ Finset.Ico M N, (2 : ℝ) ^ (-(n : ℝ)) *
      ‖blockSum X n (sibling (lIdx n j))‖ ^ 2 :=
    Finset.sum_congr rfl (fun n _ => by rw [hWs, hl])
  rw [hWsum] at fin
  linarith

theorem Z6f_blk {d : ℕ} (X : ℕ → Vec d) (N M : ℕ) (B : ℝ)
    (h : ∀ l, l < 2 ^ (N - M) → ‖blockSum X M l‖ ≤ B * 2 ^ M) :
    ∀ n, M ≤ n → n ≤ N → ∀ l, l < 2 ^ (N - n) → ‖blockSum X n l‖ ≤ B * 2 ^ n := by
  intro n hMn
  induction n, hMn using Nat.le_induction with
  | base => intro _; exact h
  | succ n hMn ih =>
    intro hn l hl
    have h2 := Z6f_two_pow_sub (show n < N by omega)
    rw [Z6f_bs_split, pow_succ]
    have a1 := ih (by omega) (2 * l) (by omega)
    have a2 := ih (by omega) (2 * l + 1) (by omega)
    have := norm_add_le (blockSum X n (2 * l)) (blockSum X n (2 * l + 1))
    linarith

theorem Z6f_blkD {d : ℕ} (X : ℕ → Vec d) (N M : ℕ) (B : ℝ)
    (h : ∀ l, l < 2 ^ (N - M) → ‖blockSum X M l‖ ≤ B * 2 ^ M) :
    ∀ n, M < n → n ≤ N → ∀ l, l < 2 ^ (N - n) → ‖blockDiff X n l‖ ≤ B * 2 ^ n := by
  intro n hMn hn l hl
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h2 := Z6f_two_pow_sub (show m < N by omega)
  rw [Z6f_bd_eq, pow_succ]
  have a1 := Z6f_blk X N M B h m (by omega) (by omega) (2 * l) (by omega)
  have a2 := Z6f_blk X N M B h m (by omega) (by omega) (2 * l + 1) (by omega)
  have := norm_sub_le (blockSum X m (2 * l)) (blockSum X m (2 * l + 1))
  linarith

theorem Z6f_rpow_half_mono {M n : ℕ} (h : M ≤ n) :
    (2 : ℝ) ^ ((M : ℝ) / 2) ≤ (2 : ℝ) ^ ((n : ℝ) / 2) :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num))

/-- **Claim (6.61)** (p. 77, "exactly the same arguments as in KMT pp. 120–121"), with
`W_{n,l}` of (6.62) and `y = c₄₀/(d^{3/2}τ)` (6.49).  On the event that all
`|U_{M,l}| ≤ y 2^M` (cf. (6.60)), for `j = k 2^M`:
`|S_j - T_j| ≤ c₄₂ d^{3/2} τ (N + W_{M, l_{M,j}} + Σ_{n=M}^{N-1} W_{n, l̃_{n,j}})`.

FAITHFULNESS NOTE: reconstructed intermediate claim.  The paper's event `A` and conditions
(6.59)–(6.60) are replaced by the smallness `d^{3/2}τ ≤ c 2^{M/2}` and the block bound at level
`M` (which is what is used); `l̃_{n,j} = sibling (l_{n,j})`. -/
theorem _root_.Zaitsev.claim_6_61 :
    ∀ H : SmoothH, ∃ c₄₀ c₄₂ cs : ℝ, 0 < c₄₀ ∧ 0 < c₄₂ ∧ 0 < cs ∧
      ∀ (d N : ℕ) (τ : ℝ) (F : ℕ → Measure (Vec d)), 1 ≤ d → 1 ≤ N → 1 ≤ τ →
        (∀ k, StdSummand d τ (F k)) →
        ∀ SF SG : CDFSystem d,
          IsCDFSystem N (piLaws N fun k => Psi H (F k)) SF →
          IsCDFSystem N (piLaws N fun _ => stdGauss d) SG →
          ∀ M : ℕ, 1 ≤ M → M < N →
            (d : ℝ) ^ ((3 : ℝ) / 2) * τ ≤ cs * (2 : ℝ) ^ ((M : ℝ) / 2) →
          ∀ᵐ y ∂(piLaws N fun _ => stdGauss d),
            let X := schemeX SG SF N (ext0 y)
            let Y := ext0 y
            let dt := (d : ℝ) ^ ((3 : ℝ) / 2) * τ
            let yy := c₄₀ / dt
            let W : ℕ → ℕ → ℝ := fun n l =>
              if ‖blockSum X n l‖ ≤ yy * 2 ^ n then (2 : ℝ) ^ (-(n : ℝ)) * ‖blockSum X n l‖ ^ 2
              else 0
            (∀ l, l < 2 ^ (N - M) → ‖blockSum X M l‖ ≤ yy * 2 ^ M) →
            ∀ k : ℕ, 1 ≤ k → k ≤ 2 ^ (N - M) →
              ‖partialSum X (k * 2 ^ M) - partialSum Y (k * 2 ^ M)‖ ≤
                c₄₂ * dt * (N + W M (lIdx M (k * 2 ^ M)) +
                  ∑ n ∈ Finset.Ico M N, W n (sibling (lIdx n (k * 2 ^ M)))) := by
  have h214 : Imported.Lemma214 := Zaitsev.Z96.lemma214
  intro H
  obtain ⟨c18, c19, c20, c21, c22, c23, h18, h19, h20, h21, h22, h23, hL⟩ := lemma_6_5 H
  refine ⟨min c20 c23, 13 * max c19 c22, min c18 c21, lt_min h20 h23,
    by positivity, lt_min h18 h21, ?_⟩
  intro d N τ F hd hN hτ hF SF SG hSF hSG M hM hMN hsmall
  filter_upwards [hL d N τ F hd hN hτ hF SF SG hSF hSG] with y hy
  dsimp only at hy ⊢
  obtain ⟨h617, h618⟩ := hy
  intro hblk k hk1 hk2
  set X := schemeX SG SF N (ext0 y)
  set dt := (d : ℝ) ^ ((3 : ℝ) / 2) * τ with hdt
  have hdt0 : 0 < dt := mul_pos (Real.rpow_pos_of_pos (by exact_mod_cast hd) _) (by linarith)
  have hB := Z6f_blk X N M _ hblk
  have hBD := Z6f_blkD X N M _ hblk
  have hyy : ∀ n : ℕ, ∀ c, min c20 c23 ≤ c → min c20 c23 / dt * 2 ^ n ≤ c * 2 ^ n / dt := by
    intro n c hc
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) hdt0.le
  set A := max c19 c22 * dt
  have hA : 0 ≤ A := by positivity
  have hTop : ‖blockSum X N 0 - blockSum (ext0 y) N 0‖ ≤
      A * (1 + (2 : ℝ) ^ (-(N : ℝ)) * ‖blockSum X N 0‖ ^ 2) := by
    have := h617 (hsmall.trans (mul_le_mul (min_le_left _ _) (Z6f_rpow_half_mono hMN.le)
        (by positivity) h18.le))
      ((hB N hMN.le le_rfl 0 (by simp)).trans (hyy N c20 (min_le_left _ _)))
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hdt0.le
  have hDiff : ∀ n p, M < n → n ≤ N → p < 2 ^ (N - n) →
      ‖blockDiff X n p - blockDiff (ext0 y) n p‖ ≤
        A * (1 + (2 : ℝ) ^ (-(n : ℝ)) * max (‖blockSum X n p‖ ^ 2) (‖blockDiff X n p‖ ^ 2)) := by
    intro n p hMn hn hp
    have := h618 n p (by omega) hn hp
      (hsmall.trans (mul_le_mul (min_le_right _ _) (Z6f_rpow_half_mono hMn.le)
        (by positivity) h21.le))
      (max_le ((hB n hMn.le hn p hp).trans (hyy n c23 (min_le_right _ _)))
        ((hBD n hMn hn p hp).trans (hyy n c23 (min_le_right _ _))))
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hdt0.le
  have hj : k * 2 ^ M ≤ 2 ^ N := by
    calc k * 2 ^ M ≤ 2 ^ (N - M) * 2 ^ M := Nat.mul_le_mul_right _ hk2
      _ = 2 ^ N := by rw [← pow_add, Nat.sub_add_cancel hMN.le]
  have main := Z6f_det X (ext0 y) N M k A hA hN hMN hk1 hk2 hTop hDiff
  rw [if_pos (hB M le_rfl hMN.le _ (Z6f_lIdx_lt hMN.le hj))]
  rw [Finset.sum_congr rfl (fun n hn => if_pos (hB n (Finset.mem_Ico.1 hn).1
    (Finset.mem_Ico.1 hn).2.le _ (Z6f_sib_lt (Finset.mem_Ico.1 hn).2
      (Z6f_lIdx_lt (Finset.mem_Ico.1 hn).2.le hj))))]
  convert main using 1
  simp only [A]; ring

/-! ## Part 2: exponential moments of block sums and block oscillations (Lemma 2.11) -/

/-- keep the coordinates with index in `B`, zero the others. -/
def Z6f_TB {d N : ℕ} (B : Finset ℕ) (x : Fin (2 ^ N) → Vec d) : Fin (2 ^ N) → Vec d :=
  fun i => if (i : ℕ) ∈ B then x i else 0

/-- oscillation of the partial sums inside `B`. -/
def Z6f_osc {d N : ℕ} (B : Finset ℕ) (x : Fin (2 ^ N) → Vec d) : ℝ := Delta (Z6f_TB B x) 0

theorem Z6f_TB_meas {d N : ℕ} (B : Finset ℕ) : Measurable (Z6f_TB (d := d) (N := N) B) := by
  unfold Z6f_TB
  refine measurable_pi_iff.2 fun i => ?_
  split_ifs
  · exact measurable_pi_apply i
  · exact measurable_const

theorem Z6f_sum_TB {d N : ℕ} (B : Finset ℕ) (x : Fin (2 ^ N) → Vec d) (k : ℕ) :
    partialSumFin (Z6f_TB B x) k = ∑ i ∈ B.filter (· < k), ext0 x i := by
  unfold partialSumFin Z6f_TB
  rw [Finset.sum_filter]
  have e1 : ∀ i : Fin (2 ^ N), (if (i : ℕ) < k then (if (i : ℕ) ∈ B then x i else 0) else 0) =
      (fun j : ℕ => if j ∈ B.filter (· < k) then ext0 x j else 0) i := by
    intro i; simp only [Finset.mem_filter, ext0, i.2, dite_true]
    by_cases h1 : (i : ℕ) < k <;> by_cases h2 : (i : ℕ) ∈ B <;> simp [h1, h2]
  rw [Finset.sum_congr rfl (fun i _ => e1 i), Fin.sum_univ_eq_sum_range
    (fun j => if j ∈ B.filter (· < k) then ext0 x j else 0), Finset.sum_ite_mem]
  refine Finset.sum_subset Finset.inter_subset_right (fun i hi hn => ?_)
  have : ¬ i < 2 ^ N := fun h => hn (Finset.mem_inter.2 ⟨Finset.mem_range.2 h, hi⟩)
  simp [ext0, this]

theorem Z6f_sum_TB_all {d N : ℕ} (B : Finset ℕ) (x : Fin (2 ^ N) → Vec d) :
    ∑ i, Z6f_TB B x i = ∑ i ∈ B, ext0 x i := by
  have h1 := Z6f_sum_TB B x (2 ^ N)
  have h2 : partialSumFin (Z6f_TB B x) (2 ^ N) = ∑ i, Z6f_TB B x i := by
    unfold partialSumFin; congr 1; ext i; simp [i.2]
  rw [← h2, h1]
  refine Finset.sum_subset (Finset.filter_subset _ _) (fun i hi hn => ?_)
  have : ¬ i < 2 ^ N := fun h => hn (Finset.mem_filter.2 ⟨hi, h⟩)
  simp [ext0, this]

theorem Z6f_le_osc {d N : ℕ} (B : Finset ℕ) (x : Fin (2 ^ N) → Vec d) {k : ℕ} (hk : k ≤ 2 ^ N) :
    ‖∑ i ∈ B.filter (· < k), ext0 x i‖ ≤ Z6f_osc B x := by
  unfold Z6f_osc Delta
  have h0 : partialSumFin (0 : Fin (2 ^ N) → Vec d) k = 0 := by simp [partialSumFin]
  have := Finset.le_sup' (fun j : Fin (2 ^ N + 1) =>
    ‖partialSumFin (Z6f_TB B x) j - partialSumFin (0 : Fin (2 ^ N) → Vec d) j‖)
    (Finset.mem_univ ⟨k, by omega⟩)
  simp only [h0, sub_zero] at this
  rw [← Z6f_sum_TB]; exact this

theorem Z6f_dirac_classA {d : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) : ClassA d τ (Measure.dirac (0 : Vec d)) := by
  refine gaussian_mem_classA d _ 0 (fun _ => 0) ⟨0, Matrix.PosSemidef.zero, fun t => by
    simp [dot]⟩ ⟨inferInstance, fun t => ?_⟩ τ hτ
  simp [charFunV, cLaplace, integral_dirac, dot]

theorem Z6f_lamMax_le {d : ℕ} (hd : 1 ≤ d) (Q : Vec d → ℝ) (c : ℝ)
    (hQ : ∀ v, enorm2 v = 1 → Q v ≤ c) : lamMax d Q ≤ c := by
  unfold lamMax
  refine csSup_le ?_ ?_
  · refine ⟨Q (Pi.single ⟨0, hd⟩ 1), ⟨_, ?_, rfl⟩⟩
    simp [enorm2, Pi.single_apply, Finset.sum_ite_eq']
  · rintro b ⟨v, hv, rfl⟩; exact hQ v hv

theorem Z6f_meas_sumN {d N : ℕ} (h : ℝ) : Measurable (fun x : Fin (2 ^ N) → Vec d =>
    ENNReal.ofReal (Real.exp (h * ‖∑ i, x i‖))) :=
  ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul
    (Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)).norm))

theorem Z6f_meas_Delta0 {d N : ℕ} : Measurable (fun x : Fin (2 ^ N) → Vec d => Delta x 0) := by
  have e : (fun x : Fin (2 ^ N) → Vec d => Delta x 0) = Finset.univ.sup' Finset.univ_nonempty
      (fun (k : Fin (2 ^ N + 1)) (x : Fin (2 ^ N) → Vec d) =>
        ‖partialSumFin x k - partialSumFin (0 : Fin (2 ^ N) → Vec d) k‖) := by
    funext x; simp only [Delta, Finset.sup'_apply]
  rw [e]
  refine Finset.measurable_sup' _ (fun k _ => ?_)
  unfold partialSumFin
  exact ((Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)).sub_const _).norm

/-- Lemma 2.11 applied to the sub-family indexed by `B`. -/
theorem Z6f_blockMom {d N : ℕ} (ν : ℕ → Measure (Vec d)) {τ' : ℝ} (hd : 1 ≤ d) (hτ : 0 < τ')
    (hS : ∀ k, StdSummand d τ' (ν k)) (B : Finset ℕ) (c : ℝ) (hB : (B.card : ℝ) ≤ c) :
    (∀ h : ℝ, 0 ≤ h → h * τ' < 1 →
      ∫⁻ x, ENNReal.ofReal (Real.exp (h * ‖∑ i ∈ B, ext0 x i‖)) ∂(piLaws N ν) ≤
        ENNReal.ofReal (2 * d * Real.exp (h ^ 2 * c))) ∧
    (∀ t : ℝ, 0 ≤ t → t * τ' < 1 / 2 →
      ∫⁻ x, ENNReal.ofReal (Real.exp (t * Z6f_osc B x)) ∂(piLaws N ν) ≤
        ENNReal.ofReal (3 * d * Real.exp (4 * t ^ 2 * c))) := by
  have : ∀ k, IsProbabilityMeasure (ν k) := fun k => (hS k).1.2.1
  set F' : Fin (2 ^ N) → Measure (Vec d) := fun i =>
    if (i : ℕ) ∈ B then ν i else Measure.dirac 0 with hF'
  have hA' : ∀ i, ClassA d τ' (F' i) := by
    intro i; simp only [hF']; split_ifs
    · exact (hS i).1
    · exact Z6f_dirac_classA hτ.le
  have hm' : ∀ i, HasMeanZero (F' i) := by
    intro i; simp only [hF']; split_ifs
    · exact (hS i).2.1
    · intro j; simp [integral_dirac]
  have : ∀ i, IsProbabilityMeasure (F' i) := fun i => (hA' i).2.1
  have hmap : (piLaws N ν).map (Z6f_TB B) = Measure.pi F' := by
    have e : Z6f_TB (d := d) (N := N) B = fun (x : Fin (2 ^ N) → Vec d) (i : Fin (2 ^ N)) =>
        (if (i : ℕ) ∈ B then (id : Vec d → Vec d) else fun _ => 0) (x i) := by
      funext x i; unfold Z6f_TB; split_ifs <;> rfl
    rw [e, piLaws, Measure.pi_map_pi (fun i => by split_ifs <;> fun_prop)]
    congr 1; funext i; simp only [hF']; split_ifs
    · exact Measure.map_id
    · rw [Measure.map_const, measure_univ, one_smul]
  have hcov : ∀ v, enorm2 v = 1 → (∑ i, covQuad (F' i) v) ≤ c := by
    intro v hv
    have e : ∀ i, covQuad (F' i) v = if (i : ℕ) ∈ B then 1 else 0 := by
      intro i; simp only [hF']; split_ifs
      · obtain ⟨_, _, φ, hφ, _⟩ := (hS i).1
        rw [Z6b_covQuad_id hφ (hS i).2.1 (hS i).2.2, hv, one_pow]
      · simp [covQuad, integral_dirac, dot]
    rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_boole]
    refine le_trans ?_ hB
    norm_cast
    refine Finset.card_le_card_of_injOn (fun i : Fin (2 ^ N) => (i : ℕ)) ?_ ?_
    · intro a ha; simpa using ha
    · intro a _ b _ h; exact Fin.ext h
  have hL := lemma_2_11 d (2 ^ N) τ' F' hd hτ hA' hm'
  dsimp only at hL
  have hlam := Z6f_lamMax_le hd _ c hcov
  have hc0 : 0 ≤ c := le_trans (by positivity) hB
  refine ⟨fun h h0 hh => ?_, fun t t0 ht => ?_⟩
  · have := hL.1 h h0 hh
    rw [← hmap, lintegral_map (Z6f_meas_sumN h) (Z6f_TB_meas B)] at this
    simp only [Z6f_sum_TB_all] at this
    refine this.trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
  · have := hL.2.1 t t0 ht
    have hmD : Measurable (fun x : Fin (2 ^ N) → Vec d =>
        ENNReal.ofReal (Real.exp (t * Delta x 0))) := by
      exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul Z6f_meas_Delta0))
    rw [← hmap, lintegral_map hmD (Z6f_TB_meas B)] at this
    refine this.trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr

/-! ## Part 3: (6.63), exponential moment of the truncated quadratic `W` -/

theorem Z6f_geom9 (K : ℕ) : ∑ j ∈ Finset.range K, Real.exp (-(1 / 8)) ^ j ≤ 9 := by
  set r := Real.exp (-(1 / 8))
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r ≤ 8 / 9 := by
    have h1 := Real.add_one_le_exp (1 / 8 : ℝ)
    have h2 : r * Real.exp (1 / 8) = 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  have hr : r ≠ 1 := by intro h; rw [h] at hr1; norm_num at hr1
  rw [geom_sum_eq hr]
  have hpos : 0 ≤ r ^ K := by positivity
  rw [div_le_iff_of_neg (by linarith)]
  nlinarith

theorem Z6f_term_le (j : ℕ) :
    Real.exp (((j : ℝ) + 1) ^ 2 / 16 - (j : ℝ) ^ 2 / 4) ≤ 3 * Real.exp (-(1 / 8)) ^ j := by
  rw [← Real.exp_nat_mul]
  have h3 : Real.exp (3 / 16) ≤ 3 := by
    have := Real.exp_one_lt_d9
    have : Real.exp (3 / 16) ≤ Real.exp 1 := Real.exp_le_exp.2 (by norm_num)
    linarith
  calc Real.exp (((j : ℝ) + 1) ^ 2 / 16 - (j : ℝ) ^ 2 / 4)
      ≤ Real.exp (3 / 16 + (j : ℝ) * (-(1 / 8))) :=
        Real.exp_le_exp.2 (by nlinarith [sq_nonneg ((j : ℝ) - 2 / 3)])
    _ = Real.exp (3 / 16) * Real.exp ((j : ℝ) * (-(1 / 8))) := Real.exp_add _ _
    _ ≤ 3 * Real.exp ((j : ℝ) * (-(1 / 8))) := by gcongr

/-- (6.63) in abstract form: if `E e^{a u} ≤ D e^{a² s²}` for `0 ≤ a ≤ T/(2s²)`, then
`E exp(W/16) ≤ 27 D` for `W = u²/s²` truncated at `u ≤ T`. -/
theorem Z6f_Wmom {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (u : Ω → ℝ) (hu : Measurable u)
    (hu0 : ∀ ω, 0 ≤ u ω) (s T D : ℝ) (hs : 0 < s) (hT : 0 ≤ T) (hD : 0 ≤ D)
    (hmom : ∀ a : ℝ, 0 ≤ a → a ≤ T / (2 * s ^ 2) →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (a * u ω)) ∂μ ≤ ENNReal.ofReal (D * Real.exp (a ^ 2 * s ^ 2))) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp ((if u ω ≤ T then u ω ^ 2 / s ^ 2 else 0) / 16)) ∂μ ≤
      ENNReal.ofReal (27 * D) := by
  set K := ⌊T / s⌋₊
  set c : ℕ → ℝ := fun j => Real.exp (((j : ℝ) + 1) ^ 2 / 16 - (j : ℝ) ^ 2 / 2)
  set a : ℕ → ℝ := fun j => (j : ℝ) / (2 * s)
  have hpt : ∀ ω, ENNReal.ofReal (Real.exp ((if u ω ≤ T then u ω ^ 2 / s ^ 2 else 0) / 16)) ≤
      ∑ j ∈ Finset.range (K + 1), ENNReal.ofReal (c j) * ENNReal.ofReal (Real.exp (a j * u ω)) := by
    intro ω
    rw [Finset.sum_congr rfl (fun j _ => (ENNReal.ofReal_mul (p := c j) (Real.exp_pos _).le).symm)]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have key : ∀ j, j ≤ K → (if u ω ≤ T then u ω ^ 2 / s ^ 2 else 0) / 16 ≤
        ((j : ℝ) + 1) ^ 2 / 16 - (j : ℝ) ^ 2 / 2 + a j * u ω →
        Real.exp ((if u ω ≤ T then u ω ^ 2 / s ^ 2 else 0) / 16) ≤
          ∑ j ∈ Finset.range (K + 1), c j * Real.exp (a j * u ω) := by
      intro j hj hle
      refine le_trans ?_ (Finset.single_le_sum (f := fun j => c j * Real.exp (a j * u ω))
        (fun i _ => by positivity) (Finset.mem_range.2 (Nat.lt_succ_of_le hj)))
      simp only [c]; rw [← Real.exp_add]; exact Real.exp_le_exp.2 hle
    by_cases hT' : u ω ≤ T
    · set j0 := ⌊u ω / s⌋₊
      have hj0 : j0 ≤ K := Nat.floor_le_floor (div_le_div_of_nonneg_right hT' hs.le)
      have hus : 0 ≤ u ω / s := div_nonneg (hu0 ω) hs.le
      have h1 : (j0 : ℝ) ≤ u ω / s := Nat.floor_le hus
      have h2 : u ω / s < j0 + 1 := Nat.lt_floor_add_one _
      refine key j0 hj0 ?_
      rw [if_pos hT']
      have e1 : u ω ^ 2 / s ^ 2 = (u ω / s) ^ 2 := by rw [div_pow]
      have e2 : a j0 * u ω = (j0 : ℝ) / 2 * (u ω / s) := by simp only [a]; field_simp
      rw [e1, e2]
      nlinarith
    · refine key 0 (Nat.zero_le _) ?_
      rw [if_neg hT']; simp [a]
  have hmeas : ∀ j, Measurable fun ω => ENNReal.ofReal (Real.exp (a j * u ω)) := fun j =>
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul hu))
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_finsetSum _ (fun j _ => (hmeas j).const_mul _)]
  have hb : ∀ j ∈ Finset.range (K + 1),
      ∫⁻ ω, ENNReal.ofReal (c j) * ENNReal.ofReal (Real.exp (a j * u ω)) ∂μ ≤
        ENNReal.ofReal (D * (3 * Real.exp (-(1 / 8)) ^ j)) := by
    intro j hj
    rw [lintegral_const_mul _ (hmeas j)]
    have ha : a j ≤ T / (2 * s ^ 2) := by
      have : (j : ℝ) ≤ T / s := by
        have := Finset.mem_range.1 hj
        exact (Nat.cast_le.2 (by omega : j ≤ K)).trans (Nat.floor_le (div_nonneg hT hs.le))
      simp only [a]
      rw [show T / (2 * s ^ 2) = (T / s) / (2 * s) by field_simp]
      exact div_le_div_of_nonneg_right this (by positivity)
    refine (mul_le_mul' le_rfl (hmom (a j) (by positivity) ha)).trans ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : c j * (D * Real.exp (a j ^ 2 * s ^ 2)) =
        D * Real.exp (((j : ℝ) + 1) ^ 2 / 16 - (j : ℝ) ^ 2 / 4) := by
      simp only [c, a]; rw [mul_left_comm, ← Real.exp_add]; congr 2; field_simp; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (Z6f_term_le j) hD
  refine (Finset.sum_le_sum hb).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  have := Z6f_geom9 (K + 1)
  nlinarith

/-! ## Part 4: products of functions of disjoint coordinate blocks -/

section Indep

set_option linter.unusedSectionVars false

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace E]

def Z6f_ext (x0 : E) (T : Finset ι) (z : T → E) : ι → E :=
  fun i => if h : i ∈ T then z ⟨i, h⟩ else x0

theorem Z6f_ext_meas (x0 : E) (T : Finset ι) : Measurable (Z6f_ext x0 T) := by
  refine measurable_pi_iff.2 fun i => ?_
  unfold Z6f_ext
  by_cases h : i ∈ T
  · simp only [h, dite_true]; exact measurable_pi_apply _
  · simp only [h, dite_false]; exact measurable_const

theorem Z6f_factor (x0 : E) (T : Finset ι) (G : (ι → E) → ENNReal)
    (hdep : ∀ x y : ι → E, (∀ i ∈ T, x i = y i) → G x = G y) :
    G = (G ∘ Z6f_ext x0 T) ∘ (fun x (i : T) => x i) := by
  funext x
  refine hdep _ _ (fun i hi => ?_)
  simp [Z6f_ext, hi]

theorem Z6f_indep_prod (x0 : E) (ν : ι → Measure E) [∀ i, IsProbabilityMeasure (ν i)]
    (S : ℕ → Finset ι) (g : ℕ → (ι → E) → ENNReal) (hg : ∀ j, Measurable (g j))
    (hdep : ∀ j, ∀ x y : ι → E, (∀ i ∈ S j, x i = y i) → g j x = g j y) :
    ∀ J : Finset ℕ, (∀ j ∈ J, ∀ j' ∈ J, j ≠ j' → Disjoint (S j) (S j')) →
      ∫⁻ x, ∏ j ∈ J, g j x ∂(Measure.pi ν) = ∏ j ∈ J, ∫⁻ x, g j x ∂(Measure.pi ν) := by
  intro J
  induction J using Finset.induction_on with
  | empty => intro _; simp
  | insert j J hj ih =>
    intro hS
    simp only [Finset.prod_insert hj]
    rw [← ih (fun a ha b hb hab => hS a (Finset.mem_insert_of_mem ha) b
        (Finset.mem_insert_of_mem hb) hab)]
    set T := J.biUnion S
    have hST : Disjoint (S j) T := by
      rw [Finset.disjoint_biUnion_right]
      intro b hb
      exact hS j (Finset.mem_insert_self _ _) b (Finset.mem_insert_of_mem hb)
        (fun h => hj (h ▸ hb))
    have hind : iIndepFun (fun i (x : ι → E) => x i) (Measure.pi ν) :=
      iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
    have hI := hind.indepFun_finset (S j) T hST (fun i => measurable_pi_apply i)
    have hdepP : ∀ x y : ι → E, (∀ i ∈ T, x i = y i) →
        (∏ b ∈ J, g b x) = ∏ b ∈ J, g b y := by
      intro x y hxy
      refine Finset.prod_congr rfl (fun b hb => hdep b x y (fun i hi => hxy i ?_))
      exact Finset.mem_biUnion.2 ⟨b, hb, hi⟩
    have hmP : Measurable fun x => ∏ b ∈ J, g b x := Finset.measurable_prod _ (fun b _ => hg b)
    have e1 := Z6f_factor x0 (S j) (g j) (hdep j)
    have e2 := Z6f_factor x0 T (fun x => ∏ b ∈ J, g b x) hdepP
    have hI2 := hI.comp ((hg j).comp (Z6f_ext_meas x0 (S j))) (hmP.comp (Z6f_ext_meas x0 T))
    rw [← e1, ← e2] at hI2
    exact lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'' (hg j).aemeasurable
      hmP.aemeasurable hI2

end Indep

end Zaitsev.Proved
