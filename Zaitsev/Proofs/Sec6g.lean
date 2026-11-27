import Zaitsev.Proofs.Sec6f

/-!
# Zaitsev (1998), Section 6 (part g): towards Theorem 6.4

Helpers are prefixed `Z6g_`.  See `Sec6f_notes.md`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace Zaitsev.Proved

/-- (6.61) with an arbitrary truncation constant `c40 ≤ min c20 c23` and arbitrary level `M`,
on a single a.e. set; untruncated form (all relevant blocks are below the threshold). -/
theorem Z6g_claim_gen (h214 : Imported.Lemma214) (H : SmoothH) :
    ∃ c18 c19 c20 c21 c22 c23 : ℝ, 0 < c18 ∧ 0 < c19 ∧ 0 < c20 ∧ 0 < c21 ∧ 0 < c22 ∧ 0 < c23 ∧
      ∀ (d N : ℕ) (τ : ℝ) (F : ℕ → Measure (Vec d)), 1 ≤ d → 1 ≤ N → 1 ≤ τ →
        (∀ k, StdSummand d τ (F k)) →
        ∀ SF SG : CDFSystem d,
          IsCDFSystem N (piLaws N fun k => Psi H (F k)) SF →
          IsCDFSystem N (piLaws N fun _ => stdGauss d) SG →
          ∀ᵐ y ∂(piLaws N fun _ => stdGauss d),
            ∀ c40 cs : ℝ, 0 < c40 → c40 ≤ min c20 c23 → cs ≤ min c18 c21 →
            ∀ M : ℕ, 1 ≤ M → M < N →
              (d : ℝ) ^ ((3 : ℝ) / 2) * τ ≤ cs * (2 : ℝ) ^ ((M : ℝ) / 2) →
              (∀ l, l < 2 ^ (N - M) → ‖blockSum (schemeX SG SF N (ext0 y)) M l‖ ≤
                c40 / ((d : ℝ) ^ ((3 : ℝ) / 2) * τ) * 2 ^ M) →
              ∀ k : ℕ, 1 ≤ k → k ≤ 2 ^ (N - M) →
                ‖partialSum (schemeX SG SF N (ext0 y)) (k * 2 ^ M) -
                    partialSum (ext0 y) (k * 2 ^ M)‖ ≤
                  13 * (max c19 c22 * ((d : ℝ) ^ ((3 : ℝ) / 2) * τ)) * (N +
                    (2 : ℝ) ^ (-(M : ℝ)) *
                      ‖blockSum (schemeX SG SF N (ext0 y)) M (lIdx M (k * 2 ^ M))‖ ^ 2 +
                    ∑ n ∈ Finset.Ico M N, (2 : ℝ) ^ (-(n : ℝ)) *
                      ‖blockSum (schemeX SG SF N (ext0 y)) n (sibling (lIdx n (k * 2 ^ M)))‖ ^ 2) := by
  obtain ⟨c18, c19, c20, c21, c22, c23, h18, h19, h20, h21, h22, h23, hL⟩ := lemma_6_5 H
  refine ⟨c18, c19, c20, c21, c22, c23, h18, h19, h20, h21, h22, h23, ?_⟩
  intro d N τ F hd hN hτ hF SF SG hSF hSG
  filter_upwards [hL d N τ F hd hN hτ hF SF SG hSF hSG] with y hy
  dsimp only at hy
  obtain ⟨h617, h618⟩ := hy
  intro c40 cs hc40 hc40le hcs M hM hMN hsmall hblk k hk1 hk2
  set X := schemeX SG SF N (ext0 y)
  set dt := (d : ℝ) ^ ((3 : ℝ) / 2) * τ with hdt
  have hdt0 : 0 < dt := mul_pos (Real.rpow_pos_of_pos (by exact_mod_cast hd) _) (by linarith)
  have hB := Z6f_blk X N M _ hblk
  have hBD := Z6f_blkD X N M _ hblk
  have hyy : ∀ n : ℕ, ∀ c, c40 ≤ c → c40 / dt * 2 ^ n ≤ c * 2 ^ n / dt := by
    intro n c hc
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) hdt0.le
  set A := max c19 c22 * dt
  have hA : 0 ≤ A := by positivity
  have hcs18 : cs ≤ c18 := hcs.trans (min_le_left _ _)
  have hcs21 : cs ≤ c21 := hcs.trans (min_le_right _ _)
  have hTop : ‖blockSum X N 0 - blockSum (ext0 y) N 0‖ ≤
      A * (1 + (2 : ℝ) ^ (-(N : ℝ)) * ‖blockSum X N 0‖ ^ 2) := by
    have := h617 (hsmall.trans (mul_le_mul hcs18 (Z6f_rpow_half_mono hMN.le)
        (by positivity) h18.le))
      ((hB N hMN.le le_rfl 0 (by simp)).trans (hyy N c20 (hc40le.trans (min_le_left _ _))))
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hdt0.le
  have hDiff : ∀ n p, M < n → n ≤ N → p < 2 ^ (N - n) →
      ‖blockDiff X n p - blockDiff (ext0 y) n p‖ ≤
        A * (1 + (2 : ℝ) ^ (-(n : ℝ)) * max (‖blockSum X n p‖ ^ 2) (‖blockDiff X n p‖ ^ 2)) := by
    intro n p hMn hn hp
    have := h618 n p (by omega) hn hp
      (hsmall.trans (mul_le_mul hcs21 (Z6f_rpow_half_mono hMn.le) (by positivity) h21.le))
      (max_le ((hB n hMn.le hn p hp).trans (hyy n c23 (hc40le.trans (min_le_right _ _))))
        ((hBD n hMn hn p hp).trans (hyy n c23 (hc40le.trans (min_le_right _ _)))))
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hdt0.le
  exact Z6f_det X (ext0 y) N M k A hA hN hMN hk1 hk2 hTop hDiff

/-! ## Step 2: the path blocks of (6.61) are pairwise disjoint -/

/-- dyadic block `[b 2^n, (b+1) 2^n)` as a finset. -/
def Z6g_blk (n b : ℕ) : Finset ℕ := Finset.Ico (b * 2 ^ n) ((b + 1) * 2 ^ n)

theorem Z6g_mem_blk {n b i : ℕ} : i ∈ Z6g_blk n b ↔ i / 2 ^ n = b := by
  unfold Z6g_blk
  rw [Finset.mem_Ico]
  have hp : 0 < 2 ^ n := by positivity
  constructor
  · rintro ⟨h1, h2⟩
    exact le_antisymm (Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hp).2 h2))
      ((Nat.le_div_iff_mul_le hp).2 h1)
  · rintro rfl
    exact ⟨Nat.div_mul_le_self _ _, (Nat.div_lt_iff_lt_mul hp).1 (Nat.lt_succ_self _)⟩

theorem Z6g_blockSum_eq {d : ℕ} (x : ℕ → Vec d) (n b : ℕ) :
    blockSum x n b = ∑ i ∈ Z6g_blk n b, x i := rfl

theorem Z6g_div_pow (q a b : ℕ) : q / 2 ^ a / 2 ^ b = q / 2 ^ (a + b) := by
  rw [Nat.div_div_eq_div_mul, ← pow_add]

theorem Z6g_sib_div (b : ℕ) : sibling b / 2 = b / 2 := by
  unfold sibling; split_ifs <;> omega

theorem Z6g_sib_ne (b : ℕ) : sibling b ≠ b := by
  unfold sibling; split_ifs <;> omega

/-- the index set of the path decomposition: `n = M - 1` codes the block `(M, l_M)`,
`M ≤ n < N` the sibling block `(n, l̃_n)`. -/
def Z6g_S (M j n : ℕ) : Finset ℕ :=
  if n < M then Z6g_blk M (lIdx M j) else Z6g_blk n (sibling (lIdx n j))

theorem Z6g_S_div {M j n n' : ℕ} (hn : n < n') (hMn' : M ≤ n') {i : ℕ} (hi : i ∈ Z6g_S M j n)
    (hnM : M - 1 ≤ n) : i / 2 ^ n' = lIdx n' j := by
  unfold Z6g_S at hi
  unfold lIdx
  split_ifs at hi with h
  · rw [Z6g_mem_blk] at hi
    have e : n' = M + (n' - M) := by omega
    rw [e, ← Z6g_div_pow, hi, lIdx, Z6g_div_pow]
  · rw [Z6g_mem_blk] at hi
    have e : n' = n + 1 + (n' - n - 1) := by omega
    rw [e, ← Z6g_div_pow, ← Z6g_div_pow, hi, pow_one, Z6g_sib_div, lIdx,
      Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
    congr 1; ring

theorem Z6g_S_disj (M j : ℕ) (hM : 1 ≤ M) :
    ∀ n ∈ Finset.Ico (M - 1) N, ∀ n' ∈ Finset.Ico (M - 1) N, n ≠ n' →
      Disjoint (Z6g_S M j n) (Z6g_S M j n') := by
  have key : ∀ n n', M - 1 ≤ n → n < n' → Disjoint (Z6g_S M j n) (Z6g_S M j n') := by
    intro n n' hn hnn'
    rw [Finset.disjoint_left]
    intro i hi hi'
    have h1 := Z6g_S_div hnn' (by omega) hi hn
    unfold Z6g_S at hi'
    rw [if_neg (by omega), Z6g_mem_blk, h1] at hi'
    exact Z6g_sib_ne _ hi'.symm
  intro n hn n' hn' hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact key n n' (Finset.mem_Ico.1 hn).1 h
  · exact (key n' n (Finset.mem_Ico.1 hn').1 h).symm

end Zaitsev.Proved
