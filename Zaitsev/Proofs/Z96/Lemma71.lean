import Zaitsev.Proofs.Z96.Lemma51
import Zaitsev.Proofs.Z96.Lemma61

/-!
# Zaitsev (1996b), WP-K: Lemma 7.1 (pairs, σ²I, `d+1` coordinates) — partial

Delivered here (all proved):
* `L71_marg_pairR`: `(F₁,F₂) ∈ R_{d+1}(τ,0)` ⇒ `(F'₁,F'₂) ∈ R_d(τ,0)` (Cor. 2.6 for `Fin.init`).
* `L71_saddle`: 7.1 (3) + (8): `h'_k = hPrime τ F_k x_k` are the Lemma 5.1 saddle points of the
  marginal pair, with `σ‖h'_k‖ ≤ 2.4Γ`, `‖h'_k‖τ < 1/2`, `σ‖h'_1 − h'_2‖ ≤ Λ + 10 (τ/σ) Γ²`.
* `L71_first`, `L71_second`, `L71_y0_diff`: (2.22) `|y₁ − y₂| ≤ 52 (τ²σ⁻¹Γ³ + τΛΓ)`.
* `L71_pair_tilt`: (19)–(25), the tilted `(d+1)`-dimensional pair `(F̄₁(h₁),F̄₂(h₂))` with
  `h_k = (h'_k,0)` lies in `R_{d+1}(2τ, ε)` with explicit `ε`.
* `L71_lemma215_of_analytic : L71_Analytic → Imported.Lemma215`: all conjuncts except the analytic
  (2.23), (2.24) are discharged.
Helper names are prefixed `L71_`.  See `Lemma71_notes.md`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open Zaitsev.Proved

noncomputable section

set_option linter.unusedSectionVars false

namespace Zaitsev.Z96

variable {d : ℕ}

/-! ## Small helpers -/

/-- Cor. 2.6 for the projection `Fin.init`. -/
theorem L71_marg_pairR {τ : ℝ} {F₁ F₂ : Measure (Vec (d + 1))} (hP : PairR (d + 1) τ 0 F₁ F₂) :
    PairR d τ 0 (margInit F₁) (margInit F₂) := by
  have := ClassA_pairR_lin hP (ClassA_selMat (Fin.castSucc : Fin d → Fin (d + 1))) zero_le_one
    (fun x => by
      rw [ClassA_selMat_mulVec]; exact ClassA_enorm2_comp_le _ (Fin.castSucc_injective d) x)
    Fin.init (fun x => by rw [ClassA_selMat_mulVec]; rfl)
  rwa [one_mul] at this

theorem L71_snoc_sub (h₁ h₂ : Vec d) :
    (Fin.snoc (α := fun _ => ℝ) h₁ 0 : Vec (d + 1)) - Fin.snoc (α := fun _ => ℝ) h₂ 0 =
      Fin.snoc (α := fun _ => ℝ) (h₁ - h₂) 0 := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

theorem L71_covBil_snoc_last {F : Measure (Vec (d + 1))} {σ : ℝ}
    (hq : ∀ v, covQuad F v = σ ^ 2 * enorm2 v ^ 2) (h : Vec d) :
    ClassC_covBil F (Fin.snoc (α := fun _ => ℝ) h 0) (Pi.single (Fin.last d) 1) = 0 := by
  unfold ClassC_covBil
  rw [hq, hq, GA_enorm2_sq, GA_enorm2_sq]
  have : dot (Fin.snoc (α := fun _ => ℝ) h 0 + Pi.single (Fin.last d) 1)
      (Fin.snoc (α := fun _ => ℝ) h 0 + Pi.single (Fin.last d) 1) =
      dot (Fin.snoc (α := fun _ => ℝ) h 0 - Pi.single (Fin.last d) 1)
      (Fin.snoc (α := fun _ => ℝ) h 0 - Pi.single (Fin.last d) 1) := by
    simp [dot, Fin.sum_univ_castSucc, Pi.single_apply]
  rw [this]; ring

theorem L71_enorm2_e_sq : enorm2 (Pi.single (Fin.last d) 1 : Vec (d + 1)) ^ 2 = 1 := by
  rw [GA_enorm2_sq]; simp [dot, Pi.single_apply]

theorem L71_sqrtQ {F : Measure (Vec n)} {σ : ℝ} (hσ : 0 < σ)
    (hq : ∀ v, covQuad F v = σ ^ 2 * enorm2 v ^ 2) (v : Vec n) :
    √(covQuad F v) = σ * enorm2 v := by
  rw [hq, show σ ^ 2 * enorm2 v ^ 2 = (σ * enorm2 v) ^ 2 by ring,
    Real.sqrt_sq (mul_nonneg hσ.le (ClassA_enorm2_nonneg _))]

theorem L71_dot_last (μ : Measure (Vec (d + 1))) :
    ∫ x, dot (Pi.single (Fin.last d) 1 : Vec (d + 1)) x ∂μ = meanV μ (Fin.last d) := by
  have : (fun x : Vec (d + 1) => dot (Pi.single (Fin.last d) 1) x) = fun x => x (Fin.last d) := by
    funext x; simp [dot, Pi.single_apply]
  rw [this]; rfl

/-- covariance of the marginal law, `σ² I` (trivial for `d = 0`). -/
theorem L71_marg_cov {τ σ : ℝ} {F : Measure (Vec (d + 1))} (hH : Hyp214 d τ σ F) :
    ∀ v, covQuad (margInit F) v = σ ^ 2 * enorm2 v ^ 2 := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    intro v
    rw [Subsingleton.elim v 0, ClassC_covQuad_zero, L61_enorm2_vec0]; ring
  · exact (L61_hyp_marg hH hd).2

/-! ## 7.1 (3) and (8): the saddle points `h'_k` -/

/-- Lemma 7.1 (3), (8): `h'_k = hPrime τ F_k x_k`, and (with `Γ = max ‖x_k‖/σ`,
`Λ = ‖x₁ − x₂‖/σ`) `σ‖h'_k‖ ≤ 2.4 Γ`, `‖h'_k‖τ < 1/2`, `σ‖h'₁−h'₂‖ ≤ Λ + 10 (τ/σ) Γ²`. -/
theorem L71_saddle {τ σ : ℝ} {F₁ F₂ : Measure (Vec (d + 1))} (hH : Hyp215 d τ σ F₁ F₂)
    (x₁ x₂ : Vec d) (hx₁ : 5 * τ * enorm2 x₁ ≤ σ ^ 2) (hx₂ : 5 * τ * enorm2 x₂ ≤ σ ^ 2) :
    let Γ := max (enorm2 x₁) (enorm2 x₂) / σ
    let Λ := enorm2 (x₁ - x₂) / σ
    (enorm2 (hPrime τ F₁ x₁) * τ < 1 ∧ meanV (conj (margInit F₁) (hPrime τ F₁ x₁)) = x₁) ∧
    (enorm2 (hPrime τ F₂ x₂) * τ < 1 ∧ meanV (conj (margInit F₂) (hPrime τ F₂ x₂)) = x₂) ∧
    enorm2 (hPrime τ F₁ x₁) * τ < 1 / 2 ∧ enorm2 (hPrime τ F₂ x₂) * τ < 1 / 2 ∧
    σ * enorm2 (hPrime τ F₁ x₁) ≤ 12 / 5 * Γ ∧ σ * enorm2 (hPrime τ F₂ x₂) ≤ 12 / 5 * Γ ∧
    σ * enorm2 (hPrime τ F₁ x₁ - hPrime τ F₂ x₂) ≤ Λ + 10 * Γ * (τ / σ * Γ) := by
  intro Γ Λ
  obtain ⟨hP, hH₁, hH₂⟩ := hH
  have hσ : 0 < σ := (L61_hyp_astar hH₁).1.2.1
  have hτ : 0 < τ := hH₁.1
  have hq₁ := L71_marg_cov hH₁
  have hq₂ := L71_marg_cov hH₂
  have hPm := L71_marg_pairR hP
  have hm₁ := L61_margInit_meanZero hH₁.2.2.2
  have hm₂ := L61_margInit_meanZero hH₂.2.2.2
  have hS : ∀ (F : Measure (Vec (d + 1))), (∀ v, covQuad (margInit F) v = σ ^ 2 * enorm2 v ^ 2) →
      ∀ v, √(gaQInv (covQuad (margInit F)) v) = enorm2 v / σ := fun F hq v => by
    rw [show covQuad (margInit F) = fun u => σ ^ 2 * enorm2 u ^ 2 from funext hq]
    exact AF_sqrt_qinv_scalar hσ v
  have h5 : ∀ x : Vec d, 5 * τ * enorm2 x ≤ σ ^ 2 → 5 * (τ * (enorm2 x / σ)) ≤ σ := fun x hx => by
    rw [show 5 * (τ * (enorm2 x / σ)) = (5 * τ * enorm2 x) / σ by ring, div_le_iff₀ hσ]
    nlinarith
  have key := L51_lemma_5_1_a hPm hm₁ hm₂ le_rfl (by norm_num) hσ
    (fun u => (hq₁ u).ge) (fun u => (hq₂ u).ge) x₁ x₂
    (by rw [hS F₁ hq₁]; exact h5 x₁ hx₁) (by rw [hS F₂ hq₂]; exact h5 x₂ hx₂)
  obtain ⟨g₁, g₂, sp₁, sp₂, hg₁, hg₂, ⟨h6a, h6b⟩, -, -⟩ := key
  rw [hS F₁ hq₁, hS F₁ hq₁, hS F₂ hq₂] at h6b
  have hmean : ∀ (F : Measure (Vec d)) (x g : Vec d),
      (∀ u, ∫ y, dot u y ∂(conj F g) = dot u x) → meanV (conj F g) = x := fun F x g hg => by
    funext i
    have := hg (Pi.single i 1)
    simpa [dot, Pi.single_apply, meanV] using this
  have h24 : ∀ x : Vec d, 5 * τ * enorm2 x ≤ σ ^ 2 → 24 / 5 * τ * enorm2 x ≤ σ ^ 2 :=
    fun x hx => by have := mul_nonneg hτ.le (ClassA_enorm2_nonneg x); nlinarith
  have hP₁ := L61_hPrime hH₁ x₁ (h24 x₁ hx₁)
  have hP₂ := L61_hPrime hH₂ x₂ (h24 x₂ hx₂)
  have e₁ : g₁ = hPrime τ F₁ x₁ := hP₁.2.2.2 g₁ (by linarith) (hmean _ _ _ sp₁.1)
  have e₂ : g₂ = hPrime τ F₂ x₂ := hP₂.2.2.2 g₂ (by linarith) (hmean _ _ _ sp₂.1)
  subst e₁ e₂
  have hG₁ : enorm2 x₁ / σ ≤ Γ := div_le_div_of_nonneg_right (le_max_left _ _) hσ.le
  have hG₂ : enorm2 x₂ / σ ≤ Γ := div_le_div_of_nonneg_right (le_max_right _ _) hσ.le
  have hM : max (enorm2 x₁ / σ) (enorm2 x₂ / σ) = Γ := max_div_div_right hσ.le _ _
  rw [hM] at h6b
  refine ⟨hP₁.1, hP₂.1, hg₁, hg₂, hP₁.2.2.1.trans (by linarith),
    hP₂.2.2.1.trans (by linarith), ?_⟩
  have := h6a.trans h6b
  simpa using this

/-! ## (2.22): the difference of the `y_k` -/

/-- first term of (2.22) (paper (15)–(16)): `|g₁(h₁) − g₁(h₂)|` along the segment, using (1.8)
and `⟨D(h₁−h₂), e_{d+1}⟩ = 0`. -/
theorem L71_first {τ σ : ℝ} {F : Measure (Vec (d + 1))} (hF : ClassA (d + 1) τ F) (hσ : 0 < σ)
    (hq : ∀ v, covQuad F v = σ ^ 2 * enorm2 v ^ 2) (h₁ h₂ : Vec d)
    (hh₁ : enorm2 h₁ * τ < 1) (hh₂ : enorm2 h₂ * τ < 1) :
    |meanV (conj F (Fin.snoc (α := fun _ => ℝ) h₁ 0)) (Fin.last d) -
      meanV (conj F (Fin.snoc (α := fun _ => ℝ) h₂ 0)) (Fin.last d)| ≤
      max (enorm2 h₁) (enorm2 h₂) * τ * (σ * enorm2 (h₁ - h₂)) * σ := by
  have := hF.2.1
  obtain ⟨φ, hL, -⟩ := hF.2.2
  have hτ := hF.1
  set H₁ : Vec (d + 1) := Fin.snoc (α := fun _ => ℝ) h₁ 0 with hH₁
  set H₂ : Vec (d + 1) := Fin.snoc (α := fun _ => ℝ) h₂ 0 with hH₂
  set e : Vec (d + 1) := Pi.single (Fin.last d) 1 with he
  have hn1 : enorm2 H₁ = enorm2 h₁ := L61_enorm2_snoc h₁
  have hn2 : enorm2 H₂ = enorm2 h₂ := L61_enorm2_snoc h₂
  have hΔ : H₁ - H₂ = Fin.snoc (α := fun _ => ℝ) (h₁ - h₂) 0 := L71_snoc_sub h₁ h₂
  have hnΔ : enorm2 (H₁ - H₂) = enorm2 (h₁ - h₂) := by rw [hΔ, L61_enorm2_snoc]
  have hmax : max (enorm2 H₂) (enorm2 H₁) * τ < 1 := by
    rw [hn1, hn2]; rcases le_total (enorm2 h₂) (enorm2 h₁) with h | h
    · rw [max_eq_right h]; exact hh₁
    · rw [max_eq_left h]; exact hh₂
  have hzs : ∀ s ∈ Set.Icc (0:ℝ) 1, enorm2 (H₂ + s • (H₁ - H₂)) ≤ max (enorm2 H₂) (enorm2 H₁) :=
    fun s hs => by
      have := L14_seg_norm H₂ H₁ hs
      rwa [ClassA_ofReal_add_smul, ClassA_cnorm2_ofReal] at this
  have hC : ∀ s ∈ Set.Icc (0:ℝ) 1,
      ‖iteratedFDeriv ℂ (1 + 1) φ (ofReal H₂ + (s : ℂ) • ofReal (H₁ - H₂))
        (Fin.cons (ofReal (H₁ - H₂)) ![ofReal e])‖ ≤
        max (enorm2 h₁) (enorm2 h₂) * τ * (σ * enorm2 (h₁ - h₂)) * σ := by
    intro s hs
    set z := H₂ + s • (H₁ - H₂)
    have hz : enorm2 z * τ < 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hzs s hs) hτ) hmax
    rw [ClassA_ofReal_add_smul]
    show ‖iteratedFDeriv ℂ 2 φ (ofReal z) ![ofReal (H₁ - H₂), ofReal e]‖ ≤ _
    rw [ClassC_T2_real hL z _ e hz, Complex.norm_real, Real.norm_eq_abs]
    have h8 := lemma_1_1_8 hF z hz (H₁ - H₂) e
    rw [hΔ, L71_covBil_snoc_last hq, sub_zero, ← hΔ, L71_sqrtQ hσ hq, L71_sqrtQ hσ hq, hnΔ,
      show enorm2 e = 1 by
        have := L71_enorm2_e_sq (d := d)
        rw [← he] at this
        nlinarith [ClassA_enorm2_nonneg e], mul_one] at h8
    refine h8.trans ?_
    have hzm : enorm2 z ≤ max (enorm2 h₁) (enorm2 h₂) := by
      rw [max_comm, ← hn1, ← hn2]; exact hzs s hs
    have : 0 ≤ σ * enorm2 (h₁ - h₂) := mul_nonneg hσ.le (ClassA_enorm2_nonneg _)
    have := mul_le_mul_of_nonneg_right hzm hτ
    have := mul_le_mul_of_nonneg_right this (mul_nonneg ‹0 ≤ σ * enorm2 (h₁ - h₂)› hσ.le)
    nlinarith
  have hU : ∀ s ∈ Set.Icc (0:ℝ) 1,
      ofReal H₂ + (s : ℂ) • ofReal (H₁ - H₂) ∈ {z : Fin (d + 1) → ℂ | cnorm2 z * τ < 1} := by
    intro s hs
    show cnorm2 _ * τ < 1
    rw [ClassA_ofReal_add_smul, ClassA_cnorm2_ofReal]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hzs s hs) hτ) hmax
  have key := ClassC_seg_bound1 hL.1 (ofReal H₂) (ofReal (H₁ - H₂)) 1 ![ofReal e] hU _ hC
  rw [← ClassA_ofReal_add, add_sub_cancel, (ClassA_d12 hL H₁ e (by rw [hn1]; exact hh₁)).1,
    (ClassA_d12 hL H₂ e (by rw [hn2]; exact hh₂)).1, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, L71_dot_last, L71_dot_last] at key
  exact key

/-- second term of (2.22) (paper (17)), by (1.21): `|g₁(h) − g₂(h)| ≤ 2(‖h‖τ)²σ‖h‖σ`. -/
theorem L71_second {τ σ : ℝ} {F₁ F₂ : Measure (Vec (d + 1))} (hP : PairR (d + 1) τ 0 F₁ F₂)
    (hm₁ : HasMeanZero F₁) (hm₂ : HasMeanZero F₂) (hσ : 0 < σ)
    (hq₁ : ∀ v, covQuad F₁ v = σ ^ 2 * enorm2 v ^ 2)
    (hq₂ : ∀ v, covQuad F₂ v = σ ^ 2 * enorm2 v ^ 2)
    (h : Vec d) (hh : enorm2 h * τ < 1 / 2) :
    |meanV (conj F₁ (Fin.snoc (α := fun _ => ℝ) h 0)) (Fin.last d) -
      meanV (conj F₂ (Fin.snoc (α := fun _ => ℝ) h 0)) (Fin.last d)| ≤
      2 * (enorm2 h * τ) ^ 2 * (σ * enorm2 h) * σ := by
  have := hP.1.2.1
  have := hP.2.1.2.1
  obtain ⟨φ₁, hL₁, -⟩ := hP.1.2.2
  obtain ⟨φ₂, hL₂, -⟩ := hP.2.1.2.2
  set H : Vec (d + 1) := Fin.snoc (α := fun _ => ℝ) h 0 with hHd
  set e : Vec (d + 1) := Pi.single (Fin.last d) 1 with he
  have hn : enorm2 H = enorm2 h := L61_enorm2_snoc h
  have key := lemma_1_4_21 hP le_rfl
    (fun u => by rw [ClassA_mean_dot_zero hL₁ hm₁, ClassA_mean_dot_zero hL₂ hm₂]) H
    (by rw [hn]; exact hh) e
  rw [L71_dot_last, L71_dot_last, hn, hq₁, hq₁, hq₂, hq₂, hn, L71_enorm2_e_sq] at key
  have hs : √(σ ^ 2 * enorm2 h ^ 2 + σ ^ 2 * enorm2 h ^ 2) * √(σ ^ 2 * 1 + σ ^ 2 * 1) =
      2 * (σ * enorm2 h) * σ := by
    rw [← Real.sqrt_mul (by positivity),
      show (σ ^ 2 * enorm2 h ^ 2 + σ ^ 2 * enorm2 h ^ 2) * (σ ^ 2 * 1 + σ ^ 2 * 1) =
        (2 * (σ * enorm2 h) * σ) ^ 2 by ring,
      Real.sqrt_sq (by have := ClassA_enorm2_nonneg h; positivity)]
  calc _ ≤ _ := key
    _ = (0 ^ 2 + 0 * (enorm2 h * τ) + (enorm2 h * τ) ^ 2) *
        (√(σ ^ 2 * enorm2 h ^ 2 + σ ^ 2 * enorm2 h ^ 2) * √(σ ^ 2 * 1 + σ ^ 2 * 1)) := by ring
    _ = _ := by rw [hs]; ring

/-- **(2.22)** (Lemma 7.1 (4)): `|y₁ − y₂| ≤ 52 (τ²σ⁻¹Γ³ + τΛΓ)`. -/
theorem L71_y0_diff {τ σ : ℝ} {F₁ F₂ : Measure (Vec (d + 1))} (hH : Hyp215 d τ σ F₁ F₂)
    (x₁ x₂ : Vec d) (hx₁ : 5 * τ * enorm2 x₁ ≤ σ ^ 2) (hx₂ : 5 * τ * enorm2 x₂ ≤ σ ^ 2) :
    |y0 τ F₁ x₁ - y0 τ F₂ x₂| ≤
      52 * (τ ^ 2 / σ * (max (enorm2 x₁) (enorm2 x₂) / σ) ^ 3 +
        τ * (enorm2 (x₁ - x₂) / σ) * (max (enorm2 x₁) (enorm2 x₂) / σ)) := by
  have S := L71_saddle hH x₁ x₂ hx₁ hx₂
  simp only at S
  obtain ⟨-, -, hg₁, hg₂, hb₁, hb₂, hD⟩ := S
  obtain ⟨hP, hH₁, hH₂⟩ := hH
  obtain ⟨hAF₁, hq₁⟩ := L61_hyp_astar hH₁
  obtain ⟨-, hq₂⟩ := L61_hyp_astar hH₂
  have hσ : 0 < σ := hAF₁.2.1
  have hτ : 0 < τ := hH₁.1
  set Γ := max (enorm2 x₁) (enorm2 x₂) / σ with hΓ
  set Λ := enorm2 (x₁ - x₂) / σ with hΛ
  set g₁ := hPrime τ F₁ x₁
  set g₂ := hPrime τ F₂ x₂
  have hΓ0 : 0 ≤ Γ := div_nonneg ((ClassA_enorm2_nonneg x₁).trans (le_max_left _ _)) hσ.le
  have hΛ0 : 0 ≤ Λ := div_nonneg (ClassA_enorm2_nonneg _) hσ.le
  have I1 := L71_first hP.1 hσ hq₁ g₁ g₂ (by linarith) (by linarith)
  have I2 := L71_second hP hH₁.2.2.2 hH₂.2.2.2 hσ hq₁ hq₂ g₂ hg₂
  unfold y0
  -- bound the first term
  have hmaxσ : max (enorm2 g₁) (enorm2 g₂) * σ ≤ 12 / 5 * Γ := by
    rcases le_total (enorm2 g₁) (enorm2 g₂) with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have hD0 : 0 ≤ σ * enorm2 (g₁ - g₂) := mul_nonneg hσ.le (ClassA_enorm2_nonneg _)
  have J1 : max (enorm2 g₁) (enorm2 g₂) * τ * (σ * enorm2 (g₁ - g₂)) * σ ≤
      12 / 5 * Γ * τ * (Λ + 10 * Γ * (τ / σ * Γ)) := by
    have e : max (enorm2 g₁) (enorm2 g₂) * τ * (σ * enorm2 (g₁ - g₂)) * σ =
        (max (enorm2 g₁) (enorm2 g₂) * σ) * (τ * (σ * enorm2 (g₁ - g₂))) := by ring
    rw [e]
    calc (max (enorm2 g₁) (enorm2 g₂) * σ) * (τ * (σ * enorm2 (g₁ - g₂)))
        ≤ (12 / 5 * Γ) * (τ * (σ * enorm2 (g₁ - g₂))) :=
          mul_le_mul_of_nonneg_right hmaxσ (mul_nonneg hτ.le hD0)
      _ ≤ (12 / 5 * Γ) * (τ * (Λ + 10 * Γ * (τ / σ * Γ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD hτ.le) (by positivity)
      _ = _ := by ring
  -- bound the second term
  have hb0 : 0 ≤ σ * enorm2 g₂ := mul_nonneg hσ.le (ClassA_enorm2_nonneg _)
  have J2 : 2 * (enorm2 g₂ * τ) ^ 2 * (σ * enorm2 g₂) * σ ≤ 2 * (τ ^ 2 / σ) * (12 / 5 * Γ) ^ 3 := by
    have e : 2 * (enorm2 g₂ * τ) ^ 2 * (σ * enorm2 g₂) * σ = 2 * (τ ^ 2 / σ) * (σ * enorm2 g₂) ^ 3 := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb0 hb₂ 3) (by positivity)
  have tri : |meanV (conj F₁ (Fin.snoc (α := fun _ => ℝ) g₁ 0)) (Fin.last d) -
      meanV (conj F₂ (Fin.snoc (α := fun _ => ℝ) g₂ 0)) (Fin.last d)| ≤
      max (enorm2 g₁) (enorm2 g₂) * τ * (σ * enorm2 (g₁ - g₂)) * σ +
        2 * (enorm2 g₂ * τ) ^ 2 * (σ * enorm2 g₂) * σ := by
    refine (abs_sub_le _ (meanV (conj F₁ (Fin.snoc (α := fun _ => ℝ) g₂ 0)) (Fin.last d)) _).trans ?_
    exact add_le_add I1 I2
  have hA : 0 ≤ τ * Λ * Γ := by positivity
  have hB : 0 ≤ τ ^ 2 / σ * Γ ^ 3 := by positivity
  have e : 12 / 5 * Γ * τ * (Λ + 10 * Γ * (τ / σ * Γ)) + 2 * (τ ^ 2 / σ) * (12 / 5 * Γ) ^ 3 =
      12 / 5 * (τ * Λ * Γ) + (24 + 3456 / 125) * (τ ^ 2 / σ * Γ ^ 3) := by ring
  have := tri.trans (add_le_add J1 J2)
  rw [e] at this
  show _ ≤ 52 * (τ ^ 2 / σ * Γ ^ 3 + τ * Λ * Γ)
  linarith

/-! ## (19)–(25): the tilted `(d+1)`-dimensional pair -/

/-- (19)–(25) (the pair lemma (P) at `h_k = (h'_k,0)`): for `h'_k` with `‖h'_k‖τ < 1/2`,
`(F̄₁(h₁),F̄₂(h₂)) ∈ R_{d+1}(2τ, 2(max‖h'_k‖τ + √(2τ‖h'₁−h'₂‖)))`. -/
theorem L71_pair_tilt {τ σ : ℝ} {F₁ F₂ : Measure (Vec (d + 1))} (hP : PairR (d + 1) τ 0 F₁ F₂)
    (hσ : 0 < σ) (hq₁ : ∀ v, covQuad F₁ v = σ ^ 2 * enorm2 v ^ 2)
    (hq₂ : ∀ v, covQuad F₂ v = σ ^ 2 * enorm2 v ^ 2) (h₁ h₂ : Vec d)
    (hh₁ : enorm2 h₁ * τ < 1 / 2) (hh₂ : enorm2 h₂ * τ < 1 / 2) :
    PairR (d + 1) (2 * τ)
      (2 * (max (enorm2 h₁ * τ) (enorm2 h₂ * τ) + √(2 * τ * enorm2 (h₁ - h₂))))
      (conj F₁ (Fin.snoc (α := fun _ => ℝ) h₁ 0)) (conj F₂ (Fin.snoc (α := fun _ => ℝ) h₂ 0)) := by
  have hτ := hP.1.1
  set H₁ : Vec (d + 1) := Fin.snoc (α := fun _ => ℝ) h₁ 0
  set H₂ : Vec (d + 1) := Fin.snoc (α := fun _ => ℝ) h₂ 0
  have hn1 : enorm2 H₁ = enorm2 h₁ := L61_enorm2_snoc h₁
  have hn2 : enorm2 H₂ = enorm2 h₂ := L61_enorm2_snoc h₂
  have hnΔ : enorm2 (H₁ - H₂) = enorm2 (h₁ - h₂) := by rw [L71_snoc_sub, L61_enorm2_snoc]
  have hQ : √(covQuad F₁ (H₁ - H₂) + covQuad F₂ (H₁ - H₂)) = √2 * (σ * enorm2 (h₁ - h₂)) := by
    rw [hq₁, hq₂, hnΔ, show σ ^ 2 * enorm2 (h₁ - h₂) ^ 2 + σ ^ 2 * enorm2 (h₁ - h₂) ^ 2 =
      2 * (σ * enorm2 (h₁ - h₂)) ^ 2 by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (mul_nonneg hσ.le (ClassA_enorm2_nonneg _))]
  have hD0 : 0 ≤ σ * enorm2 (h₁ - h₂) := mul_nonneg hσ.le (ClassA_enorm2_nonneg _)
  have hs2 : (1 : ℝ) ≤ √2 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have hD : σ * enorm2 (H₁ - H₂) ≤ √(covQuad F₁ (H₁ - H₂) + covQuad F₂ (H₁ - H₂)) := by
    rw [hQ, hnΔ]; nlinarith
  have key := L14_P_sigma hP le_rfl H₁ H₂ (by rw [hn1]; exact hh₁) (by rw [hn2]; exact hh₂) hσ hD
  rw [hn1, hn2, hQ, zero_add] at key
  have hm0 : 0 ≤ max (enorm2 h₁ * τ) (enorm2 h₂ * τ) :=
    le_max_of_le_left (mul_nonneg (ClassA_enorm2_nonneg _) hτ)
  refine L14_pairR_mono_eps key (by positivity) ?_
  have h2 : τ / σ * (√2 * (σ * enorm2 (h₁ - h₂))) ≤ 2 * τ * enorm2 (h₁ - h₂) := by
    have e : τ / σ * (√2 * (σ * enorm2 (h₁ - h₂))) = √2 * (τ * enorm2 (h₁ - h₂)) := by
      field_simp
    rw [e]
    have hs : √2 ≤ 2 := by
      rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    have := mul_nonneg hτ (ClassA_enorm2_nonneg (h₁ - h₂))
    nlinarith
  have := Real.sqrt_le_sqrt h2
  linarith

/-! ## Translations of pairs (different shifts, any `ε`) -/

theorem L71_AT_one (u : Vec d) : ClassA_AT (1 : Matrix (Fin d) (Fin d) ℝ) u = u := by
  funext j; simp [ClassA_AT, Matrix.one_apply]

theorem L71_logL_shift {τ : ℝ} {F : Measure (Vec d)} {φ : (Fin d → ℂ) → ℂ} (hτ : 0 ≤ τ)
    (hL : IsLogLaplace τ F φ) (a : Vec d) :
    IsLogLaplace τ (F.map (· + a)) (ClassA_rho 1 a φ) := by
  have h := ClassA_isLogLaplace_map hτ hL 1 a
  simp only [Matrix.one_mulVec] at h
  exact FB_isLogLaplace_mono (mul_le_of_le_one_left hτ FB_opNorm2_one_le) h

/-- `R_d(τ,ε)` is invariant under **separate** translations of the two laws (only derivatives of
order 2, 3 of the log-Laplace transforms at `0` enter). -/
theorem L71_pairR_shift {τ ε : ℝ} {F₁ F₂ : Measure (Vec d)} (hP : PairR d τ ε F₁ F₂)
    (a₁ a₂ : Vec d) : PairR d τ ε (F₁.map (· + a₁)) (F₂.map (· + a₂)) := by
  obtain ⟨h1, h2, φ₁, φ₂, l1, l2, hb⟩ := hP
  have hτ := h1.1
  refine ⟨FB_classA_add_const h1 a₁, FB_classA_add_const h2 a₂, ClassA_rho 1 a₁ φ₁,
    ClassA_rho 1 a₂ φ₂, L71_logL_shift hτ l1 a₁, L71_logL_shift hτ l2 a₂, fun u v => ?_⟩
  have h0 : cnorm2 (ClassA_Lc (1 : Matrix (Fin d) (Fin d) ℝ) 0) * τ < 1 := by
    rw [map_zero]; exact ClassA_zero_mem τ
  rw [ClassA_rho_iter 1 a₁ l1.1 h0 3 (by norm_num), ClassA_rho_iter 1 a₂ l2.1 h0 3 (by norm_num),
    ClassA_rho_iter 1 a₁ l1.1 h0 2 le_rfl, ClassA_rho_iter 1 a₂ l2.1 h0 2 le_rfl,
    ClassA_Lc_vec3, ClassA_Lc_vec2, map_zero, AF_covQuad_add_const h1, AF_covQuad_add_const h2]
  simp only [L71_AT_one]
  exact hb u v

theorem L71_pairR_centre {τ ε : ℝ} {F₁ F₂ : Measure (Vec d)} (hP : PairR d τ ε F₁ F₂)
    (b₁ b₂ : Vec d) : PairR d τ ε (F₁.map (· - b₁)) (F₂.map (· - b₂)) := by
  have e : ∀ b : Vec d, (fun x : Vec d => x - b) = (· + -b) :=
    fun b => funext fun x => sub_eq_add_neg x b
  rw [e, e]
  exact L71_pairR_shift hP _ _

/-- (19)–(25) for the **centred** tilted laws `ξ*_k = ξ̄_k(h_k) − E ξ̄_k(h_k)` (the pair to which
Lemma 5.1(10) is applied in the proof of 7.1 (5)). -/
theorem L71_pair_star {τ σ : ℝ} {F₁ F₂ : Measure (Vec (d + 1))} (hP : PairR (d + 1) τ 0 F₁ F₂)
    (hσ : 0 < σ) (hq₁ : ∀ v, covQuad F₁ v = σ ^ 2 * enorm2 v ^ 2)
    (hq₂ : ∀ v, covQuad F₂ v = σ ^ 2 * enorm2 v ^ 2) (h₁ h₂ : Vec d)
    (hh₁ : enorm2 h₁ * τ < 1 / 2) (hh₂ : enorm2 h₂ * τ < 1 / 2) :
    PairR (d + 1) (2 * τ)
      (2 * (max (enorm2 h₁ * τ) (enorm2 h₂ * τ) + √(2 * τ * enorm2 (h₁ - h₂))))
      ((conj F₁ (Fin.snoc (α := fun _ => ℝ) h₁ 0)).map
        (· - meanV (conj F₁ (Fin.snoc (α := fun _ => ℝ) h₁ 0))))
      ((conj F₂ (Fin.snoc (α := fun _ => ℝ) h₂ 0)).map
        (· - meanV (conj F₂ (Fin.snoc (α := fun _ => ℝ) h₂ 0)))) :=
  L71_pairR_centre (L71_pair_tilt hP hσ hq₁ hq₂ h₁ h₂ hh₁ hh₂) _ _

/-! ## Glue to `Imported.Lemma215` -/

/-- the analytic conclusions (2.23), (2.24) of Lemma 2.15 at one pair of points. -/
def L71_Bounds (c₁₀ c₁₁ : ℝ) (d : ℕ) (τ σ : ℝ) (F₁ F₂ : Measure (Vec (d + 1)))
    (p₁ p₂ : Vec (d + 1) → ℝ) (x₁ x₂ : Vec d) : Prop :=
  (∀ w : ℝ, |w| ≤ c₁₀ * σ ^ 2 / (((d : ℝ) + 1) * τ) →
    0 < condDensShift τ F₁ p₁ x₁ w ∧ 0 < condDensShift τ F₂ p₂ x₂ w ∧
    |Real.log (condDensShift τ F₁ p₁ x₁ w / condDensShift τ F₂ p₂ x₂ w)| ≤
      c₁₁ * (τ ^ 2 / σ ^ 2) * (((d : ℝ) + 1) ^ 2 +
        ((max (enorm2 x₁) (enorm2 x₂) / σ) ^ 2 + σ / τ * (enorm2 (x₁ - x₂) / σ)) *
          (((d : ℝ) + 1) + w ^ 2 / σ ^ 2) + w ^ 4 / σ ^ 4)) ∧
  (∀ w : ℝ, 8 * σ ≤ w → w ≤ c₁₀ * σ ^ 2 / (((d : ℝ) + 1) * τ) →
    ∀ v ∈ ({condDensShift τ F₁ p₁ x₁, condDensShift τ F₂ p₂ x₂} : Set (ℝ → ℝ)),
      (∃ D, HasDerivAt (fun z => Real.log (v z)) D w ∧ D ≤ -(w / (8 * σ ^ 2))) ∧
      (∃ D, HasDerivAt (fun z => Real.log (v z)) D (-w) ∧ w / (8 * σ ^ 2) ≤ D))

/-- the part of Lemma 2.15 not yet formalised: (2.23), (2.24). -/
def L71_Analytic : Prop :=
  ∃ c₇ c₈ c₁₀ c₁₁ : ℝ, 0 < c₇ ∧ 0 < c₈ ∧ 0 < c₁₀ ∧ 0 < c₁₁ ∧
  ∀ (d : ℕ) (τ σ : ℝ) (F₁ F₂ : Measure (Vec (d + 1))),
    Hyp215 d τ σ F₁ F₂ →
    τ * ((d : ℝ) + 1) ^ ((3 : ℝ) / 2) ≤ c₇ * σ →
    ∀ p₁ p₂, IsContDensity F₁ p₁ → IsContDensity F₂ p₂ →
    ∀ x₁ x₂ : Vec d,
      ‖x₁‖ ≤ c₈ * σ ^ 2 / (((d : ℝ) + 1) ^ ((3 : ℝ) / 2) * τ) →
      ‖x₂‖ ≤ c₈ * σ ^ 2 / (((d : ℝ) + 1) ^ ((3 : ℝ) / 2) * τ) →
      L71_Bounds c₁₀ c₁₁ d τ σ F₁ F₂ p₁ p₂ x₁ x₂

/-- sup-norm smallness of `x'` gives `5τ‖x'‖₂ ≤ σ²`. -/
theorem L71_small {τ σ c : ℝ} (hτ : 0 < τ) (hc : c ≤ 1 / 5) (x' : Vec d)
    (hx : ‖x'‖ ≤ c * σ ^ 2 / (((d : ℝ) + 1) ^ ((3 : ℝ) / 2) * τ)) :
    5 * τ * enorm2 x' ≤ σ ^ 2 := by
  set R := ((d : ℝ) + 1) ^ ((3 : ℝ) / 2)
  have hR : 0 < R := Real.rpow_pos_of_pos (by positivity) _
  have h1 : enorm2 x' ≤ R * ‖x'‖ :=
    (L61_enorm2_le_sup x').trans (mul_le_mul_of_nonneg_right (L61_sqrt_le_rpow d) (norm_nonneg _))
  rw [le_div_iff₀ (by positivity)] at hx
  have h2 : τ * enorm2 x' ≤ c * σ ^ 2 := by nlinarith
  nlinarith [sq_nonneg σ]

/-- **Glue (G)**: all conjuncts of `Imported.Lemma215` except (2.23), (2.24) are proved here
((2.22) is `L71_y0_diff`, with `c₉ = 52`). -/
theorem L71_lemma215_of_analytic (hA : L71_Analytic) : Imported.Lemma215 := by
  obtain ⟨c₇, c₈, c₁₀, c₁₁, h7, h8, h10, h11, hB⟩ := hA
  refine ⟨c₇, min c₈ (1 / 5), 52, c₁₀, c₁₁, h7, lt_min h8 (by norm_num), by norm_num, h10, h11, ?_⟩
  intro d τ σ F₁ F₂ hH hsm p₁ p₂ hp₁ hp₂ x₁ x₂ hx₁ hx₂
  have hτ := hH.2.1.1
  have hR : 0 < ((d : ℝ) + 1) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  have hmono : ∀ x : Vec d, ‖x‖ ≤ min c₈ (1 / 5) * σ ^ 2 / (((d : ℝ) + 1) ^ ((3 : ℝ) / 2) * τ) →
      ‖x‖ ≤ c₈ * σ ^ 2 / (((d : ℝ) + 1) ^ ((3 : ℝ) / 2) * τ) := fun x hx =>
    hx.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg σ)) (by positivity))
  have B := hB d τ σ F₁ F₂ hH hsm p₁ p₂ hp₁ hp₂ x₁ x₂ (hmono x₁ hx₁) (hmono x₂ hx₂)
  exact ⟨L71_y0_diff hH x₁ x₂ (L71_small hτ (min_le_right _ _) x₁ hx₁)
    (L71_small hτ (min_le_right _ _) x₂ hx₂), B.1, B.2⟩

end Zaitsev.Z96
