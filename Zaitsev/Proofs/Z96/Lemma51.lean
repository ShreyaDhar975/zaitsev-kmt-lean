import Zaitsev.Proofs.Z96.Lemma41
import Zaitsev.Proofs.Z96.Lemma14

/-!
# Zaitsev (1996b), WP-I: Lemma 5.1 (pairs, non-uniform comparison by tilting)

Pair `(F₁,F₂) ∈ R_d(τ,ε)` (`PairR d τ ε F₁ F₂`), `E ξ_k = 0`, `Q_k = covQuad F_k`, `σ` a
**common** Rayleigh lower bound for `Q₁, Q₂`, `a_k = √(gaQInv Q_k x_k) = ‖D_k^{-1/2}x_(k)‖`.
See `Lemma51_notes.md`.  Helper names are prefixed `L51_`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open Zaitsev.Proved

noncomputable section

set_option linter.unusedSectionVars false

namespace Zaitsev.Z96

variable {d : ℕ}

/-! ## Small helpers -/

theorem L51_pairR_symm {τ ε : ℝ} {F₁ F₂ : Measure (Vec d)} (hP : PairR d τ ε F₁ F₂) :
    PairR d τ ε F₂ F₁ := by
  obtain ⟨h1, h2, φ₁, φ₂, hL1, hL2, hb⟩ := hP
  refine ⟨h2, h1, φ₂, φ₁, hL2, hL1, fun u v => ?_⟩
  obtain ⟨a, b⟩ := hb u v
  rw [norm_sub_rev] at a b
  rw [add_comm (covQuad F₂ v)]
  exact ⟨a, b⟩

theorem L51_covBil_sub_left {τ : ℝ} {F : Measure (Vec d)} [IsProbabilityMeasure F]
    {φ : (Fin d → ℂ) → ℂ} (hL : IsLogLaplace τ F φ) (a b v : Vec d) :
    ClassC_covBil F (a - b) v = ClassC_covBil F a v - ClassC_covBil F b v := by
  have := ClassC_bil_sub_left (iteratedFDeriv ℂ 2 φ 0) (ofReal a) (ofReal b) (ofReal v)
  rw [← ClassC_ofReal_sub, ClassC_T2_zero hL, ClassC_T2_zero hL, ClassC_T2_zero hL] at this
  exact_mod_cast this

/-- (1.20) at `h = 0`: `|⟨D₁u,v⟩ − ⟨D₂u,v⟩| ≤ ε² ‖D^{1/2}u‖ ‖D^{1/2}v‖`. -/
theorem L51_cov_diff0 {τ ε : ℝ} {F₁ F₂ : Measure (Vec d)} (hP : PairR d τ ε F₁ F₂)
    (hε : 0 ≤ ε) (u v : Vec d) :
    |ClassC_covBil F₁ u v - ClassC_covBil F₂ u v| ≤
      ε ^ 2 * Real.sqrt (covQuad F₁ u + covQuad F₂ u) *
        Real.sqrt (covQuad F₁ v + covQuad F₂ v) := by
  have := hP.1.2.1
  have := hP.2.1.2.1
  have h := lemma_1_4_20 hP hε 0 (by simp [enorm2]) u v
  rw [ClassA_conj_zero, ClassA_conj_zero] at h
  have e : enorm2 (0 : Vec d) = 0 := by simp [enorm2]
  rw [e, zero_mul, mul_zero, add_zero, zero_pow two_ne_zero, add_zero] at h
  exact h

theorem L51_sqrt_four (X : ℝ) : Real.sqrt (4 * X) = 2 * Real.sqrt X := by
  rw [show (4 : ℝ) * X = 2 ^ 2 * X by norm_num, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]

theorem L51_dot_sub (w x y : Vec d) : dot w x - dot w y = dot w (x - y) := by
  simp [dot, mul_sub, Finset.sum_sub_distrib]

/-- `r² ≤ r K`, `r ≥ 0`, `K ≥ 0` ⇒ `r ≤ K`. -/
theorem L51_le_of_sq {r K : ℝ} (hr : 0 ≤ r) (hK : 0 ≤ K) (h : r ^ 2 ≤ r * K) : r ≤ K := by
  by_contra hc
  push Not at hc
  nlinarith [mul_lt_mul_of_pos_left hc (by linarith : 0 < r)]

/-- comparability of `‖D_k^{-1/2}x‖`: if `Q' ≤ 4 Q` then `⟨Q⁻¹x,x⟩ ≤ 4⟨Q'⁻¹x,x⟩`. -/
theorem L51_qinv_cmp {F F' : Measure (Vec d)} {σ : ℝ} (hσ : 0 < σ)
    (hlow' : ∀ u, σ ^ 2 * enorm2 u ^ 2 ≤ covQuad F' u)
    (hle : ∀ u, covQuad F' u ≤ 4 * covQuad F u) (x : Vec d) :
    gaQInv (covQuad F) x ≤ 4 * gaQInv (covQuad F') x := by
  have hb := Sd_bdd F' x hσ hlow'
  refine ciSup_le fun v => ?_
  have h1 : 2 * dot ((1 / 4 : ℝ) • v) x - covQuad F' ((1 / 4 : ℝ) • v) ≤
      gaQInv (covQuad F') x := le_ciSup hb _
  rw [ClassA_dot_smul, ClassC_covQuad_smul] at h1
  have h2 := hle v
  nlinarith

/-- `a,b > 0`, `|a − b| ≤ η(a+b)`, `η ≤ 1/2` ⇒ `|log a − log b| ≤ 4η`. -/
theorem L51_log_ratio {a b η : ℝ} (ha : 0 < a) (hb : 0 < b) (hη : η ≤ 1 / 2)
    (h : |a - b| ≤ η * (a + b)) : |Real.log a - Real.log b| ≤ 4 * η := by
  have key : ∀ {a b : ℝ}, 0 < a → 0 < b → |a - b| ≤ η * (a + b) →
      Real.log a - Real.log b ≤ 4 * η := by
    intro a b ha hb h
    rw [← Real.log_div ha.ne' hb.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos ha hb)).trans ?_
    rw [div_sub_one hb.ne', div_le_iff₀ hb]
    have := le_abs_self (a - b)
    have h0 : 0 ≤ η := by
      by_contra hc; push Not at hc
      have := abs_nonneg (a - b); nlinarith
    rcases le_total (a - b) 0 with hab | hab
    · nlinarith
    · nlinarith [mul_le_mul_of_nonneg_right hη hab]
  rw [abs_le]; constructor
  · have := key hb ha (by rwa [abs_sub_comm, add_comm]); linarith
  · exact key ha hb h

/-! ## Part (6) -/

/-- Inequality (6) of Lemma 5.1, from the (14)–(17)-type properties of `h₁, h₂`:
`σ‖h₁−h₂‖ ≤ ‖D₁^{1/2}(h₁−h₂)‖ ≤ ‖D₁^{-1/2}(x₁−x₂)‖ + E₁ + 2E₂ + 4ε²R₂`. -/
theorem L51_six {τ ε σ : ℝ} {F₁ F₂ : Measure (Vec d)} (hP : PairR d τ ε F₁ F₂) (hε : 0 ≤ ε)
    (hε2 : ε ^ 2 ≤ 1 / 2) (hσ : 0 < σ) (hlow₁ : ∀ u, σ ^ 2 * enorm2 u ^ 2 ≤ covQuad F₁ u)
    (x₁ x₂ h₁ h₂ : Vec d) {E₁ E₂ R₂ : ℝ} (hE₁ : 0 ≤ E₁) (hE₂ : 0 ≤ E₂)
    (hc₁ : ∀ u, |ClassC_covBil F₁ h₁ u - dot u x₁| ≤ E₁ * Real.sqrt (covQuad F₁ u))
    (hc₂ : ∀ u, |ClassC_covBil F₂ h₂ u - dot u x₂| ≤ E₂ * Real.sqrt (covQuad F₂ u))
    (hR₂ : Real.sqrt (covQuad F₂ h₂) ≤ R₂) :
    σ * enorm2 (h₁ - h₂) ≤ Real.sqrt (covQuad F₁ (h₁ - h₂)) ∧
    Real.sqrt (covQuad F₁ (h₁ - h₂)) ≤
      Real.sqrt (gaQInv (covQuad F₁) (x₁ - x₂)) + E₁ + 2 * E₂ + 4 * ε ^ 2 * R₂ := by
  have := hP.1.2.1
  have := hP.2.1.2.1
  obtain ⟨-, -, φ₁, hL₁, -⟩ := hP.1
  set w := h₁ - h₂ with hw
  have hQ1 := ClassA_covQuad_nonneg F₁ w
  have hQ2 := ClassA_covQuad_nonneg F₂ w
  set r := Real.sqrt (covQuad F₁ w) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = covQuad F₁ w := Real.sq_sqrt hQ1
  refine ⟨Real.le_sqrt_of_sq_le (by rw [mul_pow]; exact hlow₁ w), ?_⟩
  have hcmp := LC_pair_cov_le hP hε hε2
  have hsw : Real.sqrt (covQuad F₁ w + covQuad F₂ w) ≤ 2 * r := by
    rw [hr, ← L51_sqrt_four]; exact Real.sqrt_le_sqrt (hcmp w).1
  have hsw2 : Real.sqrt (covQuad F₂ w) ≤ 2 * r := by
    rw [hr, ← L51_sqrt_four]; exact Real.sqrt_le_sqrt (by linarith [(hcmp w).1])
  have hsh : Real.sqrt (covQuad F₁ h₂ + covQuad F₂ h₂) ≤ 2 * R₂ := by
    refine (Real.sqrt_le_sqrt (hcmp h₂).2).trans ?_
    rw [L51_sqrt_four]; linarith
  have hR0 : 0 ≤ R₂ := (Real.sqrt_nonneg _).trans hR₂
  have hself : covQuad F₁ w = ClassC_covBil F₁ h₁ w - ClassC_covBil F₁ h₂ w := by
    rw [← L51_covBil_sub_left hL₁, ClassC_covBil_self]
  have d0 := abs_le.1 (L51_cov_diff0 hP hε h₂ w)
  have d1 := abs_le.1 (hc₁ w)
  have d2 := abs_le.1 (hc₂ w)
  have hΛ := Sd_dot_le F₁ (x₁ - x₂) hσ hlow₁ w
  rw [← L51_dot_sub] at hΛ
  have hΛ0 : 0 ≤ Real.sqrt (gaQInv (covQuad F₁) (x₁ - x₂)) := Real.sqrt_nonneg _
  set Λ := Real.sqrt (gaQInv (covQuad F₁) (x₁ - x₂))
  have e : Real.sqrt (Sd_dualSq F₁ (x₁ - x₂)) = Λ := rfl
  rw [e] at hΛ
  have m0 : ε ^ 2 * Real.sqrt (covQuad F₁ h₂ + covQuad F₂ h₂) *
      Real.sqrt (covQuad F₁ w + covQuad F₂ w) ≤ ε ^ 2 * (2 * R₂) * (2 * r) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hsh (sq_nonneg ε)) hsw (Real.sqrt_nonneg _)
      (by positivity)
  have m2 : E₂ * Real.sqrt (covQuad F₂ w) ≤ E₂ * (2 * r) := mul_le_mul_of_nonneg_left hsw2 hE₂
  refine L51_le_of_sq hr0 (by positivity) ?_
  rw [hr2, hself]
  nlinarith

/-! ## Parts (1)–(5): the saddle point of each law -/

/-- The Lemma 1.2 properties (1)–(5) of Lemma 5.1 for one law `F` at `x` (with the typo in
(3) corrected: `‖D^{1/2}h‖`, not `‖D^{-1/2}h‖`).  `a = √(gaQInv Q x) = ‖D^{-1/2}x‖`. -/
def L51_SP (τ σ : ℝ) (F : Measure (Vec d)) (x h : Vec d) : Prop :=
  (∀ u, ∫ y, dot u y ∂(conj F h) = dot u x) ∧
  enorm2 h * τ ≤ 12 / 5 * (τ / σ * √(gaQInv (covQuad F) x)) ∧
  σ * enorm2 h ≤ √(covQuad F h) ∧ √(covQuad F h) ≤ 12 / 5 * √(gaQInv (covQuad F) x) ∧
  (∀ u, |ClassC_covBil F h u - dot u x| ≤
    72 / 25 * τ / σ * √(gaQInv (covQuad F) x) ^ 2 * √(covQuad F u)) ∧
  |Real.log (∫ y, Real.exp (dot h y - dot h x) ∂F) + √(gaQInv (covQuad F) x) ^ 2 / 2| ≤
    252 / 25 * τ / σ * √(gaQInv (covQuad F) x) ^ 3

theorem L51_SP_exists {τ σ : ℝ} {F : Measure (Vec d)} (hF : ClassA d τ F) (hm : HasMeanZero F)
    (hσ : 0 < σ) (hlow : ∀ u, σ ^ 2 * enorm2 u ^ 2 ≤ covQuad F u) (x : Vec d)
    (hx : 5 * (τ * √(gaQInv (covQuad F) x)) ≤ σ) : ∃ h, L51_SP τ σ F x h := by
  have e : Sd_dualSq F x = gaQInv (covQuad F) x := rfl
  have hτ := hF.1
  have ha0 : 0 ≤ √(gaQInv (covQuad F) x) := Real.sqrt_nonneg _
  have hx' : 24 / 5 * τ * √(Sd_dualSq F x) ≤ σ := by
    rw [e]; nlinarith [mul_nonneg hτ ha0]
  obtain ⟨h, hmean, -, hnorm, hsq, h17, h18⟩ := lemma_1_2 hF hm hσ hlow x hx'
  rw [e] at hsq h17 h18
  refine ⟨h, hmean, ?_, hnorm, hsq, h17, h18⟩
  have e1 : 12 / 5 * (τ / σ * √(gaQInv (covQuad F) x)) =
      12 / 5 * √(gaQInv (covQuad F) x) * τ / σ := by ring
  rw [e1, le_div_iff₀ hσ]; nlinarith [mul_le_mul_of_nonneg_right (hnorm.trans hsq) hτ]

theorem L51_SP_small {τ σ : ℝ} {F : Measure (Vec d)} {x h : Vec d} (hs : L51_SP τ σ F x h)
    (hσ : 0 < σ) (hx : 5 * (τ * √(gaQInv (covQuad F) x)) ≤ σ) : enorm2 h * τ < 1 / 2 := by
  have : τ / σ * √(gaQInv (covQuad F) x) ≤ 1 / 5 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hσ]; linarith
  linarith [hs.2.1]

/-! ## Part (6) for both `l` -/

theorem L51_six_both {τ ε σ : ℝ} {F₁ F₂ : Measure (Vec d)} (hP : PairR d τ ε F₁ F₂)
    (hε : 0 ≤ ε) (hε2 : ε ^ 2 ≤ 1 / 2) (hσ : 0 < σ)
    (hlow₁ : ∀ u, σ ^ 2 * enorm2 u ^ 2 ≤ covQuad F₁ u)
    (hlow₂ : ∀ u, σ ^ 2 * enorm2 u ^ 2 ≤ covQuad F₂ u)
    {x₁ x₂ h₁ h₂ : Vec d} (hs₁ : L51_SP τ σ F₁ x₁ h₁) (hs₂ : L51_SP τ σ F₂ x₂ h₂) :
    let M := max (√(gaQInv (covQuad F₁) x₁)) (√(gaQInv (covQuad F₂) x₂))
    (σ * enorm2 (h₁ - h₂) ≤ √(covQuad F₁ (h₁ - h₂)) ∧
      √(covQuad F₁ (h₁ - h₂)) ≤
        √(gaQInv (covQuad F₁) (x₁ - x₂)) + 10 * M * (τ / σ * M + ε ^ 2)) ∧
    (σ * enorm2 (h₁ - h₂) ≤ √(covQuad F₂ (h₁ - h₂)) ∧
      √(covQuad F₂ (h₁ - h₂)) ≤
        √(gaQInv (covQuad F₂) (x₁ - x₂)) + 10 * M * (τ / σ * M + ε ^ 2)) := by
  intro M
  have hτ := hP.1.1
  set a₁ := √(gaQInv (covQuad F₁) x₁)
  set a₂ := √(gaQInv (covQuad F₂) x₂)
  have ha₁ : 0 ≤ a₁ := Real.sqrt_nonneg _
  have ha₂ : 0 ≤ a₂ := Real.sqrt_nonneg _
  have hM₁ : a₁ ≤ M := le_max_left _ _
  have hM₂ : a₂ ≤ M := le_max_right _ _
  have hts : 0 ≤ τ / σ := div_nonneg hτ hσ.le
  have hE₁ : 0 ≤ 72 / 25 * τ / σ * a₁ ^ 2 := by
    rw [mul_div_assoc]; positivity
  have hE₂ : 0 ≤ 72 / 25 * τ / σ * a₂ ^ 2 := by
    rw [mul_div_assoc]; positivity
  have sq₁ : a₁ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ ha₁ hM₁ 2
  have sq₂ : a₂ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ ha₂ hM₂ 2
  have hnum : ∀ {E E' R : ℝ}, E ≤ 72 / 25 * (τ / σ) * M ^ 2 → E' ≤ 72 / 25 * (τ / σ) * M ^ 2 →
      R ≤ 12 / 5 * M → E + 2 * E' + 4 * ε ^ 2 * R ≤ 10 * M * (τ / σ * M + ε ^ 2) := by
    intro E E' R h1 h2 h3
    have h0 : 0 ≤ τ / σ * M ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg ε), sq_nonneg ε, sq_nonneg M,
      mul_nonneg (sq_nonneg ε) (ha₁.trans hM₁)]
  have eE : ∀ a : ℝ, 72 / 25 * τ / σ * a ^ 2 = 72 / 25 * (τ / σ) * a ^ 2 := fun a => by ring
  have bE₁ : 72 / 25 * τ / σ * a₁ ^ 2 ≤ 72 / 25 * (τ / σ) * M ^ 2 := by
    rw [eE]; exact mul_le_mul_of_nonneg_left sq₁ (by positivity)
  have bE₂ : 72 / 25 * τ / σ * a₂ ^ 2 ≤ 72 / 25 * (τ / σ) * M ^ 2 := by
    rw [eE]; exact mul_le_mul_of_nonneg_left sq₂ (by positivity)
  constructor
  · obtain ⟨g1, g2⟩ := L51_six hP hε hε2 hσ hlow₁ x₁ x₂ h₁ h₂ hE₁ hE₂ hs₁.2.2.2.2.1
      hs₂.2.2.2.2.1 hs₂.2.2.2.1
    exact ⟨g1, g2.trans (by linarith [hnum bE₁ bE₂ (by linarith : 12 / 5 * a₂ ≤ 12 / 5 * M)])⟩
  · obtain ⟨g1, g2⟩ := L51_six (L51_pairR_symm hP) hε (by
      have := hε2; exact this) hσ hlow₂ x₂ x₁ h₂ h₁ hE₂ hE₁ hs₂.2.2.2.2.1
      hs₁.2.2.2.2.1 hs₁.2.2.2.1
    have ew : h₂ - h₁ = (-1 : ℝ) • (h₁ - h₂) := by rw [neg_one_smul, neg_sub]
    have ex : x₂ - x₁ = -(x₁ - x₂) := by rw [neg_sub]
    rw [ew, ClassC_covQuad_smul, ClassA_enorm2_smul] at g1
    rw [ew, ClassC_covQuad_smul] at g2
    rw [ex, GA_qinv_neg (LC_isPDQuad hP.2.1 hσ hlow₂)] at g2
    norm_num at g1 g2
    exact ⟨g1, g2.trans (by linarith [hnum bE₂ bE₁ (by linarith : 12 / 5 * a₁ ≤ 12 / 5 * M)])⟩

/-! ## Part (7) -/

/-- Part (7): `(F̄₁(h₁),F̄₂(h₂)) ∈ R_d(2τ, 20(ε + τσ⁻¹M + √(τσ⁻¹Λ₁)))`. -/
theorem L51_seven {τ ε σ : ℝ} {F₁ F₂ : Measure (Vec d)} (hP : PairR d τ ε F₁ F₂)
    (hε : 0 ≤ ε) (hε2 : ε ^ 2 ≤ 1 / 2) (hσ : 0 < σ)
    (hlow₁ : ∀ u, σ ^ 2 * enorm2 u ^ 2 ≤ covQuad F₁ u) {h₁ h₂ : Vec d} {M Λ : ℝ}
    (hM : 0 ≤ M) (hΛ : 0 ≤ Λ) (ht : τ / σ * M ≤ 1 / 5)
    (hh₁ : enorm2 h₁ * τ ≤ 12 / 5 * (τ / σ * M)) (hh₂ : enorm2 h₂ * τ ≤ 12 / 5 * (τ / σ * M))
    (h6 : √(covQuad F₁ (h₁ - h₂)) ≤ Λ + 10 * M * (τ / σ * M + ε ^ 2)) :
    PairR d (2 * τ) (20 * (ε + τ / σ * M + √(τ / σ * Λ))) (conj F₁ h₁) (conj F₂ h₂) := by
  have hτ := hP.1.1
  have hts : 0 ≤ τ / σ := div_nonneg hτ hσ.le
  set t := τ / σ * M with htdef
  have ht0 : 0 ≤ t := by positivity
  set w := h₁ - h₂
  have hQ1 := ClassA_covQuad_nonneg F₁ w
  have hQ2 := ClassA_covQuad_nonneg F₂ w
  have hD : σ * enorm2 w ≤ √(covQuad F₁ w + covQuad F₂ w) :=
    Real.le_sqrt_of_sq_le (by rw [mul_pow]; linarith [hlow₁ w])
  have hP7 := L14_P_sigma hP hε h₁ h₂ (by linarith) (by linarith) hσ hD
  have hcmp := (LC_pair_cov_le hP hε hε2 w).1
  have hsw : √(covQuad F₁ w + covQuad F₂ w) ≤ 2 * √(covQuad F₁ w) := by
    rw [← L51_sqrt_four]; exact Real.sqrt_le_sqrt hcmp
  have hε1 : ε ≤ 1 := by nlinarith
  set s := √(τ / σ * Λ) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = τ / σ * Λ := Real.sq_sqrt (by positivity)
  have hX : τ / σ * √(covQuad F₁ w + covQuad F₂ w) ≤ 2 * s ^ 2 + 20 * (t + ε) ^ 2 := by
    have h1 : τ / σ * √(covQuad F₁ w + covQuad F₂ w) ≤
        τ / σ * (2 * (Λ + 10 * M * (τ / σ * M + ε ^ 2))) :=
      mul_le_mul_of_nonneg_left (hsw.trans (by linarith)) hts
    have e : τ / σ * (2 * (Λ + 10 * M * (τ / σ * M + ε ^ 2))) =
        2 * (τ / σ * Λ) + 20 * (t * (t + ε ^ 2)) := by rw [htdef]; ring
    rw [e, ← hs2] at h1
    nlinarith [mul_le_mul_of_nonneg_left (by nlinarith : ε ^ 2 ≤ 2 * ε) ht0]
  have hY : √(τ / σ * √(covQuad F₁ w + covQuad F₂ w)) ≤ 2 * s + 5 * (t + ε) := by
    rw [show 2 * s + 5 * (t + ε) = √((2 * s + 5 * (t + ε)) ^ 2) by
      rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt (hX.trans (by nlinarith [mul_nonneg hs0 (add_nonneg ht0 hε)]))
  have hmax : max (enorm2 h₁ * τ) (enorm2 h₂ * τ) ≤ 12 / 5 * t := max_le hh₁ hh₂
  refine L14_pairR_mono_eps hP7 ?_ ?_
  · have := Real.sqrt_nonneg (τ / σ * √(covQuad F₁ w + covQuad F₂ w))
    have := le_max_left (enorm2 h₁ * τ) (enorm2 h₂ * τ)
    have := mul_nonneg (ClassA_enorm2_nonneg h₁) hτ
    linarith
  · linarith

/-- **Lemma 5.1 (1)–(7)** of Zaitsev (1996b): general covariances, common Rayleigh lower bound
`σ`, explicit constants (`c₂ = 1/5`, `c₃ : ε² ≤ 1/2`, `c₄ = 10`, `c₅ = 20`). -/
theorem L51_lemma_5_1_a {τ ε σ : ℝ} {F₁ F₂ : Measure (Vec d)} (hP : PairR d τ ε F₁ F₂)
    (hm₁ : HasMeanZero F₁) (hm₂ : HasMeanZero F₂) (hε : 0 ≤ ε) (hε2 : ε ^ 2 ≤ 1 / 2)
    (hσ : 0 < σ) (hlow₁ : ∀ u, σ ^ 2 * enorm2 u ^ 2 ≤ covQuad F₁ u)
    (hlow₂ : ∀ u, σ ^ 2 * enorm2 u ^ 2 ≤ covQuad F₂ u) (x₁ x₂ : Vec d)
    (hx₁ : 5 * (τ * √(gaQInv (covQuad F₁) x₁)) ≤ σ)
    (hx₂ : 5 * (τ * √(gaQInv (covQuad F₂) x₂)) ≤ σ) :
    let M := max (√(gaQInv (covQuad F₁) x₁)) (√(gaQInv (covQuad F₂) x₂))
    ∃ h₁ h₂ : Vec d, L51_SP τ σ F₁ x₁ h₁ ∧ L51_SP τ σ F₂ x₂ h₂ ∧
      enorm2 h₁ * τ < 1 / 2 ∧ enorm2 h₂ * τ < 1 / 2 ∧
      (σ * enorm2 (h₁ - h₂) ≤ √(covQuad F₁ (h₁ - h₂)) ∧
        √(covQuad F₁ (h₁ - h₂)) ≤
          √(gaQInv (covQuad F₁) (x₁ - x₂)) + 10 * M * (τ / σ * M + ε ^ 2)) ∧
      (σ * enorm2 (h₁ - h₂) ≤ √(covQuad F₂ (h₁ - h₂)) ∧
        √(covQuad F₂ (h₁ - h₂)) ≤
          √(gaQInv (covQuad F₂) (x₁ - x₂)) + 10 * M * (τ / σ * M + ε ^ 2)) ∧
      PairR d (2 * τ) (20 * (ε + τ / σ * M + √(τ / σ * √(gaQInv (covQuad F₁) (x₁ - x₂)))))
        (conj F₁ h₁) (conj F₂ h₂) := by
  intro M
  obtain ⟨h₁, hs₁⟩ := L51_SP_exists hP.1 hm₁ hσ hlow₁ x₁ hx₁
  obtain ⟨h₂, hs₂⟩ := L51_SP_exists hP.2.1 hm₂ hσ hlow₂ x₂ hx₂
  have h6 := L51_six_both hP hε hε2 hσ hlow₁ hlow₂ hs₁ hs₂
  have hτ := hP.1.1
  have hts : 0 ≤ τ / σ := div_nonneg hτ hσ.le
  have hM0 : 0 ≤ M := (Real.sqrt_nonneg _).trans (le_max_left _ _)
  have hb : ∀ a : ℝ, 5 * (τ * a) ≤ σ → τ / σ * a ≤ 1 / 5 := fun a ha => by
    rw [div_mul_eq_mul_div, div_le_iff₀ hσ]; linarith
  have ht : τ / σ * M ≤ 1 / 5 := by
    rcases max_choice (√(gaQInv (covQuad F₁) x₁)) (√(gaQInv (covQuad F₂) x₂)) with e | e <;>
      simp only [M, e] <;> [exact hb _ hx₁; exact hb _ hx₂]
  have hh₁ : enorm2 h₁ * τ ≤ 12 / 5 * (τ / σ * M) := hs₁.2.1.trans
    (by have := mul_le_mul_of_nonneg_left (le_max_left (√(gaQInv (covQuad F₁) x₁))
          (√(gaQInv (covQuad F₂) x₂))) hts; linarith)
  have hh₂ : enorm2 h₂ * τ ≤ 12 / 5 * (τ / σ * M) := hs₂.2.1.trans
    (by have := mul_le_mul_of_nonneg_left (le_max_right (√(gaQInv (covQuad F₁) x₁))
          (√(gaQInv (covQuad F₂) x₂))) hts; linarith)
  refine ⟨h₁, h₂, hs₁, hs₂, L51_SP_small hs₁ hσ hx₁, L51_SP_small hs₂ hσ hx₂, h6.1, h6.2, ?_⟩
  exact L51_seven hP hε hε2 hσ hlow₁ hM0 (Real.sqrt_nonneg _) ht hh₁ hh₂ h6.1.2

/-! ## Ingredients of part (10) -/

/-- The saddle point minimises `ψ(z) = log E e^{⟨z,ξ⟩} − ⟨z,x⟩` over the ball (convexity). -/
theorem L51_min {τ : ℝ} {F : Measure (Vec d)} (hF : ClassA d τ F) {x h z : Vec d}
    (hh : enorm2 h * τ < 1) (hz : enorm2 z * τ < 1)
    (hmean : ∀ u, ∫ y, dot u y ∂(conj F h) = dot u x) :
    Real.log (∫ y, Real.exp (dot h y) ∂F) - dot h x ≤
      Real.log (∫ y, Real.exp (dot z y) ∂F) - dot z x := by
  obtain ⟨hτ, hP, φ, hL, -⟩ := hF
  set w := z - h with hw
  have hseg : ∀ s ∈ Set.Icc (0:ℝ) 1, enorm2 (h + s • w) * τ < 1 :=
    fun s hs => Sd_ball_convex hτ hh hz hs
  have hdl : ∀ s : ℝ, dot (h + s • w) x = dot h x + s * dot w x := fun s => by
    rw [ClassA_dot_add_left, ClassA_dot_smul]
  set f : ℝ → ℝ := fun s => (φ (ofReal (h + s • w))).re - dot (h + s • w) x with hf
  set g : ℝ → ℝ := fun s => (iteratedFDeriv ℂ 1 φ (ofReal (h + s • w)) ![ofReal w]).re with hg
  have hgv : ∀ s ∈ Set.Icc (0:ℝ) 1, g s = ∫ y, dot w y ∂(conj F (h + s • w)) := fun s hs => by
    simp only [hg]; rw [(ClassA_d12 hL (h + s • w) w (hseg s hs)).1, Complex.ofReal_re]
  have hfd : ∀ s ∈ Set.Icc (0:ℝ) 1, HasDerivAt f (g s - dot w x) s := fun s hs => by
    have h1 := Sd_hasDeriv_re hL h w s (hseg s hs)
    have h2 : HasDerivAt (fun t : ℝ => dot (h + t • w) x) (dot w x) s := by
      simp_rw [hdl]; simpa using ((hasDerivAt_id s).mul_const (dot w x)).const_add (dot h x)
    rw [hgv s hs]; exact h1.sub h2
  have hgd : ∀ s ∈ Set.Icc (0:ℝ) 1, HasDerivAt g (covQuad (conj F (h + s • w)) w) s :=
    fun s hs => Sd_hasDeriv_mean hL h w s (hseg s hs)
  have hg0 : g 0 = dot w x := by
    rw [hgv 0 ⟨le_rfl, zero_le_one⟩, zero_smul, add_zero, hmean]
  -- `g` is nondecreasing on `[0,1]`
  have hgmono : ∀ c ∈ Set.Ioo (0:ℝ) 1, g 0 ≤ g c := fun c hc => by
    obtain ⟨c', hc', hcd⟩ := exists_hasDerivAt_eq_slope g
      (fun s => covQuad (conj F (h + s • w)) w) hc.1
      (fun s hs => (hgd s ⟨hs.1, hs.2.trans hc.2.le⟩).continuousAt.continuousWithinAt)
      (fun s hs => hgd s ⟨hs.1.le, hs.2.le.trans hc.2.le⟩)
    have hq := ClassA_covQuad_nonneg (conj F (h + c' • w)) w
    rw [hcd, le_div_iff₀ (by linarith [hc.1])] at hq
    linarith
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope f (fun s => g s - dot w x) zero_lt_one
    (fun s hs => (hfd s hs).continuousAt.continuousWithinAt)
    (fun s hs => hfd s (Set.Ioo_subset_Icc_self hs))
  have h01 : f 0 ≤ f 1 := by
    have := hgmono c hc
    rw [sub_zero, div_one] at hcd
    linarith
  have f0 : f 0 = Real.log (∫ y, Real.exp (dot h y) ∂F) - dot h x := by
    simp only [hf, zero_smul, add_zero]; rw [Sd_re_phi hL h hh]
  have f1 : f 1 = Real.log (∫ y, Real.exp (dot z y) ∂F) - dot z x := by
    simp only [hf, one_smul, hw, add_sub_cancel]; rw [Sd_re_phi hL z hz]
  rw [← f0, ← f1]; exact h01

/-- numerics of the annulus tail: `3^d e^{−σ''²r²/4} ≤ 240 (τd/σ)²`. -/
theorem L51_num_tail {τ σ : ℝ} (hd : 0 < d) (hτ : 0 < τ) (hσ : 0 < σ)
    (hsmall : 400 * (τ * d * √d) ≤ σ) :
    (3 : ℝ) ^ d * Real.exp (-((σ * √(27 / 50)) ^ 2 * (1 / (4 * τ * d)) ^ 2) / 4) ≤
      240 * (τ * d / σ) ^ 2 := by
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  set q := τ * d / σ with hq
  have hq0 : 0 < q := by positivity
  set Z := (σ * √(27 / 50)) ^ 2 * (1 / (4 * τ * d)) ^ 2 / 4 with hZ
  have hZq : Z * q ^ 2 = 27 / 3200 := by
    rw [hZ, hq, mul_pow, Real.sq_sqrt (by norm_num)]
    field_simp; ring
  have hsq : 160000 * (τ ^ 2 * d ^ 2 * d) ≤ σ ^ 2 := by
    have h0 : 0 ≤ 400 * (τ * d * √d) := by positivity
    have := pow_le_pow_left₀ h0 hsmall 2
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hdpos.le] at this; linarith
  have hdq : 160000 * d * q ^ 2 ≤ 1 := by
    rw [hq, div_pow, mul_div_assoc', div_le_one (by positivity)]; nlinarith
  have hZd : 4 * d ≤ Z := by
    by_contra hc; push Not at hc
    nlinarith [mul_lt_mul_of_pos_right hc (by positivity : 0 < q ^ 2)]
  have h3 : (3 : ℝ) ^ d ≤ Real.exp (2 * d) := by
    rw [show (2 : ℝ) * d = d * 2 by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (2 : ℝ)]) d
  have hW : Real.exp (-(Z / 2)) * (Z / 2) ≤ 1 := by
    have := Real.add_one_le_exp (Z / 2)
    have e : Real.exp (-(Z / 2)) * Real.exp (Z / 2) = 1 := by
      rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (-(Z / 2))]
  have hneg : -(Z) = -((σ * √(27 / 50)) ^ 2 * (1 / (4 * τ * d)) ^ 2) / 4 := by
    rw [hZ]; ring
  rw [← hneg]
  have h4 : Real.exp (2 * d) * Real.exp (-Z) ≤ Real.exp (-(Z / 2)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have h5 : Real.exp (-(Z / 2)) * (27 / 6400) ≤ q ^ 2 := by
    have : Real.exp (-(Z / 2)) * (Z / 2) * q ^ 2 ≤ q ^ 2 := by nlinarith [sq_nonneg q]
    nlinarith
  have := Real.exp_pos (-Z)
  nlinarith [mul_le_mul_of_nonneg_right h3 this.le]

/-- Tails of the tilted law `F̄(h)` on the region `{‖t‖(2τ)d ≥ 1/2}` needed by Lemma 3.1
(`κ = 1/2`).  `A*(τ,2,2)` only covers `{‖t‖(2τ)d ≥ 1}` after tilting (G3); the annulus
`1/2 ≤ ‖t‖(2τ)d < 1` is handled by (1.11) and the Gaussian tail. -/
theorem L51_tail {τ σ : ℝ} {F : Measure (Vec d)} (hF : AF_Astar d τ 2 2 σ F) (hd : 0 < d)
    (hτ : 0 < τ) (hsmall : 400 * (τ * d * √d) ≤ σ) (h : Vec d)
    (hh : enorm2 h * τ ≤ 1 / 10) (hdh : d * (enorm2 h * τ) ≤ 1) :
    Integrable (charFunV (conj F h)) ∧
    (∀ t, (9 / 10 * σ) ^ 2 * enorm2 t ^ 2 ≤ covQuad (conj F h) t) ∧
    ((2 * Real.pi) ^ d)⁻¹ * ∫ t in LC_T2 d (2 * τ) (1 / 2), ‖charFunV (conj F h) t‖ ≤
      250 * (τ * d / σ) ^ 2 * gaNorm (covQuad (conj F h)) := by
  have hC := AF_conj hF (by norm_num) h (by linarith) hdh
  have e2 : (2 : ℝ) / 2 = 1 := by norm_num
  rw [e2] at hC
  obtain ⟨hA', hσ', hlow', hb'⟩ := hC
  obtain ⟨hA, hσ, hlow, -⟩ := hF
  set F' := conj F h with hF'
  set σ' := √(1 - enorm2 h * τ) * σ with hσ'def
  have : IsProbabilityMeasure F' := hA'.2.1
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hσ'ge : 9 / 10 * σ ≤ σ' := by
    have : 9 / 10 ≤ √(1 - enorm2 h * τ) := Real.le_sqrt_of_sq_le (by nlinarith)
    rw [hσ'def]; nlinarith
  have hlow0 : ∀ t, (9 / 10 * σ) ^ 2 * enorm2 t ^ 2 ≤ covQuad F' t := fun t => by
    have := pow_le_pow_left₀ (by positivity) hσ'ge 2
    nlinarith [hlow' t, sq_nonneg (enorm2 t)]
  have hreg : AF_region d (2 * τ) 1 = LC_T2 d (2 * τ) 1 := by
    ext t; simp only [AF_region, LC_T2, Set.mem_ofPred_eq, one_mul]
  obtain ⟨b1, -⟩ := hb' 0 (by simp [enorm2]) 0
  rw [ClassA_conj_zero, hreg] at b1
  have hQ'PD : IsPDQuad (covQuad F') := LC_isPDQuad hA' hσ' hlow'
  have hmeas : AEStronglyMeasurable (charFunV F') := (L41_charFunV_cont F').aestronglyMeasurable
  have hi : Integrable (charFunV F') :=
    LC_integrable_of_tail (by positivity) hd hmeas (fun t _ => L41_norm_charFunV_le F' t)
      (b1.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨hi, hlow0, ?_⟩
  set G' := gaNorm (covQuad F') with hG'
  have hG'0 : 0 ≤ G' := GA_gaNorm_nonneg _
  set q := τ * d / σ with hq
  -- the outer region
  have hX1 : (2 * τ) ^ 2 * (d : ℝ) ^ 2 / σ' ^ 2 * G' ≤ 5 * q ^ 2 * G' := by
    refine mul_le_mul_of_nonneg_right ?_ hG'0
    have h1 : (2 * τ) ^ 2 * (d : ℝ) ^ 2 / σ' ^ 2 ≤ (2 * τ) ^ 2 * (d : ℝ) ^ 2 / (9 / 10 * σ) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by positivity) hσ'ge 2)
    have e : (2 * τ) ^ 2 * (d : ℝ) ^ 2 / (9 / 10 * σ) ^ 2 = 400 / 81 * q ^ 2 := by
      rw [hq]; field_simp; ring
    rw [e] at h1
    nlinarith [sq_nonneg q]
  -- the annulus
  set r := 1 / (4 * τ * d) with hr
  have hr0 : 0 ≤ r := by positivity
  set S := {t : Vec d | r ≤ enorm2 t} with hS
  have hSm : MeasurableSet S := measurableSet_le measurable_const GA_enorm2_continuous.measurable
  set S1 := LC_T2 d (2 * τ) 1
  have hS1m : MeasurableSet S1 := LC_T2_meas _ _
  set Q'' : Vec d → ℝ := fun t => 2 / 3 * covQuad F' t with hQ''
  have hhom'' : ∀ (a : ℝ) t, Q'' (a • t) = a ^ 2 * Q'' t := fun a t => by
    simp only [hQ'']; rw [GA_isPDQuad_hom hQ'PD]; ring
  have hint'' : Integrable fun t => Real.exp (-Q'' t / 2) :=
    GA_integrable_smul (GA_isPDQuad_hom hQ'PD) (GA_integrable hQ'PD) (c := 2 / 3) (by norm_num)
  have hlow'' : ∀ t, (σ * √(27 / 50)) ^ 2 * enorm2 t ^ 2 ≤ Q'' t := fun t => by
    simp only [hQ'']
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    nlinarith [hlow0 t, sq_nonneg (enorm2 t), sq_nonneg σ]
  have hgt := GA_tail_gen hhom'' hint'' hlow'' hr0
  have hscale : gaNorm Q'' ≤ (3 / 2) ^ d * G' := by
    refine LC_gaNorm_scale_le (GA_isPDQuad_hom hQ'PD) (by norm_num) (by positivity) ?_
    rw [← pow_mul, mul_comm d 2, pow_mul, ← mul_pow]
    exact one_le_pow₀ (by norm_num)
  have hnum := L51_num_tail hd hτ hσ hsmall
  have hs2 : √2 * (3 / 2) ≤ 3 := by
    have : √2 ≤ 2 := by
      rw [show (2 : ℝ) = √(2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  have hX2 : ((2 * Real.pi) ^ d)⁻¹ * ∫ t in S, Real.exp (-Q'' t / 2) ≤ 240 * q ^ 2 * G' := by
    refine hgt.trans ?_
    set E := Real.exp (-((σ * √(27 / 50)) ^ 2 * r ^ 2) / 4)
    have hE0 : 0 ≤ E := (Real.exp_pos _).le
    calc √2 ^ d * E * gaNorm Q'' ≤ √2 ^ d * E * ((3 / 2) ^ d * G') :=
          mul_le_mul_of_nonneg_left hscale (by positivity)
      _ = (√2 * (3 / 2)) ^ d * E * G' := by rw [mul_pow]; ring
      _ ≤ 3 ^ d * E * G' := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) hs2 d) hE0) hG'0
      _ ≤ 240 * q ^ 2 * G' := mul_le_mul_of_nonneg_right hnum hG'0
  -- lintegral bound
  have hpt : ∀ t ∈ S \ S1, ‖charFunV F' t‖ₑ ≤ ENNReal.ofReal (Real.exp (-Q'' t / 2)) := by
    rintro t ⟨-, ht1⟩
    simp only [S1, LC_T2, Set.mem_setOf_eq, not_le] at ht1
    have hn0 : 0 ≤ enorm2 t * (2 * τ) := mul_nonneg (ClassA_enorm2_nonneg t) (by positivity)
    have ht2 : enorm2 t * (2 * τ) < 1 := by nlinarith
    have hb := LC_norm_charFun_le hA' t ht2
    rw [← ofReal_norm_eq_enorm]
    refine ENNReal.ofReal_le_ofReal (hb.trans (Real.exp_le_exp.mpr ?_))
    simp only [hQ'']
    nlinarith [ClassA_covQuad_nonneg F' t]
  have hsub : LC_T2 d (2 * τ) (1 / 2) ⊆ S1 ∪ (S \ S1) := by
    intro t ht
    by_cases h1 : t ∈ S1
    · exact Or.inl h1
    · refine Or.inr ⟨?_, h1⟩
      simp only [LC_T2, Set.mem_setOf_eq] at ht
      simp only [hS, hr, Set.mem_setOf_eq]
      rw [div_le_iff₀ (by positivity)]; linarith
  have hL2 : ∫⁻ t in S \ S1, ‖charFunV F' t‖ₑ ≤
      ENNReal.ofReal (∫ t in S, Real.exp (-Q'' t / 2)) := by
    refine (setLIntegral_mono' (hSm.diff hS1m) hpt).trans ?_
    refine (lintegral_mono_set Set.sdiff_subset).trans (le_of_eq ?_)
    exact (ofReal_integral_eq_lintegral_ofReal hint''.integrableOn
      (ae_of_all _ fun _ => (Real.exp_pos _).le)).symm
  have hpi : (0 : ℝ) < (2 * Real.pi) ^ d := by positivity
  have hX2' : ∫ t in S, Real.exp (-Q'' t / 2) ≤ (2 * Real.pi) ^ d * (240 * q ^ 2 * G') := by
    rwa [inv_mul_le_iff₀ hpi] at hX2
  have hlin : ∫⁻ t in LC_T2 d (2 * τ) (1 / 2), ‖charFunV F' t‖ₑ ≤
      ENNReal.ofReal ((2 * Real.pi) ^ d * (250 * q ^ 2 * G')) := by
    refine (lintegral_mono_set hsub).trans ((lintegral_union_le _ _ _).trans ?_)
    refine (add_le_add b1 (hL2.trans (ENNReal.ofReal_le_ofReal hX2'))).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_le_mul_of_nonneg_left hX1 hpi.le
    nlinarith [mul_nonneg hpi.le (mul_nonneg (sq_nonneg q) hG'0)]
  exact LC_tail_of_lintegral (by positivity) hmeas hlin

/-- arithmetic for the `ψ`-comparison (41)–(42). -/
theorem L51_psi_num {ε T a m s Qs : ℝ} (hε : 0 ≤ ε) (hT : 0 ≤ T) (ha : 0 ≤ a) (ham : a ≤ 2 * m)
    (hs0 : 0 ≤ s) (hs : s ≤ 12 / 5 * (T * a)) (hQ0 : 0 ≤ Qs) (hQ : Qs ≤ 4 * (12 / 5 * a) ^ 2) :
    (ε + s) ^ 2 / 2 * Qs ≤ 1100 * (ε * m + T * m ^ 2) ^ 2 := by
  have hm : 0 ≤ m := by linarith
  have h1 : (ε + s) ^ 2 ≤ (ε + 12 / 5 * (T * a)) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h2 : (ε + s) ^ 2 / 2 * Qs ≤ (ε + 12 / 5 * (T * a)) ^ 2 / 2 * (4 * (12 / 5 * a) ^ 2) :=
    mul_le_mul (by linarith) hQ hQ0 (by positivity)
  set X := ε * a + 12 / 5 * (T * a ^ 2)
  have e : (ε + 12 / 5 * (T * a)) ^ 2 / 2 * (4 * (12 / 5 * a) ^ 2) = 288 / 25 * X ^ 2 := by ring
  have hX0 : 0 ≤ X := by positivity
  have hX : X ≤ 48 / 5 * (ε * m + T * m ^ 2) := by
    have h3 : ε * a ≤ ε * (2 * m) := mul_le_mul_of_nonneg_left ham hε
    have h4 : a ^ 2 ≤ (2 * m) ^ 2 := pow_le_pow_left₀ ha ham 2
    have h5 : T * a ^ 2 ≤ T * (2 * m) ^ 2 := mul_le_mul_of_nonneg_left h4 hT
    nlinarith [mul_nonneg hε hm, mul_nonneg hT (sq_nonneg m)]
  have h6 : X ^ 2 ≤ (48 / 5 * (ε * m + T * m ^ 2)) ^ 2 := pow_le_pow_left₀ hX0 hX 2
  nlinarith [sq_nonneg (ε * m + T * m ^ 2)]

/-- final arithmetic of part (10). -/
theorem L51_final {ε T dd m M q sd η et LP Ψ : ℝ} (hε : 0 ≤ ε) (hT : 0 ≤ T) (hd : 0 < dd)
    (hm0 : 0 ≤ m) (hsd0 : 0 ≤ sd) (hsd2 : sd ^ 2 = dd) (hMm : M ≤ 2 * m) (ht0 : 0 ≤ T * M)
    (hqT : q = T * dd) (hη : η = 7 / 6 * (1700 * (dd * et ^ 2) + 8650 * q ^ 2))
    (hdet : dd * et ^ 2 ≤ 800 * (dd * ε ^ 2 + dd * (T * M) ^ 2)) (hLP : LP ≤ 4 * η)
    (hΨ : Ψ ≤ 1100 * (ε * m + T * m ^ 2) ^ 2) :
    LP + Ψ ≤ 13000000 * (ε * (sd + m) + T * (dd + m ^ 2)) ^ 2 := by
  set S := ε * (sd + m) + T * (dd + m ^ 2) with hS
  have n1 := mul_nonneg hε hm0
  have n2 := mul_nonneg hT hd.le
  have n3 := mul_nonneg hT (sq_nonneg m)
  have n4 := mul_nonneg hε hsd0
  have hc1 : ε * sd ≤ S := by rw [hS]; nlinarith
  have hc2 : ε * m + T * m ^ 2 ≤ S := by rw [hS]; nlinarith
  have hc3 : q ≤ S := by rw [hqT, hS]; nlinarith
  have h0 : T * (dd + m ^ 2) ≤ S := by rw [hS]; nlinarith
  have hS1 : dd * ε ^ 2 ≤ S ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hc1 2
    rw [mul_pow, hsd2] at this; linarith
  have hS2 : (ε * m + T * m ^ 2) ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (by positivity) hc2 2
  have hS3 : q ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (by rw [hqT]; positivity) hc3 2
  have hc4 : 4 * (dd * (T * m) ^ 2) ≤ S ^ 2 := by
    have h1 : (T * (dd + m ^ 2)) ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (by positivity) h0 2
    have h2 : 4 * (dd * m ^ 2) ≤ (dd + m ^ 2) ^ 2 := by nlinarith [sq_nonneg (dd - m ^ 2)]
    have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg T)
    nlinarith
  have hS4 : dd * (T * M) ^ 2 ≤ S ^ 2 := by
    have h1 : (T * M) ^ 2 ≤ (T * (2 * m)) ^ 2 :=
      pow_le_pow_left₀ ht0 (mul_le_mul_of_nonneg_left hMm hT) 2
    have h2 := mul_le_mul_of_nonneg_left h1 hd.le
    nlinarith
  have hdet' : dd * et ^ 2 ≤ 1600 * S ^ 2 := by linarith
  have h4η : 4 * η ≤ 14 / 3 * (1700 * (1600 * S ^ 2) + 8650 * S ^ 2) := by
    rw [hη]; linarith
  nlinarith [sq_nonneg S]

set_option maxHeartbeats 4000000 in
/-- **Lemma 5.1 (10)** of Zaitsev (1996b), general covariances, explicit constants.
`(F₁,F₂) ∈ R_d(τ,ε)`, `F_k ∈ A*_d(τ,2,2)` with a common Rayleigh lower bound `σ`,
`E ξ_k = 0`, `a_k = ‖D_k^{-1/2}x‖`, `m = min_k a_k`. If `400 τ d^{3/2} ≤ σ`,
`4000 d τ a_k ≤ σ` (`c₆ = 1/4000`) and `4000 ε √d ≤ 1` (`c₇ = 1/4000`), then `p_k(x) > 0` and
`|log p₁(x) − log p₂(x)| ≤ 1.3·10⁷ (ε(√d + m) + τσ⁻¹(d + m²))²` (`c₈ = 1.3·10⁷`). -/
theorem L51_lemma_5_1_10 {τ ε σ : ℝ} {F₁ F₂ : Measure (Vec d)} (hP : PairR d τ ε F₁ F₂)
    (hA₁ : AF_Astar d τ 2 2 σ F₁) (hA₂ : AF_Astar d τ 2 2 σ F₂)
    (hm₁ : HasMeanZero F₁) (hm₂ : HasMeanZero F₂) (hd : 0 < d) (hτ : 0 < τ) (hε : 0 ≤ ε)
    (hε7 : 4000 * (ε * √d) ≤ 1) (hsmall : 400 * (τ * d * √d) ≤ σ) (x : Vec d)
    (hx₁ : 4000 * d * (τ * √(gaQInv (covQuad F₁) x)) ≤ σ)
    (hx₂ : 4000 * d * (τ * √(gaQInv (covQuad F₂) x)) ≤ σ)
    {p₁ p₂ : Vec d → ℝ} (hp₁ : IsContDensity F₁ p₁) (hp₂ : IsContDensity F₂ p₂) :
    0 < p₁ x ∧ 0 < p₂ x ∧
    |Real.log (p₁ x) - Real.log (p₂ x)| ≤ 13000000 *
      (ε * (√d + min (√(gaQInv (covQuad F₁) x)) (√(gaQInv (covQuad F₂) x))) +
        τ / σ * (d + min (√(gaQInv (covQuad F₁) x)) (√(gaQInv (covQuad F₂) x)) ^ 2)) ^ 2 := by
  have hσ : 0 < σ := hA₁.2.1
  have hlow₁ := hA₁.2.2.1
  have hlow₂ := hA₂.2.2.1
  have hC₁ := hP.1
  have hC₂ := hP.2.1
  have := hC₁.2.1
  have := hC₂.2.1
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hsd : 1 ≤ √(d : ℝ) := Real.one_le_sqrt.mpr hd1
  have hsd2 : √(d : ℝ) ^ 2 = d := Real.sq_sqrt hdpos.le
  have hts : 0 ≤ τ / σ := div_nonneg hτ.le hσ.le
  set a₁ := √(gaQInv (covQuad F₁) x) with ha₁def
  set a₂ := √(gaQInv (covQuad F₂) x) with ha₂def
  have ha₁ : 0 ≤ a₁ := Real.sqrt_nonneg _
  have ha₂ : 0 ≤ a₂ := Real.sqrt_nonneg _
  set m := min a₁ a₂ with hmdef
  set M := max a₁ a₂ with hMdef
  set T := τ / σ with hT
  -- smallness bookkeeping
  have hεs : ε ≤ 1 / 4000 := by nlinarith
  have hdε : d * ε ^ 2 ≤ 1 / 16000000 := by
    have h0 : 0 ≤ 4000 * (ε * √d) := by positivity
    have := pow_le_pow_left₀ h0 hε7 2
    rw [mul_pow, mul_pow, hsd2] at this; nlinarith
  have hTa : ∀ a : ℝ, 0 ≤ a → 4000 * d * (τ * a) ≤ σ → d * (T * a) ≤ 1 / 4000 := by
    intro a ha h
    rw [hT, div_mul_eq_mul_div, mul_div_assoc', div_le_iff₀ hσ]; linarith
  have hTa₁ := hTa a₁ ha₁ hx₁
  have hTa₂ := hTa a₂ ha₂ hx₂
  have hdt : d * (T * M) ≤ 1 / 4000 := by
    rcases max_choice a₁ a₂ with e | e <;> rw [hMdef, e] <;> assumption
  have hM0 : 0 ≤ M := ha₁.trans (le_max_left _ _)
  have ht0 : 0 ≤ T * M := mul_nonneg hts hM0
  have htle : T * M ≤ 1 / 4000 := by nlinarith
  have hdt2 : d * (T * M) ^ 2 ≤ 1 / 16000000 := by nlinarith
  have h5 : ∀ a : ℝ, 0 ≤ a → 4000 * d * (τ * a) ≤ σ → 5 * (τ * a) ≤ σ := fun a ha h => by
    nlinarith [mul_nonneg hτ.le ha]
  have hε2 : ε ^ 2 ≤ 1 / 2 := by nlinarith
  -- parts (1)–(7) at `x₁ = x₂ = x`
  obtain ⟨h₁, h₂, hs₁, hs₂, hlt₁, hlt₂, -, -, hpair⟩ :=
    L51_lemma_5_1_a hP hm₁ hm₂ hε hε2 hσ hlow₁ hlow₂ x x (h5 a₁ ha₁ hx₁) (h5 a₂ ha₂ hx₂)
  rw [sub_self, L41_qinv_zero (AF_isPDQuad hA₁), Real.sqrt_zero, mul_zero, Real.sqrt_zero,
    add_zero] at hpair
  set et := 20 * (ε + T * M) with het
  have het0 : 0 ≤ et := by positivity
  have het2 : et ^ 2 ≤ 1 / 2 := by nlinarith
  have hdet : d * et ^ 2 ≤ 800 * (d * ε ^ 2 + d * (T * M) ^ 2) := by
    rw [het]; nlinarith [sq_nonneg (ε - T * M), mul_nonneg hdpos.le (sq_nonneg (ε - T * M))]
  -- tilt sizes
  have hsk : ∀ {F : Measure (Vec d)} {h : Vec d} {a : ℝ}, L51_SP τ σ F x h → a = √(gaQInv (covQuad F) x) →
      0 ≤ a → d * (T * a) ≤ 1 / 4000 → enorm2 h * τ ≤ 1 / 10 ∧ d * (enorm2 h * τ) ≤ 1 := by
    intro F h a hs ha ha0 hda
    have h1 := hs.2.1
    rw [← ha] at h1
    have h0 := mul_nonneg (ClassA_enorm2_nonneg h) hτ.le
    constructor
    · nlinarith [mul_nonneg hts ha0]
    · nlinarith [mul_le_mul_of_nonneg_left h1 hdpos.le]
  obtain ⟨hs₁a, hs₁b⟩ := hsk hs₁ ha₁def ha₁ hTa₁
  obtain ⟨hs₂a, hs₂b⟩ := hsk hs₂ ha₂def ha₂ hTa₂
  have hmean : ∀ {F : Measure (Vec d)} {h : Vec d}, L51_SP τ σ F x h → meanV (conj F h) = x := by
    intro F h hs; funext i
    have := hs.1 (Pi.single i 1)
    simpa [dot, Pi.single_apply, meanV] using this
  have hsm200 : 200 * (τ * d * √d) ≤ σ := by
    have := mul_nonneg (mul_nonneg hτ.le hdpos.le) (Real.sqrt_nonneg (d : ℝ))
    linarith
  -- tilted densities
  have hZ₁ : 0 < ∫ y, Real.exp (dot h₁ y) ∂F₁ := by
    obtain ⟨-, -, φ, hL, -⟩ := hC₁
    exact integral_exp_pos (ClassA_int_exp hL h₁ (by linarith))
  have hZ₂ : 0 < ∫ y, Real.exp (dot h₂ y) ∂F₂ := by
    obtain ⟨-, -, φ, hL, -⟩ := hC₂
    exact integral_exp_pos (ClassA_int_exp hL h₂ (by linarith))
  set Z₁ := ∫ y, Real.exp (dot h₁ y) ∂F₁ with hZ₁def
  set Z₂ := ∫ y, Real.exp (dot h₂ y) ∂F₂ with hZ₂def
  have hq₁ := FB_conj_density hp₁ h₁
  have hq₂ := FB_conj_density hp₂ h₂
  rw [← hZ₁def] at hq₁
  rw [← hZ₂def] at hq₂
  set P₁ : Vec d → ℝ := fun y => Real.exp (dot h₁ y) * p₁ y / Z₁ with hP₁
  set P₂ : Vec d → ℝ := fun y => Real.exp (dot h₂ y) * p₂ y / Z₂ with hP₂
  obtain ⟨hG₁, ht₁, -⟩ := L41_tilt hA₁ hd hτ hsm200 h₁ x hs₁a hs₁b (hmean hs₁) hq₁
  obtain ⟨hG₂, ht₂, -⟩ := L41_tilt hA₂ hd hτ hsm200 h₂ x hs₂a hs₂b (hmean hs₂) hq₂
  set G₁ := gaNorm (covQuad (conj F₁ h₁))
  set G₂ := gaNorm (covQuad (conj F₂ h₂))
  set x0 := τ * d * √d / σ with hx0
  have hx0le : x0 ≤ 1 / 400 := by rw [hx0, div_le_iff₀ hσ]; linarith
  have hx00 : 0 ≤ x0 := by positivity
  have hP₁lo : 6 / 7 * G₁ ≤ P₁ x := by
    have := (abs_le.1 ht₁).1; nlinarith [mul_le_mul_of_nonneg_right hx0le hG₁.le]
  have hP₂lo : 6 / 7 * G₂ ≤ P₂ x := by
    have := (abs_le.1 ht₂).1; nlinarith [mul_le_mul_of_nonneg_right hx0le hG₂.le]
  have hP₁pos : 0 < P₁ x := by linarith
  have hP₂pos : 0 < P₂ x := by linarith
  have hpos : ∀ {p : Vec d → ℝ} {c Z : ℝ}, 0 < Z → 0 < Real.exp c * p x / Z → 0 < p x :=
    fun {p c Z} hZ h => by
      have := (div_pos_iff_of_pos_right hZ).1 h
      exact pos_of_mul_pos_right this (Real.exp_pos c).le
  have hpx₁ : 0 < p₁ x := hpos hZ₁ hP₁pos
  have hpx₂ : 0 < p₂ x := hpos hZ₂ hP₂pos
  refine ⟨hpx₁, hpx₂, ?_⟩
  -- Lemma 3.1 for the tilted pair
  obtain ⟨hi₁, hl₁, hb₁⟩ := L51_tail hA₁ hd hτ hsmall h₁ hs₁a hs₁b
  obtain ⟨hi₂, hl₂, hb₂⟩ := L51_tail hA₂ hd hτ hsmall h₂ hs₂a hs₂b
  have hmm : ∀ u, ∫ y, dot u y ∂(conj F₁ h₁) = ∫ y, dot u y ∂(conj F₂ h₂) := fun u => by
    rw [hs₁.1 u, hs₂.1 u]
  have h31 := LC_lemma_3_1 hpair hd het0 het2 (by positivity : (0:ℝ) < 9 / 10 * σ)
    (by norm_num : (1 / 2 : ℝ) ≤ 1 / 2) hmm hl₁ hl₂ hi₁ hi₂ hb₁ hb₂ hq₁ hq₂ x
  set q := τ * d / σ with hq
  have hq2 : 160000 * d * q ^ 2 ≤ 1 := by
    have h0 : 0 ≤ 400 * (τ * d * √d) := by positivity
    have := pow_le_pow_left₀ h0 hsmall 2
    rw [mul_pow, mul_pow, mul_pow, hsd2] at this
    rw [hq, div_pow, mul_div_assoc', div_le_one (by positivity)]; nlinarith
  have hq2' : q ^ 2 ≤ 1 / 160000 := by nlinarith [sq_nonneg q]
  have e31 : 1700 * d * (et ^ 2 + d * (2 * τ) ^ 2 / (9 / 10 * σ) ^ 2) =
      1700 * (d * et ^ 2) + 680000 / 81 * q ^ 2 := by rw [hq]; field_simp; ring
  rw [e31] at h31
  set η := 7 / 6 * (1700 * (d * et ^ 2) + 8650 * q ^ 2) with hη
  have hdet0 : 0 ≤ d * et ^ 2 := by positivity
  have hηle : η ≤ 1 / 2 := by rw [hη]; nlinarith
  have hΔ : |P₁ x - P₂ x| ≤ η * (P₁ x + P₂ x) := by
    refine h31.trans ?_
    have hG : G₁ + G₂ ≤ 7 / 6 * (P₁ x + P₂ x) := by linarith
    have hK0 : 0 ≤ 1700 * (d * et ^ 2) + 8650 * q ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left hG hK0
    have hq0 := sq_nonneg q
    rw [hη]
    nlinarith [mul_nonneg hq0 hG₁.le, mul_nonneg hq0 hG₂.le, mul_nonneg hdet0 hG₁.le,
      mul_nonneg hdet0 hG₂.le]
  have hlogP := L51_log_ratio hP₁pos hP₂pos hηle hΔ
  -- the log decomposition
  have hdec : ∀ {p : Vec d → ℝ} {c Z : ℝ}, 0 < Z → 0 < p x →
      Real.log (p x) = Real.log (Real.exp c * p x / Z) + (Real.log Z - c) := fun {p c Z} hZ hp => by
    rw [Real.log_div (by positivity) hZ.ne', Real.log_mul (Real.exp_pos c).ne' hp.ne',
      Real.log_exp]; ring
  have hd₁ : Real.log (p₁ x) = Real.log (P₁ x) + (Real.log Z₁ - dot h₁ x) := hdec hZ₁ hpx₁
  have hd₂ : Real.log (p₂ x) = Real.log (P₂ x) + (Real.log Z₂ - dot h₂ x) := hdec hZ₂ hpx₂
  -- comparability `a_k ≤ 2 m`
  have hcmp := LC_pair_cov_le hP hε hε2
  have hQ12 : ∀ u, covQuad F₂ u ≤ 4 * covQuad F₁ u := fun u => by
    linarith [(hcmp u).1, ClassA_covQuad_nonneg F₁ u]
  have hQ21 : ∀ u, covQuad F₁ u ≤ 4 * covQuad F₂ u := fun u => by
    linarith [(hcmp u).2, ClassA_covQuad_nonneg F₂ u]
  have ha12 : a₁ ≤ 2 * a₂ := by
    rw [ha₁def, ha₂def, ← L51_sqrt_four]
    exact Real.sqrt_le_sqrt (L51_qinv_cmp hσ hlow₂ hQ12 x)
  have ha21 : a₂ ≤ 2 * a₁ := by
    rw [ha₁def, ha₂def, ← L51_sqrt_four]
    exact Real.sqrt_le_sqrt (L51_qinv_cmp hσ hlow₁ hQ21 x)
  have hm0 : 0 ≤ m := le_min ha₁ ha₂
  have ham₁ : a₁ ≤ 2 * m := by
    rcases min_choice a₁ a₂ with e | e <;> rw [hmdef, e] <;> linarith
  have ham₂ : a₂ ≤ 2 * m := by
    rcases min_choice a₁ a₂ with e | e <;> rw [hmdef, e] <;> linarith
  have hMm : M ≤ 2 * m := max_le ham₁ ham₂
  -- the `ψ` comparison
  obtain ⟨-, -, φ₁, hL₁, -⟩ := hC₁
  obtain ⟨-, -, φ₂, hL₂, -⟩ := hC₂
  have hm0' : ∀ u, ∫ y, dot u y ∂F₁ = ∫ y, dot u y ∂F₂ := fun u => by
    rw [ClassA_mean_dot_zero hL₁ hm₁, ClassA_mean_dot_zero hL₂ hm₂]
  have m1 := L51_min hP.1 (by linarith) (by linarith : enorm2 h₂ * τ < 1) hs₁.1
  have m2 := L51_min hP.2.1 (by linarith) (by linarith : enorm2 h₁ * τ < 1) hs₂.1
  have l1 := abs_le.1 (lemma_1_4_22 hP hε hm0' h₁ hlt₁)
  have l2 := abs_le.1 (lemma_1_4_22 hP hε hm0' h₂ hlt₂)
  have hQh : ∀ {F : Measure (Vec d)} {h : Vec d}, L51_SP τ σ F x h →
      covQuad F h ≤ (12 / 5 * √(gaQInv (covQuad F) x)) ^ 2 := fun {F h} hs => by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs.2.2.2.1 2
    rwa [Real.sq_sqrt (ClassA_covQuad_nonneg F h)] at this
  have hb1 : (ε + enorm2 h₁ * τ) ^ 2 / 2 * (covQuad F₁ h₁ + covQuad F₂ h₁) ≤
      1100 * (ε * m + T * m ^ 2) ^ 2 := by
    refine L51_psi_num hε hts ha₁ ham₁ (mul_nonneg (ClassA_enorm2_nonneg h₁) hτ.le) ?_
      (add_nonneg (ClassA_covQuad_nonneg _ _) (ClassA_covQuad_nonneg _ _)) ?_
    · have := hs₁.2.1; rw [← ha₁def] at this; linarith
    · have := hQh hs₁; rw [← ha₁def] at this
      have := (hcmp h₁).1; linarith
  have hb2 : (ε + enorm2 h₂ * τ) ^ 2 / 2 * (covQuad F₁ h₂ + covQuad F₂ h₂) ≤
      1100 * (ε * m + T * m ^ 2) ^ 2 := by
    refine L51_psi_num hε hts ha₂ ham₂ (mul_nonneg (ClassA_enorm2_nonneg h₂) hτ.le) ?_
      (add_nonneg (ClassA_covQuad_nonneg _ _) (ClassA_covQuad_nonneg _ _)) ?_
    · have := hs₂.2.1; rw [← ha₂def] at this; linarith
    · have := hQh hs₂; rw [← ha₂def] at this
      have := (hcmp h₂).2; linarith
  have hψ : |(Real.log Z₁ - dot h₁ x) - (Real.log Z₂ - dot h₂ x)| ≤
      1100 * (ε * m + T * m ^ 2) ^ 2 := by
    rw [abs_le]; constructor <;> linarith
  rw [hd₁, hd₂]
  have hsplit : Real.log (P₁ x) + (Real.log Z₁ - dot h₁ x) -
      (Real.log (P₂ x) + (Real.log Z₂ - dot h₂ x)) = (Real.log (P₁ x) - Real.log (P₂ x)) +
        ((Real.log Z₁ - dot h₁ x) - (Real.log Z₂ - dot h₂ x)) := by ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  have hqT : q = T * d := by rw [hq, hT]; ring
  exact L51_final hε hts hdpos hm0 (Real.sqrt_nonneg _) hsd2 hMm ht0 hqT hη hdet hlogP hψ

end Zaitsev.Z96
