import Zaitsev.Defs

/-!
# Counterexamples to the original (uncorrected) formal statements

These three theorems show that the first formalizations of Remark 2.9, of fact (c) of §2
(`gaussian_mem_classA`) and of `classA_zero_iff` were false as literally stated; the final
statements (`Zaitsev.remark_2_9`, `Zaitsev.gaussian_mem_classA`, `Zaitsev.classA_zero_iff`)
carry the corrections (`0 ≤ τ ∨ 0 < m`; positive semi-definite quadratic `Q` in the Gaussian
law). See `Zaitsev/README.md`, section "Corrections".
-/

open MeasureTheory ProbabilityTheory

noncomputable section

namespace Zaitsev.Counterexample

/-- The statement `Zaitsev.remark_2_9` is false as written: for `m = 0` and `τ < 0`. -/
theorem ClassA_remark_2_9_false :
    ¬ (∀ (m d : ℕ) (τ : ℝ) (F G : Fin m → Measure (Vec d)),
      ((∀ i, ClassA d τ (F i)) → ClassA (m * d) τ (piLaw F)) ∧
      ((∀ i, PairR d τ 0 (F i) (G i)) → PairR (m * d) τ 0 (piLaw F) (piLaw G))) := by
  intro h
  have := ((h 0 0 (-1) (fun i => i.elim0) (fun i => i.elim0)).1 (fun i => i.elim0)).1
  norm_num at this

/-- the three-point law `⅔ δ₀ + ⅙ δ₁ + ⅙ δ₋₁` on `ℝ¹`: its characteristic function
`⅔ + ⅓ cos t` is positive, but its Laplace transform vanishes at `log(2+√3) + iπ`. -/
def ClassA_ce : Measure (Vec 1) :=
  ENNReal.ofReal (2 / 3) • Measure.dirac 0 + ENNReal.ofReal (1 / 6) • Measure.dirac (fun _ => 1) +
    ENNReal.ofReal (1 / 6) • Measure.dirac (fun _ => -1)

theorem ClassA_ce_prob : IsProbabilityMeasure ClassA_ce := by
  constructor
  simp only [ClassA_ce, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

theorem ClassA_ce_integral (f : Vec 1 → ℂ) :
    ∫ x, f x ∂ClassA_ce =
      (2 / 3 : ℂ) * f 0 + (1 / 6 : ℂ) * f (fun _ => 1) + (1 / 6 : ℂ) * f (fun _ => -1) := by
  have hi : ∀ a : Vec 1, Integrable f (Measure.dirac a) := fun a =>
    (integrable_const (f a)).congr (ae_eq_dirac f).symm
  have hs : ∀ (c : ℝ) (a : Vec 1), Integrable f (ENNReal.ofReal c • Measure.dirac a) :=
    fun c a => (hi a).smul_measure ENNReal.ofReal_ne_top
  rw [ClassA_ce, integral_add_measure ((hs _ _).add_measure (hs _ _)) (hs _ _),
    integral_add_measure (hs _ _) (hs _ _), integral_smul_measure, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
  simp only [Complex.real_smul]
  push_cast; ring

theorem ClassA_ce_cLaplace (z : Fin 1 → ℂ) :
    cLaplace ClassA_ce z = (2 / 3 : ℂ) + (1 / 6 : ℂ) * Complex.exp (z 0) +
      (1 / 6 : ℂ) * Complex.exp (-z 0) := by
  rw [cLaplace, ClassA_ce_integral]
  simp

theorem ClassA_ce_zero :
    cLaplace ClassA_ce (fun _ => ((Real.log (2 + Real.sqrt 3) : ℝ) : ℂ) + Real.pi * Complex.I)
      = 0 := by
  rw [ClassA_ce_cLaplace]
  set r : ℝ := 2 + Real.sqrt 3 with hr
  have hr0 : 0 < r := by positivity
  have h3 := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have e1 : Complex.exp ((Real.log r : ℂ) + Real.pi * Complex.I) = -(r : ℂ) := by
    rw [Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp, Real.exp_log hr0]; ring
  have hinv : r⁻¹ = 2 - Real.sqrt 3 := by
    apply inv_eq_of_mul_eq_one_right
    rw [hr]; linear_combination -h3
  have e2 : Complex.exp (-((Real.log r : ℂ) + Real.pi * Complex.I)) = -((2 - Real.sqrt 3 : ℝ) : ℂ) := by
    rw [Complex.exp_neg, e1, ← hinv]; push_cast; ring
  rw [e1, e2, hr]; push_cast; ring

/-- the three-point law satisfies `IsGaussianLaw` with `m = 0`, `Q t = -2 log(⅔ + ⅓ cos t₀)`. -/
theorem ClassA_ce_isGaussian :
    IsGaussianLaw ClassA_ce 0 (fun t => -2 * Real.log (2 / 3 + Real.cos (t 0) / 3)) := by
  refine ⟨ClassA_ce_prob, fun t => ?_⟩
  have hpos : 0 < 2 / 3 + Real.cos (t 0) / 3 := by linarith [Real.neg_one_le_cos (t 0)]
  rw [charFunV, ClassA_ce_cLaplace]
  have hd : dot t 0 = 0 := by simp [dot]
  rw [hd]
  have : Complex.I * ((0:ℝ) : ℂ) -
      ((-2 * Real.log (2 / 3 + Real.cos (t 0) / 3) / 2 : ℝ) : ℂ) =
      ((Real.log (2 / 3 + Real.cos (t 0) / 3) : ℝ) : ℂ) := by push_cast; ring
  rw [this, ← Complex.ofReal_exp, Real.exp_log hpos]
  push_cast
  rw [Complex.cos]
  have e : -(Complex.I * (t 0 : ℂ)) = -(t 0 : ℂ) * Complex.I := by ring
  rw [e, mul_comm Complex.I]
  ring

/-- `Zaitsev.gaussian_mem_classA` is false as stated (`Q` is not required to be quadratic). -/
theorem ClassA_gaussian_mem_classA_false :
    ¬ (∀ (d : ℕ) (G : Measure (Vec d)) (m : Vec d) (Q : Vec d → ℝ), IsGaussianLaw G m Q →
      ∀ τ : ℝ, 0 ≤ τ → ClassA d τ G) := by
  intro h
  obtain ⟨-, -, φ, hL, -⟩ := h 1 _ _ _ ClassA_ce_isGaussian 0 le_rfl
  have := (hL.2.2 (fun _ => ((Real.log (2 + Real.sqrt 3) : ℝ) : ℂ) + Real.pi * Complex.I)
    (by simp)).2
  rw [ClassA_ce_zero] at this
  exact Complex.exp_ne_zero _ this

/-- `Zaitsev.classA_zero_iff` is false as stated (direction `←`). -/
theorem ClassA_classA_zero_iff_false :
    ¬ (∀ (d : ℕ) (F : Measure (Vec d)), ClassA d 0 F ↔ ∃ m Q, IsGaussianLaw F m Q) := by
  intro h
  obtain ⟨-, -, φ, hL, -⟩ := (h 1 ClassA_ce).2 ⟨_, _, ClassA_ce_isGaussian⟩
  have := (hL.2.2 (fun _ => ((Real.log (2 + Real.sqrt 3) : ℝ) : ℂ) + Real.pi * Complex.I)
    (by simp)).2
  rw [ClassA_ce_zero] at this
  exact Complex.exp_ne_zero _ this

end Zaitsev.Counterexample
