import Zaitsev.Proofs.Sec8e
import Zaitsev.Proofs.Sec9
import Zaitsev.Proofs.Sec9b
import Zaitsev.Proofs.Cor14

/-!
# Final assembly: Theorems 9.1, 1.6, 1.3 and Corollary 1.4

All four are proved (hypothesis-free) by plugging `Zaitsev.thm_1_5` (Sec8e),
`Zaitsev.lemma_9_2` (Sec9b) and the proofs `Zaitsev.Z96.lemma214`, `Zaitsev.Z96.lemma215` of
Lemmas 2.14/2.15 into the reductions
of Sec9 (`thm_9_1_of_thm_1_5`, `thm_1_6_of_thm_1_5`, `thm_1_3_of_thm_1_5`) and Cor14
(`cor_1_4_reduction`).
-/

open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

namespace Zaitsev.Proved

/-- **Theorem 9.1** (pp. 100–101).  `n = 2^N ≥ τ₁²/τ₂²`, `M ≤ N` with
`τ₁² ≤ 2^M τ₂² < 2τ₁²` (9.1), `ξ̃_m = 2^{-M/2}` (block sums) (9.2), and `η̃_m` matching
moments, in `A_d(τ₃)`, `|η̃_m| ≤ λ`.

FAITHFULNESS NOTE: `1 ≤ d` added; the law of `ξ̃_m` is the image of `Π F_k` under the
normalised block sum. -/
theorem _root_.Zaitsev.thm_9_1 :
    ∀ α : ℝ, 0 < α → ∃ c₇ c₈ : ℝ, 0 < c₇ ∧ 0 < c₈ ∧
      ∀ (d N M : ℕ) (τ₁ τ₂ τ₃ lam : ℝ) (F : Fin (2 ^ N) → Measure (Vec d))
        (E : ℕ → Measure (Vec d)),
        1 ≤ d → 1 ≤ τ₂ → τ₂ ≤ τ₁ → τ₂ ≤ τ₃ → 1 ≤ lam →
        (∀ k, StdSummand d τ₁ (F k)) →
        τ₁ ^ 2 / τ₂ ^ 2 ≤ 2 ^ N → M ≤ N → τ₁ ^ 2 ≤ 2 ^ M * τ₂ ^ 2 → 2 ^ M * τ₂ ^ 2 < 2 * τ₁ ^ 2 →
        (∀ m, m < 2 ^ (N - M) →
          ClassA d τ₃ (E m) ∧ (∀ᵐ x ∂(E m), ‖x‖ ≤ lam) ∧
          SameMom123 ((Measure.pi F).map
            (fun x => (2 : ℝ) ^ (-((M : ℝ) / 2)) • blockSum (ext0 x) M m)) (E m)) →
        ∃ μ : Measure ((Fin (2 ^ N) → Vec d) × (Fin (2 ^ N) → Vec d)), IsProbabilityMeasure μ ∧
          μ.map Prod.fst = Measure.pi F ∧ μ.map Prod.snd = Measure.pi (fun _ => stdGauss d) ∧
          ∫⁻ q, ENNReal.ofReal (Real.exp
              (c₇ * τ₂ * Delta q.1 q.2 / (lam * (d : ℝ) ^ 3 * τ₁ * τ₃ ^ 2))) ∂μ ≤
            ENNReal.ofReal (Real.exp (c₈ * (lam * (d : ℝ) ^ ((3 : ℝ) / 2) * τ₃) ^ ((3 : ℝ) / 2 + α) *
              Lg (2 ^ N * τ₂ ^ 2 / τ₁ ^ 2))) :=
  have h214 : Imported.Lemma214 := Zaitsev.Z96.lemma214
  have h215 : Imported.Lemma215 := Zaitsev.Z96.lemma215
  Zaitsev.Proved.thm_9_1_of_thm_1_5 (fun _ _ => Zaitsev.thm_1_5) h214 h215

/-- **Theorem 1.6** (p. 44), (1.6)–(1.7): vanishing third moments.

FAITHFULNESS NOTE: (1.6) `E⟨ξ,u⟩⟨ξ,v⟩⟨ξ,w⟩ = 0 ∀ u v w` is stated coordinatewise
(equivalent by multilinearity); `1 ≤ d` added. -/
theorem _root_.Zaitsev.thm_1_6 :
    ∀ α : ℝ, 0 < α → ∃ c₅ c₆ : ℝ, 0 < c₅ ∧ 0 < c₆ ∧
      ∀ (d n : ℕ) (τ : ℝ) (F : Fin n → Measure (Vec d)), 1 ≤ d → 1 ≤ τ →
        (∀ k, StdSummand d τ (F k)) →
        (∀ k i j l, ∫ x, x i * x j * x l ∂(F k) = 0) →
        ∃ μ : Measure ((Fin n → Vec d) × (Fin n → Vec d)), IsProbabilityMeasure μ ∧
          μ.map Prod.fst = Measure.pi F ∧ μ.map Prod.snd = Measure.pi (fun _ => stdGauss d) ∧
          ∫⁻ q, ENNReal.ofReal (Real.exp (c₅ * Delta q.1 q.2 / ((d : ℝ) ^ 3 * τ))) ∂μ ≤
            ENNReal.ofReal (Real.exp (c₆ * (d : ℝ) ^ ((9 : ℝ) / 4 + α) * Lg (n / τ ^ 2))) :=
  have h214 : Imported.Lemma214 := Zaitsev.Z96.lemma214
  have h215 : Imported.Lemma215 := Zaitsev.Z96.lemma215
  Zaitsev.Proved.thm_1_6_of_thm_1_5 (fun _ _ => Zaitsev.thm_1_5) h214 h215

/-- **Theorem 1.3** (main theorem, p. 43), inequality (1.4).

FAITHFULNESS NOTE: `1 ≤ d` added; "Gaussian `Y_k` with the same mean and covariance" is
`N(0, I)` since `E ξ_k = 0`, `cov ξ_k = I`. -/
theorem _root_.Zaitsev.thm_1_3 :
    ∀ α : ℝ, 0 < α → ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ (d n : ℕ) (τ : ℝ) (F : Fin n → Measure (Vec d)), 1 ≤ d → 1 ≤ τ →
        (∀ k, StdSummand d τ (F k)) →
        ∃ μ : Measure ((Fin n → Vec d) × (Fin n → Vec d)), IsProbabilityMeasure μ ∧
          μ.map Prod.fst = Measure.pi F ∧ μ.map Prod.snd = Measure.pi (fun _ => stdGauss d) ∧
          ∫⁻ q, ENNReal.ofReal (Real.exp (c₁ * Delta q.1 q.2 / (τ * (d : ℝ) ^ 3 * Lg d))) ∂μ ≤
            ENNReal.ofReal (Real.exp (c₂ * (d : ℝ) ^ ((9 : ℝ) / 4 + α) * Lg (n / τ ^ 2))) :=
  have h214 : Imported.Lemma214 := Zaitsev.Z96.lemma214
  have h215 : Imported.Lemma215 := Zaitsev.Z96.lemma215
  Zaitsev.Proved.thm_1_3_of_thm_1_5 (fun _ _ => Zaitsev.thm_1_5) Zaitsev.lemma_9_2 h214 h215

/-- **Corollary 1.4** (p. 43), (1.5): `Σ_{j≤n} X_j - Σ_{j≤n} Y_j = O(log n)` a.s., with
`X_k` i.i.d. `∼ L(ξ)` and `Y_k` i.i.d. Gaussian with the same mean and covariance.

FAITHFULNESS NOTE: the Gaussian law `Φ(F)` is characterised by `IsGaussianLaw G (meanV F)
(covQuad F)`; the probability space is the coupling `μ` on pairs of sequences, with
`Measure.infinitePi` marginals; `O(log n)` is `∃ C, ∀ n ≥ 2, … ≤ C log n` pathwise. -/
theorem _root_.Zaitsev.cor_1_4 :
    ∀ (d : ℕ) (F : Measure (Vec d)) [IsProbabilityMeasure F],
      (∃ V ∈ 𝓝 (0 : Vec d), ∀ h ∈ V, Integrable (fun x => Real.exp (dot h x)) F) →
      ∃ G : Measure (Vec d), ∃ hG : IsGaussianLaw G (meanV F) (covQuad F),
        haveI := hG.1
        ∃ μ : Measure ((ℕ → Vec d) × (ℕ → Vec d)), IsProbabilityMeasure μ ∧
          μ.map Prod.fst = Measure.infinitePi (fun _ : ℕ => F) ∧
          μ.map Prod.snd = Measure.infinitePi (fun _ : ℕ => G) ∧
          ∀ᵐ q ∂μ, ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
            ‖partialSum q.1 n - partialSum q.2 n‖ ≤ C * Real.log n :=
  have h214 : Imported.Lemma214 := Zaitsev.Z96.lemma214
  have h215 : Imported.Lemma215 := Zaitsev.Z96.lemma215
  Zaitsev.Proved.cor_1_4_reduction (fun _ _ => Zaitsev.thm_1_3) h214 h215

end Zaitsev.Proved
