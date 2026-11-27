import Zaitsev.Defs

/-!
# Lemmas 2.14 and 2.15 (Zaitsev 1996b, Lemmas 6.1 and 7.1): statements

Lemmas 2.14 and 2.15 of the paper are not proved in Zaitsev (1998); they are quoted from
Zaitsev (1996b, Sib. Math. J. 37, Lemmas 6.1 and 7.1).  Their statements are the `Prop`s
`Imported.Lemma214`, `Imported.Lemma215` below (definitions, not axioms).  Both are proved in this
project: `Zaitsev.Z96.lemma214 : Imported.Lemma214` (`Proofs/Z96/Lemma61b.lean`) and
`Zaitsev.Z96.lemma215 : Imported.Lemma215` (`Proofs/Z96/Lemma71b.lean`).  The 49 final theorems are
hypothesis-free; internal helper lemmas may take `h214`/`h215` as arguments, and the final
theorems instantiate them with these proofs.

Specialisations (all make the imported statement *weaker*, hence safer):
* the covariance operator is `D = σ² I` (the only case used in the paper): then
  `(D')^{-1/2} x' = x'/σ`, `|(D')^{-1/2}x'| = |x'|/σ` (max norm, as in the paper's hypothesis),
  `‖(D')^{-1/2}x'‖ = ‖x'‖/σ` (Euclidean, as in the paper's conclusions);
* `τ > 0` (the paper allows `τ ≥ 0`; `τ = 0` is the Gaussian case and is never used);
  this lets us write `c σ²/(d τ)` literally;
* the paper's dimension `d` is `d + 1` here (`x' ∈ ℝ^d`); for paper-`d = 1` (our `d = 0`) the
  `x'`-quantities are `0` automatically, matching the paper's "natural agreement";
* the conclusions are asserted for **every** continuous density `p` of `F` (a continuous density
  is unique, so this is equivalent to the paper's "the density"), and the existence of a
  continuous density is part of the conclusion;
* `h'(x')` is the vector chosen by `hPrime` (`Classical.epsilon`), whose defining property is
  asserted; since `h'` is unique on `{‖h'‖τ < 1}` this is faithful.
* `θ`-notation `a = b · exp(θ c X)` with `|θ| ≤ 1` is written `0 < a ∧ |log (a / b)| ≤ c X`
  (with `b > 0`).
-/

open MeasureTheory ProbabilityTheory

noncomputable section

namespace Zaitsev

namespace Imported

/-- **Lemma 2.14** (Zaitsev 1996b, Lemma 6.1), specialised to `D = σ² I`, `τ > 0`.
Paper dimension `d` = our `d + 1`; `Dd := d + 1`.

FAITHFULNESS NOTE: see the module docstring for the list of specialisations. -/
def Lemma214 : Prop :=
  ∃ c₁ c₂ c₃ c₄ c₅ c₆ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < c₄ ∧ 0 < c₅ ∧ 0 < c₆ ∧
  ∀ (d : ℕ) (τ σ : ℝ) (F : Measure (Vec (d + 1))),
    Hyp214 d τ σ F →
    τ * ((d : ℝ) + 1) ^ ((3 : ℝ) / 2) ≤ c₁ * σ →
    (∃ p, IsContDensity F p) ∧
    ∀ p, IsContDensity F p →
    ∀ x' : Vec d, ‖x'‖ ≤ c₂ * σ ^ 2 / (((d : ℝ) + 1) ^ ((3 : ℝ) / 2) * τ) →
      -- existence of `h'(x')` solving `E ξ̄'(h') = x'`
      (enorm2 (hPrime τ F x') * τ < 1 ∧ meanV (conj (margInit F) (hPrime τ F x')) = x') ∧
      -- (2.16)
      |y0 τ F x'| ≤ 2.88 * τ * enorm2 x' ^ 2 / σ ^ 2 ∧
      -- (2.17) and (2.18)
      (∀ w : ℝ, |w| ≤ c₃ * σ ^ 2 / (((d : ℝ) + 1) * τ) →
        (0 < condDensShift τ F p x' w ∧
          |Real.log (condDensShift τ F p x' w / phiS σ w)| ≤
            c₄ * (τ / σ) * (((d : ℝ) + 1) ^ ((3 : ℝ) / 2) +
              ((d : ℝ) + 1) * (enorm2 x' / σ) * (1 + w ^ 2 / σ ^ 2) + |w| ^ 3 / σ ^ 3)) ∧
        (1 / (2 * Real.sqrt (2 * Real.pi) * σ) * Real.exp (-(w ^ 2 / σ ^ 2)) ≤
            condDensShift τ F p x' w ∧
          condDensShift τ F p x' w ≤
            2 / (Real.sqrt (2 * Real.pi) * σ) * Real.exp (-(w ^ 2 / (4 * σ ^ 2))))) ∧
      -- (2.19)
      (∀ w : ℝ, condDensShift τ F p x' w ≤
        c₅ / σ * Real.exp (-(min (w ^ 2 / (4 * σ ^ 2)) (c₆ * |w| / (((d : ℝ) + 1) * τ)))))

/-- **Lemma 2.15** (Zaitsev 1996b, Lemma 7.1), specialised to common covariance `D = σ² I`,
`τ > 0`.  `Λ = ‖x'₁ - x'₂‖/σ`, `Γ = max_k ‖x'_k‖/σ` (2.21); `y_k = y0 τ F_k x'_k`;
`v_k = condDensShift τ F_k p_k x'_k` (the densities of `G_k E_{-y_k}`).

FAITHFULNESS NOTE: (2.24) is stated with an explicit `HasDerivAt` (the paper implicitly asserts
differentiability of `log v_k` there).  Other specialisations as for `Lemma214`. -/
def Lemma215 : Prop :=
  ∃ c₇ c₈ c₉ c₁₀ c₁₁ : ℝ, 0 < c₇ ∧ 0 < c₈ ∧ 0 < c₉ ∧ 0 < c₁₀ ∧ 0 < c₁₁ ∧
  ∀ (d : ℕ) (τ σ : ℝ) (F₁ F₂ : Measure (Vec (d + 1))),
    Hyp215 d τ σ F₁ F₂ →
    τ * ((d : ℝ) + 1) ^ ((3 : ℝ) / 2) ≤ c₇ * σ →
    ∀ p₁ p₂, IsContDensity F₁ p₁ → IsContDensity F₂ p₂ →
    ∀ x₁ x₂ : Vec d,
      ‖x₁‖ ≤ c₈ * σ ^ 2 / (((d : ℝ) + 1) ^ ((3 : ℝ) / 2) * τ) →
      ‖x₂‖ ≤ c₈ * σ ^ 2 / (((d : ℝ) + 1) ^ ((3 : ℝ) / 2) * τ) →
      let Λ := enorm2 (x₁ - x₂) / σ
      let Γ := max (enorm2 x₁) (enorm2 x₂) / σ
      let v₁ := condDensShift τ F₁ p₁ x₁
      let v₂ := condDensShift τ F₂ p₂ x₂
      -- (2.22)
      |y0 τ F₁ x₁ - y0 τ F₂ x₂| ≤ c₉ * (τ ^ 2 / σ * Γ ^ 3 + τ * Λ * Γ) ∧
      -- (2.23)
      (∀ w : ℝ, |w| ≤ c₁₀ * σ ^ 2 / (((d : ℝ) + 1) * τ) →
        0 < v₁ w ∧ 0 < v₂ w ∧
        |Real.log (v₁ w / v₂ w)| ≤
          c₁₁ * (τ ^ 2 / σ ^ 2) * (((d : ℝ) + 1) ^ 2 +
            (Γ ^ 2 + σ / τ * Λ) * (((d : ℝ) + 1) + w ^ 2 / σ ^ 2) + w ^ 4 / σ ^ 4)) ∧
      -- (2.24)
      (∀ w : ℝ, 8 * σ ≤ w → w ≤ c₁₀ * σ ^ 2 / (((d : ℝ) + 1) * τ) →
        ∀ v ∈ ({v₁, v₂} : Set (ℝ → ℝ)),
          (∃ D, HasDerivAt (fun z => Real.log (v z)) D w ∧ D ≤ -(w / (8 * σ ^ 2))) ∧
          (∃ D, HasDerivAt (fun z => Real.log (v z)) D (-w) ∧ w / (8 * σ ^ 2) ≤ D))

end Imported

end Zaitsev
