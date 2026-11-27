# WP-E notes — `Zaitsev/Proofs/Z96/Lemma14.lean` (namespace `Zaitsev.Z96`)

**Status:** complete. Compiles with no errors, no warnings and no `sorry`. `#print axioms` was checked on a copy for every main
theorem: only `propext, Classical.choice, Quot.sound`. No `.olean` has been built for this file. `ClassC.olean` was
built under `.lake/build/lib/lean/Zaitsev/Proofs/Z96/`.

Imports only `Zaitsev.Proofs.Z96.ClassC`. Helpers are prefixed `L14_`.

Notation: `(F₁,F₂) ∈ R_d(τ,ε)` is `PairR d τ ε F₁ F₂`. `Q u := covQuad F₁ u + covQuad F₂ u` (= `⟨Du,u⟩`, `D = D₁+D₂`).
`s := enorm2 h * τ`. Only quadratic forms are used: no determinants, no `D^{±1/2}`.

## Results

| paper | Lean | statement |
|---|---|---|
| core | `L14_core` | complex `ζ`, `s=|ζ|‖h‖τ<1/2`: `‖∇²φ₁(ζh)[u,u] − ∇²φ₂(ζh)[u,u]‖ ≤ (ε²+εs+s²) Q u` |
| (19) | `lemma_1_4_19` (sharp), `lemma_1_4_19'` (paper: `2(ε+s)²`) | `|⟨D₁(h)u,u⟩ − ⟨D₂(h)u,u⟩|` |
| (20) | `lemma_1_4_20` | `|covBil(F̄₁(h)) u v − covBil(F̄₂(h)) u v| ≤ (ε²+εs+s²)√Q u √Q v` |
| (21) | `lemma_1_4_21` | means: `≤ (ε²+εs+s²)√Q h √Q u` |
| (22)/(23) | `lemma_1_4_22c` | `‖φ₁(ζh) − φ₂(ζh)‖ ≤ ½|ζ|²(ε+|ζ|‖h‖τ)² Q h` |
| (22) | `lemma_1_4_22` | `|log E e^{⟨h,ξ₁⟩} − log E e^{⟨h,ξ₂⟩}| ≤ ½(ε+s)² Q h` |
| (23) | `lemma_1_4_23` | `‖φ₁(i t) − φ₂(i t)‖ ≤ ½(ε+‖t‖τ)² Q t`; `L14_charFun`: `exp φ(it) = charFunV F t` |
| (b) | `lemma_1_4_b` | `PairR d (2τ) (2(ε+s)) (conj F₁ h) (conj F₂ h)` |
| (P) | `L14_P` | `‖hₖ‖τ < 1/2` ⇒ `PairR d (2τ) (2(ε + max sₖ + √(‖h₁−h₂‖τ))) (conj F₁ h₁) (conj F₂ h₂)` |
| (P), σ-form | `L14_P_sigma` | if `σ‖h₁−h₂‖ ≤ √Q(h₁−h₂)`, `σ>0`: same with `√(τ/σ·√Q(h₁−h₂))` |

Other useful pieces:
* `L14_Bd`: the (2.3) conditions for given `φ₁, φ₂`.
* `L14_bd_of_pairR`: PairR's bounds hold for **any** log-Laplace transforms (uniqueness).
* `L14_conj_logL`: `z ↦ φ(z+h) − φ(h)` is a log-Laplace transform of `F̄(h)` on the `2τ`-ball (`‖h‖τ ≤ 1/2`).
* `L14_conj_iter`: its derivatives at `0` are those of `φ` at `h`.
* `L14_d3`: `‖∇³φ₁(h)[u,v,v] − ∇³φ₂(h)[u,v,v]‖ ≤ (ε+2s)‖u‖τ Q v`.
* `L14_pairR_mono_eps`: PairR is monotone in `ε ≥ 0`.
* `L14_seg_norm`, `L14_enorm2_add_le`, `L14_enorm2_sub_le`, `L14_Q_le_two` (`Q_k ≤ 2 Q_k(h)` for `s ≤ 1/2`).

## Statement fixes / choices

* All parts assume `0 ≤ ε` and `‖h‖τ < 1/2`. That is the paper's range.
* (19), (20) and (b) do **not** need `E ξ₁ = E ξ₂`. Only (21)–(23) need it, written as
  `hm : ∀ u, ∫ dot u x ∂F₁ = ∫ dot u x ∂F₂`.
* Constants are explicit and sharper than the paper's:
  * (19)–(21) use `ε²+εs+s² ≤ (ε+s)²`.
  * (22)/(23) give exactly the paper's `½(ε+s)²`.
* (23) is stated for `φ(i t)`, which is the log of the c.f. (`L14_charFun`). It is not stated through `Complex.log`.
* (P): the paper has unspecified constants `c` and an unspecified radius `‖hₖ‖τ ≤ c`.
  * Here the radius is `‖hₖ‖τ < 1/2`, with the constant `2` and with `δ = ‖h₁−h₂‖τ` (Euclidean).
  * The paper's `τσ⁻¹‖D^{1/2}(h₁−h₂)‖` enters through `L14_P_sigma`, under the hypothesis
    `σ‖x‖ ≤ √Q x` for `x = h₁−h₂`. `ClassC_lamMin_le` gives this when `σ² ≤ λ_min(D)`.
  * Proof outline: Lemma 1.3 and (1.3) on the segment `[h₂,h₁]`, plus `L14_d3` / `L14_core` at `h₂`,
    plus `Q_k ≤ 2Q_k(h_k)`, plus `δ ≤ √δ` (since `δ < 1`).
* (b) is the special case `h₁ = h₂` of (P).
