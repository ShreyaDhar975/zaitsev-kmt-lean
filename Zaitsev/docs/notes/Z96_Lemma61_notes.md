# WP-J notes — `Zaitsev/Proofs/Z96/Lemma61.lean` (namespace `Zaitsev.Z96`, prefix `L61_`)

**Status: PARTIAL.** Everything in the file compiles with no sorry.
`#print axioms` was run on a copy and shows only `propext, Classical.choice, Quot.sound`.
Imports `Lemma41` and `Zaitsev.Imported`.

What is done:
* All glue conjuncts of `Imported.Lemma214` are proved.
* The analytic bounds (2.17)–(2.19), i.e. 1996b 6.1 (4)–(6), are **not** proved. They are isolated as the Prop `L61_Analytic`.

## Proved
* `L61_density_exists : Hyp214 d τ σ F → ∃ p, IsContDensity F p`.
  - `L61_density_of_astar` (general `AF_Astar n τ δ 4 σ`) also gives `Integrable (charFunV F)`.
* `L61_hPrime`. Hypotheses: `Hyp214` and `24/5·τ·‖x'‖₂ ≤ σ²`. Conclusions:
  - the defining property of `hPrime`;
  - `‖h'‖τ ≤ 1/2`;
  - `σ‖h'‖ ≤ (12/5)‖x'‖/σ`;
  - **uniqueness**: every `g` with `‖g‖τ<1` and `meanV (conj F' g) = x'` equals `hPrime`.

  The proof uses `lemma_1_2` on `F' = margInit F`, plus `Sd_unique` and `L61_int_dot_eq`. The latter
  shows that coordinates are integrable under `F̄(h)` for `‖h‖τ<1`, via the mgf/`integrableExpSet` argument.
  For `d = 0` (paper `d = 1`) the result is trivial.
  **This closes the "uniqueness of hPrime" obligation (G13).**
* `L61_y0`: (2.16) `|y0| ≤ 2.88τ‖x'‖²/σ²`, exactly the paper's constant.
  - Use (1.9) `lemma_1_1_9` with `u = e_{d+1}`; then `⟨Dh,e⟩ = 0` since `D = σ²I` and `h_{d+1} = 0`.
  - This gives `|y0| ≤ τσ²‖h'‖²/2 ≤ (τ/2)(2.4‖x'‖/σ)²`.
* `L61_ratio_tilt`, `L61_condDens_tilt`: (6.11). Let `p̄ = e^{⟨h,·⟩}p/Z` with `h = (h',0)`; this is
  the continuous density of `F̄(h)` by `FB_conj_density`. Then
  `condDensShift τ F p x' w = p̄(x', w+y0) / margDens p̄ x'`.
  - It holds pointwise for every `x'`, because `⟨h,(x',s)⟩ = ⟨h',x'⟩` does not depend on `s`.
* `L61_lemma214_of_analytic : L61_Analytic → Imported.Lemma214`.
  - `L61_Analytic` is the ∃-constants statement of the bounds (2.17)–(2.19), as `L61_Bounds`, under the same
    hypotheses and smallness as `Lemma214`.
  - The glue uses `c₂ := min c₂ (1/5)`.
  - `L61_small` converts the sup-norm smallness into `24/5 τ‖x'‖₂ ≤ σ²`, using `‖x'‖₂ ≤ √d‖x'‖ ≤ (d+1)^{3/2}‖x'‖`.

## Restatements
* The defining property of `hPrime` and its uniqueness need only `24/5·τ‖x'‖₂ ≤ σ²`; no `c₁` condition is required.
* (2.16) holds with the exact constant 2.88.

## Remaining: prove `L61_Analytic` (exact steps)
Fix `h' = hPrime` (bounds from `L61_hPrime`), `h = (h',0)`, `F̄ = conj F h`, and `a := meanV F̄`, so that
`a = (x', y0)` by `FB_marg_conj` and `L61_hPrime`. Let `ξ* = F̄.map (· - a)`.

1. **G11 (pointwise marginal).** `margDens p̄ x'` must equal the continuous density `q'` of
   `margInit F̄ = conj F' h'` at the point `x'`. Steps:
   - (a) **A.e.:** Fubini through `MeasurableEquiv.piFinSnoc`/`Fin.snocEquiv` (`Vec (d+1) ≃ Vec d × ℝ`, volume
     preserving), so `margInit (vol.withDensity p̄) = vol.withDensity (margDens p̄)`.
   - (b) **Continuity of `margDens p̄`:** use dominated convergence with the bound
     `p̄(x) ≤ M e^{-c|x_{d+1}|}`, uniform in `x'`. To get it:
     - tilt `F̄` by `±s·e_{d+1}` with `s = 1/(8τ(d+1))`;
     - bound the tilted sup by `FB_densV_le` and the integrable c.f. (from `AF_conj` and `L61_density_of_astar`);
     - use `FB_conj_conj`.
   - (c) Apply `FB_dens_unique`/`FB_isContDensity_unique` to the measure `margInit F̄`.
   Steps (a)–(c) give `margDens p = q'·Z·e^{-⟨h',x'⟩}`, i.e. G11 for `F` itself.
2. **Denominator (6.17).** `ξ*' ∈ A*_d(2τ,2,2)` by `AF_marg_conj` with `a = -meanV F̄`. Apply `L41_tilt`
   (or `LC_lemma_2_1` directly) at the mean to get `q'(x') = G_d(D(h)')·e^{θ c τ d^{3/2}/σ}`.
   - Needs `‖h'‖τ ≤ 1/10` and `d‖h'‖τ ≤ 1`, which follow from `‖h'‖τ ≤ 2.4τ‖x'‖₂/σ²` and the smallness `c₂`.
   - For `d = 0`: `q' ≡ 1` and the denominator is `1`.
3. **Numerator (6.18)–(6.21).** `ξ* ∈ A*_{d+1}(2τ,2,2)` by `AF_conj_centre_44`. Apply `L41_lemma_4_1`
   at `(0,…,0,w)`, with `a² = gaQInv (covQuad F̄) (0,…,0,w) = κ_dd w²`. The `κ_dd` bounds come from
   `GA_loewner_eps` and `ClassA_eq_2_4`: `|κ_dd σ² − 1| ≤ c‖h‖τ`.
   - Translate `p̄(x', w+y0) = p*(0,…,0,w)` (density of the shift).
4. **Normaliser ratio.** Need `G_{d+1}(D(h))/G_d(D(h)') = (2πσ²)^{-1/2}e^{θc(d+1)‖h‖τ}`:
   - the GaussA I2(a)/(e) lemmas, or the block-determinant formula;
   - this is the only piece still needing a new Gaussian identity (Schur complement for `gaNorm`).

   Then (2.17) follows with `(d+1)‖h‖τ ≤ c τσ⁻¹(d+1)‖x'‖/σ`; (2.18) follows from (2.17) with small `c₁, c₂, c₃`.
5. **(2.19)** (6.22)–(6.33):
   - tilt by `h* = (0,…,0,±c₃/(4τ(d+1)))`;
   - `sup p̄_* ≤ cG` (`FB_densV_le` plus `LC_lemma_2_1`);
   - lower bound `q'(x') ≥ ½G_d e^{-‖x'‖²/σ²}` (`L41_lemma_4_1` for `F'` in dimension `d`, `d ≥ 1`).
6. Differentiability (needed only for Lemma 215 (2.24)) is not needed here.
