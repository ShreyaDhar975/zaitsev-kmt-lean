# WP-F notes (`Zaitsev/Proofs/Z96/AstarF.lean`, namespace `Zaitsev.Z96`, prefix `AF_`)

Imports `Z96.GaussA`, `Z96.FourierB`, `Z96.ClassC` (oleans for all three are under
`.lake/build/lib/lean/Zaitsev/Proofs/Z96/`).

## Definition
* `AF_region d τ ρ = {t | 1 ≤ ρ‖t‖τd}`.
* `AF_Astar d τ δ ρ σ F` (Def. 2.12 of 1996b, general covariance `D = cov F`):
  `ClassA d τ F`, `0 < σ`, `∀ v, σ²‖v‖² ≤ covQuad F v`, and for all `‖h‖τ < 1` and all `v`:
  - `∫⁻_{region} ‖F̄(h)^‖ₑ ≤ ofReal ((2π)^d · (τ²d²/σ² · gaNorm (covQuad F)))`
  - `∫⁻_{region} ‖⟨t,v⟩ F̄(h)^‖ₑ ≤ ofReal ((2π)^d · (√(gaQInv (covQuad F) v) · gaNorm (covQuad F) / δ))`.

**Restatement:** `σ` is a *Rayleigh lower bound* (`σ² ≤ λ_min(D)`), not the exact minimal eigenvalue.
This makes the predicate slightly weaker (the RHS `τ²d²/σ²` grows as σ shrinks). All later uses of σ
(tails `GA_tail`, `GA_kappa`) only need the lower bound. There are no determinants and no `D^{±1/2}`.
`IsPDQuad (covQuad F)` is a consequence (`AF_isPDQuad`), not part of the definition.

## Results
* `AF_classAstar_iff : ClassAstar d τ δ ρ σ F ↔ AF_Astar d τ δ ρ σ F ∧ HasCovScalar F (σ²)`.
  The forward direction is `AF_of_classAstar`. It is proved with `AF_covQuad_scalar`
  (`cov = s2·I ⇒ covQuad F v = s2‖v‖²`), `GA_gaNorm_scalar'` and `AF_sqrt_qinv_scalar`
  (`√⟨(σ²I)⁻¹v,v⟩ = ‖v‖/σ`).
* `AF_add_const` gives translation invariance. `AF_covQuad_add_const` gives translation
  invariance of `covQuad` under `ClassA`.
* **(S) conjugation**, `AF_conj`: suppose `AF_Astar d τ δ ρ σ F`, `0 < δ`, `‖h‖τ ≤ 1/4` and
  `d‖h‖τ ≤ 1`. Then `AF_Astar d (2τ) (δ/2) (ρ/2) (√(1−‖h‖τ)·σ) (conj F h)`, taken with respect to
  `F̄(h)`'s own covariance.
  Proof:
  - `ClassA_conj_mem` for the class `A(2τ)`;
  - Remark 1.1 `F̄(h)(h₂) = F̄(h+h₂)` with `‖h+h₂‖τ < 3/4`;
  - the region identity `AF_region_two`;
  - `lemma_1_1_12` for `G(D) ≤ e^{d‖h‖τ/2} G(D(h))`;
  - (2.4) and `GA_loewner_eps` for `⟨D⁻¹v,v⟩ ≤ (1+ε)⟨D(h)⁻¹v,v⟩`;
  - `lemma_1_1_13_pt` for the new σ.

  The numerical slack is `√(1+ε)·e^{1/2} ≤ 2` and `e^{1/2} ≤ 4`.
  The blueprint's "`‖h‖τ ≤ c/d`" is made explicit as `‖h‖τ ≤ 1/4 ∧ d‖h‖τ ≤ 1`.
* `AF_conj_add_const` (any shift), `AF_conj_centre` (shift `−meanV (conj F h)`), and
  `AF_conj_centre_44`, which has the 1996b constants `A*(τ,4,4) → A*(2τ,2,2)`.
* **(S) marginals**, `AF_marg_conj`: if `margInit F ∈ A*_d(τ,δ,ρ,σ)`, then
  `margInit ((conj F (h',0)).map (·+a)) ∈ A*_d(2τ,δ/2,ρ/2,√(1−‖h'‖τ)σ)`.
  The proof uses (6.12) `FB_marg_conj` and `AF_margInit_map_add`.
  The marginal's covariance is `covQuad (conj (margInit F) h')`.

## Status
The file compiles with no `sorry`; the only warnings are two `if_pos`/`if_neg` deprecations. The
olean is built. `#print axioms` on a copy for `AF_classAstar_iff`, `AF_conj_centre_44`,
`AF_marg_conj` and `AF_isPDQuad` shows only `propext, Classical.choice, Quot.sound`.
Not done: a version with the exact minimal eigenvalue, which is not needed because σ is only a
lower bound. A version of (S) for pairs `R_d` belongs to WP-E (P).
