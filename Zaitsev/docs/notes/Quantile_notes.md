# WP7a and WP7b notes: quantile transforms and the dyadic scheme (`Zaitsev/Proofs/Quantile.lean`)

## Status

- The file has no `sorry` and imports only `Zaitsev.Statements`.
- `#print axioms` (run on a copy) reports only `propext`, `Classical.choice` and `Quot.sound` for `claim_5_0`, `ZQ_target` and `ZQ_source`.
- The olean is at `.lake/build/lib/lean/Zaitsev/Proofs/Quantile.olean`.

## Proved

**`Zaitsev.Proved.claim_5_0`.** This is Claim 5.0, with exactly the type in `Statements.lean`. An `example … type_of% … := rfl` checks this.

I found no faithfulness problem with the statement. The generalisation flagged in WP0 is fine:
- it drops the A_d(cτ) assumption;
- it allows any version of the r.c.d.f.s;
- it only requires `GY k ≪ volume`.

`eq_5_12` was already proved in `Easy.lean`.

## WP7a building blocks

Conventions: the d.f. is left-continuous, `P{X < t}`, and the quantile is `sup {x : F x ≤ s}`.

- **`ZQ_le_quantile_iff`, `ZQ_quantile_lt_iff`.** The Galois connection: for s ∈ (0,1), `quantile F s < t ↔ s < F t`.
- **`ZQ_measurable_quantile`.** `(c, s) ↦ quantile (F c) s` is jointly measurable on all of `Γ × ℝ`, including s ∉ (0,1). This matters because `Measure.map` of a non-measurable map is a dirac.
- **`ZQ_measurable_uncurry`.** Joint measurability of `(c, x) ↦ F c x`, derived from left-continuity.
- **`ZQ_target1` and `ZQ_source1`.** The conditional one-dimensional quantile transform, and the conditional probability-integral transform. The latter holds under `Λ(ZQ_disc F) = 0`, where `ZQ_disc` is a measurable set with countable sections containing the discontinuities.
- **`ZQ_target` and `ZQ_source`.** The multi-coordinate (Rosenblatt) versions, for any `Q` on `Vec d × Vec d` and d.f.s satisfying `IsCondCDF`. Uniforms: `ZQ_U d = (Leb|(0,1))^d`.

## WP7b pipeline

1. **`ZQ_BI`: block independence.** It gives `ZQ_pairs_law`: the pairs `(U*_{n,k}, Ũ*_{n,k})` have joint law `Measure.pi (pairLaw …)`.
2. **Absolute continuity.**
   - `ZQ_topLaw_ac`: `topLaw ≪ δ₀ ⊗ Leb`.
   - `ZQ_pairLaw_ac`: `pairLaw ≪ Leb ⊗ Leb`. It uses independent sums, a translation argument, and the linear map `(a,b) ↦ (a+b, a−b)`.
   - From these, `ZQ_disc_null` shows that the discontinuity set is null, via a Fubini argument along one coordinate.
3. **`ZQ_multiblock`.** One level of the scheme for independent blocks.
4. **`ZQ_main`.** Induction on the depth `t`: the law of `(U_{N−t,k})_k` equals the law of `(U*_{N−t,k})_k`. It uses `ZQ_g_spec`, which shows that the depth-`t` scheme is a measurable function of the level-`(N−t)` block sums of `Y`.
