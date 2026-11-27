# Final.lean: notes and coverage table

`Zaitsev/Proofs/Final.lean` proves `Zaitsev.Proved.thm_9_1`, `thm_1_6`, `thm_1_3`, `cor_1_4`
by plugging `Zaitsev.Proved.thm_1_5` (Sec8e) and `Zaitsev.Proved.lemma_9_2` (Sec9b) into the
reductions `thm_9_1_of_thm_1_5`, `thm_1_6_of_thm_1_5`, `thm_1_3_of_thm_1_5` (Sec9) and
`cor_1_4_reduction` (Cor14). Each has an `example : type_of% @Zaitsev.Proved.X = type_of% @Zaitsev.X := rfl`
check. `#print axioms` (run on a scratch copy) gives `[propext, Classical.choice, Quot.sound]`
for all four (and for `thm_1_5`, `lemma_9_2`).

## Coverage of the 49 statements of `Statements.lean`

Computed by script: theorem names in `Statements.lean` minus `theorem`/`lemma` names declared
in `Proofs/*.lean` (all inside `namespace Zaitsev.Proved`, each with a `type_of%` rfl check in
the same file). The column "Imported" lists the explicit hypotheses
`h214 : Imported.Lemma214`, `h215 : Imported.Lemma215` kept as in `Statements.lean`.
No `sorry`/`admit`/`axiom`/`native_decide` occurs in `Proofs/*.lean`.

| Statement | Proved as | File | Imported |
|---|---|---|---|
| `Zaitsev.thm_1_3` | `Zaitsev.Proved.thm_1_3` | `Proofs/Final.lean` | h214, h215 |
| `Zaitsev.claim_1_4a` | `Zaitsev.Proved.claim_1_4a` | `Proofs/Cor14.lean` | — |
| `Zaitsev.cor_1_4` | `Zaitsev.Proved.cor_1_4` | `Proofs/Final.lean` | h214, h215 |
| `Zaitsev.thm_1_5` | `Zaitsev.Proved.thm_1_5` | `Proofs/Sec8e.lean` | h214, h215 |
| `Zaitsev.thm_1_6` | `Zaitsev.Proved.thm_1_6` | `Proofs/Final.lean` | h214, h215 |
| `Zaitsev.remark_1_7` | `Zaitsev.Proved.remark_1_7` | `Proofs/Easy.lean` | — |
| `Zaitsev.claim_1_2a` | `Zaitsev.Proved.claim_1_2a` | `Proofs/Laplace.lean` | — |
| `Zaitsev.classA_mono` | `Zaitsev.Proved.classA_mono` | `Proofs/ClassA.lean` | — |
| `Zaitsev.classA_conv` | `Zaitsev.Proved.classA_conv` | `Proofs/ClassA.lean` | — |
| `Zaitsev.gaussian_mem_classA` | `Zaitsev.Proved.gaussian_mem_classA` | `Proofs/ClassA.lean` | — |
| `Zaitsev.classA_zero_iff` | `Zaitsev.Proved.classA_zero_iff` | `Proofs/ClassA.lean` | — |
| `Zaitsev.eq_2_2` | `Zaitsev.Proved.eq_2_2` | `Proofs/ClassA.lean` | — |
| `Zaitsev.remark_2_3` | `Zaitsev.Proved.remark_2_3` | `Proofs/ClassA.lean` | — |
| `Zaitsev.lemma_2_4` | `Zaitsev.Proved.lemma_2_4` | `Proofs/ClassA.lean` | — |
| `Zaitsev.lemma_2_5` | `Zaitsev.Proved.lemma_2_5` | `Proofs/ClassA.lean` | — |
| `Zaitsev.cor_2_6` | `Zaitsev.Proved.cor_2_6` | `Proofs/ClassA.lean` | — |
| `Zaitsev.lemma_2_7` | `Zaitsev.Proved.lemma_2_7` | `Proofs/ClassA.lean` | — |
| `Zaitsev.lemma_2_8` | `Zaitsev.Proved.lemma_2_8` | `Proofs/ClassA.lean` | — |
| `Zaitsev.remark_2_9` | `Zaitsev.Proved.remark_2_9` | `Proofs/ClassA.lean` | — |
| `Zaitsev.lemma_2_11` | `Zaitsev.Proved.lemma_2_11` | `Proofs/Easy.lean` | — |
| `Zaitsev.lemma_3_1` | `Zaitsev.Proved.lemma_3_1` | `Proofs/Sec3.lean` | h214 |
| `Zaitsev.lemma_3_2` | `Zaitsev.Proved.lemma_3_2` | `Proofs/Sec3.lean` | h214 |
| `Zaitsev.lemma_3_3` | `Zaitsev.Proved.lemma_3_3` | `Proofs/Sec3.lean` | h214 |
| `Zaitsev.lemma_4_1` | `Zaitsev.Proved.lemma_4_1` | `Proofs/Sec4.lean` | h214, h215 |
| `Zaitsev.lemma_4_2` | `Zaitsev.Proved.lemma_4_2` | `Proofs/Sec4.lean` | h214, h215 |
| `Zaitsev.lemma_4_3` | `Zaitsev.Proved.lemma_4_3` | `Proofs/Sec4.lean` | h214, h215 |
| `Zaitsev.claim_5_0` | `Zaitsev.Proved.claim_5_0` | `Proofs/Quantile.lean` | — |
| `Zaitsev.eq_5_12` | `Zaitsev.Proved.eq_5_12` | `Proofs/Easy.lean` | — |
| `Zaitsev.lemma_5_1` | `Zaitsev.Proved.lemma_5_1` | `Proofs/Easy.lean` | — |
| `Zaitsev.cor_5_3` | `Zaitsev.Proved.cor_5_3` | `Proofs/Easy.lean` | — |
| `Zaitsev.remark_5_4` | `Zaitsev.Proved.remark_5_4` | `Proofs/Easy.lean` | — |
| `Zaitsev.lemma_6_1` | `Zaitsev.Proved.lemma_6_1` | `Proofs/Easy.lean` | — |
| `Zaitsev.lemma_6_2` | `Zaitsev.Proved.lemma_6_2` | `Proofs/Sec6a.lean` | — |
| `Zaitsev.claim_6_14` | `Zaitsev.Proved.claim_6_14` | `Proofs/Sec6b.lean` | — |
| `Zaitsev.thm_6_4` | `Zaitsev.Proved.thm_6_4` | `Proofs/Sec6h.lean` | h214 |
| `Zaitsev.lemma_6_5` | `Zaitsev.Proved.lemma_6_5` | `Proofs/Sec6e.lean` | h214 |
| `Zaitsev.claim_6_61` | `Zaitsev.Proved.claim_6_61` | `Proofs/Sec6f.lean` | h214 |
| `Zaitsev.remark_7_1` | `Zaitsev.Proved.remark_7_1` | `Proofs/Easy.lean` | — |
| `Zaitsev.lemma_7_2` | `Zaitsev.Proved.lemma_7_2` | `Proofs/Sec7e.lean` | h214, h215 |
| `Zaitsev.claim_8_0` | `Zaitsev.Proved.claim_8_0` | `Proofs/Sec8a.lean` | — |
| `Zaitsev.eq_8_9` | `Zaitsev.Proved.eq_8_9` | `Proofs/Easy.lean` | — |
| `Zaitsev.eq_8_14` | `Zaitsev.Proved.eq_8_14` | `Proofs/Easy.lean` | — |
| `Zaitsev.lemma_8_1` | `Zaitsev.Proved.lemma_8_1` | `Proofs/Sec8c.lean` | h214, h215 |
| `Zaitsev.lemma_8_2` | `Zaitsev.Proved.lemma_8_2` | `Proofs/Sec8c.lean` | h214, h215 |
| `Zaitsev.lemma_8_3` | `Zaitsev.Proved.lemma_8_3` | `Proofs/Sec8c.lean` | h214, h215 |
| `Zaitsev.eq_8_98_8_100` | `Zaitsev.Proved.eq_8_98_8_100` | `Proofs/Sec8d.lean` | h214, h215 |
| `Zaitsev.thm_9_1` | `Zaitsev.Proved.thm_9_1` | `Proofs/Final.lean` | h214, h215 |
| `Zaitsev.lemma_9_2` | `Zaitsev.Proved.lemma_9_2` | `Proofs/Sec9b.lean` | — |
| `Zaitsev.lemma_9_3` | `Zaitsev.Proved.lemma_9_3` | `Proofs/Easy.lean` | — |

## Not proved

None: all 49 statements have a proof (with `claim_1_2a` in `Proofs/Laplace.lean`).
The only remaining assumptions are the imported Lemmas 2.14 and 2.15 (`Zaitsev.Imported`),
which appear as explicit hypotheses exactly where `Statements.lean` has them.
