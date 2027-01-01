# zaitsev-kmt-lean

By **Shreya Dhar** (University of Chicago), with Claude (Anthropic's AI model). Every proof is checked by Lean.

This is a Lean 4 / Mathlib formalization of A. Yu. Zaitsev, *Multidimensional version of the results of Komlós, Major and Tusnády for vectors with finite exponential moments*, ESAIM: Probability and Statistics 2 (1998), 41–108.

The formalization states and proves 49 statements of the paper, including the main Theorem 1.3 and Corollary 1.4, as the hypothesis-free theorems `Zaitsev.X`.

- **Imported lemmas are proved.** The paper imports Lemmas 2.14 and 2.15 from Zaitsev (1996b). They are proved here as well.
- **No `sorry`.** The Lean code contains no `sorry`, `admit`, `axiom` or `native_decide`.
- **Standard axioms only.** Every theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.

## Where to read next

- `Zaitsev/README.md`: what is proved, how to build and verify, the file map, modelling choices, and the corrections to the paper found during the formalization. Start here.
- `Zaitsev/NOTES.md`: consolidated development notes, constants, and a record of the cleanup.
- `Zaitsev/docs/`: blueprints, plans and the original per-file notes.
- The papers themselves (Zaitsev 1998, ESAIM P&S; Zaitsev 1996) are not included for copyright reasons.

## Build

The project uses Lean 4.36.0 and Mathlib v4.36.0.

```
lake exe cache get
lake build Zaitsev
lake env lean tools_zaitsev/verify.lean
```
