# Sec6a notes: Section 6, part a (`Zaitsev/Proofs/Sec6a.lean`)

## Proved

The file has no `sorry`. `#print axioms` (run on a copy) reports only `propext`, `Classical.choice` and `Quot.sound`. The olean is at `.lake/build/lib/lean/Zaitsev/Proofs/Sec6a.olean`. The file imports only `Zaitsev.Statements`.

### `Zaitsev.Proved.lemma_6_2`

- Proves (6.2)–(6.7).
- Its type is exactly `Zaitsev.lemma_6_2`, checked by `example … := rfl` in the file.
- The constants are c₁ = 1/100, c₂ = 1/200, c₆ = 1/200 and c₇ = 1/400. The others depend on `H`.

How the proof goes:

- **Density form.** `Z6a_Hh_eq` rewrites Ĥ_h(t) as `Z6a_F/Z6a_Z`, i.e. ∫ w(x)e^{hx}e^{itx}dx / ∫ w e^{hx}.
- **Decay.** Six integrations by parts, moving the derivatives onto `w` only (`Z6a_ibp_iter`), give |t|⁶|Ĥ_h(t)| ≤ B for |h| ≤ 2 (`Z6a_decay`).
- **(6.2).** Compactness plus a strict inequality: `Z6a_lt_one_gen` shows |φ(t)| < 1 for t ≠ 0 and any continuous compactly supported density. This gives `Z6a_sup_lt`, valid for any threshold ε > 0.
- **(6.3).** Third-order Taylor expansion around the conjugate mean (`Z6a_taylor_gen`), together with Var(H_h) ≥ 0.49 for |h| ≤ 1/100 (`Z6a_V_bound`).
- **(6.4).** Bounds |Ĥ| and t²|Ĥ| by const/(1+t²).
- **(6.5)–(6.7).** Exact factorisation `Z6a_Hsh_eq`: Ĥ*_h(t) = Ĥ_{h₀+h₁}(t₀+t₁)·Ĥ_{h₀−h₁}(t₀−t₁). From there, polynomial inequalities and Fubini on `Fin 2`.

### `Zaitsev.Proved.Z6a_smoothH_nonempty : Nonempty SmoothH`

An explicit `H` with variance exactly 1/2: w = (ψ(x−s) + ψ(x+s))/2, where ψ is a normed `ContDiffBump` supported in (−1/4, 1/4) and s = √(1/2 − Var ψ).

## Not proved: `claim_6_14`

I believe the statement is faithful and true; I found no defect in it. It is a single conjunction, and none of its class-A parts is available:

1. **`Klaw H d ∈ A_d(c)`** needs a bounded 1-D law in `A_1(c)`, i.e. `claim_1_2a` for d = 1. That is not proved in `ClassA.lean`. It would also need the induction `Klaw H (d+1) = prodLaw (Klaw H d) (Klaw H 1)` together with `lemma_2_7`.
2. **`Ψ(F) ∈ A_d(c₁₅τ)`**. Planned route:
   - Write Ψ(F) as `convV` of `Klaw` and M = ⅞δ₀ + ⅛L(2X), then use `classA_conv`.
   - For M, ψ = log(⅞ + ⅛e^{φ_X(2z)}) is analytic by composition, so no Osgood theorem is needed.
   - The difficulty is bounding |φ_X| on the *complex* ball from the real-direction bound (1.3). That needs polarisation over complex directions, using symmetry of `iteratedFDeriv`, followed by a Taylor estimate and a one-variable Cauchy estimate along s ↦ z + su.
   - I estimate 1000+ lines.
3. **C^∞ density of Ψ(F).** Feasible separately: p(x) = ∫ k(x − y) dL(μX)(y), via `HasCompactSupport.contDiff_convolution_right` with the measure L(μX). It does not close the claim on its own, so I did not do it.
4. **The sums part (6.15)** follows from part 2 plus `ClassA_sumLaw` / `classA_conv`.
