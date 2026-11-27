# WP0 report: statement skeleton for Zaitsev (1998)

Files (all compile with `lc.sh`; oleans in `.lake/build/lib/lean/Zaitsev/`):
- `Zaitsev/Defs.lean`: definitions only. No `sorry`, no warnings.
- `Zaitsev/Imported.lean`: `Imported.Lemma214` and `Imported.Lemma215` as `def … : Prop`. No axioms, no `sorry`.
- `Zaitsev/Statements.lean`: 49 theorems, each `:= by sorry`. The only warnings are "declaration uses sorry".
- `Zaitsev.lean` imports Basic, Defs, Imported and Statements, and compiles.

The page images (PDF rendered with PDFKit) were re-read for §§2–9 statement shapes.

## Statement ↔ paper number

| Lean name | Paper | Uses imports |
|---|---|---|
| `thm_1_3` | Thm 1.3, (1.4) | 214, 215 |
| `claim_1_4a` | p.43 "F ∈ A_d(c(F))" | – |
| `cor_1_4` | Cor 1.4, (1.5) | 214, 215 |
| `thm_1_5` | Thm 1.5 | 214, 215 |
| `thm_1_6` | Thm 1.6, (1.6)–(1.7) | 214, 215 |
| `remark_1_7` | Remark 1.7 | – |
| `claim_1_2a` | p.42–43 (bounded case) | – |
| `classA_mono`, `classA_conv`, `gaussian_mem_classA`, `classA_zero_iff` | p.48 facts (a), (b), (c) | – |
| `eq_2_2` | (2.2) | – |
| `remark_2_3` | Remark 2.3 (same moments ⇒ R(τ,0)) | – |
| `lemma_2_4` | Lemma 2.4, (2.4)–(2.6), b) | – |
| `lemma_2_5` | Lemma 2.5 | – |
| `cor_2_6` | Cor 2.6 | – |
| `lemma_2_7`, `lemma_2_8` | Lemmas 2.7, 2.8 | – |
| `remark_2_9` | Remark 2.9 (finite products) | – |
| `lemma_2_11` | Lemma 2.11, (2.9) | – |
| `Imported.Lemma214`, `Imported.Lemma215` | Lemmas 2.14, 2.15 (Props) | – |
| `lemma_3_1`, `lemma_3_2`, `lemma_3_3` | Lemmas 3.1–3.3 | 214 |
| `lemma_4_1`, `lemma_4_2`, `lemma_4_3` | Lemmas 4.1–4.3 | 214, 215 |
| `claim_5_0` | Claim 5.0 (correctness of the scheme, p.68) | – |
| `eq_5_12` | (5.12) | – |
| `lemma_5_1`, `cor_5_3`, `remark_5_4` | Lemma 5.1 (5.13), Cor 5.3, Remark 5.4 | – |
| `lemma_6_1` | Lemma 6.1 | – |
| `lemma_6_2` | Lemma 6.2, (6.2)–(6.7) | – |
| `claim_6_14` | (6.14) + (6.15) + C^∞ density | – |
| `thm_6_4` | Thm 6.4, (6.16) | 214 |
| `lemma_6_5` | Lemma 6.5, (6.17)–(6.18) | 214 |
| `claim_6_61` | (6.61) with (6.62) | 214 |
| `remark_7_1` | Remark 7.1 | – |
| `lemma_7_2` | Lemma 7.2, (7.2)–(7.3) | 214, 215 |
| `claim_8_0` | Claim 8.0 (construction (8.8) gives the right laws) | – |
| `eq_8_9` | (8.9) | – |
| `eq_8_14` | (8.11)–(8.14) | – |
| `lemma_8_1`, `lemma_8_2`, `lemma_8_3` | Lemmas 8.1–8.3 | 214, 215 |
| `eq_8_98_8_100` | (8.94)–(8.98), (8.100) | 214, 215 |
| `thm_9_1` | Thm 9.1 | 214, 215 |
| `lemma_9_2`, `lemma_9_3` | Lemmas 9.2, 9.3 | – |

## Modelling choices

- **Spaces and norms.** `Vec d = Fin d → ℝ`, and Mathlib's `‖·‖` on it is the paper's max norm `|·|`. The paper's Euclidean norm is `enorm2`.
- **Laws, couplings and independence.**
  - Laws are measures on `Vec d`.
  - Independence of summands inside a law is built with `bind` (in `convV`, `prodLaw`, `Wlaw`/`Psi`). This avoids SFinite instance issues.
  - Couplings are measures on pairs, with marginals given by `Measure.pi` or `Measure.infinitePi`.
- **Exponential moments use `∫⁻`.** All exponential-moment bounds are written with `∫⁻ ofReal (exp …)`. With a Bochner integral, a non-integrable integrand would make a bound trivially true.
- **`ClassA` uses an existential log.** It asserts *some* analytic `φ` with `φ 0 = 0` and `exp φ = ` Laplace transform. `PairR` is the general ε-version (2.3), with D = D₁ + D₂.
- **`ClassAstar` is specialised to cov = σ²I.** Then det D = σ^{2d} and ⟨D⁻¹v,v⟩^{1/2} = ‖v‖/σ. The (2π)^{-d} factor is moved to the right-hand side.
- **The dyadic scheme (§5) is fully defined.** It is written for any `CDFSystem`: conditional d.f.s using the paper's convention P{π_j < t | …}, which is left-continuous, and the quantile sup{x : F(x) ≤ t}.
  - `IsCDFSystem` says the system is a version of the regular conditional d.f.s of (U*_{n,k}, Ũ*_{n,k}).
  - Because of this, the pointwise estimates (Lemmas 6.5, 7.2, 8.1 and (6.61)) are stated `∀ᵐ y`. Theorems 6.4 and 8.x hold for every version.
  - Sequences are `ℕ → Vec d` with 0-based indices. `ext0`/`restr` convert to and from `Fin (2^N)`. The paper's 1-based `j` is kept wherever the paper uses it (`lIdx`, the §8 indices).
- **The §8 construction (8.8) is fully defined** (`S8Data`, `Ylev`, `Zlev`, `Xt`).
  - `K = (N−M)/p` mixed levels; level `K` is the final §5 step with all-ξ̃ targets.
  - The random indices β_j(N), β_i(N−p) and ν, and the quantities ρ, γ, δ, U₀^{(n)} and S₀^{{n}}, follow (8.15)–(8.39) as printed.
  - Naming discrepancy: the paper calls (8.15)/(8.16) "μ" and (8.35)/(8.36) "ν". The blueprint has these swapped. γ_j(N) uses ν, i.e. (8.35). μ itself is not needed in any statement, so it is not defined.
- **`H` is the paper's law exactly:** the structure has a field `var_half : ∫ x² w = 1/2`, and Ψ uses α = 1/2. I did not use the blueprint's generalised variance s_H. With a general s_H the explicit constants exp(−t²/6) and exp(−‖t‖²/3) in (6.3) and (6.6) would be false for small s_H. WP5 must therefore construct such an H.
  - Constants in §§6–8 are quantified after `∀ H`, matching "H fixed, constants absolute".
- **Imported lemmas.** Specialisations, all of which make the import weaker:
  - D = σ²I and τ > 0;
  - the paper's dimension d is our d+1;
  - the conclusions hold for every continuous density, and existence of such a density is part of the conclusion;
  - h'(x') is chosen by `Classical.epsilon`, and the import asserts its defining property;
  - θ-notation is written as a log-ratio bound;
  - (2.24) is stated with an explicit `HasDerivAt`.

  The max norm is used in the hypotheses on x' and the Euclidean norm in the conclusions, exactly as on p.51–52.

## Faithfulness doubts

1. **`claim_6_61` is a reconstruction.** The paper only says "same arguments as KMT pp.120–121". I replaced the event A with the smallness condition d^{3/2}τ ≤ c·2^{M/2} plus the level-M block bound.
2. **Lemmas 8.1–8.3 and (8.98) are stated for all a₁ ≤ ā and a₂ ≤ min(ā, a₁²)**, not for the exact formulas (8.3). This assumes the proof only uses upper bounds on a₁ and a₂. a₃, a₄ and a are quantified after a₁, a₂, which themselves depend only on v. If this assumption fails, restate with the explicit (8.3) formulas.
3. **(8.100) padding.** Laws beyond 2^N are whatever satisfies `Sec8Hyp`; the paper uses copies of L(ξ̃₁) and L(η̃₁). This is a generalisation.
4. **`claim_5_0` is generalised:** it is stated without the A_d(cτ) assumption and for any versions of the r.c.d.f.s. I believe it is true: G(V) is uniform when Y is absolutely continuous, and null-set changes don't matter.
5. **Lemma 2.11:** for B = 0 the Lean tail bound is trivial (x²/0 = 0 in Lean). `0 < τ` and `1 ≤ d` are assumed.
6. **Omitted:** the Prokhorov inequality (p.48 (d), never used, as the blueprint recommends); the Bernstein-type and infinitely divisible parts of Claim 1.2a; and (7.1), which follows from `claim_6_14` and `classA_mono`.
7. **`1 ≤ d` was added** in the main theorems, and `1 ≤ p` in Lemma 7.2.
8. **Vacuity checks.**
   - Hypotheses are jointly satisfiable, e.g. by Gaussians or Ψ-type laws.
   - Conclusions use strict or nontrivial bounds with `∫⁻`.
   - `remark_5_4` and `eq_5_12` are elementary by nature.
   - No statement assumes `False`-like data.
