# WP13 notes: Section 9 (`Zaitsev/Proofs/Sec9.lean`)

## Status

- The file has no `sorry` and no `axiom`. `#print axioms`, run on a copy, reports only `propext`, `Classical.choice` and `Quot.sound` for `Z9_glue`, `thm_9_1_of_thm_1_5`, `thm_1_6_of_thm_1_5` and `thm_1_3_of_thm_1_5`.
- Hypotheses of the form `type_of% @Zaitsev.X` are the *types* of the sorry'd statements, so no `sorryAx` leaks in.
- Imports: `Easy`, `ClassA`, `Laplace`, `Quantile`.
- It compiles with about 19 harmless warnings (deprecated `if_pos`/`dif_pos`, unused section variables).
- Every reduction theorem is checked against `Statements.lean` by an `example … := rfl` on `type_of%`.

## Proved

| Lean name | Content | Conditional on |
|---|---|---|
| `Z9_glue` | Berkes–Philipp gluing lemma, general (standard Borel spaces); via `condDistrib` and `Kernel.parallelComp` | nothing |
| `thm_9_1_of_thm_1_5` | `type_of% thm_1_5 → type_of% thm_9_1` | Thm 1.5 |
| `thm_1_6_of_thm_9_1` / `thm_1_6_of_thm_1_5` | Theorem 1.6 | Thm 9.1 / Thm 1.5 |
| `thm_1_3_of_thm_9_1` / `thm_1_3_of_thm_1_5` | Theorem 1.3 | (Thm 9.1 or Thm 1.5) **and** Lemma 9.2 |

`Imported.Lemma214` and `Imported.Lemma215` simply pass through, exactly as in the statements.

**Not proved:** the unconditional `thm_9_1`, `thm_1_3`, `thm_1_6` and `lemma_9_2`.

## Reusable helpers

- **Product measures.**
  - `Z9_blk_law` and `Z9_blk_marg`: block reshaping of `Measure.pi`.
  - `Z9_pi_restrict`: the marginal of `Measure.pi` on an injective sub-index.
  - `Z9_pi_mul`, `Z9_pi_mul3`: independence products.
- **Moments of normalised sums** `c • Σ zᵢ`:
  - `Z9_S_mean`, `Z9_S_cov`, `Z9_S_third`: means, covariance and third moments.
  - `Z9_S_classA`: `A_d(|c|τ)`.
  - `Z9_gauss_sum`: `m c² = 1` ⇒ the normalised sum of i.i.d. `N(0,I)` is `N(0,I)`, proved via `cLaplace` and `charFunV`.
- **Standard Gaussian.**
  - `Z9_gauss_std`: `StdSummand d τ (stdGauss d)` for every `τ ≥ 0`.
  - `Z9_gauss_third`: its third moments vanish.
- **Other measure facts.**
  - `Z9_mom3_of_classA`: `ClassA ⇒ Mom3Finite`.
  - `Z9_covQuad_std`, `Z9_lamMax_std`: `B² = m` for standard summands.
- **Δ bookkeeping.**
  - `Z9_Delta_split`: `Δ ≤ 2^{M/2}Δ(blocks) + W(x) + W(y)`.
  - `Z9_Delta_restrict`.
- **`Z9_Rad`.** i.i.d. Rademacher coordinates: mean 0, covariance `I`, symmetric, `|·| ≤ 1`, and in `A_d(c)` uniformly in `d` (via `claim_1_2a` with `d = 1`, `remark_2_9`, and a reindexing).

## Deviations from the paper (all harmless)

- **Theorem 1.6** uses Rademacher vectors (`λ = 1`) for `η̃_m` instead of `√2 K`. Any bounded symmetric law with covariance `I` in `A_d(c)` will do.
- **No case `M > N` is needed for Theorems 1.3 and 1.6.** The family is padded with `N(0,I)` summands up to `2^N` with `N = max(M, ⌈log₂ n⌉)`, so `M ≤ N` always holds. Then `Lg(2^N/τ²) ≤ 2 Lg(n/τ²)` (`Z9_two_pow_N_bound`), and the coupling is restricted to the first `n` coordinates (`Z9_restrict_coupling`).
- **Theorem 9.1** uses `exp(u+v+w) ≤ (e^{3u}+e^{3v}+e^{3w})/3` instead of Hölder. The constants are `c₇ = min(c₃/5, 1/9)` and `c₈ = max(c₄, 4)`.
- **Exponents.** Theorem 1.6 uses 9.1 with `α' = 2α/3`; Theorem 1.3 uses `α' = α/2`. In 1.3 the factor `(1 + log d)^{3/2+α/2}` is absorbed using `log d ≤ d^ε/ε`.

## Lemma 9.2: is the statement true?

**Short answer.** I believe `Zaitsev.lemma_9_2`, as typed, is **true**. It is not formalised here, and Theorem 1.3 is proved only conditionally on it.

### The blueprint's worry, and where the cheap route fails

The blueprint (§4.3) worries that `η₁` is bounded only in max norm (`≲ log d`), so the "bounded support ⇒ `A_d(c·radius)`" route (`claim_1_2a`) gives `A_d(c√d log d)`. That worry is correct for that route, and the route is unusable.

### Why the statement is nevertheless true

The construction itself does give an absolute `c₇₀`. I checked this by hand:

1. **The rescaled layers are tiny in Euclidean norm.** In the layered law `F₁` (9.26), every piece with `j ≥ 2` is `s^{1/3} μ ζ_j/(dj)` with `|ζ_j|_∞ < Rj`. So its *Euclidean* norm is at most `2√d·Rj/(dj) = 2R/√d`, which is bounded by an absolute constant because `R = 4c₇₁(1+log d)`.
2. **The layer-1 piece inherits Euclidean exponential moments from `ξ`.** It is `s^{1/3}μζ₁` with `ζ₁ = ξ | {|ξ|_∞ < R}`, `q₁ ≥ 1/2` and `|s^{1/3}μ| ≤ 2`. Since `ξ ∈ A_d(1)` and `cov ξ = I`, (2.5) gives `E e^{a|⟨t,ζ₁⟩|} ≤ 2·2·e^{a²}` for Euclidean-unit `t` and `a ≤ 1/2`.
3. **`η₂` is small.** With `η₂ = √2 D₂^{1/2}K` and `‖D₂‖ ≤ 1/(4d)`, we have `‖η₂‖₂ ≤ 1/√2`.
4. **Uniform exponential moments.** Hence `sup_{‖t‖₂=1} E e^{a₀|⟨t,η⟩|} ≤ K₀`, with absolute `a₀, K₀`.
5. **Bound on the Laplace transform.** For complex `w`, `|⟨w,η⟩| ≤ ‖Re w‖|⟨t₁,η⟩| + ‖Im w‖|⟨t₂,η⟩|`. Therefore `|E e^{⟨w,η⟩} − 1| ≤ E|⟨w,η⟩|e^{|⟨w,η⟩|} ≤ C‖w‖`. So on a ball `‖w‖ ≤ r₀` (absolute `r₀`), `L_G` lies in `{|L−1| ≤ 1/2}`. This means `φ = log L_G` is analytic there with `|φ| ≤ 1`. Analyticity of `L_G` on all of ℂ^d holds because `G` has bounded support (the Banach-algebra argument of `Laplace.lean`).
6. **Cauchy estimate.** For `‖z‖ ≤ r₀/2`, apply the two-variable Cauchy estimate to `(λ₁,λ₂) ↦ φ(z + λ₁û + λ₂v̂)` on `|λᵢ| ≤ r₀/4`. This gives `|d_u d_v² φ(z)| ≤ 128 r₀^{-3} ‖u‖‖v‖² = 128 r₀^{-3} ‖u‖ covQuad G v`, because `cov G = I`.

So `G ∈ A_d(c₇₀)` with `c₇₀ = max(2/r₀, 128/r₀³)`, which is absolute.

The support bound and the moment identities (9.27)–(9.34) were already checked in the blueprint. Neither the claim nor the constants need to change.

### Simplification for a future formalisation

The infinite layer mixture (9.26) can be written as *one* measure: `(F.withDensity (w³/s)).map (x ↦ x/w(x))`, with `w = 1` on `{|x|_∞ < R}` and `w = dj` on layer `j`. Moments then follow from `integral_map` and `withDensity`, with no `tsum`.

### What is missing

- the moment and covariance bookkeeping (9.21)–(9.34), with Lemma 2.11 supplying the tails;
- the matrix square root `D₂^{1/2}` (CFC);
- the two-variable complex Cauchy estimate. `Sec6b.lean` (`Z6b_cauchy3`, complex polarisation) is building similar tools.

I estimate 1500+ lines of Lean.
