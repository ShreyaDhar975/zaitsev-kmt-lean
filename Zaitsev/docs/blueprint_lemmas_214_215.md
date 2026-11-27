# Blueprint: proving `Imported.Lemma214` / `Imported.Lemma215` (Zaitsev 1996b, Lemmas 6.1 and 7.1)

Target: Lean 4 v4.36.0 / Mathlib (as pinned in `lake-manifest.json`), lake lib `Zaitsev`.
Source: A. Yu. Zaitsev, *Estimates for the quantiles of smooth conditional distributions and the
multidimensional invariance principle*, Sib. Math. J. 37 (1996) 706–729 (English pagination;
PDF page = journal page − 705). Every formula below was read off rendered page images of
`sources/zaitsev1996b.pdf` (PDFKit Swift script, 2× scale), not from the garbled text dump.
Formula `(k.n)` = formula (n) of §k of 1996b; bare `(n)` = formula of the lemma under discussion.
ESAIM numbers are written "ESAIM (2.17)" etc.

Notation (as in 1996b): `|x|` max norm, `‖x‖` Euclidean, `θ` = a quantity with `|θ| ≤ 1`
(complex where the left side is complex), `c, c₁, …` absolute constants, `F̄(h)` conjugate
(Cramér-tilted) law, `ξ̄(h)` a vector with that law, `D(h) = cov ξ̄(h)`, `Φ(F)` Gaussian law with
the same mean/covariance, `φ(F,z) = log E e^{⟨z,ξ⟩}`, `x' ∈ ℝ^{d-1}` first `d−1` coordinates,
`D'` the upper-left `(d−1)×(d−1)` block.

---------------------------------------------------------------------------------------------

## 0. Executive summary

* 1996b proves Lemmas 6.1/7.1 from a tower: §1 cumulant facts (Lemmas 1.1–1.4, **all quoted
  without proof** from Zaitsev 1986 and from "[21]", which is a mis-citation, see §5), §2–§3
  uniform local CLTs by Fourier inversion (Lemmas 2.1, 3.1), §4–§5 non-uniform local CLTs by
  the saddle-point/Cramér-tilt method (Lemmas 4.1, 5.1), §6–§7 the conditional versions.
  §8 (quantiles) is **not** needed. ESAIM Section 3–4 re-do it in a different way.
* The proofs are standard but full of "easily", "choosing c sufficiently small", and typos.
  None of the gaps I found is fatal. All can be fixed, mostly by restating internal lemmas
  with slightly different region constants (§5).
* The biggest **infrastructure** gaps in Mathlib:
  1. "a probability measure on ℝ^d with integrable characteristic function has a bounded
     continuous density given by the inversion formula (and C¹ when `⟨t,v⟩F̂(t)` is
     integrable)";
  2. the density / Fourier transform of a nondegenerate Gaussian with **general** covariance.
* Internal lemmas must be stated for **general** covariance operators. They are applied to
  tilted laws `F̄(h)` with covariance `D(h) ≠ σ²I`. Our `ClassAstar` (specialised to `σ²I`)
  is therefore **not** reusable as the internal hypothesis. A general-`D` version is needed.
* Estimate: **≈ 9–13k lines of Lean in 12 work packages**, i.e. about 0.6–0.9× the ≈15k lines
  already spent on ESAIM §§3–7. Riskiest: Fourier-inversion infrastructure (WP-B) and Lemma 5.1
  (WP-I).

---------------------------------------------------------------------------------------------

## 1. Statements of 1996b Lemmas 6.1, 7.1 and comparison with `Imported.lean`

### 1.1 Lemma 6.1 (p. 719–720)

Assume `τ ≥ 0`, and
`F = L(ξ) ∈ A*_d(τ,4,4)`; moreover, if `d > 1`, then `F' = L(ξ') ∈ A*_{d−1}(τ,4,4)`. (6.1.1)

Suppose `Eξ = 0` and `ξ_d` is uncorrelated with `ξ_1,…,ξ_{d−1}`. Let `σ² = ⟨De_d,e_d⟩ = Eξ_d² > 0`
be the **minimal eigenvalue** of `D = cov F`. Let `p` be the density of `ξ`, `p'` the density of
`ξ'`, and `p^{(d)}(x_d | x') = p(x)/p'(x')` (for `d = 1`, `p^{(1)}(x_1|x') = p(x)`). Let `K_d = K_{d,x'}`
be the corresponding conditional law. Then there are absolute `c₁,…,c₆` such that the following
hold for `τd^{3/2}/σ ≤ c₁` and `|(D')^{-1/2}x'| ≤ c₂σ/(d^{3/2}τ)` (**max norm**; for `d = 1` all
`x'`-quantities are 0).

* For `d ≥ 2` there is `h' = h'(x') ∈ ℝ^{d−1}` with `Eξ̄'(h') = x'`. Put `h = (h',0) ∈ ℝ^d` (`h = 0` if
  `d = 1`), `y = (0,…,0,y_d)`, `y_d = E⟨ξ̄(h),e_d⟩`. Then
  `|y_d| ≤ 2.88τ‖(D')^{-1/2}x'‖² ≤ 2.88τ‖x'‖²/σ²`. (3)
* If `|x_d| ≤ c₃σ²/(dτ)`, the density `v` of `H_d = K_d E_{−y_d}` satisfies
  `v(x_d) = φ_σ(x_d) exp(θ c₄ (τ/σ)(d^{3/2} + d‖(D')^{-1/2}x'‖(1 + x_d²/σ²) + |x_d|³/σ³))`, (4)
  `(2√(2π)σ)^{-1} e^{−x_d²/σ²} ≤ v(x_d) ≤ 2(√(2π)σ)^{-1} e^{−x_d²/(4σ²)}`. (5)
* For all `x_d`: `v(x_d) ≤ (c₅/σ) exp(−min{x_d²/(4σ²), c₆|x_d|/(dτ)})`. (6)

### 1.2 Lemma 7.1 (p. 722–723)

`τ ≥ 0`, `(F₁,F₂) ∈ R_d(τ,0)`, `F_k ∈ A*_d(τ,4,4)` and (if `d > 1`) `F'_k ∈ A*_{d−1}(τ,4,4)`.
`Eξ₁ = Eξ₂ = 0`, last coordinates uncorrelated with the others, and a **common** covariance
`D = D₁ = D₂` with minimal eigenvalue `σ² = ⟨De_d,e_d⟩`. Densities `p_k`, `p'_k`, conditionals
`p_k^{(d)}`, `K_{k,d}` as in 6.1. There are absolute `c₁,…,c₅` such that, for `τd^{3/2}/σ ≤ c₁`
and `|(D')^{-1/2}x'_k| ≤ c₂σ/(d^{3/2}τ)`, `k = 1,2`:

* there are `h'_k` with `Eξ̄'_k(h'_k) = x'_k`; put `h_k = (h'_k,0)`;
  `Λ = ‖(D')^{-1/2}x'_1 − (D')^{-1/2}x'_2‖` and `Γ = max_k ‖(D')^{-1/2}x'_k‖`; (3)
* `y_{k,d} = E⟨ξ̄_k(h_k),e_d⟩` satisfies `|y_{1,d} − y_{2,d}| ≤ c₃(τ²σ^{-1}Γ³ + τΛΓ)`; (4)
* the densities `v_k` of `K_{k,d}E_{−y_{k,d}}` satisfy, for `|w| ≤ c₄σ²/(dτ)`,
  `v₁(w) = v₂(w) exp(θ c₅ (τ²/σ²)(d² + (Γ² + στ^{-1}Λ)(d + w²/σ²) + w⁴/σ⁴))`; (5)
* for `8σ ≤ w ≤ c₄σ²/(dτ)`: `(log v_k)'(w) ≤ −w/(8σ²)` and `(log v_k)'(−w) ≥ w/(8σ²)`. (6)

### 1.3 Faithfulness of `Imported.Lemma214` / `Lemma215`

I checked them against the above, using the definitions in `Defs.lean` (`ClassAstar`, `Hyp214`,
`Hyp215`, `hPrime`, `y0`, `condDensShift`, `margDens`, `PairR`).

| Item | 1996b | Lean | Verdict |
|---|---|---|---|
| dimension | `d` | `d+1`, `x' : Vec d` | faithful; Lean `d = 0` ↔ paper `d = 1` (vacuous `x'`) |
| covariance | general `D`, last coordinate uncorrelated, `σ²` = min eigenvalue | `HasCovScalar F σ²` (`D = σ²I`) | **specialisation** (weaker, safe); implies uncorrelatedness and min-eigenvalue `σ²` |
| `A*` | (1.24)–(1.25) with `det D`, `⟨D^{-1}v,v⟩` | `ClassAstar` with `det D = σ^{2d}`, `‖v‖/σ`, factor `(2π)^d` moved right | faithful for `D = σ²I`; region `1 ≤ ρ‖t‖τd` matches |
| `τ` | `τ ≥ 0` | `0 < τ` | specialisation (safe) |
| smallness | `τd^{3/2}/σ ≤ c₁`, `|(D')^{-1/2}x'| ≤ c₂σ/(d^{3/2}τ)` | `τ(d+1)^{3/2} ≤ c₁σ`, `‖x'‖ ≤ c₂σ²/((d+1)^{3/2}τ)` (sup norm) | faithful (`(D')^{-1/2}x' = x'/σ`) |
| `h'` | "there is a parameter `h'`" | `hPrime` = `Classical.epsilon` + assert `‖h'‖τ < 1 ∧ mean = x'` | faithful **only via uniqueness** of the solution on `{‖h‖τ < 1}`. 1996b never states uniqueness; we must prove it (strict convexity, WP-D) |
| (3) | `|y_d| ≤ 2.88τ‖x'‖²/σ²` | `|y0| ≤ 2.88 τ ‖x'‖₂²/σ²` | faithful |
| (4),(5) | `|x_d| ≤ c₃σ²/(dτ)` | `|w| ≤ c₃σ²/((d+1)τ)`, log-form with `0 < v` | faithful (θ-form ↔ `|log(v/φ_σ)| ≤ …`) |
| (6) | `c₅/σ · exp(−min{…})` | same | faithful |
| density | "the density `p`, the density `p'` of `ξ'`" | **every** continuous density `p`; `p' := margDens p = ∫ p(x',w)dw`; existence of a continuous `p` is a *conclusion* | stronger in form but equivalent. Needs two extra facts not in the paper: existence of a continuous density, and that `x' ↦ ∫p(x',w)dw` equals the continuous density of `ξ'` **everywhere** (see §5, G11) |
| 7.1 (5) | constant `c₅`, range `c₄` | `c₁₁`, range `c₁₀` | faithful |
| 7.1 (6) | derivative of `log v_k` (existence implicit) | `∃ D, HasDerivAt … ∧ D ≤ −w/(8σ²)`; same range constant as (5) | faithful; differentiability must be proved (from (1.25) via Fourier, G12) |
| 7.1 positivity | implicit | `0 < v₁ w ∧ 0 < v₂ w` | follows from 6.1 (5) applied to each `F_k` (`Hyp215` contains `Hyp214` for both) |
| 7.1 densities | given | `p₁ p₂` arbitrary continuous densities (hypotheses) | faithful |

**Conclusion.** Both Props are faithful specialisations of 1996b. There are three hidden proof
obligations that 1996b does not discharge: uniqueness of `h'`, everywhere-equality of the
marginal density, and differentiability. No statement change is needed.

---------------------------------------------------------------------------------------------

## 2. Dependency tree

```
Lemma214 (Lean) ── glue G ── 6.1 ──┬── 4.1 ──┬── 1.2 (saddle point) ── 1.1(9),(10) ── A-calculus
                                   │         ├── 2.1 ── 1.1(11), Fourier inversion, Gaussian integrals
                                   │         └── 1.1(7),(12),(13), tilted-density (1.3)
                                   ├── 1.1(b),(9),(12) ; Remark 1.1 ; A*-stability (S)
                                   └── 2.1 (for (6)) ; 1.1(10)
Lemma215 (Lean) ── glue G ── 7.1 ──┬── 5.1 ──┬── 1.2, 1.3, 1.4, 3.1 ── 1.4(23), Fourier inversion
                                   │         └── conjugate-pair lemma (P) ── 1.3, 1.4(b)
                                   ├── 4.1(3) (derivative)
                                   ├── 1.1(8),(1.21), 1.3, 1.4(b), (P), (S)
                                   └── 6.1 (positivity only, via Hyp214)
```

Lean line estimates are for proofs written against an explicit-constant style (see §4, design
rules). Difficulty: E easy, M medium, H hard, VH very hard.

### 2.0 Infrastructure (not lemmas of 1996b)

**I1. Fourier inversion for measures on `Vec d`.** — H, 600–900 lines.
If `μ` is a probability measure on `Vec d` and `μ̂ ∈ L¹`, then
`p(x) := (2π)^{-d} ∫ e^{−i⟨t,x⟩} μ̂(t) dt` is real, `≥ 0`, continuous, bounded by `(2π)^{-d}‖μ̂‖₁`,
and `μ = p·Leb`. If moreover `⟨t,v⟩μ̂(t) ∈ L¹`, then `p` is differentiable in direction `v`, with
`d_v p(x) = (2π)^{-d} ∫ (−i⟨t,v⟩) e^{−i⟨t,x⟩} μ̂(t) dt`, continuous. A continuous density is unique
everywhere.
*Sketch.*
* Transfer to `EuclideanSpace ℝ (Fin d)`; `ClassA_ext_charFunV` already does this kind of transfer.
* For Schwartz `g`: `∫ g dμ = ∫ 𝓕g · μ̂` and `∫ g p = ∫ 𝓕g · μ̂` (Fubini twice), so the two agree.
* Nonnegativity: test against bumps and use continuity.
* Total mass and characteristic function: take `g_R ↑ 1` and `e^{i⟨s,x⟩}g_R`, then dominated convergence.
* Conclude with `Measure.ext_of_charFun`.
* Derivative: `hasFDerivAt_integral_of_dominated_of_fderiv_le`.

The input condition comes from `A*`: `μ̂` is bounded by 1 on the bounded set `{ρ‖t‖τd < 1}` and
integrable on its complement by (1.24).

**I2. Gaussian integrals for a general positive-definite form.** — M/H, 400–600 lines.
Define the normaliser `G_d(D) := (2π)^{-d} ∫ e^{−⟨Dt,t⟩/2} dt`, which equals `(2π)^{-d/2}(det D)^{-1/2}`.
Needed facts:
* (a) **scaling.** If `(1−ε)⟨Dt,t⟩ ≤ ⟨D̃t,t⟩ ≤ (1+ε)⟨Dt,t⟩`, then `G(D̃) = G(D)·exp(θ·d·ε)` for `ε ≤ 1/2`.
  Proof by monotonicity and `integral_comp_smul`; no determinants needed.
* (b) **Gaussian Fourier transform** (2.12 used as the density formula of `Φ`):
  `(2π)^{-d} ∫ e^{−i⟨t,x⟩−⟨Dt,t⟩/2} dt = G(D) e^{−⟨D^{-1}x,x⟩/2}`.
  Proof: diagonalise `D` (`Matrix.IsHermitian` spectral theorem) and change variables, then use
  Mathlib `integral_cexp_neg_mul_sum_add`, or use a square root (`ClassA_psd_factor`) with
  `fourier_gaussian_innerProductSpace'`.
* (c) (2.15): `(2π)^{-d} ∫ ⟨t,v⟩² e^{−⟨Dt,t⟩/2} dt = G(D)⟨D^{-1}v,v⟩`.
* (d) tail: `(2π)^{-d} ∫_{‖t‖τd ≥ r} e^{−⟨Dt,t⟩/2} ≤ c·(τd/σ)·G(D)` when `τd^{3/2}/σ ≤ c₂` (2.14).
* (e) `G_d(σ²I) = (2πσ²)^{-d/2}`, and for block-diagonal `D` the normaliser factors.

**I3. Quadratic-form / matrix toolkit.** — M, 300–500 lines.
* Covariance matrix of a measure as a `Matrix`; it is PD when its min eigenvalue is `> 0`.
* `⟨D^{-1}x,x⟩ = sup_u (2⟨u,x⟩ − ⟨Du,u⟩)`.
* Loewner comparisons: `(1±ε)`-comparability passes to inverses.
* Polarization: if `B` is symmetric bilinear with `|B(u,u)| ≤ εA(u,u)`, then `|B(u,v)| ≤ ε√(A(u,u)A(v,v))`.
* Min eigenvalue = inf of the Rayleigh quotient.
* `(D(h)^{-1})_{dd}` versus `σ^{-2}`, the replacement of (6.16)/(7.32). This avoids adjugates/Cramer
  via `κ_dd = ⟨D(h)^{-1}e_d,e_d⟩` and the Loewner comparison.
* `‖x‖ ≤ √d |x|`.

**I4. Tilting calculus.** — M, 300–400 lines.
* (1.3) density of `F̄(h)` is `e^{⟨h,x⟩}p(x)/Ee^{⟨h,ξ⟩}`.
* `\hat{F̄(h)}(t) = exp(φ(h+it) − φ(h))`. The project already has `Z6c_charFun_eq`.
* Remark 1.1 `F̄(h₁)(h₂) = F̄(h₁+h₂)`: Mathlib `tilted_tilted`.
* `E ξ̄(h) = ∇φ(h)` and `cov ξ̄(h) = ∇²φ(h)`: done, `ClassA_d12`.
* For `h = (h',0)`: `L(ξ̄(h)') = L(ξ̄'(h'))` (6.12).
* Translation invariance of `A_d(τ)`, `A*`, `R_d(τ,ε)`, needed for centring `ξ̄(h) − Eξ̄(h)`.
* `Ee^{⟨h,ξ⟩−⟨h,x⟩}` bookkeeping (6.9)–(6.11).

**I5. Taylor along segments for φ.** — M, 200–300 lines.
`f(h) − f(0) = ∫₀¹ d_h f(sh) ds` and the second-order version with weight `(1−s)`, for
`f = d_u^k φ`, along real and imaginary directions (`it`). The project's `ClassA_line_deriv` and
`ClassA_D2_line_bound` (in `ClassA.lean`) already cover most of this.

### 2.1 §1 of 1996b (quoted; proofs reconstructed here)

**Lemma 1.1** (Zaitsev 1986, Lemmas 2.1, 3.1). `F ∈ A_d(τ)`, `Eξ = 0`, `‖h‖τ < 1`:
* (7) `⟨D(h)u,u⟩ = ⟨Du,u⟩(1+θ‖h‖τ)`;
* (8) `⟨D(h)u,v⟩ = ⟨Du,v⟩ + θ‖h‖τ⟨Du,u⟩^{1/2}⟨Dv,v⟩^{1/2}`;
* (9) `E⟨ξ̄(h),u⟩ = ⟨Dh,u⟩ + ½θ‖h‖τ⟨Du,u⟩^{1/2}⟨Dh,h⟩^{1/2}`;
* (10) `log Ee^{⟨h,ξ⟩} = ½⟨Dh,h⟩(1+θ‖h‖τ/3)`;
* (11) `log Ee^{i⟨h,ξ⟩} = −½⟨Dh,h⟩(1+θ‖h‖τ/3)` (complex θ);
* (b) `‖h‖τ ≤ 1/2 ⇒ F̄(h) ∈ A_d(2τ)`;
* (c) (12) `(det D(h))^{1/2} = (det D)^{1/2}e^{cθd‖h‖τ}` and (13) `σ(h) = σe^{cθ‖h‖τ}`.

**Already proved:** (7), (10), (11), (b). This is `lemma_2_4` / `ClassA_eq_2_4` /
`ClassA_conj_mem` in `Proofs/ClassA.lean`.
* To do (8): polarization of (7). E, 60 lines.
* To do (9): integrate (8) along `s ↦ sh`. E, 60 lines.
* To do (12): use I2(a) in the `G(D)` form. E/M, 60 lines.
* To do (13): Rayleigh quotient. E, 60 lines.

**Lemma 1.2** (Zaitsev 1986, Lemma 3.2; saddle point). Conditions of 1.1. For
`4.8τσ^{-1}‖D^{-1/2}x‖ ≤ 1` there is `h̃` such that:
* (14) `Eξ̄(h̃) = x`;
* (15) `‖h̃‖τ ≤ 1/2`;
* (16) `σ‖h̃‖ ≤ ‖D^{1/2}h̃‖ ≤ 2.4‖D^{-1/2}x‖`;
* (17) `‖D^{1/2}h̃ − D^{-1/2}x‖ ≤ 2.88τσ^{-1}‖D^{-1/2}x‖²`;
* (18) `E exp(⟨ξ,h̃⟩ − ⟨x,h̃⟩) = exp(−½‖D^{-1/2}x‖² + 10.08θτσ^{-1}‖D^{-1/2}x‖³)`.

M/H, 400–600 lines. *Sketch (reconstructed; the 1986 proof is not in our sources).*
1. Let `ψ(z) = φ(z) − ⟨z,x⟩` on the compact ellipsoid `E_R = {‖D^{1/2}z‖ ≤ R}` with `R = 2.4‖D^{-1/2}x‖`.
   On `E_R`, `‖z‖τ ≤ τR/σ ≤ 1/2`.
2. By (10), on `∂E_R`: `ψ ≥ ½R²(1 − 1/6) − R‖D^{-1/2}x‖ = 0 = ψ(0)`. The constants 2.4 and 4.8
   make this **exactly tight**.
3. `ψ` is strictly convex, because `∇²ψ = D(z) ≻ 0` by (7). So the minimiser over `E_R` is unique.
   If it lay on `∂E_R` its value would be `≤ ψ(0) = 0 ≤ ψ|_{∂E_R}`, so `0` would also be a minimiser,
   forcing `x = 0`. Hence the minimiser is interior and `∇ψ = 0`, giving (14).
4. (15), (16) are immediate.
5. (17) comes from (9) with `u = D^{-1/2}w`: the bound is `½·(τ/σ)·5.76‖D^{-1/2}x‖²` = 2.88.
6. (18): write `b = a + e`, `a = D^{-1/2}x`, `b = D^{1/2}h̃`. Then `½‖b‖² − ⟨a,b⟩ = −½‖a‖² + ½‖e‖²`.
   With `‖e‖ ≤ 2.88(τ/σ)‖a‖²` and (10), the error is `≤ (0.864 + 2.304)τσ^{-1}‖a‖³ ≤ 10.08…` ✓.

Also prove **uniqueness**: any `h` with `‖h‖τ < 1` and `Eξ̄(h) = x` equals `h̃`, by strict
monotonicity of `∇φ` on the convex ball. This is needed for `hPrime` (E/M, 80 lines).
Mathlib: `IsCompact.exists_isMinOn`, `IsLocalMin.hasFDerivAt_eq_zero`, `StrictConvexOn` along lines.

**Lemma 1.3** ("[21, Lemma 1]"). `|d_w d_u d_v² φ(z)| < 2‖w‖τ‖u‖τ⟨Dv,v⟩` for `‖z‖τ < 1/2`.
M, 150–250 lines. *Sketch.* `f(ζ) = d_u d_v²φ(z+ζw)` is holomorphic on `|ζ| < 1/(2‖w‖τ)` and
bounded there by `‖u‖τ⟨Dv,v⟩` (1.3). Apply the Cauchy estimate
`Complex.norm_deriv_le_of_forall_mem_sphere_norm_le` with radii `↑ 1/(2‖w‖τ)`. This gives `≤`;
the strict `<` is not needed. The pain is identifying `deriv f 0` with `iteratedFDeriv ℂ 4 φ z ![w,u,v,v]`.

**Lemma 1.4** ("[21, Lemma 2]"). `(F₁,F₂) ∈ R_d(τ,ε)`, `‖h‖τ < 1/2`, `Eξ₁ = Eξ₂`, `D = D₁+D₂`:
* (19) `|⟨D₁(h)u,u⟩ − ⟨D₂(h)u,u⟩| ≤ 2(ε+‖h‖τ)²⟨Du,u⟩`;
* (20) the bilinear version;
* (21) means;
* (22) `|log Ee^{⟨h,ξ₁⟩} − log Ee^{⟨h,ξ₂⟩}| ≤ ½(ε+‖h‖τ)²⟨Dh,h⟩`;
* (23) the same for `e^{i⟨h,ξ⟩}`;
* (b) `(F̄₁(h),F̄₂(h)) ∈ R_d(2τ, 2(ε+‖h‖τ))`.

M/H, 400–600 lines. *Sketch.*
* (19): second-order Taylor of `d_u²g_k` at 0; differences of 2nd/3rd cumulants by (1.4)–(1.5);
  the 4th-order remainder by Lemma 1.3. Keeping the sharper `ε² + εs a + s²a²` gives the ½ in (22).
* (20) by polarization (I3).
* (21), (22) by integrating (20)/(19) along `sh`.
* (23) like (22) along `ish`, using Lemma 1.3 at complex points.
* (b): Lemma 1.1(b), plus the cumulant differences at `h`, plus `D(h) ≥ ½D`.

**Remark 1.1** `F̄(h₁)(h₂) = F̄(h₁+h₂)`. E, 30 lines (`tilted_tilted`).

### 2.2 New auxiliary lemmas that 1996b uses implicitly

**(S) A*-stability.** M, 250–400 lines.
If `F ∈ A*_d(τ,4,4)` (general `D`) and `‖h‖τ ≤ c/d`, then `L(ξ̄(h) − Eξ̄(h)) ∈ A*_d(2τ,2,2)` with
respect to its own covariance `D(h)` and min eigenvalue `σ(h)`. Same for marginals (`F'`, `h'`).
Used in 4.1→6.1 (17), (21), in 5.1(10)→7.1 (18), (34), and in 4.1(3)→7.1 (35); 1996b says only
"(1.7), (1.12), (1.13), (2.15) and Remark 1.1".
*Sketch.*
* `F̄(h)(h₂) = F̄(h+h₂)` with `‖h+h₂‖τ < 1/2 + c/d < 1`.
* The regions `{2‖t‖(2τ)d ≥ 1} = {4‖t‖τd ≥ 1}` coincide.
* The right-hand sides change by `e^{O(d‖h‖τ)}` through I2(a), Lemma 1.1(7), (13), and I3 inverse
  comparison. The slack factors 4 → 2 absorb it.
* Translation does not change `|F̂|`.

**(P) Conjugate-pair lemma.** Generalises 5.1(7) and 7.1(19)–(25); M/H, 300–400 lines.
`(F₁,F₂) ∈ R_d(τ,ε)`, `‖h_k‖τ ≤ c`. Then
`(F̄₁(h₁),F̄₂(h₂)) ∈ R_d(2τ, c(ε + max‖h_k‖τ + √(τσ^{-1}‖D^{1/2}(h₁−h₂)‖)))`.
*Sketch.* Compare `g₁` at `h₁` and `h₂` with Lemma 1.3 (the 4th derivative) along the segment,
then compare `g₁` and `g₂` at `h₂` with Lemma 1.4(b). Use (1.7) to switch `D ↔ D_k(h_k)`.

### 2.3 §2–§3: uniform local CLTs

**Lemma 2.1** (p. 711). `F ∈ A_d(τ)`, with `(2π)^{-d}∫_{‖t‖τd ≥ 1}|F̂| ≤ τd^{3/2}/(σ(2π)^{d/2}(det D)^{1/2})`.
Then, for `τd^{3/2}/σ ≤ c₂`:
* (2) `sup|p − q| ≤ c₁τd^{3/2}/(σ(2π)^{d/2}(det D)^{1/2})`, where `q` is the density of `Φ(F)`;
* (4) if also `(2π)^{-d}∫_{‖t‖τd≥1}|⟨t,v⟩F̂| ≤ ⟨D^{-1}v,v⟩^{1/2}/(…)` (3), then
  `sup|d_v p| ≤ 4⟨D^{-1}v,v⟩^{1/2}/((2π)^{d/2}(det D)^{1/2})`.

M/H, 400–600 lines. *Sketch.*
* Inversion: I1 and I2(b).
* Split `T₁ = {‖t‖τ < 1/d}`.
* On `T₁`: by (1.11), `|F̂(t)| ≤ exp(−½⟨Dt,t⟩(1 − 1/(3d)))`.
* `|e^{z₁} − e^{z₂}| ≤ |z₁ − z₂| max|e^{z_i}|`.
* `s^{3/2}e^{−s/(12d)} ≤ cd^{3/2}` gives (11), and (12) gives (13).
* `∫_{T₂}|Φ̂|` by I2(d).
* (4): Cauchy–Schwarz on `T₁` with I2(c), and `(1 − 1/(2d))^{-d/2} ≤ c`.

Mean is arbitrary; only `D` matters.

**Lemma 3.1** (p. 713). `0 ≤ ε ≤ 1/√2`, `(F₁,F₂) ∈ R_d(τ,ε)`, `Eξ₁ = Eξ₂`,
`(2π)^{-d}∫_{‖t‖τd≥1}|F̂_k| ≤ τ²d²/(σ_k²(2π)^{d/2}(det D_k)^{1/2})`, `σ² = max σ_k²`. Then
`sup|p₁ − p₂| ≤ c₁d(ε² + dτ²/σ²) max_k ((2π)^{d/2}(det D_k)^{1/2})^{-1}`.

M, 300–450 lines. *Sketch.* As in 2.1. On `T₁` use `log F̂₁ − log F̂₂` from (1.23) and (1.11):
`|F̂₁ − F̂₂| ≤ c(ε² + ‖t‖²τ²) max_k⟨D_kt,t⟩exp(−½⟨D_kt,t⟩(1 − 1/(3d)))`. Then
`s²e^{−s/(6d)} ≤ cd²`. **Soft spot (G3):** fix the region.

### 2.4 §4–§5: non-uniform local CLTs

**Lemma 4.1** (p. 713–714). `F ∈ A*_d(τ,2,2)`, `Eξ = 0`. For `τd^{3/2}/σ ≤ c₂` and
`τσ^{-1}‖D^{-1/2}x‖ ≤ c₃/d`:
* (2) `p(x) = q(x)exp(θc₁τσ^{-1}(d^{3/2} + ‖D^{-1/2}x‖³))`;
* (3) `d_x log p(y)|_{y=x} ≤ −(1/7)‖D^{-1/2}x‖²` if `‖D^{-1/2}x‖ > 7`.

M/H, 400–600 lines. *Sketch.*
* Take the saddle point `h̃ = h̃(x)` from 1.2, with `‖h̃‖τ ≤ c₄/d`. Then `F̄(h̃) ∈ A_d(2τ)` and `F̄(h̃)` has mean `x`.
* Apply Lemma 2.1 (with `2τ`) to `F̄(h̃)` at its mean: `p̃(x) = G(D(h̃))(1 + θcτd^{3/2}/σ)`.
  Then I2(a) gives (11) `p̃(x) = G(D)exp(θc(τd^{3/2}/σ + dτσ^{-1}‖D^{-1/2}x‖))`.
* `p(x) = p̃(x)·Ee^{⟨ξ,h̃⟩−⟨x,h̃⟩}`, with (1.18); then
  `q(x) = G(D)e^{−‖D^{-1/2}x‖²/2}` (I2(b)); then Young `d‖a‖ ≤ d^{3/2} + ‖a‖³`.
* (3): `d_x log p = d_x log p̃ − ⟨x,h̃⟩`.
  * `|d_x log p̃| ≤ 5‖D^{-1/2}x‖`, by Lemma 2.1(4) for `F̄(h̃)` and `p̃(x) ≈ G(D)`.
  * `⟨x,h̃⟩ ≥ ‖a‖² − 2.88τσ^{-1}‖a‖³`, by (1.17).
  * `5‖a‖ < (5/7)‖a‖²`.

**Lemma 5.1** (p. 715–718). `τ, ε ≥ 0`, `(F₁,F₂) ∈ R_d(τ,ε)`, `σ_k²` min eigenvalues,
`σ² = max σ_k²`, `D = D₁+D₂`, `Eξ_k = 0`. For `τd^{3/2}/σ_k ≤ c₁`, `τσ_k^{-1}‖D_k^{-1/2}x_{(k)}‖ ≤ c₂`,
`ε ≤ c₃d^{-1/2}` there are `h̃_k` with:
* (1)–(5) the Lemma 1.2 properties for each `k`. In (3), `‖D_k^{-1/2}h̃_k‖` is a **typo** for `D_k^{1/2}`.
* (6) `σ_l‖h̃₁ − h̃₂‖ ≤ ‖D_l^{1/2}h̃₁ − D_l^{1/2}h̃₂‖ ≤ ‖D_l^{-1/2}x_{(1)} − D_l^{-1/2}x_{(2)}‖ + c₄ max_k‖D_k^{-1/2}x_{(k)}‖(τσ^{-1}max_k‖D_k^{-1/2}x_{(k)}‖ + ε²)`.
* (7) `(F̄₁(h̃₁),F̄₂(h̃₂)) ∈ R_d(2τ, c₅(ε + τσ^{-1}max‖D_k^{-1/2}x_{(k)}‖ + √(τσ^{-1}Λ)))`, with
  `Λ = ‖D₁^{-1/2}x_{(1)} − D₁^{-1/2}x_{(2)}‖`.
* (10) If moreover `x_{(1)} = x_{(2)} = x`, `τσ_k^{-1}‖D_k^{-1/2}x‖ ≤ c₆/d`, `ε ≤ c₇d^{-1/2}` and
  `F_k ∈ A*_d(τ,2,2)`, then
  `p₁(x) = p₂(x)exp(θc₈(ε(√d + min_k‖D_k^{-1/2}x‖) + (τ/σ)(d + min_k‖D_k^{-1/2}x‖²))²)`.

H, 900–1400 lines in total.
*Sketch.*
* (1)–(5): Lemma 1.2 for each `k`.
* (6): from (1.20) at `h = 0` and (1.9); inequalities (14)–(19) of the proof.
* (7): (P), via Lemma 1.3 and (1.4)–(1.5).
* (10):
  * (28)–(31): `p̃_k(x) = G(D_k)e^{cθ}` (Lemma 2.1 for `F̄_k(h̃_k)` at its mean).
  * (32): `det D₁ = e^{cθdε²}det D₂`. In `G`-form use I2(a) with (1.5).
  * Lemma 3.1 for the pair `(F̄₁(h̃₁),F̄₂(h̃₂))` with `ε̃ = c(ε + τσ^{-1}min‖D_k^{-1/2}x‖)` gives (37).
  * The tilt factors are compared through `ψ_k(z) = φ(F_k,z) − ⟨z,x⟩`. Each is minimised at `h̃_k`
    (convexity, (39)–(40)). Then
    `|ψ₁(h̃₁) − ψ₂(h̃₂)| ≤ max_l|ψ₁(h̃_l) − ψ₂(h̃_l)|` (41), bounded by (1.22) (42).

### 2.5 §6–§7: the target lemmas

**Lemma 6.1.** H, 700–1000 lines (written directly for `D = σ²I`, `d+1` coordinates, internal
calls to 4.1 at general covariance).

*Sketch of (3)–(5), `d ≥ 2`.*
1. Get `h'` from (d−1)-dim Lemma 1.2 applied to `F'`. Put `h = (h',0)`, `‖h‖τ ≤ c₇/d` (13).
2. (11): `v(x_d) = p̄(x+y)/p̄'(x')`.
3. (12): `L(ξ̄'(h')) = L(ξ̄(h)')`, mean `x'`, `cov = D(h)'`, `‖h‖ = ‖h'‖`.
4. (3) from (1.9) with `u = e_d`, `⟨Dh,e_d⟩ = 0`.
5. (16) `κ_dd = (D(h)^{-1})_{dd} = σ^{-2}e^{θcd‖h‖τ}`, via I3 rather than determinants.
6. (17) `p̄'(x') = G_{d−1}(D(h)')e^{θcτσ^{-1}d^{3/2}}`: (d−1)-dim Lemma 4.1 at the mean for the
   centred `ξ̄'(h')`, which lies in `A*_{d−1}(2τ,2,2)` by (S).
7. (18)–(21): Lemma 4.1 for the centred `ξ*(h) = ξ̄(h) − a` at `x^{(d)} = (0,…,0,x_d)`, with
   `‖D(h)^{-1/2}x^{(d)}‖² = κ_dd x_d²`.
8. Divide: `G_d(D(h))/G_{d−1}(D(h)') = (2πσ²)^{-1/2}e^{θcd‖h‖τ}` (I2(a), (e)).
   Then `d‖h‖τ ≤ cτσ^{-1}d‖(D')^{-1/2}x'‖`, which gives (4).
9. (5) from (4) by choosing `c₁, c₂, c₃` small.
10. `d = 1`: directly from Lemma 4.1(2).

*Sketch of (6).*
1. Tilt with `h* = (0,…,0,c₃/(4τd))`: `‖h*‖τ = c₃/(4d)`.
2. `p(x) = p̄_*(x)Ee^{⟨h*,ξ⟩−⟨h*,x⟩}`.
3. (25): `log Ee^{⟨h*,ξ⟩} ≤ c₃²σ²/(16τ²d²) ≤ c₃x_d/(16τd)` for `x_d ≥ c₃σ²/(dτ)`.
4. (28): `sup p̄_* ≤ cG_d(D)` (Lemma 2.1 for `F̄(h*)`).
5. (30): `p'(x') ≥ ½G_{d−1}(D')e^{−‖(D')^{-1/2}x'‖²}`. The printed `(D')^{1/2}` is a **typo**.
   This is (d−1)-dim Lemma 4.1 applied to `F'` directly.
6. (31), (32): `‖(D')^{-1/2}x'‖² ≤ c₂²σ²/(d²τ²) ≤ c₃x_d/(16τd)` uses `c₃ = 4c₂`, and
   `|⟨h*,y⟩| ≤ c₃x_d/(16τd)`.
7. Combine: `v ≤ (c/σ)e^{−c₃|x_d|/(16dτ)}` (33). Small `|x_d|` is covered by (5); `x_d < 0` is symmetric.

**Lemma 7.1.** H/VH, 800–1200 lines.

*Sketch.*
1. (8): (d−1)-dim Lemma 5.1 with ε = 0 applied to `(F'_1,F'_2) ∈ R_{d−1}(τ,0)`. Cor. 2.6 is already
   proved (`cor_2_6`). This gives `h'_k`, `‖h'_1 − h'_2‖τ ≤ c(τΓ/σ)² + τΛ/σ`, and
   `(F̄'_1(h'_1),F̄'_2(h'_2)) ∈ R_{d−1}(2τ, c(τΓ/σ + √(τΛ/σ)))`.
2. (4), via (15)–(17):
   * `|d_{h₂−h₁}d_{e_d}g₁| ≤ c(τ²Γ³/σ + τΛΓ)` on the segment, by (1.8) with `⟨D(h₂−h₁),e_d⟩ = 0`. Integrate.
   * `|E⟨ξ̄₁(h₂) − ξ̄₂(h₂),e_d⟩| ≤ cτ²Γ³/σ` by (1.21).
3. (18) `p̄'_1(x'_1) = p̄'_2(x'_2)exp(θcτ²σ^{-2}d(d + Γ² + στ^{-1}Λ))`: (d−1)-dim Lemma 5.1(10)
   for the centred pair at 0, using (S).
4. (19)–(25): `(F̄₁(h₁),F̄₂(h₂)) ∈ R_d(2τ,cε)` with `ε = τΓ/σ + √(τΛ/σ) ≤ 1`. This is (P).
5. (26)–(34): Lemma 5.1(10) for the centred pair `ξ*_k(h_k)` at `t_w = (0,…,0,w)`, with
   `‖D_k(h_k)^{-1/2}t_w‖² = κ^{(k)}_dd w² ≤ cw²/σ²`. Together with (18) and (11) this gives (5).
6. (35): `(log v_k)'(w) = w^{-1}d_{t_w}log p*_k(t_w) ≤ −(7w)^{-1}κ_dd w² ≤ −w/(8σ²)` for `w ≥ 8σ`.
   This uses Lemma 4.1(3) for `ξ*_k(h_k)` ∈ `A*(2τ,2,2)` (S). `−w` is symmetric.
7. `d = 1`: from Lemmas 4.1(3) and 5.1(10) with ε = 0, `h_k = 0`, `y_k = 0`.

### 2.6 Glue to the Lean Props (G)

M/H, 400–700 lines.
* Specialise to `D = σ²I`; translate `Vec (d+1)` / `Fin.snoc` / `Fin.init` / `margInit`.
* (2.15) ↔ (6.1.1).
* Prove `margDens p` is the continuous density of `F'` everywhere (G11).
* `hPrime` = the saddle point (uniqueness, WP-D).
* `condDensShift` = `v`.
* θ-form → `|log(a/b)| ≤ …`.
* `HasDerivAt` for (2.24) from I1-differentiability in the `e_{d+1}` direction (G12).
* Lemma215 positivity from Lemma214.
* Absolute constants: take mins/maxes of the internal ones.

### 2.7 Totals

| Block | Lines |
|---|---|
| I1–I5 infrastructure | 1800–2700 |
| §1 (1.1 rest, 1.2, 1.3, 1.4, Rem 1.1) | 1300–2000 |
| (S), (P) | 550–800 |
| 2.1, 3.1 | 700–1050 |
| 4.1, 5.1 | 1300–2000 |
| 6.1, 7.1 | 1500–2200 |
| glue G | 400–700 |
| **Total** | **≈ 7.5k–11.5k, realistically 9–13k with refactoring overhead** |

---------------------------------------------------------------------------------------------

## 3. Mathlib infrastructure: present vs. missing

Present, checked in the local `.lake/packages/mathlib`:
* **Fourier inversion for functions on inner-product spaces:**
  `MeasureTheory.Integrable.fourierInv_fourier_eq` and `Continuous.fourierInv_fourier_eq`
  (`Analysis/Fourier/Inversion.lean`), Schwartz-space Fourier, `tendsto_integral_gaussian_smul`.
* **Gaussian integrals:**
  * `integral_cexp_neg_mul_sum_add` / `integral_cexp_neg_sum_mul_add` (diagonal, complex shifts);
  * `fourier_gaussian_innerProductSpace'`, `fourierIntegral_gaussian`, `integral_rexp_neg_mul_sq_norm`
    (`Analysis/SpecialFunctions/Gaussian/FourierTransform.lean`);
  * `multivariateGaussian μ S` with `charFun_multivariateGaussian`, covariance lemmas
    (`Probability/Distributions/Gaussian/Multivariate.lean`), but **no density**.
* **Characteristic functions:** `charFun`, `Measure.ext_of_charFun` (on inner-product spaces).
  The project already bridges `charFunV` on `Vec d` (`ClassA_ext_charFunV`).
* **Tilted measures:** `Measure.tilted`, `tilted_tilted`, `integral_tilted`,
  `isProbabilityMeasure_tilted`.
* **Complex analysis:** `Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`,
  `norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le` (Cauchy estimates, one variable),
  `AnalyticOnNhd` API. That is enough for Lemma 1.3 by restricting to a complex line.
* **Differentiation under the integral sign:** `hasFDerivAt_integral_of_dominated_of_fderiv_le`,
  `hasDerivAt_integral_of_dominated_loc_of_deriv_le`.
* **Linear algebra:** `Matrix.IsHermitian.det_eq_prod_eigenvalues`, spectral theorem, `PosDef`,
  CFC square roots, `adjugate_apply`.
* **Optimisation:** `IsCompact.exists_isMinOn`, `IsLocalMin.hasFDerivAt_eq_zero`, convexity API.

Missing (to build):
1. **Density from integrable characteristic function** (I1). This is the main gap. There is
   also no "continuous density is unique everywhere" packaging, and no `C¹` from integrable
   `⟨t,v⟩μ̂`.
2. **Density / Fourier transform of a non-diagonal Gaussian** (I2(b)) and its second moment (I2(c)).
   Doable from the diagonal case by an orthogonal change of variables.
3. **Multivariate Taylor-along-segment for `iteratedFDeriv`** at orders 3–4, with complex directions.
   Partly done in `ClassA.lean`.
4. **Saddle-point existence** (Lemma 1.2) and tilting algebra for marginals.
5. A `Vec d` (sup-norm `Pi` type) ↔ `EuclideanSpace` dictionary for Fourier and volume. This is
   recurring friction: Mathlib Fourier needs `InnerProductSpace`, while our `Vec d` carries the sup norm.

No Osgood/Hartogs is needed: analyticity is assumed in `ClassA`, and tilting preserves it
(`ClassA_conj_mem`).

---------------------------------------------------------------------------------------------

## 4. Work packages (single agent each, in order)

**Design rules for all WPs:**
* State every internal lemma for **general** covariance, through quadratic forms (`covQuad`,
  `⟨D^{-1}v,v⟩` via the sup formula) and the normaliser `G_d(D)`. **Avoid determinants and `D^{±1/2}`
  in statements.**
* Use **explicit numeric constants** where 1996b says "sufficiently small". Fix the whole
  constant chain in a table before WP-H.
* Parameterise Fourier regions by a constant `κ` (`{‖t‖τd ≥ κ}`) to absorb G3.
* Keep everything in a new namespace `Zaitsev.Z96` under `Zaitsev/Proofs/Z96/`.

| WP | Content | Depends on | Lines | Grade |
|---|---|---|---|---|
| WP-A | I2 + I3: `G_d(D)`, scaling, Gaussian FT (general D), (2.15) moment, tail (2.14); quadratic-form toolkit, polarization, Loewner inverse, `κ_dd` bound | — | 700–1000 | M/H |
| WP-B | I1 + I4: density from integrable c.f. (existence, continuity, uniqueness, C¹), `Vec d`↔Euclidean bridge; tilted density, c.f. of tilted law, marginal-of-tilt (6.12), translation invariance of A/A*/R | — | 900–1300 | H |
| WP-C | I5 + Lemma 1.1 (8),(9),(12),(13) + Lemma 1.3 + Remark 1.1 | `ClassA.lean` | 500–800 | M |
| WP-D | Lemma 1.2 (saddle point) + uniqueness | WP-C | 400–600 | M/H |
| WP-E | Lemma 1.4 + (P) conjugate-pair lemma | WP-C | 600–900 | M/H |
| WP-F | General-`D` `A*` predicate + (S) stability (conjugation, centring, marginals); bridge `ClassAstar` (σ²I) → general | WP-A, WP-B, WP-C | 300–450 | M |
| WP-G | Lemmas 2.1 and 3.1 (with κ-regions) | WP-A, WP-B, WP-E(1.4(23)) | 700–1000 | M/H |
| WP-H | Lemma 4.1 | WP-D, WP-F, WP-G | 400–600 | M/H |
| WP-I | Lemma 5.1 (all parts) | WP-D, WP-E, WP-G, WP-H(style) | 900–1400 | H |
| WP-J | Lemma 6.1 (σ²I, `d+1` coordinates) | WP-H, WP-F | 700–1000 | H |
| WP-K | Lemma 7.1 | WP-I, WP-J, WP-E | 800–1200 | H/VH |
| WP-L | Glue: `Imported.Lemma214`, `Imported.Lemma215` as theorems; marginal-density continuity (G11), `HasDerivAt` (G12), constants | WP-J, WP-K, WP-B | 400–700 | M/H |

Parallelism:
* WP-A, WP-B and WP-C are independent.
* WP-D and WP-E can follow WP-C in parallel.
* WP-F and WP-G come after WP-A/B.
* After that the critical path is H → I → K → L.
* WP-L's G11/G12 part can start right after WP-B.

---------------------------------------------------------------------------------------------

## 5. Gaps and soft spots in 1996b (and fixes)

* **G1. §1 lemmas are imported.**
  * Lemmas 1.1, 1.2 are from Zaitsev (1986, TVP 31). That paper is not among our sources;
    the reconstruction in §2.1 is mine.
  * Lemmas 1.3, 1.4 are cited as "[21, Lemmas 1, 2]", but [21] is the Saulis–Statulevičius book.
    The intended reference is almost certainly [22] (Zaitsev 1996a, Euler Inst. volume).
  * Reconstructed proofs (Cauchy estimate; Taylor plus cumulant differences) look routine.
* **G2. Lemma 1.1(12)–(13) is stated for `‖h‖τ < 1`.** With absolute `c` it is false as
  `‖h‖τ → 1`: `(1−ε)^{d/2}` is not `≥ e^{−cdε}` uniformly. Fix: assume `‖h‖τ ≤ 1/2`.
  All uses have `‖h‖τ ≤ c/d`.
* **G3. Lemma 3.1, `d = 1`.**
  * On `T₁ = {‖t‖τ < 1/d}`, the proof uses (1.23), which needs `‖t‖τ < 1/2`. That fails for
    `d = 1` (and inside applications with `τ̃ = 2τ`).
  * Fix: use `T₁ = {‖t‖τd < κ}` with `κ ≤ 1/4`. The tail hypothesis is then needed on
    `{‖t‖τd ≥ κ}`. `A*(τ,4,4)` supplies exactly `{4‖t‖τd ≥ 1}`, so the final statements are unaffected.
  * The same region bookkeeping is needed in 2.1 when it is applied with `2τ`.
* **G4. Typos.**
  * 5.1(3) `D_k^{-1/2}h̃_k` should be `D_k^{1/2}h̃_k`.
  * 6.1(30), (31) `(D')^{1/2}x'` should be `(D')^{-1/2}x'`.
  * 5.1(32) cites "(1.6) and (2.12)" but means (1.5) plus I2(a). Note that `dε² ≤ c` is required
    there (ok since `ε ≤ c₇d^{-1/2}`).
* **G5. "Derived easily":**
  * 6.1 and 7.1 for `d = 1`. Checked: genuinely easy.
  * "the second [inequality of 7.1(6)] can be obtained similarly". Easy, symmetric.
  * "Inequality (6) can be derived easily" in 5.1. A few lines of triangle inequalities.
  * 5.1(10) "from (33), (37), (38), (41), (42)". Easy algebra, but the squared bracket must be
    expanded carefully.
* **G6. Lemma 1.2's constants are exactly tight** (boundary value `= ψ(0)`). The proof needs the
  strict-convexity/uniqueness trick (§2.1); a naive "ψ > ψ(0) on the boundary" argument fails.
* **G7. Constant chains.** 6.1 uses `c₂ < 5c₇/12` and `c₃ = 4c₂`, plus "c₁, c₂, c₃, c₇ sufficiently
  small" in four places. The required smallness relations are consistent, but nobody has written
  them down. Each lemma must expose its constants in ∃-form with explicit dependence; otherwise
  agents will thrash.
* **G8. Hidden general-covariance requirement.** 4.1 and 5.1 are applied to tilted laws with
  covariance `D(h)`, and 5.1 to pairs with unequal covariances `D₁(h₁) ≠ D₂(h₂)`. The `A*` membership
  of these tilted/centred laws, (S), is asserted without proof ("by (1.7), (1.12), (1.13), (2.15)
  and Remark 1.1"). It is routine but must be written down.
* **G9. Lemma 7.1 (5) relies on the full 5.1(7)/(P) argument repeated at `h₁ ≠ h₂`** that are not
  saddle points of the d-dimensional laws. 1996b repeats it inline as (19)–(25). In Lean, factor
  it out as (P).
* **G10. Lemma 2.1 also needs `σ` = min eigenvalue of the covariance of the tilted law**, i.e.
  `σ(h)`, and conversions by (1.13). Easy.
* **G11. Marginal density everywhere.** The paper silently identifies `p'` with the
  (continuous) density of `ξ'`. In Lean, `margDens p x' = ∫p(x',w)dw` must equal the
  inversion-formula density of `F'` at **every** `x'`.
  * Proof: `margDens p` is continuous by dominated convergence, using the tilted bound
    `p(x) ≤ C e^{−c|x_d|/(dτ)}` locally uniformly in `x'` (as in the proof of 6.1(6), with `h* = ±…`).
    It then agrees a.e. with the continuous density, hence everywhere.
  * Not in the paper; M, ≈200 lines.
* **G12. Differentiability for (2.24).** `p` is `C¹` in `e_d` by I1 and (1.25)/(S). Any continuous
  density equals the inversion density everywhere. Not stated in the paper but immediate once I1 exists.
* **G13. Uniqueness of `h'`** (for `hPrime`), §1.3. Not stated in the paper; easy via strict convexity.
* **G14. Measurability/integrability side conditions**: integrability of `e^{⟨h,ξ⟩}`, of
  `|F̂_h|` on bounded sets, Fubini in I1. Routine but voluminous.

**Overall effort estimate.** ≈ 9–13k Lean lines, 12 WPs, about **0.6–0.9×** the ≈15k lines
spent on ESAIM §§3–7. This is better than the earlier "at least doubles" guess in `blueprint.md`
§0, because:
* ESAIM's Rosenblatt/dyadic machinery is not involved;
* `ClassA.lean` already supplies Lemma 1.1(7), (10), (11), (b), and the `iteratedFDeriv` line
  calculus.

Main risks:
* WP-B: Fourier-inversion infrastructure plus the `Vec d`/Euclidean friction. Could exceed 1.5k lines.
* WP-I/WP-K: deep θ-bookkeeping with squared brackets, many constants, general covariances.

Mitigation: do WP-A/B/C first and fix the constant table before WP-H.
