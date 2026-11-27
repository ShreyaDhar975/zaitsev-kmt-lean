# Sec6b notes: Claim (6.14) and (6.15) (`Zaitsev/Proofs/Sec6b.lean`)

## Proved

`Zaitsev.Proved.claim_6_14` is proved. Its type matches `Zaitsev.claim_6_14` exactly, checked by `example : type_of% … = type_of% … := rfl`.

- The file has no `sorry`.
- `#print axioms`, run on a copy, reports only `[propext, Classical.choice, Quot.sound]`.
- It imports `Laplace`, `ClassA` and `Sec6a`, and compiles with no warnings.
- The olean is at `.lake/build/lib/lean/Zaitsev/Proofs/Sec6b.olean`. I also built `ClassA.olean`, which was missing.
- All helpers are prefixed `Z6b_`.

The constants are `c₁₄ = c` from `claim_1_2a` (which is 128) and `c₁₅ = max c 40000`.

### 1. `Klaw H d ∈ A_d(c₁₄)`, uniformly in `d`

Applying `claim_1_2a` to `Klaw H d` directly would give `c·√d`, because the support radius is `√d`. So that is not used. Instead:

- Apply `claim_1_2a` to `Klaw H 1`, whose support has radius 1 (`Z6b_klaw1_ae`).
- Use `remark_2_9` to get `piLaw (fun _ => Klaw H 1) ∈ A_{d*1}(c)`.
- Map it by the reindexing isometry `Vec (d*1) → Vec d` (`ClassA_map_linmap`).
- `Z6b_klaw_eq` identifies the resulting law with `Klaw H d`.

### 2. `Ψ(F) ∈ A_d(c₁₅τ)`

- **Decomposition.** `Z6b_psi_eq` shows `Ψ(F) = convV M (Klaw H d)`, where `M = ⅞δ₀ + ⅛L(2X)` (`Z6b_mix`). Then `classA_conv` and `classA_mono` finish the step, given the bound on `M` below.
- **Bound on `φ_X` over the complex ball.**
  - The third derivative in complex directions is reduced to real directions by multilinearity: `w = a + i b`, with polarisation in the last two slots. No symmetry of the derivative is needed (`Z6b_D3_cplx`, `Z6b_D2_cplx`, `Z6b_D1_cplx`).
  - The second-order Taylor bound (`ClassA_line_taylor'`) then gives `|φ_X(w)| ≤ 2‖w‖² + 2τ‖w‖³` (`Z6b_phiX_bound`).
- **The logarithm for `M`.** Put `φ_M = log(⅞ + ⅛e^{φ_X(2z)})`. It is analytic, and `|φ_M| ≤ 5‖z‖²` on `‖z‖·64τ < 1`.
- **Cauchy estimates.** Three one-variable Cauchy estimates along the complex lines `z + t·u` and `z + t·v` (`Z6b_cauchy_dir`, `Z6b_cauchy3`), with radius `200/(40000τ)`, bound the third derivative. The bound is `≤ ‖u‖·40000τ·covQuad M v`, where `covQuad M v = ‖v‖²/2`.

### 3. `C^∞` density

- The density of `Klaw H d` is `k(x) = ∏ w(xᵢ)` (`Z6b_klaw_density`, via `Measure.pi_eq`).
- The density of `Ψ(F)` is `p(x) = ∫ k(x−y) dM(y)` (`Z6b_conv_density`, via translation invariance and Tonelli).
- `p` is `C^∞` by `HasCompactSupport.contDiff_convolution_right` (`Z6b_density_smooth`). This lemma does not need an invariant measure.

### 4. Sums (6.15)

This follows from part 2 together with `ClassA_sumLaw`.

## Faithfulness

I found no defect in `claim_6_14`.

## Other Section 6/7 statements

These remain unproved:

- `thm_6_4`, `lemma_6_5` and `claim_6_61`. They need the full §6 coupling analysis built on `Imported.Lemma214` and the Section 3/4 quantile lemmas, plus the scheme bookkeeping.
- `lemma_7_2`. It needs the same, plus `Imported.Lemma215`.

None of them follows from the results proved so far without that large development. `lemma_6_1`, `remark_7_1` and `eq_8_9` are already proved in `Easy.lean`.
