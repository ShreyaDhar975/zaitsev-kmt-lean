# Laplace notes: Claim 1.2a (`Zaitsev/Proofs/Laplace.lean`)

## Proved

`Zaitsev.Proved.claim_1_2a` is proved with constant `c = 128`. Its type matches `Zaitsev.claim_1_2a` exactly, checked in the file by `example : type_of% … = type_of% … := rfl`.

- The file has no `sorry`.
- `#print axioms`, run on a copy, reports only `[propext, Classical.choice, Quot.sound]`.
- It imports only `Zaitsev.Statements` and compiles with no warnings.
- The olean is at `.lake/build/lib/lean/Zaitsev/Proofs/Laplace.olean`.
- All helpers are prefixed `ZL_`.

### How analyticity is obtained without Hartogs/Osgood

The proof works in the commutative Banach algebra `B = Vec d →ᵇ ℂ`:

- `ZL_clamp τ` clamps each coordinate to `[-|τ|, |τ|]`.
- `ZL_iota τ : (Fin d → ℂ) →L[ℂ] B` sends `z` to `x ↦ Σ z_i clamp(x)_i`.
- `ZL_Lam F : B →L[ℂ] ℂ` sends `f` to `∫ f dF`.

On the support of `F`, `clamp x = x`. Therefore `cLaplace F z = ZL_Lam F (exp (ZL_iota τ z))` for every `z` (`ZL_lap_eq`). This is analytic on all of `ℂ^d`, since it is a continuous linear map composed with `NormedSpace.exp_analytic` composed with a continuous linear map (`ZL_A0_analytic`).

Derivatives along real lines come from `hasFDerivAt_exp` in the commutative algebra (`ZL_A_deriv`): `d/ds A_G(z+sw) = A_{G·ι w}`, where `A_G(z) = Λ(G·exp(ι z))`. No differentiation under the integral sign is needed.

### Remaining steps

- **Definition of `φ`.** `φ = log ∘ A_1` (`ZL_phi`). On the ball `‖z‖·128τ < 1`, `|e^{⟨z,x⟩} − 1| ≤ 1/64`, so `A_1` lies in the slit plane.
- **Derivative formulas.**
  - `ZL_P1`: `D¹φ[w]`.
  - `ZL_P2`: `D²φ[w,w]`.
  - `ZL_P3raw`: `D³φ[u,v,v]`, obtained by iterating the line derivative and uniqueness of derivatives.
- **Rewriting as a tilted moment.** `ZL_lin` together with `field_simp` gives `D³φ = Λ((U−b)(V−a)²E)/A_0`.
- **The estimate.** `ZL_key` is a pure integral estimate. It shows `|·| ≤ 80‖u‖τ·Var_F⟨v,ξ⟩`, using integral Cauchy–Schwarz (`ZL_cs`) and `|a − E V| ≤ (1/32)E|V − EV|`.

## Not attempted: `claim_6_14`

I ran out of budget, and nothing towards it was proved here. Sec6a_notes.md lists what it needs.

- **Part 1 (`Klaw H d ∈ A_d(c)`, uniformly in `d`)** is still not immediate. `claim_1_2a` gives a constant proportional to the support radius, and that radius is `√d` for `Klaw H d`. The uniform constant still needs `claim_1_2a` for `d = 1` (now available), an identification of `Klaw H d = Measure.pi (fun _ => H.law)` with iterated `prodLaw`/`piLaw`, and `lemma_2_7` / `remark_2_9` from `ClassA.lean`. Importing `ClassA.lean` would require building its olean first.
- **Parts 2–4** are unchanged from Sec6a_notes.md. The main obstacle is the complex-ball bound for `Ψ(F)`.
