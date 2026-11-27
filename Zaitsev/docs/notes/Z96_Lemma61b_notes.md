# WP-J2 notes — `Zaitsev/Proofs/Z96/Lemma61b.lean` (namespace `Zaitsev.Z96`, prefix `L61b_`)

**Status: COMPLETE.** `L61b_analytic : L61_Analytic` and `lemma214 : Imported.Lemma214` are proved.
The file compiles with no errors and no sorry, about 1280 lines. `#print axioms Zaitsev.Z96.lemma214`
was run on a copy and shows `propext, Classical.choice, Quot.sound`. The olean and ilean are built.
Imports `Lemma61`. No existing files were edited.

**Pitfall.** Inside `namespace Zaitsev.Z96`, a bare `lemma_2_4` resolves to the sorry'd skeleton
`Zaitsev.lemma_2_4`. Write `Zaitsev.Proved.lemma_2_4` instead.

## Constants (fixed; the original statements hold as given, nothing needed correcting)
| constant | value |
|---|---|
| c₁ | 1/1000 |
| c₂ | 1/5000 |
| c₃ | 1/5000 |
| c₄ | 400 |
| c₅ | 12 |
| c₆ | 1/20000 |

The raw form of (2.17), `L61b_small`, is

`|log(v/φ_σ)| ≤ 368(τ/σ)(d+1)^{3/2} + 342(τ/σ)|w|³/σ³ + 4.8 τ‖x'‖/σ² + 2.4 (τ‖x'‖/σ²)(w²/σ²)`.

This is stronger than the paper: the `‖x'‖` term carries no factor `(d+1)`.

## Pieces
* `L61b_mono`: `A*(τ,4,4)` implies `A*(τ,2,2)`.
* `L61b_dens_add`: density of a translated measure.
* `L61b_meanV_marg`, `L61b_covQuad_marg`: mean and covariance of the marginal.
* `L61b_qinv_smul`: homogeneity of `gaQInv`.
* `L61b_gaNorm0`, `L61b_dens0`: the case `d = 0`.
* `L61b_phiS`: closed formula for `φ_σ`.
* `L61b_tiltx`: Lemma 2.1 for `F̄(h)` at any point; gives `p' ≤ (1+56x₀)G(D(h))`.
* `L61b_den`: (6.17) via `L41_tilt` on `F'`, with `d = 0` handled separately.
* `L61b_schur`: the Schur complement `G_{d+1}(Q) = G_d(Q(·,0))·κ^{1/2}/√(2π)`, where `κ = gaQInv Q e_last`.
  The proof uses the matrix shear and `GA_int_1d`.
* `L61b_marg_dens` (G11): if `q ≤ K/(1+x_last²)`, then `margDens q` is a continuous density of `margInit`.
  The proof uses dominated convergence and Tonelli via `piFinSuccAbove`.
* `L61b_pbar_le`, `L61b_marg_ok`: the tail bound `p̄ ≤ 3G_{d+1}(σ²)(Z(h±λe)/Z(h))e^{∓λx_last}`,
  which yields G11 for `p̄`.
* `L61b_Zratio`: `Z(h+λe)/Z(h) ≤ e^{λy₀}e^{(2/3)⟨D(h)λe,λe⟩}`, from (2.5) applied to the centred conjugate.
* `L61b_cmp`: comparison of `D(h)` with `σ²I`, and the resulting bounds on `G`.
* `L61b_gauss`: the bounds on `κ` and the Schur identity.
* `L61b_num`: (6.18)–(6.21) via `L41_lemma_4_1` on the centred conjugate.
* `L61b_small`: (2.17) in raw form.
* `L61b_tail`: (2.19) for large `|w|`, with `λ₀ = 1/(10⁴(d+1)τ)`.
* `L61b_bounds`: assembles (2.17), (2.18) and (2.19).
