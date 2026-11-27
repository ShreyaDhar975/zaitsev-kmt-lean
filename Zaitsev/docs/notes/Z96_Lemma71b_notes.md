# WP-K2 notes — `Zaitsev/Proofs/Z96/Lemma71b.lean` (namespace `Zaitsev.Z96`, prefix `L71b_`)

**Status: COMPLETE.** `L71b_analytic : L71_Analytic` and `lemma215 : Imported.Lemma215` are proved.
The file compiles with no errors and no sorry; only unused-variable and deprecation warnings remain.
`#print axioms Zaitsev.Z96.lemma215` was run from a temporary importing file, since deleted:
`propext, Classical.choice, Quot.sound`. The olean and ilean are built.
Imports `Lemma61b` and `Lemma71`. No existing files were edited.

## Constants (the statement holds as given; nothing needed fixing)
| constant | value |
|---|---|
| c₇ | 1/1000 |
| c₈ | 10⁻¹⁰ (the glue then uses `min c₈ (1/5)`) |
| c₉ | 52 (from `L71_y0_diff`) |
| c₁₀ | 10⁻⁵ |
| c₁₁ | 10¹¹ |

## Pieces
* `L71b_astar_mono`: `A*` is monotone in the Rayleigh bound σ. Both laws use the common σ' = 0.9σ.
* `L71b_pair_gen`: (P) in any dimension with covariance σ²I. Used for the marginal pair.
* `L71b_eps`: with `ε = 2(max‖h'_k‖τ + √(2τ‖h'₁−h'₂‖))`, gives
  `ε² ≤ 208(τ/σ)²(Γ² + σΛ/τ)` and `4000ε√(d+1) ≤ 1`. It needs `(d+1)τΓ ≤ 10⁻¹⁰σ`, which is where c₈ comes from.
* `L71b_law`: `ξ* = L71b_star`, with density `L71b_ps`. Facts:
  - `ξ* ∈ A*(2τ,2,2,0.9σ)` and has mean 0;
  - `p̄(x,w+y) = p*(w e)`;
  - `κ = ⟨D(h)⁻¹e,e⟩ ∈ [0.998, 1000/999]·σ⁻²`.
* `L71b_mlaw` (d ≥ 1): the centred marginal `F̄'(h').map(·−x)` has density `margDens p̄ (·+x)`, by G11 = `L61b_marg_ok`.
  `L71b_m0` (d = 0): `margDens p̄ x = 1`.
* `L71b_den`: Lemma 5.1(10) in dimension d at the point 0.
* `L71b_num`: Lemma 5.1(10) in dimension d+1 at `w e` on `L71_pair_star`.
* `L71b_deriv` (G12): `p* = FB_densV ξ*` by uniqueness.
  - It is differentiable along e by `FB_densV_hasDerivAt_line`, using the L¹ facts from `L71b_integrable`.
  - Lemma 4.1(3) at `z e` (`√(z²κ) > 7` for `|z| ≥ 8σ`) gives `(log v)'(z)·z ≤ −z²κ/7 ≤ −z²/(8σ²)`.
  - The denominator is positive by `L61b_denf`.
* `L71b_224`, `L71b_fin` (numerics), `L71b_xs`, `L71b_bounds`, `L71b_analytic`, `lemma215`.
