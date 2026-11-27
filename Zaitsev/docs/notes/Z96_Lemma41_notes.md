# WP-H notes — `Zaitsev/Proofs/Z96/Lemma41.lean` (namespace `Zaitsev.Z96`, prefix `L41_`)

**Status:** complete. The file compiles with no `sorry`. The only warning is an unused `try simp only` (harmless).
`#print axioms` was run from a temporary importing file on `L41_lemma_4_1`, `L41_tilt` and `L41_saddle`.
All three depend only on `propext, Classical.choice, Quot.sound`.
`Lemma41.olean`/`.ilean` were built.
The main theorem uses `set_option maxHeartbeats 1000000`.

Imports `Saddle`, `AstarF`, `LocalCLT`. `Saddle.olean` was built for this WP.

## Main result: `L41_lemma_4_1` (1996b Lemma 4.1)

Hypotheses:
* `AF_Astar d τ 2 2 σ F`: general covariance `Q = covQuad F`, with `σ` a Rayleigh lower bound;
* `HasMeanZero F`, `0 < d`, `0 < τ`;
* `200 * (τ * d * √d) ≤ σ`, i.e. `c₂ = 1/200`;
* `25 * d * (τ * a) ≤ σ`, where `a = √(gaQInv Q x) = ‖D^{-1/2}x‖`, i.e. `c₃ = 1/25`;
* `IsContDensity F p`.

Conclusions:
* (2) `0 < p x` and `|log p x − log (gaNorm Q · e^{−gaQInv Q x / 2})| ≤ 115 (τ/σ)(d√d + a³)`.
  This is the θ-form with `c₁ = 115`. `q(x) = G(D)e^{−a²/2}` is the `N(0,D)` density.
* (3) If `7 < a` and `HasDerivAt (fun s => p (x + s • x)) D 0`, then `D ≤ −(gaQInv Q x / 7) · p x`.
  This is `d_x log p(y)|_{y=x} ≤ −a²/7` in multiplied-out form, so no division is needed.

## Pieces
* `L41_saddle` repackages `lemma_1_2` and gives:
  * `meanV (conj F h) = x`;
  * `‖h‖τ ≤ 2.4 τa/σ`;
  * `⟨h,x⟩ ≥ a² − 2.88(τa/σ)a²`, obtained from (17) through `a² − 2⟨h,x⟩ + ⟨Dh,h⟩ ≤ E²`;
  * (18).
* `L41_tilt` covers `F̄(h)` at its mean `x`. Its hypotheses are `‖h‖τ ≤ 1/10` and `d‖h‖τ ≤ 1`.
  * It uses `AF_conj`, which gives `A*(2τ,1,1)` with `σ' = √(1−‖h‖τ)σ ≥ 0.9σ`. Its region equals `LC_T2 d (2τ) 1`, so `κ = 1`.
  * `LC_lemma_2_1` then gives `|p̃(x) − G(D(h))| ≤ 56 x₀ G(D(h))`, with `x₀ = τd√d/σ`.
  * `LC_lemma_2_1_deriv` together with `GA_loewner_eps` gives `|d_x p̃(x)| ≤ 3.1·a·G(D(h))`.
* Helpers:
  * `L41_charFunV_cont`, `L41_norm_charFunV_le` (‖F̂‖ ≤ 1), `L41_abs_dot_le`;
  * `L41_qinv_zero`;
  * `L41_abs_log_le`: `|log y| ≤ 2|y−1|` for `|y−1| ≤ ½`;
  * `L41_young`: `d·a ≤ d√d + a³`.

## Restatements / deviations
* `σ` is a Rayleigh lower bound, not the exact minimal eigenvalue, as in WP-F/WP-G.
* The paper's "sufficiently small" `c₂, c₃` are explicit (1/200, 1/25). They are not optimised.
* The tail hypotheses come directly from `A*(τ,2,2)` through stability (S) = `AF_conj`.
  Because of the region `{‖t‖(2τ)d ≥ 1}`, Lemma 2.1 is applied with `κ = 1`.
* `p` is any continuous density. The tilted density `e^{⟨h,y⟩}p(y)/Ee^{⟨h,ξ⟩}` comes from
  `FB_conj_density`; no uniqueness argument is needed.
* (2) is stated in log/abs form rather than as `p = q·exp(θ…)`. The two are equivalent given `p x > 0`.
