# WP-D notes — `Zaitsev/Proofs/Z96/Saddle.lean` (namespace `Zaitsev.Z96`)

**Status:** complete, compiles cleanly (no warnings, no sorry). `#print axioms` (on a copy) for
`lemma_1_2`, `Sd_core`, `Sd_unique`: only `propext, Classical.choice, Quot.sound`.
No `.olean` built yet (build with `lc.sh ... -o .lake/build/lib/lean/Zaitsev/Proofs/Z96/Saddle.olean -i ...ilean`).

Imports `Zaitsev.Proofs.Z96.ClassC` (needs its olean:
`.lake/build/lib/lean/Zaitsev/Proofs/Z96/ClassC.olean`, built). Helpers prefixed `Sd_`.

## Encoding (no determinants, no `D^{±1/2}`)

- `Sd_dualSq F x := ⨆ u, (2⟨u,x⟩ − ⟨Du,u⟩)`  (= `‖D^{-1/2}x‖²`). With `a := √(Sd_dualSq F x)`:
  `Sd_le_dualSq`, `Sd_dualSq_nonneg`, `Sd_dot_le : ⟨u,x⟩ ≤ a·√⟨Du,u⟩`. Bounded (hence meaningful)
  because of the hypothesis `σ > 0`, `σ²‖u‖² ≤ ⟨Du,u⟩` (Lean's `iSup` of an unbounded family is 0).
- `‖D^{1/2}h‖ = √(covQuad F h)`; `⟨Dh,u⟩ = ClassC_covBil F h u`.
- `σ`: any positive lower bound `σ²‖u‖² ≤ ⟨Du,u⟩` (paper: `σ² = λ_min`); more general.
- Constants as fractions: 2.4 = 12/5, 4.8 = 24/5, 2.88 = 72/25, 10.08 = 252/25.

## Results

- `lemma_1_2` (hyps `ClassA d τ F`, `HasMeanZero F`, `σ`, `24/5·τ·a ≤ σ`): ∃ h with
  (14) `∀ u, ∫ ⟨u,y⟩ d(conj F h) = ⟨u,x⟩`; (15) `‖h‖τ ≤ 1/2`;
  (16) `σ‖h‖ ≤ √⟨Dh,h⟩ ≤ 12/5·a`;
  (17) `∀ u, |⟨Dh,u⟩ − ⟨u,x⟩| ≤ 72/25·τ/σ·a²·√⟨Du,u⟩` (= `‖D^{1/2}h − D^{-1/2}x‖ ≤ 2.88τσ⁻¹a²`);
  (18) `|log ∫ exp(⟨h,y⟩ − ⟨h,x⟩) dF + a²/2| ≤ 252/25·τ/σ·a³` (θ-form as an abs bound;
  the proof actually gives constant 3.168).
- `Sd_core`: existence part (14) + `⟨Dh,h⟩ ≤ (12/5·a)²`.
- `Sd_unique` (hyps `ClassA`, `∀ u ≠ 0, 0 < ⟨Du,u⟩`; no mean-zero needed): two points with
  `‖hᵢ‖τ < 1` and equal tilted means are equal (MVT on `t ↦ E⟨ξ̄(h₁+t(h₂−h₁)), h₂−h₁⟩`,
  derivative `⟨D(h_t)w,w⟩ ≥ (1−‖h_t‖τ)⟨Dw,w⟩ > 0`).
- Helpers: `Sd_re_phi` (`Re φ(h) = log E e^{⟨h,ξ⟩}`), `Sd_hasDeriv_re`, `Sd_hasDeriv_mean`,
  `Sd_enorm2_add_le`, `Sd_ball_convex`, `Sd_bdd`.

## Proof notes / statement fixes

- Existence: minimise `ψ(h) = Re φ(h) − ⟨h,x⟩` on the compact ellipsoid `⟨Dh,h⟩ ≤ R²`,
  `R = 2.4a`. G6 (exact tightness) is handled **without** strict convexity: if the minimiser `h*`
  were on the boundary then (10) gives `ψ(h*) ≥ (5/12)R² − aR = 0 ≥ ψ(0) ≥ ψ(h*)`, so
  `⟨h*,x⟩ ≥ (5/12)R²`; comparing with `ψ(h*/2) ≥ ψ(h*) ≥ 0` and (10) at `h*/2` gives
  `⟨h*,x⟩ ≤ (13/48)R²`, contradiction (`a > 0`). Case `a = 0` ⇒ `x = 0`, `h = 0`.
  Interior minimiser ⇒ directional derivatives vanish (`IsLocalMin.hasDerivAt_eq_zero`).
- (18) via the identity `a² − 2⟨h,x⟩ + ⟨Dh,h⟩ = sup_v (2(⟨v,x⟩ − ⟨Dh,v⟩) − ⟨Dv,v⟩) ∈ [0, E²]`,
  `E = 2.88τa²/σ` (from (17)), plus (10) = `Proved.lemma_2_4`.
- (14) is stated as equality of all linear functionals of the tilted mean (matches
  `lemma_1_1_9`'s style); `meanV` form follows by `u = Pi.single i 1`.
