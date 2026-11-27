# WP-I notes — `Zaitsev/Proofs/Z96/Lemma51.lean` (namespace `Zaitsev.Z96`, prefix `L51_`)

**Status:** complete. All parts (1)–(7) and (10) are proved, with no `sorry` and no errors; only deprecation and unused-variable
warnings remain. `#print axioms` was run on a copy for `L51_lemma_5_1_a`, `L51_lemma_5_1_10`, `L51_tail` and `L51_min`:
only `propext, Classical.choice, Quot.sound`. The `.olean` is built. Part (10) uses `maxHeartbeats 4000000`.
(Parts (8)/(9) of the paper are a definition of `Λ` and a hypothesis, not claims.)

Imports `Lemma41` (hence `Saddle`, `AstarF`, `LocalCLT`) and `Lemma14`.

Notation: `Q_k = covQuad F_k`, `a_k = √(gaQInv Q_k x_k) = ‖D_k^{-1/2}x_(k)‖`, `M = max a_k`, `m = min a_k`,
`T = τ/σ`, `Λ_l = √(gaQInv Q_l (x₁ − x₂))`.

## Main results

* `L51_SP τ σ F x h`: the Lemma 1.2 properties (1)–(5) of 5.1 for one law: tilted mean `x`
  (∀u form), `‖h‖τ ≤ 2.4 T a`, `σ‖h‖ ≤ √Q h ≤ 2.4 a` (**typo (3) fixed**: `D^{1/2}h`),
  (17) `|⟨Dh,u⟩ − ⟨u,x⟩| ≤ 2.88 T a² √Q u`, (18) `|log E e^{⟨h,ξ⟩−⟨h,x⟩} + a²/2| ≤ 10.08 T a³`.
  `L51_SP_exists` (from `lemma_1_2`, hyp `5τa ≤ σ`), `L51_SP_small` (`‖h‖τ < 1/2`).
* `L51_lemma_5_1_a` — parts (1)–(7). Hyps: `PairR d τ ε F₁ F₂`, `E ξ_k = 0`, `0 ≤ ε`, `ε² ≤ 1/2`,
  common Rayleigh bound `σ` for `Q₁, Q₂`, `5τa_k ≤ σ` (`c₂ = 1/5`). Gives `h₁, h₂` with `L51_SP`, `‖h_k‖τ<1/2`,
  * (6) for `l = 1, 2`: `σ‖h₁−h₂‖ ≤ √Q_l(h₁−h₂) ≤ Λ_l + 10 M (T M + ε²)` (`c₄ = 10`);
  * (7) `PairR d (2τ) (20(ε + T M + √(T Λ₁))) (conj F₁ h₁) (conj F₂ h₂)` (`c₅ = 20`).
  Pieces: `L51_six` (quadratic-form proof of (14)–(19)), `L51_six_both`, `L51_seven` (via `L14_P_sigma`).
* `L51_lemma_5_1_10` — part (10). Hyps: `PairR`, `AF_Astar d τ 2 2 σ F_k` (same σ), `E ξ_k = 0`,
  `0 < d`, `0 < τ`, `0 ≤ ε`, `4000 ε √d ≤ 1` (`c₇`), `400 τ d√d ≤ σ`, `4000 d τ a_k ≤ σ` for both k
  (`c₆`), continuous densities `p_k`. Concl: `p_k(x) > 0` and
  `|log p₁ x − log p₂ x| ≤ 1.3·10⁷ (ε(√d + m) + T(d + m²))²` (`c₈ = 1.3·10⁷`).

## Proof route for (10)
* tilt at `h_k`; `log p_k(x) = log p̃_k(x) + ψ_k(h_k)`, `ψ_k(z) = log E e^{⟨z,ξ_k⟩} − ⟨z,x⟩`;
* `L41_tilt` gives `p̃_k(x) ≥ (6/7) G(D_k(h_k))`;
* `LC_lemma_3_1` for the tilted pair (from (7) with `Λ = 0`), `κ = 1/2`, common σ' = 0.9σ;
  then `L51_log_ratio` (`|a−b| ≤ η(a+b)` ⇒ `|log a − log b| ≤ 4η`) — this **avoids (32)**
  (no comparison `det D₁` vs `det D₂` is needed);
* `L51_min`: `h_k` minimises `ψ_k` on the ball (two MVTs, `covQuad ≥ 0`), giving (41);
  (42) is `lemma_1_4_22` + `L51_psi_num`;
* comparability `a_k ≤ 2 a_l` (`L51_qinv_cmp`, from `Q_l ≤ 4Q_k`).

## Statement fixes / deviations
* **G3 (region gap) is real here and is fixed inside 5.1.** `A*(τ,2,2)` after tilting gives tails only on
  `{‖t‖(2τ)d ≥ 1}`, but Lemma 3.1 (pair in `R(2τ,·)`) needs `κ ≤ 1/2`, i.e. `{‖t‖(2τ)d ≥ 1/2}`.
  `L51_tail` covers the annulus `1/2 ≤ ‖t‖(2τ)d < 1` by (1.11) (`LC_norm_charFun_le`:
  `|F̂| ≤ e^{−Q/3}` there), `GA_tail_gen`, `LC_gaNorm_scale_le` and the numerics `L51_num_tail`
  (`3^d e^{−σ²/(119τ²d²)} ≤ 240 (τd/σ)²`). So the paper's hypothesis `A*(τ,2,2)` is kept.
* σ: one common lower bound (the paper's `σ_k` are comparable by (11), so this costs constants only).
* Smallness hypotheses are required for **both** `a_k` (equivalent to the min-form up to factor 2).
* (2) of 5.1 (`‖h_k‖τ < 1/2`) holds strictly because of `5τa ≤ σ` (paper's 4.8 gives only `≤`).
* Constants explicit, not optimised.
