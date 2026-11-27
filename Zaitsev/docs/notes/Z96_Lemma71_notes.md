# WP-K notes — `Zaitsev/Proofs/Z96/Lemma71.lean` (namespace `Zaitsev.Z96`, prefix `L71_`)

**Status: PARTIAL.** The file compiles with no sorry, errors or warnings.
`#print axioms` was run on a copy for `L71_lemma215_of_analytic`, `L71_y0_diff`, `L71_pair_tilt`, `L71_pair_star`
and `L71_saddle`: only `propext, Classical.choice, Quot.sound`. The `.olean`/`.ilean` are built.
Imports `Lemma51` and `Lemma61`. It does **not** import `Lemma61b`.

## Proved
* `L71_marg_pairR`: `PairR (d+1) τ 0 F₁ F₂ → PairR d τ 0 (margInit F₁) (margInit F₂)`. This is Cor. 2.6 via
  `ClassA_pairR_lin` and `ClassA_selMat Fin.castSucc`.
* `L71_marg_cov`: `covQuad (margInit F) = σ²‖·‖²` under `Hyp214`. For `d = 0` it is trivial.
* `L71_saddle` (7.1 (3) and (8)). Hypotheses: `Hyp215`, `5τ‖x_k‖₂ ≤ σ²`. Gives:
  * the `hPrime` property for both laws;
  * `‖h'_k‖τ < 1/2`;
  * `σ‖h'_k‖ ≤ 2.4Γ`;
  * `σ‖h'₁−h'₂‖ ≤ Λ + 10(τ/σ)Γ²`.

  Proof: `L51_lemma_5_1_a` (ε = 0) on the marginal pair. Its saddle points are `hPrime` by the uniqueness
  in `L61_hPrime`.
* `L71_first` ((15)–(16)): segment bound `ClassC_seg_bound1`, plus `lemma_1_1_8`, plus `⟨D(h₁−h₂),e_{d+1}⟩ = 0`.
* `L71_second` ((17)): `lemma_1_4_21`, with ε = 0.
* **`L71_y0_diff` = (2.22)** with `c₉ = 52`:
  `|y0 τ F₁ x₁ − y0 τ F₂ x₂| ≤ 52(τ²/σ·Γ³ + τΛΓ)`.
* `L71_pair_tilt` ((19)–(25), the pair (P)): for `‖h'_k‖τ < 1/2`,
  `PairR (d+1) (2τ) (2(max‖h'_k‖τ + √(2τ‖h'₁−h'₂‖))) (conj F₁ (h'₁,0)) (conj F₂ (h'₂,0))`.
* `L71_pairR_shift`, `L71_pairR_centre`: `R_d(τ,ε)` is invariant under **separate** translations of the
  two laws, for any ε. `FB_pairR_add_const` only covered a common shift and ε = 0.
* `L71_pair_star`: the same pair statement for the centred laws `ξ*_k`.
* `L71_lemma215_of_analytic : L71_Analytic → Imported.Lemma215`. It uses `c₈ := min c₈ (1/5)` and `c₉ = 52`.
  `L71_small` turns sup-norm smallness into `5τ‖x‖₂ ≤ σ²`.

## Restatements
* (2.22) needs only `5τ‖x_k‖₂ ≤ σ²`. It does not need the `c₇` condition.
* `L71_Analytic` / `L71_Bounds` are exactly the (2.23), (2.24) conjuncts of `Imported.Lemma215`, with the `let`s
  unfolded (defeq).

## Remaining: prove `L71_Analytic` (exact steps)
Fix `h'_k = hPrime τ F_k x_k` (bounds from `L71_saddle`) and `H_k = (h'_k,0)`. Let `p̄_k` be the tilted
continuous densities (`FB_conj_density`) and `a_k = meanV (conj F_k H_k) = (x_k, y_k)`. For `a_k`, use
`FB_marg_conj` with `L71_saddle`.
1. **Representation.** Apply `L61_condDens_tilt` to each k:
   `v_k(w) = p̄_k(x_k, w+y_k)/margDens p̄_k x_k`. Hence
   `log(v₁/v₂) = [log p̄₁(x₁,w+y₁) − log p̄₂(x₂,w+y₂)] − [log margDens p̄₁ x₁ − log margDens p̄₂ x₂]`.
2. **G11** (shared with WP-J, see `Lemma61_notes.md` step 1 / `Lemma61b.lean`):
   `margDens p̄_k x_k = q'_k(x_k)`, where `q'_k` is the continuous density of `conj F'_k h'_k`.
3. **Denominator (18).** Apply `L51_lemma_5_1_10` in dimension `d` (d ≥ 1) to the centred marginal pair
   `(conj F'_k h'_k).map (· − x_k)`, at the point `0`. The pieces:
   * **pair:** `L71_pairR_centre` of `L51_lemma_5_1_a`(7), or of `L14_P_sigma` applied to the marginal pair;
   * **A\*:** `AF_marg_conj` (gives `A*(2τ,2,2)`, σ' = √(1−‖h‖τ)σ). It needs `‖h'‖τ ≤ 1/4` and `d‖h'‖τ ≤ 1`, which follow
     from `L71_saddle` and `c₈` small;
   * **mean zero:** after centring;
   * **ε-smallness** `4000ε√d ≤ 1`: holds with `ε = 20(τΓ/σ + √(τΛ/σ))`, given `c₇, c₈` small (Λ ≤ 2Γ).

   Since `a = 0`, the result is `|log q'₁(x₁) − log q'₂(x₂)| ≤ 1.3·10⁷(ε√d + τ d/σ)²`. This is
   `≤ c τ²σ⁻²d(d + Γ² + στ⁻¹Λ)`.
4. **Numerator (26)–(34).** Apply `L51_lemma_5_1_10` in dimension `d+1` to `L71_pair_star`. The pieces:
   * **A\*:** `AF_conj_centre_44` for each k;
   * **point:** `t_w = (0,…,0,w)`. `p̄_k(x_k, w+y_k)` equals the density of `ξ*_k` at `t_w` (translation of densities);
   * **quadratic form:** `√gaQInv(covQuad(conj F_k H_k)) t_w ≤ c|w|/σ`, via `lemma_1_1_13` / `GA_loewner_eps`.

   Note that `min_k a_k² ≤ c w²/σ²`. Expanding `(ε(√(d+1)+|w|/σ) + τ/σ(d+1+w²/σ²))²` gives the bracket of (2.23).
   Positivity of `v_k` comes from the positivity part of 5.1(10), plus the denominators from step 3.
5. **(2.24).** The pieces:
   * **differentiability:** `w ↦ p̄_k(x_k, w+y_k)` is differentiable (G12: `FB_densV` is C¹ in direction `e_{d+1}` by
     I1, because `|t|·|F̂| ∈ L¹` comes from the second A* bound);
   * **derivative bound:** Lemma 4.1(3) (`L41_*`, the `d_u log p` bound) for `ξ*_k` at `t_w`, direction `e_{d+1}`.

   This gives `(log v_k)'(w) ≤ −κ_dd w/7 ≤ −w/(8σ²)` for `w ≥ 8σ`. The case `−w` is symmetric.
6. Choose `c₇, c₈, c₁₀` small and `c₁₁` large. For `d = 0` (paper `d = 1`), `h' = 0`, `y = 0`, and only step 4
   (dimension 1) and step 5 are needed.
