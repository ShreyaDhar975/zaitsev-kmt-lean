# Sec6f notes (Claim (6.61), Theorem 6.4)

## claim_6_61: PROVED (exact Statements.lean type)
`#print axioms` gives only propext / Classical.choice / Quot.sound, and the `type_of%` rfl check passes.

**Faithfulness.** The statement as typed is correct, so it was not changed. It is a purely
deterministic consequence of the `lemma_6_5` conclusions on the a.e. set. Constants:

- `c40 = min c20 c23`
- `cs = min c18 c21`
- `c42 = 13 * max c19 c22`

**Proof (`Z6f_det`).** Write `l_n = lIdx n (k 2^M)` and define:

- `e_n = |S - T|` at `(l_n+1)2^n`
- `D_n` = the error of `U_{n,l_n}`
- `D~_n` = the error of `Ũ_{n,l_n}`
- `P_n = 2^{-n}|U_{n,l_n}|²`

Then:

- `e_n + |D_n| ≤ e_{n+1} + |D_{n+1}| + |D~_{n+1}|` (`Z6f_stepE`, both parities)
- `|D~_{n+1}| ≤ A(1 + P_n + W_{n,sib})`
- `P_{n+1} ≤ ¾P_n + (3/2)W_{n,sib}`. This is the (1+ε) trick with ε = ½.

Telescoping gives `Σ P ≤ 4P_M + 6ΣW`, so there is no loss of a factor N. The block bounds at
levels `n > M` follow from the level-M hypothesis (`Z6f_blk`, `Z6f_blkD`).

## thm_6_4: NOT proved. Infrastructure landed (sorry-free, standard axioms)

- **`Z6f_blockMom`**: Lemma 2.11 applied to the sub-family indexed by any `B : Finset ℕ` under `piLaws N ν`, with `ν k` StdSummand(τ'). It works by zeroing the other coordinates (`Z6f_TB`), so no marginalisation is needed. It gives:
  - `E e^{h‖Σ_{i∈B} x_i‖} ≤ 2d e^{h²c}`
  - `E e^{t·osc_B} ≤ 3d e^{4t²c}`

  Here `c ≥ #B` and `osc_B = Z6f_osc B`. `Z6f_le_osc` shows `osc_B` dominates all within-block partial sums.
- **`Z6f_Wmom`**: this is (6.63) in abstract form. If `E e^{au} ≤ D e^{a²s²}` for `0 ≤ a ≤ T/(2s²)`, then `E exp(W/16) ≤ 27D`, where `W = u²/s²·1{u ≤ T}`. The proof uses discrete layers, so no layer-cake integral is needed.
- **`Z6f_indep_prod`**: `∫⁻ Π_j g_j = Π_j ∫⁻ g_j` under `Measure.pi`, for measurable `g_j` that depend on pairwise disjoint coordinate sets.

### Planned proof (an exponential-moment version, so no tail-to-integral step)
Set:

- `h = c16/dt`
- `c40 ≤ min(c20, c23, 1/(4c15))`
- `M0` = the least `M ∈ [1, N]` with `M = N` or `dt ≤ cs 2^{M/2}`. Then `2^{M0} ≤ max(2, 2dt²/cs²)`.
- `G_M` = "all level-M X-blocks have norm ≤ (c40/dt)2^M"
- `M*` = the least `M ≥ M0` with `M = N` or `G_M`

Pointwise, a.e.: `e^{hΔ} ≤ Σ_{M∈[M0,N)} (1 + Σ_{k≥1} Z_{M,k}) + Σ_{M∈[M0,N]} J_M Σ_l (e^{3h oscX_l} + e^{3h oscY_l})`, where:

- `Z_{M,k} = exp(3hc42 dt (N + W_path + ΣW_sib))` comes from `Z6f_det` and `lemma_6_5` on `G_M`. The claim_6_61 proof should be generalised to an arbitrary `c40 ≤ min c20 c23`.
- `J_{M0} = 1`, and `J_M = Σ_{l'} e^{μ(|U_{M-1,l'}| - θ_{M-1})}` with `μ = c40/(8dt)`. `J_M ≥ 1` when `G_{M-1}` fails.

Expectations:

- **The Z terms.** Transfer to `piLaws F` by `claim_5_0` (its map equation also yields AEMeasurable). The path blocks partition `[0,2^N)`. Then apply `Z6f_indep_prod` and `Z6f_Wmom` with `D = 2d`, giving `≤ 2^N e^{N}(54d)^{N}`.
- **The J·osc terms.** Use `e^{a+b} ≤ (e^{2a}+e^{2b})/2` together with the factor `e^{-μθ}`. With `c16 ≤ c40/48`, each term is `≤ 2^{2N}·O(d)`.

Summing gives `≤ exp(c17 N Lg d)`.

Remaining work, roughly 600 lines: the pointwise decomposition, the disjointness of the path blocks, the transfer, and the numeric assembly.

## Sec6g.lean progress (compiles, no sorry; Sec6f olean built with `lc.sh -o/-i`)
Landed:

- **`Z6g_claim_gen` (step 4 of the plan).** This is the (6.61) bound on a single a.e. set, uniformly in:
  - `c40 ∈ (0, min c20 c23]`
  - `cs ≤ min c18 c21`
  - the level `M`

  It is in untruncated form. The constant is `13·max c19 c22·dt`.
- **The disjoint path blocks.** These are:
  - `Z6g_blk n b = Ico(b2^n, (b+1)2^n)`, with `Z6g_mem_blk : i ∈ blk ↔ i/2^n = b`
  - `Z6g_S M j n`, where `n = M-1` gives the block `(M, l_M)` and `M ≤ n < N` gives the sibling block `(n, l̃_n)`
  - `Z6g_S_disj`, which shows the sets are pairwise disjoint over `Finset.Ico (M-1) N`

  `blockSum x n b = Σ_{i∈Z6g_blk n b} x i` holds by rfl (`Z6g_blockSum_eq`).

### Exact remaining steps
1. **`Z6g_Zmom`.** Show that under `piLaws N ν` (ν StdSummand(τ'), with `a·τ'` small):
   `∫⁻ Π_{n∈Ico(M-1)N} ofReal(exp((1/16)·W_n)) ≤ (54d)^{N-M+1}`.
   - `W_n = 2^{-m}‖Σ_{i∈Z6g_S n} ext0 x i‖²·1{≤ yy2^m}`, where `m = M` for the first block and `m = n` otherwise.
   - Use `Z6f_indep_prod` on `ι = Fin (2^N)`, with `S' n = univ.filter (↑i ∈ Z6g_S M j n)`.
   - For each factor, use `Z6f_Wmom` with `D = 2d` and `s = √(2^m)`, taking `hmom` from `Z6f_blockMom` part 1 with `c = 2^m`. The block card is `2^m`.
   - The truncation condition needs `(yy/2)·c15τ < 1`, which follows from `c40·c15 ≤ 1`.
2. **Transfer.** `claim_5_0` gives `(piLaws G).map schemeMap = piLaws (Psi∘F)`, which implies AEMeasurable schemeMap. Also `schemeX … (ext0 y) = ext0 (schemeMap y)` on `[0,2^N)`, and blocks inside `[0,2^N)` agree (cf. `Z6c_blockSum_restr`).
3. **Pointwise decomposition and assembly,** as in the plan above. Use `Delta (schemeMap y) y = max_{i≤2^N} ‖partialSum X i − partialSum Y i‖`, with `partialSumFin (restr) = partialSum`. Oscillation sets are `Z6f_osc (Z6g_blk M l)`, and `Z6f_le_osc` handles the within-block increments.

## Sec6h.lean progress (compiles, no sorry)
- `Z6h_Zmom` (step 1), `Z6h_mom_path` (with e^{N/16} factor).
- `Z6h_transfer` (step 2): AEMeasurable + map equation. NOTE: in this Mathlib a non-AEMeasurable
  map is a Dirac (not 0), so AEMeasurability uses that `piLaws (Psi∘F)` has no atoms (needs `1 ≤ d`).
- `Z6h_gauss_std`: stdGauss is StdSummand(τ') for all τ' ≥ 0.
- `Z6h_split`, `Z6h_pointwise` (step 3a): `exp(hΔ(x,y)) ≤ Z6h_Phi M0 h yy μ x y` given the (6.61)
  bound `hZ` on good levels M ≥ M0 (scale M* chosen by `Nat.find`).
- `Z6h_EPhi` (step 3b): `∫⁻ ofReal(Phi(S y, y)) ≤ ofReal(R)` with explicit finite-sum `R`.
- `Z6h_Wsum`, `Z6h_M0`, `Z6h_dsum`, `Z6h_num` (numerics, c17 = log(93312 e^L) + 1).
- **`thm_6_4` PROVED** in Sec6h.lean (exact Statements.lean type, `type_of%` rfl check in file).
  Constants: τ' = c15 τ, yy = c40/dt, μ = yy/8, h = c16/dt, c40 = min(min c20 c23)(1/c15),
  c16 = min(1/(48·13 max c19 c22))(c40/100), L = 72 c16² max 1 (1/cs²), cs = min c18 c21.
  Statement unchanged (faithful as typed).
