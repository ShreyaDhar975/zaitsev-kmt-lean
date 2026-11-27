# Sec7 notes: towards Lemma 7.2 (`Zaitsev/Proofs/Sec7.lean`, prefix `Z7_`)

## Status (first pass)

- The file has no `sorry`. `#print axioms` (run on a copy) gives `[propext, Classical.choice, Quot.sound]` for every main result.
- It imports `Sec6e` and `Sec4`. The olean is at `.lake/build/lib/lean/Zaitsev/Proofs/Sec7.olean`.
- **`lemma_7_2` is NOT proved yet.** The building blocks below are done.

## Proved

| Result | Paper | Content |
|---|---|---|
| `Z7_num`, `Z7_astar_genR` | (7.7)–(7.20) | Like `Z6d_astar_genR`, but with exponent `2L` and covariance `4L·2^p`. Needs `τ'² j³ (p+1) ≤ ε L`; the factor `2^{pj/2}` is absorbed. |
| `Z7_card`, `Z7_PL_prod` | (7.6) | Product bound for `Z6e_PL (Measure.pi ν)` when `ν i = Ψ(F i)` only for `i ≡ 0 mod 2^p`. The exponent is `2^{n-1-p}`; the other factors are bounded by 1. |
| `Z7_np` | — | `τ²d³p/2^{n-p} ≤ c ≤ 1/4` gives `n ≥ p+2`, plus a natural-power form of the bound. |
| `Z7_verif`, `Z7_hyp214` | (7.5)–(7.20) | `A*_j(c₃₄τ,4,4)` with `σ² = 2^n`, and `Hyp214`, for such a family. |
| `Z7_PL_pairR`, `Z7_hyp215` | (7.4) | `R_j(√2 c₁₅ τ, 0)` for the (tgt, src) pair laws, via `ClassA_pairR_sumLaw`, `ClassA_pairR_lin`, `cor_2_6`, `remark_2_3` and `remark_7_1`. Gives **`Hyp215 j (c₃₄τ) √(2^n)`** for the exact `tgt` and `src` of `Statements.lemma_7_2`. |
| `Z7_between`, `Z7_cd_eq`, `Z7_margDens_pos`, `Z7_qstep` | (7.21) | Coordinate step: `|quantile (Z6c_cd p₁ x₁) (Z6c_cd p₂ x₂ w) − w| ≤ ϕ(w − y₂) + c₉(τ²Γ³/σ + τΛΓ)`. It uses `lemma_4_1` and (2.22), needs only monotonicity, and includes the shift removal. |
| `Z7_SF_ae`, `Z7_SG_ae`, `Z7_psi_ac` | — | A.e. identification of `SF.diff` (target, through `claim_5_0`) and `SG.diff` (source, directly) with `Z6c_cd` of the pair-law densities, for generic families. |

## Remaining (precise)

### 1. Pair core (7.22)–(7.30)

This is the analogue of `Z6e_core`. Fix `n, k` and let `u = rosenblatt G' F' v`, where `v = Ṽ_{n,k}` (source) and `u = Ũ_{n,k}` (target).

- For each `i < d`, apply `Z7_qstep` with:
  - `F₁` = the target `Z6e_PL … (d+i+1)`, `F₂` = the source one;
  - `x₁ = join(U, u)^{<d+i}`, `x₂ = join(V, v)^{<d+i}`.
- Densities come from `h214` (Lemma 2.14).
- Prove by induction on `i`, in the sup norm:
  - `e_i := |u_i − v_i| ≤ A + (1/16) max(‖U−V‖, max_{l<i} e_l)`, with `A = c τ²d²/2^{n/2}(1 + 2^{-3n/2} max(|U|,|ũ|)³)`;
  - `|v_i| ≤ |u_i| + e_i`, which keeps the source coordinate small enough for `Z7_qstep`. This is (7.26).
  - The `ϕ` terms are in `|w − y₂|`, the source coordinate. Convert them with `|w| ≤ |u_i| + e_i`, and absorb `e_i³τ²/σ⁴` into `e_i`.
- Then `max_i e_i ≤ 2A + ‖U−V‖/8` gives (7.2).
- `‖x‖₂ ≤ √j ‖x‖` is `Z4_enorm2_le`. Note that `Λ` carries `σ/τ`, so its coefficient is `τ(j + |z|/σ)/σ`, which is small.

### 2. Assembly of (7.2)

This follows `Z6e_6_18`:
- `filter_upwards [Z7_SG_ae src, Z7_SF_ae tgt src]`;
- rewrite with `eq_5_12`;
- apply the core.

### 3. Part (b), (7.3)

The single-block analogue at level `N`, with `j = 1..d`. Needed:
- a `Z6c_UL`-type law with Ψ-factors only at `2^p`-multiples, through `Z7_astar_genR` with `Rm = id` (the exponent is `2^{N-p}`, so `L = 2^{N-p-2}`, and the covariance is `2^N`);
- `PairR` via `ClassA_pairR_sumLaw` and the projection;
- identification at `top` (as in `Z6c_SF_ae` / `Z6c_SG_ae`, but with generic families and `Z6c_cd` on both sides);
- the induction (7.40)–(7.45).

### 4. Final step

`lemma_7_2 = ⟨constants, (a) ∧ (b)⟩`, plus a `type_of%` check.

## Faithfulness

No defect found in `lemma_7_2` as stated. Three points were checked:
- the `k % 2^p = 0` indexing;
- the sup norm (the paper's `|·|`, consistent with the `j^{1/2}` in (7.22));
- that `SameMom123` + `ClassA` give `PairR(·,0)` for every summand pair.

## Sec7b.lean (second pass): stopped early because context ran short

`Zaitsev/Proofs/Sec7b.lean` imports `Sec7` and has no `sorry`. Its axioms are the standard three.

**Proved:** `Z7b_induct` and `Z7b_induct_max`. These are the abstract coordinate inductions for (7.25)–(7.30) and (7.40)–(7.45):

`e_i ≤ A + max(D, B)/16` whenever all earlier `e_l ≤ B`, for every `i`
⟹ `e_i ≤ 2A + D/8` for every `i`.

**Exact next steps:**
1. **`Z7b_core`**, the analogue of `Z6e_core`. For fixed `n, k`:
   - set `v = Ṽ_{n,k}`, `u = rosenblatt G' F' v`, `U, V` (the block sums) and `e_i = |u_i − v_i|`;
   - get the densities of the `Z6e_PL` laws from `h214`, as in `Z6e_core`;
   - for each `i`, apply `Z7_qstep` (with `Hyp215` from `Z7_hyp215`, `σ = √(2^n)`, `τ' = c₃₄τ`) to `x₁ = join(U,u)^{<d+i}` and `x₂ = join(V,v)^{<d+i}`. Rewrite `u_i` with `Z6c_ros_apply'` and the identification hypotheses;
   - bound `Z7_phi + Z7_ydiff` by `A + max(‖U−V‖, B)/16`:
     - `enorm2 ≤ √D ‖·‖` (`Z4_enorm2_le`);
     - `|v_i| ≤ |u_i| + B`;
     - `|y0| ≤ 2.88τ‖x‖²/σ²` (h214, (2.16));
     - `D ≤ 2d`; `D^{3/2} ≤ 3d^{3/2}` (`Z6e_D32`);
     - the condition `τ²d³p/2^{n−p} ≤ c₄₃` gives `τ d^{3/2}/2^{n/2} ≤ √c₄₃`.
   - conclude with `Z7b_induct_max`.
2. **Assembly of (7.2):** `filter_upwards [Z7_SG_ae src, Z7_SF_ae tgt src (Z7_psi_ac …)]`, then `eq_5_12`, then the core, following `Z6e_6_18`.
3. **Part (b):**
   - a `Z6c_UL`-type law with Ψ-factors only at `2^p`-multiples (as `Z7_PL_prod`, with `Rm = id`);
   - `Z7_astar_genR` with `L = 2^{N−p−2}`;
   - `PairR` via `ClassA_pairR_sumLaw` and `cor_2_6`;
   - top-level identification for generic families;
   - core with `x₁ = U^{<i}`, `x₂ = V^{<i}`, then `Z7b_induct_max` with `D = 0`.
4. **Final:** `lemma_7_2` and the `type_of%` check.

## Sec7c.lean (third pass): stopped at a clean point because context ran short

`Zaitsev/Proofs/Sec7c.lean` imports `Sec7` and `Sec7b`. It has no `sorry`, and its axioms are the standard three. The oleans for Sec7b and Sec7c are built.

**`lemma_7_2` is still NOT proved.**

### Two gaps in the earlier plan

These are now fixed by the lemmas below.

1. **The source level must be in (0,1).** The source level `s = G'_i(v_i)` must lie in `(0,1)`.
   - Otherwise `quantile T s = sSup ℝ = 0` (junk), and (7.2) is false at that `y`.
   - This holds only a.e. It is now provided by **`Z7c_src_unit`** (via `ZQ_source` + `ZQ_disc_null` + `ZQ_pairLaw_ac`): a.e. `y`, `SG.diff n k i (V) (trunc_i Ṽ) (Ṽ i) ∈ Ioo 0 1`.
   - Add it to the `filter_upwards` of the (7.2) assembly, with `S = src` and `hac = Z7_psi_ac`.
2. **The (7.26) argument was circular.** "|v_i| ≤ |u_i| + e_i" cannot give the range of `v_i`: `v_i` is not bounded by the hypotheses, and `Z7_qstep` needs `|v_i − y₂| ≤ a3σ²/(Jτ')`.
   - **`Z7c_coord`** derives the range `|v_i − y₂| ≤ R` from `|u_i| < R − ϕ(±R) − |y₁|`, by monotonicity and the Galois connection `ZQ_le_quantile_iff` / `ZQ_quantile_lt_iff`, using `s ∈ (0,1)`.
   - It then gives `|u_i − v_i| ≤ ϕ(v_i − y₂) + |y₁ − y₂|`.
   - **`Z7c_qstep`** is `Z7_qstep` in sandwich form. It exposes the strict Lemma 4.1 inequalities for `Z6c_cd`, (2.16) `|y_k| ≤ 2.88 τ enorm2(x_k)²/σ²`, and (2.22).
   - Use `R = ρσ²/(Jτ')`, where `ρ ≤ a3` and `a4ρ² ≤ 1/16`.

### Remaining (exact)

#### (A) `Z7c_alg`: pure-real lemma, normalised by σ

**Variables and hypotheses:**
- `t = τ'/σ`, `r = √J` with `J = d+i+1`;
- `m = max(‖U‖,‖u‖)/σ`, `ε = (D + B)/σ` with `D = ‖U−V‖` and `B = 2A + D/8`;
- `G = Γ ≤ r(m+ε)`, `L = Λ ≤ rε`, `Y₂ ≤ 3tG²`;
- `ζ = |v_i−y₂|/σ ≤ m + e + Y₂`, `tζ ≤ ρ`;
- `e ≤ a4(t²r⁴ + (t²G²+tL)(r²+ζ) + t²ζ³) + a9(t²G³+tLG)`;
- smallness: `tr³, tr²m, tr²ε ≤ s`, with `s` small in terms of `a4` and `a9`.

**Conclusion:** `e ≤ K·t²r⁴(1+m³) + ε/16`.

**Proof plan.** Let `Q = t²r⁴(1+m³)` and `β = t²G²+tL ≤ 5s`.
1. Absorb ζ, using `a4βζ + a4t²ζ³ ≤ (3/32)ζ`. This gives `ζ ≤ 2W`, with `W = m+Y₂+X` and `X = a4(t²r⁴+βr²) + yd`.
2. Then bound `e ≤ X + 2a4βW + 8a4t²W³`.
3. Bound each piece by `CQ + Csε`, never leaving a bare `m`. The key peelings:
   - `t³r⁴m⁴ = Q·(tm)`;
   - `t²LG² ≤ 2ε(t²r³m² + t²r³ε²)`;
   - `tQ ≤ 2s³`, so `t²Q³ ≤ Q`;
   - `t⁵r⁶m⁶ ≤ Q s³`.
   - Bound `βY₂` and `βm` from the exact forms, **not** from `β ≤ 5s`.
4. With `κ = d^{3/2}τ/σ`:
   - `tr³ ≤ 3c34κ`, `tr²m ≤ 2c34·c45` and `tr²ε ≤ 2c34·η`;
   - `η` comes from `A ≤ K(κ³+c45³)σ²/dt` and `D ≤ 2M`;
   - `κ² ≤ c43` (because `p ≥ 1` and `2^{n−p} ≤ 2^n`).
5. Choose `K` first, then `c45` and `c43`.

#### (B) `Z7c_core`

This follows the shape of `Z6e_core`, with extra hypotheses:
- the `SG` identification (from `Z7_SG_ae`);
- `G'_i(v_i) ∈ (0,1)`;
- the `SF` identification (from `Z7_SF_ae`);
- `max(max ‖U‖ ‖V‖) ‖u‖ ≤ c45 2^n/dt`.

**Proof, per coordinate `i`:**
1. Get `Hyp215` from `Z7_hyp215`.
2. Get the densities from the first conjunct of h214 applied to `Hyp215.2.1/2.2`.
3. Apply `Z7c_qstep`, then `Z7c_coord` with `T₁ = Z6c_cd p₁ x₁`, `T₂ = Z6c_cd p₂ x₂`, and `u_i` rewritten by `Z6c_ros_apply'`.
4. Use the bounds `‖x₁−x₂‖ ≤ D + B` (coordinatewise, via `Z6e_join`) and `enorm2 ≤ √j‖·‖` (`Z4_enorm2_le`).
5. Apply `Z7c_alg`.

**Finish with `Z7b_induct`, not `_max`.** `_max` quantifies over an arbitrary `B`, which breaks the smallness hypotheses. `Z7b_induct` fixes `B = 2A + D/8`.

#### (C) Assembly of (7.2)

Same as before, plus `Z7c_src_unit`.

#### (D) Part (b), and the final `lemma_7_2`

As in the earlier sections of these notes. Part (b) needs the same two fixes: `s ∈ (0,1)` at `top` (from `ZQ_source` on `topLaw`), and `Z7c_coord`.

## Sec7d.lean (fourth pass)

`Zaitsev/Proofs/Sec7d.lean` imports `Sec7c`. It compiles with no `sorry`. It contains:
- **`Z7d_alg`** (A): this is the normalised lemma, with `K = 10^5 (a4+a9+1)^2` and its own `s`. It also gives the range inequality (`Z7d_range`) needed by `Z7c_coord`.
- **`Z7d_coord`**: one coordinate of (7.22)–(7.30) in vector form. It takes the `Z7c_qstep` outputs at `x₁, x₂ : Vec j`, plus `‖x₁‖ ≤ M`, `‖x₁-x₂‖ ≤ E` and `|u_i| ≤ M`, together with the smallness conditions `t√J³, t J (M/σ), t J (E/σ) ≤ s`. It concludes `|u_i - v_i| ≤ σ K t² J² (1+(M/σ)³) + E/16`, with `ρ = min a3 (1/(4(a4+1)))` chosen internally.

- **`Z7d_xdiff`**: `‖(U,u^{<i}) - (V,v^{<i})‖ ≤ D + B` (joined vectors composed with `castLE`).
- **`Z7d_core`** (B): proved. It uses the constants
  - `lam = min 1 (W/Γ)` with `W = min(a1,e₁,s,a2)` and `Γ = 3c34(5+16Kc34²)`;
  - `c43 = min c43₀ lam²`, `c44 = 8Kc34²`, `c45 = lam`.

  Its hypotheses are the `SG`/`SF` identifications, `G'_i(v_i) ∈ (0,1)` and `max(max ‖U‖ ‖V‖) ‖u‖ ≤ c45 2^n/dt`. The proof finishes with `Z7b_induct`, where `A = σK(τ'/σ)²(2d)²(1+(M/σ)³)`.
- **`Z7d_7_2`** (C): (7.2) is proved, with exactly the shape of the first conjunct of `lemma_7_2`. It goes through `filter_upwards [Z7_SG_ae, Z7_SF_ae, Z7c_src_unit]`, then `eq_5_12`, then `Z7d_core`.
- Axioms of `Z7d_7_2`: `propext`, `Classical.choice`, `Quot.sound`.

**`lemma_7_2` is still NOT proved.**

### Remaining (exact): (D) part (b) (7.3), then the final `lemma_7_2`

1. **Top core `Z7d_top`.** This is the analogue of `Z7d_core` at level `N`, for the top Rosenblatt map `u = rosenblatt SG.top SF.top (blockSum Y N 0)`.
   - It is 1-block: `x₁ = u^{<i}` and `x₂ = v^{<i}` in `Vec i`, so the dimension is `j = i` and there is no `U`, `V` (so `D = 0`).
   - It needs the top analogues of three lemmas:
     - `Z7_hyp215`: Hyp215 for the marginals of `L(U*_{N,0})` with `p ≤ N`;
     - `Z7_SF_ae` / `Z7_SG_ae` at `top`;
     - `Z7c_src_unit` at `top` (via `ZQ_source` on `topLaw`).
   - Check which of these already exist in Sec7.lean / Sec6c.lean (`Z6c_6_17` handles the Gaussian top case and is the template).
   - Then apply `Z7d_coord` with `M = ‖u‖` and `E = B = 2A` (since `D = 0`), and `Z7b_induct` with `D = 0`. Its smallness condition comes from `τ²d³p/2^{N-p} ≤ c46`.
   - Hypothesis: `‖blockSum X N 0‖ ≤ c48 2^N/dt`. The source `‖v‖` is not bounded, but `Z7c_coord` gives the range, and `‖x₂‖ ≤ ‖x₁‖ + B`.
   - Note: `blockSum X N 0 = schemeU … 0 0 = rosenblatt SG.top SF.top (blockSum Y N 0)` (by `eq_5_12` with `n = N`).
2. **Final `lemma_7_2`.**
   - Take the constants from `Z7d_7_2` (`c43`, `c44`, `c45`) and from `Z7d_top` (`c46`, `c47`, `c48`).
   - Assemble with `filter_upwards [h72 …, h73 …] with y h1 h2; exact ⟨h1, h2⟩`.
   - Add `example : type_of% @Zaitsev.Proved.lemma_7_2 = type_of% @Zaitsev.lemma_7_2 := rfl`.

## Sec7e.lean (fifth pass): Lemma 7.2 is PROVED

`Zaitsev/Proofs/Sec7e.lean` imports `Sec7d`. It compiles with no `sorry`, and its olean is built.
- `Z7e_PL_top`: the top marginals `L((U*_{N,0})^{(j)})` for `j ≤ d` equal `Z6e_PL P N 0`. Because of this, `Z7_hyp215` at `n = N, k = 0` gives the top Hyp215 directly, and no new hyp215 is needed.
- The top a.e. facts are `Z7e_SG_top`, `Z7e_SF_top` (via `claim_5_0`) and `Z7e_src_top` (via `ZQ_source` on `topLaw` and `ZQ_topLaw_ac`).
- `Z7e_core` is the 1-block analogue of `Z7d_core`, with `D = 0`, `M = ‖u‖` and `x = u ∘ castLE`. Its constants are `c46 = min c43₀ lam²`, `c47 = 8Kc34²` and `c48 = lam`.
- `Z7e_7_3` gives (7.3).
- `Zaitsev.Proved.lemma_7_2` gives the exact statement. It is checked with `type_of% … = type_of% Zaitsev.lemma_7_2 := rfl`.
- Axioms: `propext`, `Classical.choice`, `Quot.sound`.
