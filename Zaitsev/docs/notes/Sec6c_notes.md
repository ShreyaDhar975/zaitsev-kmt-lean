# Sec6c notes: WP8 verification and Lemma 6.5 a), analytic part (`Zaitsev/Proofs/Sec6c.lean`)

## Status

- The file has no `sorry` and adds no axioms. It imports `Easy`, `Sec6b`, `Sec3` and `Quantile`.
- `#print axioms`, run on a copy, reports only `[propext, Classical.choice, Quot.sound]` for every main result listed below.
- The olean is at `.lake/build/lib/lean/Zaitsev/Proofs/Sec6c.olean`. It was built with `lc.sh -o … -i …`.
- All helpers are prefixed `Z6c_`.
- **`lemma_6_5`, `claim_6_61` and `thm_6_4` are NOT proved.** The (6.17) conjunct of `lemma_6_5` is fully proved as `Z6c_6_17`; the precise remaining gaps are listed at the end.
- `Defs`, `Imported`, `Statements` and the other agents' files were not touched.

## Proved

### Part B: the generic WP8 lemma and the paper's inequalities

| Result | Paper | Content |
|---|---|---|
| `Z6c_1d` | (6.26)–(6.28), (6.33)–(6.35) | For a factor φ with `0 ≤ φ ≤ 1` satisfying (6.2)–(6.4): `∫ φ^L ≤ (√(6π)+C c₄)/√L` and `∫ t² φ^L ≤ (12√(12π)+C c₅)/(L√L)` |
| `Z6c_sup_T` | (6.23) | On `‖t‖ ≥ r`, `∏ φ_i(t_i) ≤ max(e^{-r²/6}, c₃)` |
| `Z6c_T_bound` | (6.29), (6.36) | Integrals over `T` of `∏ φ_i^{2L}` and of `‖t‖² ∏ φ_i^{2L}` |
| `Z6c_num`, `Z6c_facts` | (6.25), (6.30), (6.37) | The numerical choices |

**`Z6c_astar_gen` (the generic WP8 lemma)** takes:

- constants `c₃ < 1`, `c₄`, `c₅`;
- a law `G` on `Vec j` with `G ∈ A_j(τ')` and `HasCovScalar G (2L)`;
- factors `φ h i` satisfying (6.2)–(6.4) whenever `‖h‖τ' < 1`;
- the product bound `‖Ĝ_h(t)‖ ≤ ∏ φ h i (t_i)^{2L}`.

It concludes `ClassAstar j τ' 4 4 (√(2L)) G`, provided `τ'² j³ ≤ ε L` for some `ε > 0` that depends only on `c₃, c₄, c₅`.

The (6.20) part uses `|t| ≤ 1/(2σ) + σ|t|²/2` in place of Hölder.

### Part A: the product bound (6.22)

All of the following identities are unconditional, with no integrability side conditions:

| Result | Content |
|---|---|
| `Z6c_charFun_eq` | `F̂_h(t) = N/Z` |
| `Z6c_charFun_sum` | For an independent sum, the conjugate characteristic function is the product |
| `Z6c_charFun_proj` | Restriction to the first `j` coordinates corresponds to padding `h, t` by zeros |
| `Z6c_charFun_psi_le` | `‖Ψ(F)^_h(t)‖ ≤ ‖K̂_h(t)‖` |
| `Z6c_charFun_klaw` | `K̂_h(t) = ∏ Ĥ_{h_i}(t_i)` |

Together these give **`Z6c_prod_bound`**: `‖F̂_h(t)‖ ≤ ∏_a ‖Ĥ_{h_a}(t_a)‖^m`, where `F` is the law of the first `j` coordinates of a sum of `m` independent `Ψ`-vectors.

### Parts C and D: hypotheses of Lemmas 2.14 and 3.1 for `L(U^j_{N,0})`

- `Z6c_UL H N F hj` is the law of the first `j` coordinates of `U*_{N,0}` under `piLaws N (Ψ ∘ F)`. `Z6c_UL_eq` identifies it with `sumLaw`.
- `Z6c_sum_mean_cov` gives mean `0` and covariance `2^N I`, using Remark 7.1 from `Easy`.
- **`Z6c_verif_a`** gives (6.19)–(6.20) in every dimension `j ≤ d`: `ClassAstar j (c₂₄τ) 4 4 √(2^N) (Z6c_UL …)` and mean zero, whenever `d^{3/2}τ ≤ c₁₈ 2^{N/2}`.
- **`Z6c_hyp214_a`** gives `Hyp214 j (c₂₄τ) √(2^N) (Z6c_UL … (j+1))`, i.e. "these distributions satisfy the conditions of Lemmas 2.14 and 3.1" (p.72).

### Parts E, F and G: (6.39)–(6.41) and (6.17)

- **`Z6c_quantile_step`** applies to any `G` with `Hyp214 j τ σ G`. It combines Lemma 3.1, (2.16) and the quantile Galois connection. Let `u = F⁻¹(Φ_σ(w₀) | x')`, where `F(t | x') = ∫_{Iic(t−y₀)} condDensShift`, and suppose `|u|` is small. Then

  `|u − w₀| ≤ B τ ((j+1)^{3/2} + (j+1)δ(1+|u|/σ) + u²/σ² + δ²)`, with `δ = ‖x'‖₂/σ`.

  This includes the shift removal that the paper describes as "by a suitable choice of constants". The step is reusable verbatim for (6.46).
- `Z6c_ros_apply'` and `Z6c_ros_trunc` describe the structure of the Rosenblatt recursion.
- **`Z6c_6_17_core`** proves (6.17) for `u = rosenblatt SG.top SF.top v`. It assumes that the source d.f.s at `v` equal `Φ_σ` and that the target d.f.s at the constructed point are the density conditional d.f.s `(∫_{Iic t} p(x',w)dw)/p'(x')`.
- **`Z6c_6_17_of_ident`** and **`Z6c_6_17_ae`** give the exact (6.17) clause of `Statements.lemma_6_5`, for every `y` (respectively a.e. `y`) at which `Z6c_IdentTop H N F SG SF y` holds.

### Parts H and I: Gap 1 is closed (second pass)

**Uniqueness of versions.**
- `Z6c_cond_unique`: two `IsCondCDF` versions agree a.e. as functions of `t`.
- The proof uses a.e. uniqueness from set integrals on the law of `(q.1, truncBelow j q.2)`, then the rationals plus left-continuity (`Z6c_eq_of_rat`).

**Source side.**
- `Z6c_gauss_sum`: `L(V_{N,0}) = Measure.pi (gaussianReal 0 2^N)`, proved via characteristic functions.
- `Z6c_pi_indep_trunc` and `Z6c_gauss_cond`: the constant `Φ_σ` is a version of the source conditional d.f.
- `Z6c_SG_ae`: the source half of the identification, a.e.

**Target side.**
- `Z6c_cd p x'` is the density conditional d.f. It is replaced by `PhiS 1` where `margDens p x' = 0`.
- Supporting lemmas:
  - `Z6c_lint_snoc` (Tonelli along the last coordinate);
  - `Z6c_cd_cdf` and `Z6c_cd_meas`;
  - `Z6c_density_cond`, the core Fubini identity;
  - `Z6c_target_cond`;
  - `Z6c_contDensity_unique` (a continuous density is unique);
  - `Z6c_ac_pi` and `Z6c_stdGauss_ac`.
- `Z6c_SF_ae`: the target half, transported through `claim_5_0` and `ZQ_measurable_schemeU`.

**Results.**
- `Z6c_IdentTop_ae`: the identification holds a.e.
- **`Z6c_6_17`**: the first conjunct of `Statements.lemma_6_5`, i.e. the a.e. (6.17) clause. It is proved with exactly that clause's type and constants quantified as in the statement. There is no extra hypothesis beyond `h214`.

**Changes made to the first-pass lemmas.**
- `Z6c_IdentTop` and `Z6c_6_17_core` now state the target d.f. as `Z6c_cd p x'`.
- `Z6c_quantile_step` now also returns `0 < margDens p x'`.

## Remaining gaps (precise)

### Gap 2: (6.18), Lemma 6.5 b). Only the first analytic brick is done

**Proved (Part J).** `Z6c_pair_lint`: `∫∫ g(s+r) h(s−r) = ½ ∫g ∫h`. It is proved via `map_linearMap_addHaar_eq_smul_addHaar`, using `Z6c_Apair` (determinant −2).

**Suggested route for (ii).** Change variables globally on `Vec (d+m+1)` with the block map `R`: `(s,r) ↦ (s+r, s−r)` on the paired coordinates `(l, d+l)` for `l ≤ m`, and the identity elsewhere. Then:
- `‖Rt‖ ≥ ‖t‖`;
- the integrand becomes `∏ ψ_i((Rt)_i)^{2L'}`, where `L = 2L'`, `ψ = φ` on the paired coordinates and `ψ = φ²` on the singles;
- `ψ` satisfies the hypotheses of `Z6c_T_bound`.

What remains is to redo the numerics of `Z6c_astar_gen` with `σ² = 4L'`: an extra `(√2)^j` factor that `M^j` absorbs.

**Everything else listed below is still missing.**

The structure is the same as for (6.17); every step needs a "pair" version.

**(i) Law and product bound.**
- For `0 ≤ m < d`, let `L_m` be the law on `Vec (d+m+1)` of `Fin.append U*_{n,k} (Ũ*_{n,k} ∘ castLE)` under `piLaws N (Ψ∘F)`.
- With `U = a+b`, `Ũ = a−b` and `a, b` independent sums of `2^{n−1}` `Ψ`-vectors (`ZQ_BI`):
  - `dot (h₁,h₂)(U,Ũ) = dot(h₁+ĥ₂)a + dot(h₁−ĥ₂)b`;
  - hence, by `Z6c_charFun_sum`, `Z6c_charFun_psi_le` and `Z6c_charFun_klaw`:
    `|L̂_h(t)| ≤ ∏_{l≤m} φ(t₁ₗ+t₂ₗ)^{L} φ(t₁ₗ−t₂ₗ)^{L} ∏_{l>m} φ(t₁ₗ)^{2L}`, with `L = 2^{n−1}`.

**(ii) Paired variant of `Z6c_astar_gen`.**
- Each pair unit integrates to `½ ∫φ^L ∫φ^L` by the change of variables `(s,r) ↦ (s+r, s−r)`.
- The sup bound on `T` follows because the squared arguments sum to `2‖t‖²`.
- `L` is even whenever `d^{3/2}τ ≤ c₂₁ 2^{n/2}` with `c₂₁ < 1/2`, since then `n ≥ 3`.
- Two further facts are needed:
  - covariance `2^n I`, since `cov(U,Ũ) = 0`;
  - `L_m ∈ A(√2 c₁₅ τ)`, from `lemma_2_7` and `lemma_2_5`.
- Together these give `Hyp214 (d+m) (c₃₄τ) √(2^n) L_m`.

**(iii) Reused, plus a pair core.**
- `Z6c_quantile_step` applies verbatim.
- A pair analogue of `Z6c_6_17_core` is needed, for `schemeUt` / `rosenblatt (SG.diff …) (SF.diff …)` with `x' = (U_{n,k}, Ũ^{<m})`.
- The final arithmetic uses `max(|U|, |Ũ|)` and the `2^{3/2}` factors.

**(iv) Pair analogue of Gap 1.**
- Source side: `(V, Ṽ)` are independent `N(0, 2^{n−1}·2 I)` vectors, so the conditional d.f. is `Φ_σ`.
- Target side: `Z6c_target_cond` and `Z6c_density_cond` generalise directly, with the first component of `pairLaw` as extra conditioning.
- Transport through `claim_5_0` and `eq_5_12`.

**(v) Assembly.**
`lemma_6_5 = ⟨constants, Z6c_6_17 ∧ (6.18)⟩`. This needs a common constant choice: take the minimum of the two `c₁₈`'s.

### Not attempted

`claim_6_61` and `thm_6_4`. Both depend on the full `lemma_6_5`.

## Faithfulness

I found no defect in `lemma_6_5`, `claim_6_61` or `thm_6_4` as stated.

`Z6c_IdentTop` quantifies over every continuous density `p`. This is equivalent to "the" density, because a continuous density is unique.

## Sec6d.lean (Gap 2, third pass)

### Step 2 is done

`Zaitsev/Proofs/Sec6d.lean` has no `sorry`, and `#print axioms` reports the standard three only.

- `Z6d_chain` is the change of variables by a linear `R` with `|det R| ≥ 1`. It uses `map_linearMap_addHaar_eq_smul_addHaar`.
- `Z6d_T_boundR` is (6.29)/(6.36) in the coordinates `R t`.
- **`Z6d_astar_genR`** is the paired generic lemma. The product bound is `‖Ĝ_h(t)‖ ≤ ∏ φ h i ((R t) i)^{2L}`, assuming `‖t‖ ≤ ‖R t‖` and `|det R| ≥ 1`. The covariance is `4L·I` and the conclusion is `ClassAstar j τ' 4 4 √(4L) G`.
- Restatement relative to the plan: the pairing is abstracted into an arbitrary linear `R`.

### Step 1 is still missing

**Laws.**
- `PL := (piLaws N (Ψ∘F)).map (x ↦ Fin.append (blockSum (ext0 x) n k) (blockDiff (ext0 x) n k))`.
- `L_m := PL.map (· ∘ castLE)` on `Vec (d+m+1)`.

**Facts needed.**
1. Factorise `Z6c_e` over the summands `i ∈ I_a ∪ I_b`, which are disjoint index blocks. This gives
   `|L̂_m(h)(t)| ≤ ∏_l ‖Ĥ_{(h₁+h₂)_l}((t₁+t₂)_l)‖^{2^{n−1}} ‖Ĥ_{(h₁−h₂)_l}((t₁−t₂)_l)‖^{2^{n−1}}`.
2. Choose `R`: `(s,r) ↦ (s+r, s−r)` on the coordinate pairs `(l, d+l)` for `l ≤ m`, and the identity elsewhere.
   - `|det R| = 2^{m+1}`. This can be shown by writing `R` as an upper-triangular shear followed by a lower-triangular map, then using `Matrix.det_of_upperTriangular` / `det_of_lowerTriangular`.
   - On the paired coordinates `ψ = φ`; on the single coordinates `ψ = φ²`.
   - The exponents are `2L₀` with `4L₀ = 2^n`, so `n ≥ 2`. This holds automatically under the smallness condition.
3. `cov L_m = 2^n I`, using `cov(U,Ũ) = 0`.
4. `L_m ∈ A(√2 c₁₅ τ)`, via `lemma_2_7` and `lemma_2_5` with `ClassA_opNorm2_le_of`.
5. `Hyp214`.

### Steps 3–5

As listed above.

## Sec6e.lean (Gap 2 closed; Lemma 6.5 fully proved)

`Zaitsev/Proofs/Sec6e.lean` (imports Sec6d; olean built) has no `sorry`; `#print axioms` on a copy
gives `[propext, Classical.choice, Quot.sound]` for `Zaitsev.Proved.lemma_6_5` and `Z6e_6_18`.
`lemma_6_5` is proved with exactly the `Statements.lean` type (`type_of%` rfl check in file).

- Step 1: `Z6e_R` (pairing map on `Vec j`, `j ≤ d+d`; `Z6e_norm_le`, `Z6e_det` via `R∘R` diagonal),
  `Z6e_jmap`/`Z6e_PL` (law of the first `j` coords of `(U*_{n,k}, Ũ*_{n,k})` on `Vec (d+d)`),
  `Z6e_PL_mean_cov` (cov `2^n I`), `Z6e_PL_classA` (`√2 c₁₅ τ`), `Z6e_PL_prod` (product bound in
  coordinates `R t`, exponent `2^{n-1}`), `Z6e_verif`/`Z6e_hyp214` (via `Z6d_astar_genR`, `n ≥ 2`
  forced by `c₂₁ ≤ 1/2`).
- Step 3: `Z6e_core` (pair analogue of `Z6c_6_17_core`; uses `D^{3/2} ≤ 3 d^{3/2}` for `D ≤ 2d`).
- Step 4: `Z6e_transfer` (cond. d.f. of coord `d+i` of the joined vector ⇒ cond. d.f. for
  `pairLaw`), `Z6e_gauss_pair`, `Z6e_gauss_cond`, `Z6e_SG_ae`, `Z6e_SF_ae`.
- Step 5: `Z6e_6_18`, `lemma_6_5`. No common-constant `min` was needed: the statement has
  separate `c₁₈` (6.17) and `c₂₁` (6.18).
- Faithfulness: no defect found in the (6.18) clause.
