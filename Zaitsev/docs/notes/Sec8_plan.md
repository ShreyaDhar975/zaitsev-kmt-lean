# Section 8 (proof of Theorem 1.5): proof plan

Sources: `paper_text.txt` pp. 86–100 (garbled but readable), `blueprint.md` §1 (Section 8 items), §4.10,
`WP0_report.md` doubts 2–3, `Defs.lean` (§8 construction), `Statements.lean` (§8 statements).
Lean file for the proofs: `Zaitsev/Proofs/Sec8a.lean` (prefix `Z8a_`), later `Sec8b.lean`, ….

## 0. Faithfulness re-check (against pp. 86–88, 99–100)

* Construction (8.8) (pp. 87–88): `K = (N-M)/p` mixed levels `l = 0..K-1`, each a §5/§7 scheme on
  `2^{N-lp}` vectors whose targets are `Ψ(L(η̃_r))` at block starts `r ≡ 0 mod 2^{(l+1)p}` (0-based)
  and `L(ξ̃_r)` elsewhere; final pure §5 step on `2^M = 2^{N-Kp}` vectors `Y_* = Y^{[M]}`.
  `S8Data.{srcLaw,tgtLaw,Ylev,Zlev,level,Xt}` match this exactly (checked index by index:
  `level r = l < K` ⇒ `2^{lp} ∣ r`, `(r/2^{lp}) % 2^p ≠ 0`, so the target law is `F r`; `level = K` ⇒
  target `F r`).  OK.
* `claim_8_0`: faithful (and more general: `K p ≤ N`, arbitrary prob. laws). It needs
  `Ψ(E) ≪ volume` for arbitrary `E` (true: `Ψ(E) = mix(E) ∗ Klaw`, `Klaw ≪ volume`).
* (8.94)–(8.98): `b(N) ≤ b(N-p) r(N)` uses that the §8 construction for `N-p` started from `Y_*`
  is the same as the one for `N` restricted to block starts ("good coordination", p. 99).  In Lean
  this is the identity `D.Xstar y = D'.Xt (D.Ystar y)` with the shifted data `D' = D.shift`
  (`SG,SF` shifted by one level, `N-p`, `K-1`) — proved in Sec8a (`Z8a_Xt_shift`).  NB `b(N-p)` is
  then a statement about the *shifted* data `D'` whose source law is the law of `Y_*`, i.e.
  `Π Ψ(L(η̃_{k2^p}))` — so (8.95) is an induction on `K` over the family of data `D`, with laws
  `F ∘ (·2^p)`, `E ∘ (·2^p)`. Since `Sec8Hyp` is ∀ k, it is stable under this reindexing. OK.
* (8.98) Lean: `2^N exp(a₅ N X) ≤ exp(a N X)` needs `X = (λ d^{3/2} τ)^{1/v} ≥ 1`: true. OK.
* (8.100) Lean: "N' ≤ M, run the construction with `2^M` vectors, use `DeltaSeq (2^{N'})`" — a
  generalisation of the paper (padding laws arbitrary admissible); fine.
* DOUBT (WP0 #2, kept): Lemmas 8.1–8.3, (8.98) are stated for all `a₁ ≤ ā`, `a₂ ≤ min(ā, a₁²)`
  instead of the formulas (8.3).  The proof of Lemma 8.1 uses `a₁ ≤ c₆₇/5`, `a₁ ≤ (126 c₆₆)^{-1/2}`,
  `a₁ ≤ 1 - 2^{-w/2}` and `a₂ ≤ c₆₈`, `a₂ ≤ a₁²`, `a₂ ≤ 1` — only upper bounds — so the
  generalisation looks harmless; re-check when (8.43)–(8.60) are formalised.
* DOUBT (new): `lemma_8_1` (8.41) is an inequality of lower Lebesgue integrals; its proof needs the
  independence of `(δ_i(N-p), ρ_i(N-p))` (functions of `Y_*`) and `γ_j(N)` (function of the
  non-block-start `Z^{[N]}`), hence *measurability* of `Xt`, `β`, `ν` in `y`.  Measurability of
  `Xt` is proved in Sec8a; `β`, `ν` are `sInf` of finitely many measurable conditions (routine).
* DOUBT (new, minor): `sec8M` is an `sSup` of a set that must be nonempty & bounded; nonempty needs
  `a₂ ≤ τ² d³ p 2^p` (true for `a₂ ≤ 1`).  `sec8p` needs `a₁ > 0`.  Fine under the hypotheses.

## 1. Claim 8.0  (Sec8a, ~350 lines)  — DONE in Sec8a (see file)

1. `Z8a_psi_ac`: `Ψ(E) ≪ volume` (via `Z6b_psi_eq`, `ClassA_convV_eq`, `conv_absolutelyContinuous`,
   `Z6c_ac_pi`).
2. Locality: `schemeU … y t k` depends only on `y|[0,2^N)` for `t ≤ N`, `k < 2^t`.
3. Shift: `S8Data.shift`, `Ylev (l+1) = D'.Ylev (Ylev 1) l`, `Zlev` likewise, `level` via
   `Nat.find_comp_succ`, hence `Xt y r = if 2^p ∣ r then D'.Xt (Zlev y 0 ∘ (·2^p)) (r/2^p) else Zlev y 0 r`.
4. Splitting lemma: `(pi A ⊗ pi B).map unblk = pi C` with `unblk (a,b) r = if 2^p∣r then a (r/2^p) else b r`.
5. Induction on `K`: `Measurable D.map ∧ law(D.map) = Π F` using `claim_5_0` for level 0 + IH for `D'`.

## 2. Lemma 8.1  (est. 2500–3500 lines; needs Lemma 7.2)

Take `h72 : type_of% @Zaitsev.lemma_7_2` as hypothesis until Sec7c lands.
1. Deterministic identities (8.17)–(8.30): `U = V_*` part + `U_0`, `S = S_0 + S_*`,
   `δ_j(N) ≤ |U0-sum| + δ_i(N-p)` (8.30), via `eq_8_14`, `eq_5_12`.  (~400 l.)
2. Bounds on `β`, `ν`: `ρ_j(N) ≤ ρ_i(N-p) + …` (8.43)–(8.49) — case analysis `ν = N+1` / `ν ≤ N`. (~600 l.)
3. Downward induction `n = N-1 … ν` (8.50)–(8.60) using Lemma 7.2(a) at each level and (7.3) at the
   top, with parameter relations (8.1)–(8.7) (`2^{-w/2}` geometric series). (~1200 l.)
4. (8.40) assembled; (8.41) from independence of the block-start family and the rest under
   `Π tgtLaw 0` (the `unblk` splitting lemma of Sec8a) + measurability. (~400 l.)

## 3. Lemma 8.2 (est. 800 l.)  — Lemma 2.11 (proved in ClassA/Laplace?) + Hölder
Split on `ν = N+1` (8.76)–(8.81) and `ν = m` (8.83)–(8.88); tail bounds for `U0`, `S0brace` via
Lemma 2.11 (they are sums of independent `L(ξ̃)` vectors), union over `n ≤ N`, geometric sums.

## 4. Lemma 8.3 (est. 300 l.) — `N = M`: `ρ_j(M) ≤ 10 λ 2^M`, `δ_j(M) ≤ |S_j| + |T_j|`,
Lemma 2.11 for `S_j`, (8.10) `|T_j| ≤ 4λ2^M`, and `2^M ≲ p (λ d^{3/2}τ)^{1/v}`-type bound from (8.4)–(8.5).

## 5. (8.94)–(8.100) (est. 400 l.) — induction on `K` with `D.shift`, `b(N) ≤ b(N-p) r(N)`,
union bound `exp(εΔ) ≤ Σ_m exp(εδ_m)`, absorb `2^N`.

## 6. Theorem 1.5 (est. 500 l.) — needs Thm 6.4 (`type_of% @Zaitsev.thm_6_4` hypothesis until Sec6h)
WLOG `α ≤ 1/5`, `v = 2/(3+α)`, pad `n` to `2^N` (as in Sec9 `Z9_*` padding), Gaussian→Ψ coupling by
Thm 6.4, Ψ→ξ̃ by §8 (measurable map, so coupling = pushforward), glue (`Z9_glue` or direct
pushforward since §8 is a function), Cauchy–Schwarz on `exp(c(Δ₁+Δ₂))`, (8.103)–(8.104) arithmetic.
Valid CDF systems must be *chosen*: existence of `IsCDFSystem` versions (Sec6/7 have `Z6c_SF_ae`-type
lemmas; need an existence lemma — check Quantile/Sec6e).

Total remaining after Claim 8.0: ~5–6k lines.

## Status (Sec8a.lean, compiles, no sorry; `#print axioms claim_8_0` = propext, choice, Quot.sound)

* DONE: `claim_8_0` (`type_of%` rfl check), `Z8a_main` (also `Measurable D.map`), `Z8a_psi_ac`,
  locality (`Z8a_schemeU_congr`, `Z8a_Xt_congr`), shift (`Z8a_shift`, `Z8a_Xt_shift`),
  splitting law `Z8a_unblk_law`, coordination lemmas `Z8a_Xstar_shift`, `Z8a_deltaNp_shift`,
  `Z8a_betaNp_shift`, `Z8a_rhoNp_shift` (rfl), `Z8a_Ystar_eq`.
* NEXT: §2 step 1 (deterministic identities (8.17)–(8.30)), measurability of `betaN`/`nuN`/`gammaN`,
  then (8.41) from (8.40) via `Z8a_unblk_law` (independence of `Y_*` and the non-block-start `Z`s).

## Status (Sec8b.lean, compiles, no sorry, olean built) — Lemma 8.1 DONE conditionally

* `lemma_8_1_of_lemma_7_2 (H72 : type_of% @Zaitsev.lemma_7_2) : type_of% @Zaitsev.lemma_8_1`
  (type checked by `rfl` against `type_of% lemma_7_2 → type_of% lemma_8_1` on a copy;
  `#print axioms` = propext, Classical.choice, Quot.sound).  Statement unchanged, no doubts left:
  the generalisation "all `a₁ ≤ ā`, `a₂ ≤ min(ā, a₁²)`" is harmless (`ā` = min of `c45/6`, `c48/2`,
  `1/(217 c44+1)`, `1/(217 c47+1)`, `c43`, `c46`, `1`, `1/(4+2/(1-2^{-w}))`).
* Pieces: index arithmetic (`Z8b_split`, `Z8b_count`, `Z8b_kIdx_*`), (8.30) `Z8b_830`, abstract
  downward induction `Z8b_down` (one-step invariant `‖U-V‖ ≤ 2E(n)`, no geometric sums), Lemma-7.2
  step `Z8b_DU` ((8.52)–(8.60)), `Z8b_case1` (`ν ≤ N`, uses `m = max ν (β_i-1)` in place of the
  paper's `μ`), `Z8b_case2` (`ν = N+1`), deterministic (8.40) `Z8b_core`; `sec8p`/`sec8M` facts
  (`Z8b_sec8p`, `Z8b_sec8M`: `p ≤ M`, needed so that `β_i(N-p)`'s set is nonempty);
  measurability (`Z8b_meas_sInf`, `Z8b_meas_betaN`, `Z8b_meas_gammaG`), `γ` as a function of the
  masked level-0 output (`Z8b_Wm`, `Z8b_mask`, `Z8b_gamma_eq`), locality (`Z8b_betaN_congr`,
  `Z8b_deltaN_congr`), `Z8b_shift_valid`, independence `Z8b_indep` (via `Z8a_unblk_law`).
* NEXT: Lemma 8.2, 8.3, (8.94)–(8.100) (§§3–5 above); `Z8b_shift_valid`, `Z8b_meas_betaN`,
  `Z8b_deltaN_congr` should be reusable for the induction on `K`.

## Status (Sec8c.lean, compiles, no sorry) — Lemmas 8.1 (unconditional), 8.2, 8.3 DONE

* `Zaitsev.Proved.lemma_8_1 := lemma_8_1_of_lemma_7_2 lemma_7_2`; `lemma_8_2`, `lemma_8_3` with
  exact `Statements` types (`type_of%` rfl examples at end of file).  Statements unchanged
  (`ab = 1` works for both; `a₃ = 20 k Cp + 64/(1-2^{-(2v-1)}) + 8`, `a₄ = 15 k Cp + 2`,
  `k = a₁²/(512 a₂)`, `Cp = 16 + 2(4/a₁)^{1/v}` with `2^p ≤ Cp X^{1/v}` (`Z8c_twop`)).
* Lemma 8.3: `ρ ≤ 10λ2^N` (`Z8c_rhoN_le`), `|T_j| ≤ 4λ j` a.s. (`Z8c_ps_bound`, from `eq_8_9`),
  `S_j` via `Z8a_main` (law of `D.map`) + `Z6f_blockMom`; `a₂ 2^M ≤ τ²d³p2^p` (`Z8c_twoM`).
* Lemma 8.2: γ as function of the masked level-0 output (`Z8b_gamma_eq`), `U0`, `S0` = sums of
  `ext0 x` over index sets `Z8c_Bu`/`Z8c_Bs` avoiding block starts (`Z8c_repU/S`, card ≤ 2^n);
  deterministic pointwise bound `Z8c_pt` (indicators ≤ `exp(h(Z-t))`, AM-GM for the `ν=N+1`
  term with `K = a²2^N/8`); moments `Z8c_blockMom`/`Z8c_atom` (Lemma 2.11 when only the laws on
  `B` are standard); per-term bound `Z8c_term` (`≤ 32d/a² 2^{-(m-1)} 2^{-(2v-1)(n-m+1)}`),
  geometric sums `Z8c_geomI/O`, `a² 2^{M+1} ≥ 1` from maximality of `M` (`Z8c_rat_lt`).
* NEXT: (8.94)–(8.100) (`eq_8_98_8_100`) by induction on `K` (§5), then Theorem 1.5 (§6).

## Status (Sec8d.lean, compiles, no sorry, olean built) — (8.94)–(8.100) DONE; Thm 1.5 NOT yet

* `eq_8_98_8_100` with exact `Statements` type (`type_of%` rfl example in file; `#print axioms` =
  propext, Classical.choice, Quot.sound).  `ab = min(b₈.₁, b₈.₂, b₈.₃, 1)`, `a = a₃ + a₄ + 2`.
  Pieces: `Z8d_blockLaw` (law of `Y_*` = `Π Ψ(E(k2^p))`), `Z8d_shift_int` (`E exp ε(δ_i(N-p)+ρ_i(N-p))`
  = `b` of `Z8a_shift D` at `iIdx j`), `Z8d_ind` (induction on `K`: `b ≤ exp((a₄+K a₃) p X)`),
  `Z8d_sum_bound` (union bound), `Z8d_psFin`, `Z8d_exp_sup`, `Z8d_meas_delta`, `Z8d_two_pow`.
* Also DONE (for Thm 1.5): existence of conditional d.f. systems: `Z8d_condCDF_exists`
  (`IsCondCDF Q j cF` for every prob. `Q`, via `condCDF` of `Q.map ((q.1, trunc q.2), q.2 j)` and
  `leftLim`), `Z8d_cdfSystem_exists : ∃ S, IsCDFSystem N P S` for every prob. `P`.
* NEXT — Theorem 1.5 (new file Sec8e, prefix `Z8e_`), exact remaining steps:
  1. `StdSummand d τ (E k)` from `ClassA ∧ SameMom123 (F k) (E k)` + `StdSummand (F k)` (needed for
     `Zaitsev.Proved.thm_6_4` with `F := E`).
  2. Parameters: WLOG `α ≤ 1/5` (larger α weaker since base `λd^{3/2}τ ≥ 1`), `v = 2/(3+α)`
     (`5/8 ≤ v < 2/3`, `1/v = 3/2+α/2`); fix `a₁ = a₂ = min(ab, ab)²`-type choice from
     `eq_8_98_8_100`; `p = sec8p`, `M = sec8M`; bound `p ≤ a₆ (1+log(λd^{3/2}τ))` (from minimality
     of `sec8p`, cf. `Z8c_twop`: `2^p ≤ Cp X^{1/v}`).
  3. Padding: `n = 0` trivial; else extend `F, E : Fin n → _` to `ℕ → _` by `F 0`, `E 0`;
     choose `N`: if `n ≤ 2^M` use (8.100) with `N' = ⌈log₂ n⌉`, `D.N = M`, `K = 0`; else minimal
     `K` with `n ≤ 2^{M+Kp}` (8.98).  `S8Data` CDF systems by `Z8d_cdfSystem_exists` for each level
     (laws `piLaws (N-lp) (srcLaw/tgtLaw)`) ⇒ `D.Valid`; Thm 6.4 systems `SF` (for `Π Ψ(E)`),
     `SG` (for `Π stdGauss`) likewise.
  4. Coupling: `μ := (Π stdGauss).map (fun y => (restrₙ (D.map (T y)), restrₙ y))`, `T = schemeMap SG SF`;
     marginals via `claim_5_0` (Gauss ≪ volume) + `Z8a_main` + `Z9_pi_restrict`.
  5. `Δ(X̃,Y) ≤ Δ(X̃,Ỹ) + Δ(Ỹ,Y)` on the first `n` sums; `exp(c(u+w)) ≤ (exp 2cu + exp 2cw)/2`;
     `c₃ := min(a₁²/512, c₁₆)/2` works since `λ d^{3/2} τ ≥ 1`.  Ỹ-part: law of `T y` is `Π Ψ(E)`
     so `E exp(εΔ(D.map Ỹ, Ỹ))` is (8.98)/(8.100) after `lintegral_map`.
  6. Arithmetic (8.103)–(8.104): `N ≤ c log n + p` (≤ `c' Lg n + p`), `N Lg d`, `p X` absorbed into
     `c₄ (λd^{3/2}τ)^{3/2+α} Lg n` (`L(x) ≤ C_α x^{α/2}`).

## Status (Sec8e.lean, compiles, no sorry) — Theorem 1.5 DONE

* `Zaitsev.Proved.thm_1_5` with exact `Statements` type (`type_of%` rfl example in file;
  `#print axioms` = propext, Classical.choice, Quot.sound).
* Route: only (8.98) is used (no (8.100)): `K = ⌊log₂ n⌋/p + 1`, `N = M + K p`, so `n ≤ 2^N` and
  `2^N ≤ C X^8 n` (`Z8e_two_N`, from `Z8e_two_p`: `2^p ≤ 64(4/a₁+1)² X²`, `Z8e_two_M`), hence
  `N ≤ C' X^β Lg n` (`Z8e_N_le`, β = α'/2).  Coupling = pushforward of `Π stdGauss` by
  `y ↦ (r(D.map(T y)), r y)`, `T = schemeMap SG SF N`; marginals by `claim_5_0`, `Z8a_main`,
  `Z8e_pi_restrict`.  `c₃ = min(a₁²/512, c₁₆)/2`, `c₄ = (a + 3c₁₇) C'`.
* Gotcha: `set N := …` caused whnf timeouts (Nat.pow unfolding); `N` is introduced opaquely via
  `obtain ⟨N, hNdef⟩ : ∃ N', N' = M + K * p`.
