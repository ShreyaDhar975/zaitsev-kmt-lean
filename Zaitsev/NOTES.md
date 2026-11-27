# Notes: modelling choices, corrections, proof architecture, constants

This consolidates the per-file working notes. The originals are in `docs/notes/`; they were written during development and use the old names (`Statements.lean` skeleton, `Zaitsev.Proved.X`, `Zaitsev.Main.X`, hypotheses `h214`/`h215`). Lean names
below are the current ones: the 49 results are `Zaitsev.X`, helpers are `Zaitsev.Proved.*` and
`Zaitsev.Z96.*`, and counterexamples are `Zaitsev.Counterexample.*`.

## Modelling choices

- **Spaces and norms.** `Vec d = Fin d → ℝ`. Mathlib's `‖·‖` on it is the paper's max norm `|·|`, and the paper's
  Euclidean `‖·‖` is `enorm2` (`cnorm2` on `ℂ^d`). `Delta`/`DeltaSeq` (the coupling error `max_k |S_k − T_k|`)
  use the max norm. Lemmas 2.14/2.15 keep the paper's mix exactly: the max norm in the smallness hypothesis on
  `x'`, and the Euclidean norm in the conclusions.
- **Laws and couplings.** Laws are probability measures on `Vec d`. Independent sums and products are built with
  `bind` (`convV`, `prodLaw`, `piLaw`, `Wlaw`/`Psi`). "Construct on one probability space" is modelled by a
  coupling: a probability measure `μ` on pairs `(Fin n → Vec d) × (Fin n → Vec d)` with the prescribed
  marginals. For sequences, the marginals are `Measure.infinitePi` laws. Thm 9.1 glues couplings
  (Berkes–Philipp) through `condDistrib`.
- **Exponential moments use `∫⁻`.** Every bound is written `∫⁻ ofReal (exp …) ≤ ofReal …`. A Bochner integral of
  a non-integrable function would be 0 and make the bound vacuous.
- **`ClassA d τ F` (Def. 1.2)** requires:
  - `0 ≤ τ`;
  - that `F` is a probability measure;
  - a function `φ` that is analytic on `{cnorm2 z · τ < 1}`, has `φ 0 = 0`, and satisfies `exp φ = cLaplace F`
    (with the integrand integrable there);
  - the bound (1.3) `‖D³φ(z)[u,v,v]‖ ≤ ‖u‖τ⟨Dv,v⟩`.

  Any two such `φ` agree on the ball (`ClassA_logL_unique`).
- **`PairR`** is (2.3) with a general ε and `D = D₁ + D₂`. The 1998 paper uses only ε = 0; the Z96 proofs also
  use ε > 0.
- **`IsGaussianLaw G m Q`** says the characteristic function is `exp(i⟨t,m⟩ − Q t/2)`. The statements that need
  a genuine Gaussian also require `Q` to be a positive semi-definite quadratic form (see Corrections).
- **`D = σ²I`.** `ClassAstar` (Def. 2.12), `Hyp214`, `Hyp215` and Lemmas 2.14/2.15 are specialised to
  `cov = σ² I`, the only case the paper uses. Inside the Z96 proofs a general `D` appears only through quadratic
  forms (`gaNorm`, `gaQInv`, Rayleigh lower bounds). These proofs never use determinants or `D^{±1/2}`.
- **Dimension shift.** In Lemmas 2.14/2.15, 3.x and 4.x, the paper's dimension `d` is Lean's `d + 1`, with
  `x' : Vec d`. Lean `d = 0` is paper `d = 1`, where the `x'`-quantities vanish.
- **Lemmas 2.14/2.15** (Zaitsev 1996b, Lemmas 6.1/7.1) are the `Prop`s `Imported.Lemma214/215`, proved as
  `Zaitsev.Z96.lemma214` and `Zaitsev.Z96.lemma215`. In these statements:
  - the conclusions are asserted for every continuous density, and the existence of one is part of the
    conclusion;
  - `h'(x')` is `hPrime`, chosen by `Classical.epsilon`, and its uniqueness is proved;
  - θ-notation `a = b·exp(θcX)` is written `0 < a ∧ |log(a/b)| ≤ cX`;
  - (2.24) has an explicit `HasDerivAt`;
  - `τ > 0` is assumed.
- **Constants.** Constants are existentially quantified before `∀ d n τ …`. In §§6–8 they come after
  `∀ H : SmoothH`: the paper fixes `H`, and the constants may depend on it. Lemmas 8.1–8.3 and (8.98) are stated
  for all `a₁ ≤ ā` and `a₂ ≤ min(ā, a₁²)`, instead of the exact formulas (8.3). The proof only uses these upper
  bounds.
- **The law `H`.** `SmoothH` is exactly the paper's law, with variance ½. Existence is `Z6a_smoothH_nonempty`.
- **Dyadic scheme (§5).** It is defined for any `CDFSystem` of left-continuous conditional d.f.s, with quantile
  `sup{x : F(x) ≤ t}`. Conditional d.f.s are only determined a.e. (`IsCDFSystem` = "some version"), so the
  pointwise estimates (Lemmas 6.5, 7.2, 8.1, (6.61)) hold `∀ᵐ y`. Theorems 6.4 and 8.x hold for every version.
- **§8 construction (8.8)** is fully defined (`S8Data`, `Ylev`, `Zlev`, `Xt`).
- **Small side conditions.**
  - Added: `1 ≤ d` in the main theorems and Lemma 9.2, and `1 ≤ p` in Lemma 7.2.
  - Thm 1.6's third-moment condition is stated coordinatewise.
  - The Gaussian `Y_k` in Thm 1.3 is `N(0, I)`.
  - Cor 1.4's "O(log n) a.s." is formalised as `∃ C` (depending on the path) `∀ n ≥ 2, … ≤ C log n`.
  - Not formalised: the Prokhorov inequality (p. 48 (d), unused), the Bernstein and infinitely-divisible parts of
    Claim 1.2a, and (7.1).

## Corrections (to the paper, to 1996b, or to the first formal statements)

1. **Remark 2.9 needs `0 ≤ τ ∨ 0 < m`.**
   - The literal statement is false for `m = 0, τ < 0`. The family is empty, so the hypotheses hold vacuously,
     but `ClassA` requires `0 ≤ τ`.
   - Counterexample: `Counterexample.ClassA_remark_2_9_false`.
   - Corrected version: `Zaitsev.remark_2_9`.
2. **The Gaussian law needs a PSD quadratic `Q`.**
   - With an arbitrary `Q`, the three-point law `⅔δ₀ + ⅙δ₁ + ⅙δ₋₁` satisfies `IsGaussianLaw`: its
     characteristic function `⅔ + ⅓ cos t` is positive.
   - Its Laplace transform vanishes at `log(2+√3) + iπ`, so the law lies in no `A₁(τ)`.
   - Counterexamples: `Counterexample.ClassA_gaussian_mem_classA_false` and
     `Counterexample.ClassA_classA_zero_iff_false`.
   - Fix: require `∃ S` positive semi-definite with `Q t = ⟨t, S t⟩` (in `gaussian_mem_classA`, `classA_zero_iff`).
3. **Source level must lie in (0,1) a.e. (gap in the proof of Lemma 7.2).**
   - The source level `s = G'_i(v_i)` must lie in `(0,1)`. Otherwise `quantile T s` is the junk value and (7.2)
     fails at that point.
   - This holds only almost everywhere. It is supplied by `Z7c_src_unit` (via `ZQ_source`, `ZQ_disc_null`,
     `ZQ_pairLaw_ac`) and by `Z7e_src_top`.
   - The paper's (7.26) step "|v_i| ≤ |u_i| + e_i" is circular. `Z7c_coord` replaces it, using monotonicity and
     the quantile Galois connection.
   - Related: AE-measurability in `Z6h_transfer` needs atomlessness, hence `1 ≤ d`.
4. **Gaussian tail bound.** The Gaussian tail estimate has the factor `τ d^{3/2}/σ`, not `τ d/σ` as in the
   blueprint's restatement; 1996b (14) is correct. Proved as `GA_tail`, `GA_tail'` and `GA_tail_gen`.
5. **1996b Lemma 1.1 (12)–(13)** are false with an absolute constant on the whole range `‖h‖τ < 1`, because
   `(1−ε)^{d/2} ≥ e^{−cdε}` fails as ε → 1.
   - Proved instead in sharp form for ε < 1 (`lemma_1_1_12_sharp`, `lemma_1_1_13_sq`).
   - Proved in exponential form for `‖h‖τ ≤ 1/2` (`lemma_1_1_12`, `lemma_1_1_13`).
   - Every use has `‖h‖τ ≤ c/d`.
6. **1996b Lemma 3.1 in the range `d = 1` (gap G3).**
   - The proof uses (1.23), which needs `‖t‖τ < 1/2`. On `{‖t‖τ < 1/d}` that fails for d = 1, and also after
     τ ↦ 2τ.
   - Fix: the Fourier regions are parametrised as `{κ ≤ ‖t‖τd}`, with `κ ≤ 1/2` for Lemma 3.1 and `κ ≤ 1` for
     Lemma 2.1.
   - Proved as `LC_lemma_3_1` and `LC_lemma_2_1`.
7. **G3 reappears in Lemma 5.1(10).**
   - After tilting, `A*(τ,2,2)` only controls `{‖t‖(2τ)d ≥ 1}`.
   - `L51_tail` covers the missing annulus `1/2 ≤ ‖t‖(2τ)d < 1`. It uses `|F̂| ≤ e^{−Q/3}`, `GA_tail_gen` and
     `L51_num_tail`.
   - So the paper's hypothesis is kept.
8. **Typos in 1996b.**
   - 5.1(3): `D_k^{-1/2}` should be `D_k^{1/2}`.
   - 6.1(30)–(31): `(D')^{1/2}x'` should be `(D')^{-1/2}x'`.
   - 5.1(32) cites the wrong equations. The proof avoids (32) through `L51_log_ratio`.
   - Lemmas 1.3/1.4 are cited as [21] but mean [22].
9. **Other 1996b gaps filled.**
   - Lemma 1.2's constants are exactly tight; existence uses a two-point comparison.
   - The `A*`-stability of tilted and centred laws is asserted without proof in the paper. It is proved as
     `AF_conj`, `AF_conj_centre_44` and `AF_marg_conj`.
   - The marginal density holds everywhere, not just a.e. (`L61b_marg_dens`).
   - Differentiability needed for (2.24): `L71b_deriv`.
   - Uniqueness of `h'`: `L61_hPrime`, `Sd_unique`.
10. **Lemma 2.11, `B = 0`.** The Lean value of `x²/(4B²)` is 0, where the paper's is +∞. So the bound is trivial
    there. The statement also assumes `0 < τ` and `1 ≤ d`.
11. **Claim (6.61)** is only sketched in the paper ("same arguments as KMT"). The proof here is a reconstruction:
    - smallness `d^{3/2}τ ≤ c·2^{M/2}` plus a level-M block bound;
    - the (1+ε) trick with ε = ½.
12. **Lemma 9.2**: the paper omits the proof of the `A_d(c₇₀)` part. It is proved by a single-layer construction
    and a Cauchy-estimate criterion (`Z9b_crit`).
13. **(6.14)**: `A_d` is not closed under mixtures in general. For the specific mixture `⅞δ₀ + ⅛L(2X)` the claim
    is proved directly (`Sec6b`).
14. **Cor 1.4** ("easily derived") needs three ingredients the paper does not supply:
    - `F ∈ A_d(c(F))` (Claim 1.4a);
    - normalisation of a singular covariance (pseudo-inverse plus independent Gaussian noise);
    - doubly-exponential blocks `2^{2^k}` with Borel–Cantelli, since dyadic blocks only give O(log² n).
15. **Typos in the 1998 paper.**
    - p. 103: "Lemma 9.2 with γ = 1 − 1/(8d)" should be Lemma 9.3.
    - (9.26): `Σ_{j=1}^∞` should be `Σ_{j=2}^∞`.
    - (6.9) is garbled.
16. **Lemmas 2.14 and 2.15** hold as stated, with explicit constants. (2.17) is even proved without the factor
    `(d+1)` on the `‖x'‖` term.

## Proof architecture (deviations from the paper)

- **Lemmas 3.1–3.3 and 4.1–4.3**: direct changes of variables replace the inverse-function arguments.
- **Thm 6.4**: proved as an exponential-moment bound, with no tail-to-integral step.
- **Lemma 6.5**: proved through a generic `A*` verification (`Z6c_astar_gen`, `Z6d_astar_genR`).
- **Lemma 8.1**: uses `m = max ν (β_i − 1)` in place of the paper's μ.
- **Thm 1.5**: uses only (8.98), not (8.100).
- **Thm 1.6**: uses Rademacher vectors.
- **Padding**: padding to `2^N` with N(0, I) summands removes the case M > N.
- **Hölder's inequality** is replaced by `e^{u+v+w} ≤ (e^{3u}+e^{3v}+e^{3w})/3`.
- **Claim 1.2a**: analyticity comes from the Banach algebra `Vec d →ᵇ ℂ`.

## Constants (explicit, not optimised)

- **Claim 1.2a:** c = 128.
- **(6.14):** c₁₄ = 128.
- **Lemma 6.2:** c₁ = 1/100, c₂ = 1/200, c₆ = 1/200, c₇ = 1/400.
- **Lemma 2.14:** c₁ = 1/1000, c₂ = c₃ = 1/5000, c₄ = 400, c₅ = 12, c₆ = 1/20000. (2.16) holds with the exact
  constant 2.88.
- **Lemma 2.15:** c₇ = 1/1000, c₈ = 10⁻¹⁰, c₉ = 52, c₁₀ = 10⁻⁵, c₁₁ = 10¹¹.
- **Thm 9.1:** c₇ = min(c₃/5, 1/9), c₈ = max(c₄, 4).
- **Lemma 9.2:** c₆₉ = 600, c₇₀ = max(16κ, 48κ³), with κ = 384·3(6 + 2e⁴⁰).
- **1996b Lemma 4.1:** c₁ = 115, c₂ = 1/200, c₃ = 1/25.
- **1996b Lemma 5.1:** c₈ = 1.3·10⁷.
- **§§6–8:** the constants are recorded in `docs/notes/Sec6f_notes.md`, `Sec7_notes.md` and `Sec8_plan.md`.

## Cleanup record

- Before the final restructuring, the 49 theorems existed three times: a skeleton
  `Statements.lean` (`:= by sorry`), conditional proofs `Zaitsev.Proved.X (h214) (h215)`, and
  unconditional wrappers `Zaitsev.Main.X`.
- Each of them now exists once, as `Zaitsev.X`, with the type of the former `Zaitsev.Main.X`.
  `tools_zaitsev/verify.lean` checks this: `Zaitsev/types_before.txt` and `Zaitsev/types_after.txt` are
  identical. The hypotheses `h214`/`h215` are instantiated inside the proofs by `Zaitsev.Z96.lemma214/215`.
- Unused declarations were found with `tools_zaitsev/usage.lean`, which computes the transitive closure of
  the constants used by the 49 theorems and by `Defs`, `Imported` and `Counterexamples`.
  - 46 unused helper declarations were deleted (list: `tools_zaitsev/history/deleted_decls.txt`), together
    with the files `Statements.lean`, `Basic.lean` and `Proofs/Unconditional.lean`.
  - Five unused helpers are kept: `ZQ_half_val`, `ZL_g_apply`, `ZC_e_symm`, `Z6e_pad_natAdd` and
    `Z6e_pad_castAdd`. They are rfl-lemmas used by name in `simp only [...]` calls that close by definitional
    unfolding, so they do not occur in the proof terms, but deleting them breaks the build.
  - The counterexamples to the uncorrected statements were moved to `Counterexamples.lean`. They are kept
    deliberately, as the formal record of the corrections.
- The scripts used are in `tools_zaitsev/history/`: `transform.py`, `manual_fix.py` and `dump_before.lean`.
  They were run once, and `dump_before.lean` needs the old tree.
