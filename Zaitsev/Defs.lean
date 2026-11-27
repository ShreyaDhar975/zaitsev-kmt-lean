import Mathlib

/-!
# Zaitsev (1998): definitions (WP0)

All definitions used in the statements of the 49 theorems `Zaitsev.X` (no theorems here).

Conventions (see `blueprint.md` §2):
* `Vec d = Fin d → ℝ`; Mathlib's norm `‖x‖` on it is the **max norm** `|x|` of the paper;
  the Euclidean norm `‖x‖` of the paper is `enorm2 x`.
* Distributions are measures on `Vec d`; independence is encoded by `Measure.pi` /
  `Measure.bind`; "a random vector constructed from `Y`" is a measurable function of `Y`.
* Paper's dimension `d` in Lemmas 2.14/2.15 is our `d + 1` (so that `x' ∈ Vec d`).
* Dyadic sequences are `ℕ → Vec d` (only the indices `< 2^N` matter); `ext0` / `restr`
  convert to/from `Fin (2^N) → Vec d`.  All indices are **0-based** (paper index `k` ↔ our `k-1`).
-/

open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

namespace Zaitsev

/-! ## Vectors, norms, basic functionals (Notation 1.1, 2.1) -/

/-- ambient space; Mathlib's norm on it is the max norm `|x|` of the paper. -/
abbrev Vec (d : ℕ) := Fin d → ℝ

/-- Euclidean norm `‖x‖` of the paper. -/
def enorm2 {d : ℕ} (x : Vec d) : ℝ := Real.sqrt (∑ i, x i ^ 2)

/-- complex Euclidean norm on `ℂ^d`. -/
def cnorm2 {d : ℕ} (z : Fin d → ℂ) : ℝ := Real.sqrt (∑ i, Complex.normSq (z i))

/-- `L(b) = max {1, log b}`. -/
def Lg (b : ℝ) : ℝ := max 1 (Real.log b)

/-- real scalar product `⟨u, x⟩`. -/
def dot {d : ℕ} (u x : Vec d) : ℝ := ∑ i, u i * x i

/-- real vector viewed in `ℂ^d`. -/
def ofReal {d : ℕ} (u : Vec d) : Fin d → ℂ := fun i => (u i : ℂ)

/-- complex Laplace transform `∫ e^{⟨z,x⟩} F(dx)` (for real `x`, `⟨z,x⟩ = Σ z_j x_j`). -/
def cLaplace {d : ℕ} (F : Measure (Vec d)) (z : Fin d → ℂ) : ℂ :=
  ∫ x, Complex.exp (∑ i, z i * (x i : ℂ)) ∂F

/-- characteristic function `F̂(t) = ∫ e^{i⟨t,x⟩} F(dx)`. -/
def charFunV {d : ℕ} (F : Measure (Vec d)) (t : Vec d) : ℂ :=
  cLaplace F (fun i => Complex.I * (t i : ℂ))

/-- mean vector. -/
def meanV {d : ℕ} (F : Measure (Vec d)) : Vec d := fun i => ∫ x, x i ∂F

/-- `⟨D v, v⟩ = Var ⟨v, ξ⟩` where `D = cov F`. -/
def covQuad {d : ℕ} (F : Measure (Vec d)) (v : Vec d) : ℝ :=
  ∫ x, (dot v x - ∫ y, dot v y ∂F) ^ 2 ∂F

/-- covariance matrix entry. -/
def covEntry {d : ℕ} (F : Measure (Vec d)) (i j : Fin d) : ℝ :=
  ∫ x, (x i - meanV F i) * (x j - meanV F j) ∂F

/-- `E ξ = 0`. -/
def HasMeanZero {d : ℕ} (F : Measure (Vec d)) : Prop := ∀ i, ∫ x, x i ∂F = 0

/-- `cov ξ = I` (stated through raw second moments; used together with `HasMeanZero`). -/
def HasCovId {d : ℕ} (F : Measure (Vec d)) : Prop :=
  ∀ i j, ∫ x, x i * x j ∂F = if i = j then 1 else 0

/-- `cov ξ = s2 · I`. -/
def HasCovScalar {d : ℕ} (F : Measure (Vec d)) (s2 : ℝ) : Prop :=
  ∀ i j, covEntry F i j = if i = j then s2 else 0

/-- finite third absolute moment. -/
def Mom3Finite {d : ℕ} (F : Measure (Vec d)) : Prop :=
  Integrable (fun x => ‖x‖ ^ 3) F

/-- "`F` and `G` have the same moments of the first three orders" (raw moments; both finite). -/
def SameMom123 {d : ℕ} (F G : Measure (Vec d)) : Prop :=
  Mom3Finite F ∧ Mom3Finite G ∧
  (∀ i, ∫ x, x i ∂F = ∫ x, x i ∂G) ∧
  (∀ i j, ∫ x, x i * x j ∂F = ∫ x, x i * x j ∂G) ∧
  (∀ i j k, ∫ x, x i * x j * x k ∂F = ∫ x, x i * x j * x k ∂G)

/-- `λ_max` of a quadratic form: `sup_{‖v‖ = 1} Q v`. -/
def lamMax (d : ℕ) (Q : Vec d → ℝ) : ℝ := sSup (Q '' {v | enorm2 v = 1})

/-- Euclidean operator norm `‖A‖` of a real matrix. -/
def opNorm2 {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) : ℝ :=
  sSup ((fun x => enorm2 (A.mulVec x)) '' {x | enorm2 x ≤ 1})

/-! ## Laws built from laws (independence via `bind`) -/

/-- law of `ξ + η`, `ξ ∼ F`, `η ∼ G` independent (convolution `F G`). -/
def convV {d : ℕ} (F G : Measure (Vec d)) : Measure (Vec d) :=
  F.bind (fun x => G.map (fun y => x + y))

/-- law of `ξ₁ + ⋯ + ξ_m` for independent `ξ_i ∼ G i`. -/
def sumLaw {d m : ℕ} (G : Fin m → Measure (Vec d)) : Measure (Vec d) :=
  (Measure.pi G).map (fun x => ∑ i, x i)

/-- law of the pair `(ξ⁽¹⁾, ξ⁽²⁾) ∈ ℝ^{d₁+d₂}` for independent components. -/
def prodLaw {d₁ d₂ : ℕ} (F₁ : Measure (Vec d₁)) (F₂ : Measure (Vec d₂)) :
    Measure (Vec (d₁ + d₂)) :=
  F₁.bind (fun x => F₂.map (fun y => Fin.append x y))

/-- law of `(ξ_1, …, ξ_m) ∈ ℝ^{m d}` for independent `ξ_i ∼ F i` (Remark 2.9). -/
def piLaw {m d : ℕ} (F : Fin m → Measure (Vec d)) : Measure (Vec (m * d)) :=
  (Measure.pi F).map (fun x i => x (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)

/-- conjugate (Cramér) distribution `F̄(h)`, (2.1). -/
def conj {d : ℕ} (F : Measure (Vec d)) (h : Vec d) : Measure (Vec d) :=
  F.tilted (fun x => dot h x)

/-- standard Gaussian `N(0, I)` on `Vec d`. -/
def stdGauss (d : ℕ) : Measure (Vec d) := Measure.pi fun _ => gaussianReal 0 1

/-- `G` is the Gaussian law with mean `m` and covariance quadratic form `Q`
(characterised by its characteristic function). -/
def IsGaussianLaw {d : ℕ} (G : Measure (Vec d)) (m : Vec d) (Q : Vec d → ℝ) : Prop :=
  IsProbabilityMeasure G ∧
  ∀ t, charFunV G t = Complex.exp (Complex.I * (dot t m : ℂ) - ((Q t / 2 : ℝ) : ℂ))

/-- one-dimensional `N(0, σ²)` density `φ_σ`. -/
def phiS (σ w : ℝ) : ℝ := gaussianPDFReal 0 (σ ^ 2).toNNReal w

/-- one-dimensional `N(0, σ²)` distribution function `Φ_σ`. -/
def PhiS (σ z : ℝ) : ℝ := cdf (gaussianReal 0 (σ ^ 2).toNNReal) z

/-! ## The class `A_d(τ)` (Definition 1.2) and pairs `R_d(τ,ε)` (Definition 2.2) -/

/-- `φ` is an analytic logarithm of the Laplace transform of `F` on `{‖z‖ τ < 1}` with `φ 0 = 0`. -/
def IsLogLaplace {d : ℕ} (τ : ℝ) (F : Measure (Vec d)) (φ : (Fin d → ℂ) → ℂ) : Prop :=
  AnalyticOnNhd ℂ φ {z | cnorm2 z * τ < 1} ∧ φ 0 = 0 ∧
  ∀ z, cnorm2 z * τ < 1 →
    Integrable (fun x => Complex.exp (∑ i, z i * (x i : ℂ))) F ∧
    Complex.exp (φ z) = cLaplace F z

/-- Zaitsev's class `A_d(τ)` (Definition 1.2): (1.2) analytic log-Laplace transform on the
ball `‖z‖τ < 1` and the third-derivative bound (1.3)
`|d_u d_v² φ(z)| ≤ ‖u‖ τ ⟨D v, v⟩`. -/
def ClassA (d : ℕ) (τ : ℝ) (F : Measure (Vec d)) : Prop :=
  0 ≤ τ ∧ IsProbabilityMeasure F ∧
  ∃ φ : (Fin d → ℂ) → ℂ, IsLogLaplace τ F φ ∧
    ∀ z, cnorm2 z * τ < 1 → ∀ u v : Vec d,
      ‖iteratedFDeriv ℂ 3 φ z ![ofReal u, ofReal v, ofReal v]‖ ≤ enorm2 u * τ * covQuad F v

/-- the standing hypothesis on summands: `L(ξ) ∈ A_d(τ)`, `E ξ = 0`, `cov ξ = I`. -/
def StdSummand (d : ℕ) (τ : ℝ) (F : Measure (Vec d)) : Prop :=
  ClassA d τ F ∧ HasMeanZero F ∧ HasCovId F

/-- pairs `(F₁, F₂) ∈ R_d(τ, ε)` (Definition 2.2, (2.3)), with `D = D₁ + D₂`.
Only `ε = 0` is used in the paper. -/
def PairR (d : ℕ) (τ ε : ℝ) (F₁ F₂ : Measure (Vec d)) : Prop :=
  ClassA d τ F₁ ∧ ClassA d τ F₂ ∧
  ∃ φ₁ φ₂ : (Fin d → ℂ) → ℂ, IsLogLaplace τ F₁ φ₁ ∧ IsLogLaplace τ F₂ φ₂ ∧
    ∀ u v : Vec d,
      ‖iteratedFDeriv ℂ 3 φ₁ 0 ![ofReal u, ofReal v, ofReal v] -
          iteratedFDeriv ℂ 3 φ₂ 0 ![ofReal u, ofReal v, ofReal v]‖ ≤
        ε * enorm2 u * τ * (covQuad F₁ v + covQuad F₂ v) ∧
      ‖iteratedFDeriv ℂ 2 φ₁ 0 ![ofReal v, ofReal v] -
          iteratedFDeriv ℂ 2 φ₂ 0 ![ofReal v, ofReal v]‖ ≤
        ε ^ 2 * (covQuad F₁ v + covQuad F₂ v)

/-- smooth subclass `A*_d(τ, δ, ρ)` (Definition 2.12), **specialised to `cov F = σ² I`**
(the only case used): then `det D = σ^{2d}`, `⟨D⁻¹v,v⟩^{1/2} = ‖v‖/σ` and the minimal
eigenvalue is `σ²`.  The factor `(2π)^{-d}` is moved to the right-hand side. -/
def ClassAstar (d : ℕ) (τ δ ρ σ : ℝ) (F : Measure (Vec d)) : Prop :=
  ClassA d τ F ∧ 0 < σ ∧ HasCovScalar F (σ ^ 2) ∧
  ∀ h : Vec d, enorm2 h * τ < 1 → ∀ v : Vec d,
    (∫⁻ t in {t : Vec d | 1 ≤ ρ * enorm2 t * τ * d}, ‖charFunV (conj F h) t‖ₑ) ≤
        ENNReal.ofReal ((2 * Real.pi) ^ d *
          (τ ^ 2 * (d : ℝ) ^ 2 / (σ ^ 2 * (2 * Real.pi) ^ ((d : ℝ) / 2) * σ ^ d))) ∧
    (∫⁻ t in {t : Vec d | 1 ≤ ρ * enorm2 t * τ * d},
        ‖(dot t v : ℂ) * charFunV (conj F h) t‖ₑ) ≤
        ENNReal.ofReal ((2 * Real.pi) ^ d *
          ((enorm2 v / σ) / (δ * (2 * Real.pi) ^ ((d : ℝ) / 2) * σ ^ d)))

/-! ## Densities and conditional densities (Notation 2.13, Lemmas 2.14, 2.15) -/

/-- `p` is a continuous density of `F` w.r.t. Lebesgue measure. -/
def IsContDensity {d : ℕ} (F : Measure (Vec d)) (p : Vec d → ℝ) : Prop :=
  Continuous p ∧ (∀ x, 0 ≤ p x) ∧ F = volume.withDensity (fun x => ENNReal.ofReal (p x))

/-- `F' = L(ξ')`, law of the first `d` coordinates of a vector in `ℝ^{d+1}`. -/
def margInit {d : ℕ} (F : Measure (Vec (d + 1))) : Measure (Vec d) := F.map Fin.init

/-- `p'(x') = ∫ p(x', w) dw` (density of `ξ'` computed from `p`). -/
def margDens {d : ℕ} (p : Vec (d + 1) → ℝ) (x' : Vec d) : ℝ :=
  ∫ w, p (Fin.snoc (α := fun _ => ℝ) x' w)

/-- the conjugacy parameter `h'(x')` solving `E ξ̄'(h') = x'` with `‖h'‖τ < 1`
(chosen by `Classical.epsilon`; existence is part of `Imported.Lemma214`). -/
def hPrime {d : ℕ} (τ : ℝ) (F : Measure (Vec (d + 1))) (x' : Vec d) : Vec d :=
  Classical.epsilon (fun h' : Vec d => enorm2 h' * τ < 1 ∧ meanV (conj (margInit F) h') = x')

/-- `y₀ = E ⟨ξ̄(h), e_d⟩` with `h = (h'(x'), 0)`. -/
def y0 {d : ℕ} (τ : ℝ) (F : Measure (Vec (d + 1))) (x' : Vec d) : ℝ :=
  meanV (conj F (Fin.snoc (α := fun _ => ℝ) (hPrime τ F x') 0)) (Fin.last d)

/-- `v(w)`: density of `G E_{-y₀}`, i.e. `v(w) = p(x', w + y₀) / p'(x')`. -/
def condDensShift {d : ℕ} (τ : ℝ) (F : Measure (Vec (d + 1))) (p : Vec (d + 1) → ℝ)
    (x' : Vec d) (w : ℝ) : ℝ :=
  p (Fin.snoc (α := fun _ => ℝ) x' (w + y0 τ F x')) / margDens p x'

/-- hypotheses of Lemma 2.14, specialised to `D = σ² I` (paper dimension = `d + 1`).
`0 < τ` is an extra (harmless) restriction, see `Imported.lean`. -/
def Hyp214 (d : ℕ) (τ σ : ℝ) (F : Measure (Vec (d + 1))) : Prop :=
  0 < τ ∧ ClassAstar (d + 1) τ 4 4 σ F ∧ (1 ≤ d → ClassAstar d τ 4 4 σ (margInit F)) ∧
  HasMeanZero F

/-- hypotheses of Lemma 2.15 (common covariance `σ² I`). -/
def Hyp215 (d : ℕ) (τ σ : ℝ) (F₁ F₂ : Measure (Vec (d + 1))) : Prop :=
  PairR (d + 1) τ 0 F₁ F₂ ∧ Hyp214 d τ σ F₁ ∧ Hyp214 d τ σ F₂

/-! ## The fixed law `H` and `Ψ` (Lemma 6.1, Definition 6.3) -/

/-- the fixed symmetric law `H` on `[-1,1]` with `C^∞` density `w` and `E η² = 1/2` (§6). -/
structure SmoothH where
  w : ℝ → ℝ
  smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) w
  nonneg : ∀ x, 0 ≤ w x
  support : ∀ x, 1 < |x| → w x = 0
  symm : ∀ x, w (-x) = w x
  integral_one : ∫ x, w x = 1
  var_half : ∫ x, x ^ 2 * w x = 1 / 2

/-- the law `H` on `ℝ`. -/
def SmoothH.law (H : SmoothH) : Measure ℝ := volume.withDensity (fun x => ENNReal.ofReal (H.w x))

/-- law of `K` with i.i.d. `H` coordinates. -/
def Klaw (H : SmoothH) (d : ℕ) : Measure (Vec d) := Measure.pi fun _ => H.law

/-- `H* = L(ζ)`, `ζ = (η*₁ + η*₂, η*₁ - η*₂)`. -/
def Hstar (H : SmoothH) : Measure (Vec 2) := (Klaw H 2).map (fun e => ![e 0 + e 1, e 0 - e 1])

/-- law of the random variable `μ` of Lemma 6.1: `0` w.p. `1 - a³`, `a⁻¹` w.p. `a³`. -/
def muLaw (a : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - a ^ 3) • Measure.dirac 0 + ENNReal.ofReal (a ^ 3) • Measure.dirac a⁻¹

/-- law of `W = μ X + K`, with `X ∼ PX`, `K ∼ PK`, `μ ∼ muLaw a` mutually independent. -/
def Wlaw {d : ℕ} (a : ℝ) (PX PK : Measure (Vec d)) : Measure (Vec d) :=
  PX.bind fun x => (muLaw a).bind fun m => PK.map fun k => m • x + k

/-- `Ψ(L(X)) = L(μ X + K)` (Definition 6.3: `D = I`, `α = 1/2`, `K` with i.i.d. `H` coords). -/
def Psi {d : ℕ} (H : SmoothH) (F : Measure (Vec d)) : Measure (Vec d) :=
  Wlaw (1 / 2) F (Klaw H d)

/-- the law of `μ` in Lemma 9.3 (Yurinskii). -/
def yurinskiiLaw (γ : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 / 2 - 1 / (2 * Real.sqrt (1 + 4 * γ ^ 3))) •
      Measure.dirac ((1 + Real.sqrt (1 + 4 * γ ^ 3)) / (2 * γ)) +
    ENNReal.ofReal (1 / 2 + 1 / (2 * Real.sqrt (1 + 4 * γ ^ 3))) •
      Measure.dirac ((1 - Real.sqrt (1 + 4 * γ ^ 3)) / (2 * γ))

/-! ## Partial sums and the KMT functional `Δ` (1.1) -/

/-- `S_k = Σ_{i<k} x_i` for a finite family. -/
def partialSumFin {d n : ℕ} (x : Fin n → Vec d) (k : ℕ) : Vec d :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k), x i

/-- `Δ(X, Y) = max_{k ≤ n} |Σ_{i≤k} X_i - Σ_{i≤k} Y_i|` (max norm). -/
def Delta {d n : ℕ} (x y : Fin n → Vec d) : ℝ :=
  Finset.sup' (Finset.univ : Finset (Fin (n + 1))) Finset.univ_nonempty
    (fun k => ‖partialSumFin x k - partialSumFin y k‖)

/-- `S_m = Σ_{i<m} x_i` for a sequence. -/
def partialSum {d : ℕ} (x : ℕ → Vec d) (m : ℕ) : Vec d := ∑ i ∈ Finset.range m, x i

/-- `Δ_m(x,y) = max_{k ≤ m} |S_k(x) - S_k(y)|` for sequences. -/
def DeltaSeq {d : ℕ} (m : ℕ) (x y : ℕ → Vec d) : ℝ :=
  Finset.sup' (Finset.range (m + 1)) (by simp)
    (fun k => ‖partialSum x k - partialSum y k‖)

/-- extend a `2^N`-family by zero to a sequence. -/
def ext0 {d N : ℕ} (x : Fin (2 ^ N) → Vec d) : ℕ → Vec d :=
  fun i => if h : i < 2 ^ N then x ⟨i, h⟩ else 0

/-- restrict a sequence to its first `2^N` terms. -/
def restr {d : ℕ} (N : ℕ) (x : ℕ → Vec d) : Fin (2 ^ N) → Vec d := fun i => x i

/-! ## Dyadic scheme (§5) -/

/-- block sum `U_{m,k} = S_{(k+1)2^m} - S_{k 2^m}` (5.2). -/
def blockSum {d : ℕ} (x : ℕ → Vec d) (m k : ℕ) : Vec d :=
  ∑ i ∈ Finset.Ico (k * 2 ^ m) ((k + 1) * 2 ^ m), x i

/-- `Ũ_{n,k} = U_{n-1,2k} - U_{n-1,2k+1}` (5.3). -/
def blockDiff {d : ℕ} (x : ℕ → Vec d) (n k : ℕ) : Vec d :=
  blockSum x (n - 1) (2 * k) - blockSum x (n - 1) (2 * k + 1)

/-- `x ↦ (x_1, …, x_{j-1}, 0, …, 0)` (coordinates `< j`, 0-based). -/
def truncBelow {d : ℕ} (j : Fin d) (x : Vec d) : Vec d := fun i => if i < j then x i else 0

/-- quantile `F⁻¹(t) = sup {x : F(x) ≤ t}` (paper's convention, p. 67). -/
def quantile (G : ℝ → ℝ) (t : ℝ) : ℝ := sSup {x | G x ≤ t}

/-- auxiliary for `rosenblatt`: first `j` coordinates filled in. -/
def rosAux {d : ℕ} (G F : Fin d → Vec d → ℝ → ℝ) (v : Vec d) : ℕ → Vec d
  | 0 => 0
  | j + 1 =>
    if h : j < d then
      Function.update (rosAux G F v j) ⟨j, h⟩
        (quantile (F ⟨j, h⟩ (truncBelow ⟨j, h⟩ (rosAux G F v j)))
          (G ⟨j, h⟩ (truncBelow ⟨j, h⟩ v) (v ⟨j, h⟩)))
    else rosAux G F v j

/-- Rosenblatt transform (5.7)–(5.9): `U^{(j)} = (F^{(j)})⁻¹(G^{(j)}(V^{(j)} | V^{<j}) | U^{<j})`.
`G j x t`, `F j x t` are conditional d.f.s of coordinate `j` given coordinates `< j` of `x`. -/
def rosenblatt {d : ℕ} (G F : Fin d → Vec d → ℝ → ℝ) (v : Vec d) : Vec d := rosAux G F v d

/-- a family of conditional distribution functions for the dyadic scheme:
`top j x t = F^{(j)}_{N,0}(t | x^{<j})`,
`diff n k j y x t = F̃^{(j)}_{n,k}(t | y; x^{<j})`. -/
structure CDFSystem (d : ℕ) where
  top : Fin d → Vec d → ℝ → ℝ
  diff : ℕ → ℕ → Fin d → Vec d → Vec d → ℝ → ℝ

/-- `Q`-a.e. regular conditional d.f. (paper convention `P{π_j < t | …}`, left-continuous) of
the coordinate `j` of the second component, given the first component and the coordinates `< j`
of the second component. -/
def IsCondCDF {d : ℕ} (Q : Measure (Vec d × Vec d)) (j : Fin d)
    (cF : Vec d → Vec d → ℝ → ℝ) : Prop :=
  (∀ y x, Monotone (cF y x) ∧ (∀ t, ContinuousWithinAt (cF y x) (Set.Iio t) t) ∧
      Tendsto (cF y x) atBot (𝓝 0) ∧ Tendsto (cF y x) atTop (𝓝 1)) ∧
  (∀ y x, cF y x = cF y (truncBelow j x)) ∧
  (∀ t, Measurable fun q : Vec d × Vec d => cF q.1 q.2 t) ∧
  ∀ (t : ℝ) (B : Set (Vec d × Vec d)), MeasurableSet B →
    Q {q | (q.1, truncBelow j q.2) ∈ B ∧ q.2 j < t} =
      ∫⁻ q in {q | (q.1, truncBelow j q.2) ∈ B}, ENNReal.ofReal (cF q.1 q.2 t) ∂Q

/-- joint law of `(0, U*_{N,0})` under `P`. -/
def topLaw {d : ℕ} (N : ℕ) (P : Measure (Fin (2 ^ N) → Vec d)) : Measure (Vec d × Vec d) :=
  P.map fun x => ((0 : Vec d), blockSum (ext0 x) N 0)

/-- joint law of `(U*_{n,k}, Ũ*_{n,k})` under `P`. -/
def pairLaw {d : ℕ} (N : ℕ) (P : Measure (Fin (2 ^ N) → Vec d)) (n k : ℕ) :
    Measure (Vec d × Vec d) :=
  P.map fun x => (blockSum (ext0 x) n k, blockDiff (ext0 x) n k)

/-- `S` is a system of regular conditional d.f.s (as in §5) for the joint law `P`. -/
def IsCDFSystem {d : ℕ} (N : ℕ) (P : Measure (Fin (2 ^ N) → Vec d)) (S : CDFSystem d) : Prop :=
  (∀ j, IsCondCDF (topLaw N P) j (fun _ x => S.top j x)) ∧
  ∀ n, 1 ≤ n → n ≤ N → ∀ k, k < 2 ^ (N - n) → ∀ j, IsCondCDF (pairLaw N P n k) j (S.diff n k j)

/-- the dyadic scheme (5.7)–(5.10): `schemeU SG SF N y t k = U_{N-t,k}`, built from the source
sequence `y` (the `Y`'s, with conditional d.f.s `SG`) and target conditional d.f.s `SF`. -/
def schemeU {d : ℕ} (SG SF : CDFSystem d) (N : ℕ) (y : ℕ → Vec d) : ℕ → ℕ → Vec d
  | 0, _ => rosenblatt SG.top SF.top (blockSum y N 0)
  | t + 1, k =>
    (1 / 2 : ℝ) • (schemeU SG SF N y t (k / 2) +
      (if k % 2 = 0 then (1 : ℝ) else -1) •
        rosenblatt (fun j v => SG.diff (N - t) (k / 2) j (blockSum y (N - t) (k / 2)) v)
          (fun j x => SF.diff (N - t) (k / 2) j (schemeU SG SF N y t (k / 2)) x)
          (blockDiff y (N - t) (k / 2)))

/-- `Ũ_{n,k}` of the scheme, (5.8)–(5.9). -/
def schemeUt {d : ℕ} (SG SF : CDFSystem d) (N : ℕ) (y : ℕ → Vec d) (n k : ℕ) : Vec d :=
  rosenblatt (fun j v => SG.diff n k j (blockSum y n k) v)
    (fun j x => SF.diff n k j (schemeU SG SF N y (N - n) k) x) (blockDiff y n k)

/-- `X_{k+1} = U_{0,k}` (5.11) (0-based: `schemeX … k = U_{0,k}`). -/
def schemeX {d : ℕ} (SG SF : CDFSystem d) (N : ℕ) (y : ℕ → Vec d) : ℕ → Vec d :=
  fun i => schemeU SG SF N y N i

/-- the scheme as a map on `2^N`-families. -/
def schemeMap {d : ℕ} (SG SF : CDFSystem d) (N : ℕ) (y : Fin (2 ^ N) → Vec d) :
    Fin (2 ^ N) → Vec d :=
  restr N (schemeX SG SF N (ext0 y))

/-- product of laws indexed by `Fin (2^N)`, read off a sequence of laws. -/
def piLaws {d : ℕ} (N : ℕ) (G : ℕ → Measure (Vec d)) : Measure (Fin (2 ^ N) → Vec d) :=
  Measure.pi fun k : Fin (2 ^ N) => G k

/-- `l_{n,m}` of (5.13) for 1-based `m`: `l·2^n < m ≤ (l+1)·2^n`. -/
def lIdx (n m : ℕ) : ℕ := (m - 1) / 2 ^ n

/-- index of the sibling block (`l̃` in (6.61)). -/
def sibling (l : ℕ) : ℕ := if l % 2 = 0 then l + 1 else l - 1

/-! ## Section 8: parameters, recursive construction (8.8), random indices -/

/-- `p` of (8.4): minimal integer with `p ≥ 4` and `a₁ 2^{vp} / (d^{3/2} τ) ≥ 4λ`. -/
def sec8p (v a₁ lam τ : ℝ) (d : ℕ) : ℕ :=
  sInf {p : ℕ | 4 ≤ p ∧ 4 * lam ≤ a₁ * (2 : ℝ) ^ (v * p) / ((d : ℝ) ^ ((3 : ℝ) / 2) * τ)}

/-- `M` of (8.5): maximal integer with `τ² d³ p / 2^{M-p} ≥ a₂`. -/
def sec8M (a₂ τ : ℝ) (d p : ℕ) : ℕ :=
  sSup {m : ℕ | a₂ ≤ τ ^ 2 * (d : ℝ) ^ 3 * p / (2 : ℝ) ^ ((m : ℝ) - p)}

/-- data of the §8 construction: `K` mixed levels (`K = (N - M)/p`), level `l ≤ K` has
`2^{N - l p}` vectors; `SG l`, `SF l` are the conditional d.f. systems used at level `l`. -/
structure S8Data (d : ℕ) where
  SG : ℕ → CDFSystem d
  SF : ℕ → CDFSystem d
  N : ℕ
  p : ℕ
  K : ℕ

/-- source law at level `l`, position `k` (0-based): `Ψ(L(η̃_{k 2^{lp}}))`. -/
def S8Data.srcLaw {d : ℕ} (D : S8Data d) (H : SmoothH) (E : ℕ → Measure (Vec d)) (l k : ℕ) :
    Measure (Vec d) :=
  Psi H (E (k * 2 ^ (l * D.p)))

/-- target law at level `l`: `Ψ(L(η̃_r))` for the first vector of each `2^p`-block when
`l < K`, `L(ξ̃_r)` otherwise (`r = k 2^{lp}`). -/
def S8Data.tgtLaw {d : ℕ} (D : S8Data d) (H : SmoothH) (F E : ℕ → Measure (Vec d)) (l k : ℕ) :
    Measure (Vec d) :=
  if l < D.K ∧ k % 2 ^ D.p = 0 then Psi H (E (k * 2 ^ (l * D.p))) else F (k * 2 ^ (l * D.p))

/-- all conditional d.f. systems are valid for the respective level laws. -/
def S8Data.Valid {d : ℕ} (D : S8Data d) (H : SmoothH) (F E : ℕ → Measure (Vec d)) : Prop :=
  ∀ l, l ≤ D.K →
    IsCDFSystem (D.N - l * D.p) (piLaws (D.N - l * D.p) (D.srcLaw H E l)) (D.SG l) ∧
    IsCDFSystem (D.N - l * D.p) (piLaws (D.N - l * D.p) (D.tgtLaw H F E l)) (D.SF l)

/-- `Y^{[N - l p]}` (sources at level `l`). -/
def S8Data.Ylev {d : ℕ} (D : S8Data d) (y : ℕ → Vec d) : ℕ → ℕ → Vec d
  | 0 => y
  | l + 1 => fun k =>
      schemeX (D.SG l) (D.SF l) (D.N - l * D.p) (S8Data.Ylev D y l) (k * 2 ^ D.p)

/-- `Z^{[N - l p]}` (outputs of the §5 scheme at level `l`). -/
def S8Data.Zlev {d : ℕ} (D : S8Data d) (y : ℕ → Vec d) (l : ℕ) : ℕ → Vec d :=
  schemeX (D.SG l) (D.SF l) (D.N - l * D.p) (D.Ylev y l)

/-- the level at which `X̃_r` (0-based `r`) is finalised. -/
def S8Data.level {d : ℕ} (D : S8Data d) (r : ℕ) : ℕ :=
  @Nat.find (fun l => l = D.K ∨ ¬ (2 ^ ((l + 1) * D.p) ∣ r)) (Classical.decPred _)
    ⟨D.K, Or.inl rfl⟩

/-- the final sequence `X̃` of the §8 construction. -/
def S8Data.Xt {d : ℕ} (D : S8Data d) (y : ℕ → Vec d) (r : ℕ) : Vec d :=
  D.Zlev y (D.level r) (r / 2 ^ (D.level r * D.p))

/-- the §8 construction as a map on `2^N`-families. -/
def S8Data.map {d : ℕ} (D : S8Data d) (y : Fin (2 ^ D.N) → Vec d) : Fin (2 ^ D.N) → Vec d :=
  restr D.N (D.Xt (ext0 y))

/-- standing hypotheses of §8 (and Theorem 1.5): `ξ̃_k` standard summands in `A_d(τ)`,
`η̃_k ∈ A_d(τ)` with the same moments of orders 1–3 and `|η̃_k| ≤ λ` a.s. -/
def Sec8Hyp (d : ℕ) (τ lam : ℝ) (F E : ℕ → Measure (Vec d)) : Prop :=
  1 ≤ d ∧ 1 ≤ τ ∧ 1 ≤ lam ∧
  ∀ k, StdSummand d τ (F k) ∧ ClassA d τ (E k) ∧ SameMom123 (F k) (E k) ∧
    ∀ᵐ x ∂(E k), ‖x‖ ≤ lam

/-- parameters entering the random indices of §8. -/
structure S8Par where
  v : ℝ
  a₁ : ℝ
  a₂ : ℝ
  lam : ℝ
  τ : ℝ

namespace S8Data

/-- `d^{3/2} τ`. -/
def dt (P : S8Par) (d : ℕ) : ℝ := (d : ℝ) ^ ((3 : ℝ) / 2) * P.τ

/-- `τ² d³ p / 2^{m - p}`. -/
def ratio (P : S8Par) (d p m : ℕ) : ℝ := P.τ ^ 2 * (d : ℝ) ^ 3 * p / (2 : ℝ) ^ ((m : ℝ) - p)

variable {d : ℕ}

/-- `Y_{*,k} = Z^{[N]}_{(k-1)2^p+1}` (8.17) (0-based). -/
def Ystar (D : S8Data d) (y : ℕ → Vec d) (k : ℕ) : Vec d := D.Zlev y 0 (k * 2 ^ D.p)

/-- `X_{*,k} = X̃_{(k-1)2^p+1}` (8.22) (0-based). -/
def Xstar (D : S8Data d) (y : ℕ → Vec d) (k : ℕ) : Vec d := D.Xt y (k * 2 ^ D.p)

/-- `i = i(j)`, the largest `i` with `(i-1)2^p + 1 ≤ j`. -/
def iIdx (D : S8Data d) (j : ℕ) : ℕ := (j - 1) / 2 ^ D.p + 1

/-- `k_s = ⌈j / 2^s⌉`. -/
def kIdx (s j : ℕ) : ℕ := (j + 2 ^ s - 1) / 2 ^ s

/-- `δ_j(N) = |T_j - S̃_j|` (8.28). -/
def deltaN (D : S8Data d) (y : ℕ → Vec d) (j : ℕ) : ℝ := ‖partialSum y j - partialSum (D.Xt y) j‖

/-- `δ_i(N - p) = |T_{*,i} - S_{*,i}|` (8.28). -/
def deltaNp (D : S8Data d) (y : ℕ → Vec d) (j : ℕ) : ℝ :=
  ‖partialSum (D.Ystar y) (D.iIdx j) - partialSum (D.Xstar y) (D.iIdx j)‖

/-- `V^{(n)}`: block of `2^n` source summands containing `Ỹ_j`. -/
def Vn (D : S8Data d) (y : ℕ → Vec d) (j n : ℕ) : Vec d :=
  have _ := D; blockSum y n (lIdx n j)

/-- `U^{(n)}`: block of `2^n` summands `Z^{[N]}` containing `Z_j`. -/
def Un (D : S8Data d) (y : ℕ → Vec d) (j n : ℕ) : Vec d := blockSum (D.Zlev y 0) n (lIdx n j)

/-- `V_*^{(n)}`: block of `2^n` summands `Y_{*,k}` containing `Y_{*,i}`. -/
def Vstar (D : S8Data d) (y : ℕ → Vec d) (j n : ℕ) : Vec d :=
  blockSum (D.Ystar y) n (lIdx n (D.iIdx j))

/-- `U_0^{(n)} = U^{(n)} - V_*^{(n-p)}` (8.21). -/
def U0 (D : S8Data d) (y : ℕ → Vec d) (j n : ℕ) : Vec d := D.Un y j n - D.Vstar y j (n - D.p)

/-- `S_0^{{s}} = S^{{s}} - T_*^{{s-p}}` (8.24). -/
def S0brace (D : S8Data d) (y : ℕ → Vec d) (j s : ℕ) : Vec d :=
  (partialSum (D.Zlev y 0) (kIdx s j * 2 ^ s) - partialSum (D.Ystar y) (kIdx s j * 2 ^ (s - D.p)))
    - (partialSum (D.Zlev y 0) j - partialSum (D.Ystar y) (D.iIdx j))

/-- `β_j(N)` (8.31)–(8.32). -/
def betaN (D : S8Data d) (P : S8Par) (y : ℕ → Vec d) (j : ℕ) : ℕ :=
  if ratio P d D.p D.N > P.a₂ ∨ ‖D.Vn y j D.N‖ > 4 * P.a₁ * 2 ^ D.N / dt P d then D.N + 1
  else sInf {m : ℕ | D.p ≤ m ∧ m ≤ D.N ∧ ratio P d D.p m ≤ P.a₂ ∧
    ∀ n, m ≤ n → n ≤ D.N →
      ‖D.Vn y j n‖ ≤ 4 * P.a₁ * (2 : ℝ) ^ ((1 - P.v) * m + P.v * n) / dt P d}

/-- `β_i(N - p)` (8.33)–(8.34). -/
def betaNp (D : S8Data d) (P : S8Par) (y : ℕ → Vec d) (j : ℕ) : ℕ :=
  if ratio P d D.p (D.N - D.p) > P.a₂ ∨
      ‖D.Vstar y j (D.N - D.p)‖ > 4 * P.a₁ * 2 ^ (D.N - D.p) / dt P d then D.N - D.p + 1
  else sInf {m : ℕ | D.p ≤ m ∧ m ≤ D.N - D.p ∧ ratio P d D.p m ≤ P.a₂ ∧
    ∀ n, m ≤ n → n ≤ D.N - D.p →
      ‖D.Vstar y j n‖ ≤ 4 * P.a₁ * (2 : ℝ) ^ ((1 - P.v) * m + P.v * n) / dt P d}

/-- `ν = ν_j` (8.35)–(8.36). -/
def nuN (D : S8Data d) (P : S8Par) (y : ℕ → Vec d) (j : ℕ) : ℕ :=
  if ratio P d D.p D.N > P.a₂ ∨ ‖D.U0 y j D.N‖ > P.a₁ * 2 ^ D.N / dt P d ∨
      ‖D.S0brace y j D.N‖ > P.a₁ * 2 ^ D.N / dt P d then D.N + 1
  else sInf {m : ℕ | D.p ≤ m ∧ m ≤ D.N ∧ ratio P d D.p m ≤ P.a₂ ∧
    ∀ n, m ≤ n → n ≤ D.N →
      ‖D.S0brace y j n‖ ≤ P.a₁ * 2 ^ n / dt P d ∧
      ‖D.U0 y j n‖ ≤ P.a₁ * (2 : ℝ) ^ ((1 - P.v) * m + P.v * n) / dt P d}

/-- `ρ_j(N) = 5λ 2^{β_j(N)}` (8.37). -/
def rhoN (D : S8Data d) (P : S8Par) (y : ℕ → Vec d) (j : ℕ) : ℝ := 5 * P.lam * 2 ^ D.betaN P y j

/-- `ρ_i(N - p) = 5λ 2^{β_i(N-p)}` (8.37). -/
def rhoNp (D : S8Data d) (P : S8Par) (y : ℕ → Vec d) (j : ℕ) : ℝ :=
  5 * P.lam * 2 ^ D.betaNp P y j

/-- `γ_j(N)` (8.38)–(8.39). -/
def gammaN (D : S8Data d) (P : S8Par) (y : ℕ → Vec d) (j : ℕ) : ℝ :=
  if D.nuN P y j ≤ D.N then 10 * P.lam * 2 ^ D.nuN P y j
  else ‖D.U0 y j D.N‖ + ‖D.S0brace y j D.N‖ + 22 * P.lam * 2 ^ D.N

end S8Data

end Zaitsev
