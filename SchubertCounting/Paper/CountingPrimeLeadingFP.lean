module

public import SchubertCounting.Paper.CountingOptimizerFP
public import SchubertCounting.Paper.CountingRankLeadingTest
public import Mathlib.RingTheory.AdjoinRoot

/-!
# The leading-data test in polynomial time (statement)

The leading-data test over the prime fields `𝔽_p`, applied to the least maximizing pair
`(V_*, R_*)` of the lattice optimizer (with `Σ𝒪^s ⊆ R_*`), on bit strings.
This is how the test at one prime uses it: the bases returned by the lattice
optimizer are passed to the leading-data test together with the observation matrix `E_0`.

* **Input** (`leadingTestEnc`): the input of the optimizer (`optimizerEnc`), the exponents `g_j`
  of `Σ`, descriptions of the entries of the polynomial rows of `E_0` and their exponents `e_i`.
* **Output**: the first bit says whether both tests (`H V_* = R_*`, `E_0 V_*` integral) passed.
  Then come (`leadEnc`) the size `ℓ`, a monic irreducible `q ∈ 𝔽_p[X]` presenting the finite
  extension `K = 𝔽_p[X]/(q)`, the matrices `Z_i ∈ Mat_ℓ(K)`, numerator and denominator of
  `χ(θ) ∈ K(θ)`, and those of the entries of `C_Σ(θ)`. Elements of `K` are given by the
  coefficients of their representatives of degree `< deg q`; polynomials over `K` by their
  coefficient lists.
* **`LeadSound`**: the properties of the output: along `U_i(θ) = I_ℓ + θ(Z_i - I_ℓ)` the
  determinant of `H_ℓ(θ)` has order `ℓ d`, `d` the maximum of `vol R - vol V` over the lattice
  pairs with `A_f V ⊆ R`, with leading
  coefficient `χ(θ)`, and `E_{0,ℓ}(θ) H_ℓ(θ)⁻¹ Σ_ℓ` is integral with reduction `C_Σ(θ)`.
* **The test** (`LeadSpec`, in `CountingPrimeTestSound`): a polynomial-time `f` whose output has
  these properties when its first bit is `true`, and whose first bit is the leading-data test
  (`OptData.leadingTest`) for bases `G_V`, `G_R` of the least maximizing pair: its inputs are the
  orders of the entries of `E_0 G_V` and the invertibility of `red(G_R⁻¹ H G_V)` over `𝔻` (the test
  passes exactly when `H V_* = R_*` and `E_0` is integral on `V_*`).
-/

@[expose] public section

namespace Counting

open Complexity LinearProgramming Polynomial Matrix

variable {p : ℕ} [Fact p.Prime]

/-- The code of an element `x` of `𝔽_p[X]/(q)`: the coefficients (in unary) of its
representative of degree `< deg q`. -/
noncomputable def extEnc {q : (ZMod p)[X]} (hq : q.Monic) (x : AdjoinRoot q) : List Bool :=
  listEnc ((List.range q.natDegree).map fun i =>
    List.replicate ((AdjoinRoot.modByMonicHom hq x).coeff i).val true)

/-- The code of a polynomial over `𝔽_p[X]/(q)`: the list of the codes of its coefficients up to
its degree. -/
noncomputable def extPolyEnc {q : (ZMod p)[X]} (hq : q.Monic) (P : (AdjoinRoot q)[X]) :
    List Bool :=
  listEnc ((List.range (P.natDegree + 1)).map fun i => extEnc hq (P.coeff i))

/-- The code of the output of the leading-data test: `ℓ` in unary, the coefficients of `q`, the
matrices `Z_i`, the pair `(χ_num, χ_den)`, and the pairs `(C_num, C_den)` of the entries of
`C_Σ`, rows `(i, α)` and columns `(j, β)` in lexicographic order. -/
noncomputable def leadEnc {r s t : ℕ} {q : (ZMod p)[X]} (hq : q.Monic) (ℓ : ℕ)
    (Z : Fin r → Matrix (Fin ℓ) (Fin ℓ) (AdjoinRoot q)) (χn χd : (AdjoinRoot q)[X])
    (Cn Cd : Fin t × Fin ℓ → Fin s × Fin ℓ → (AdjoinRoot q)[X]) : List Bool :=
  pair (List.replicate ℓ true) (pair
    (listEnc ((List.range (q.natDegree + 1)).map fun i => List.replicate (q.coeff i).val true))
    (pair (listEnc (List.ofFn fun i => listEnc (List.ofFn fun α =>
        listEnc (List.ofFn fun β => extEnc hq (Z i α β)))))
      (pair (pair (extPolyEnc hq χn) (extPolyEnc hq χd))
        (listEnc (List.ofFn fun i => List.ofFn fun α => listEnc ((List.ofFn fun j =>
          List.ofFn fun β => pair (extPolyEnc hq (Cn (i, α) (j, β)))
            (extPolyEnc hq (Cd (i, α) (j, β)))).flatten)).flatten))))

/-- The input of the leading-data test: the input of the optimizer, the exponents `g` of `Σ`, the
descriptions of the entries of the polynomial rows of `E_0` and their exponents `e_0`. -/
def leadingTestEnc {r m s t : ℕ} (W : ℕ) (B : Fin m → Fin s → Fin s → AcycDesc p r) (a : Fin r → ℤ)
    (b : Fin m → ℤ) (g : Fin s → ℤ) (E : Fin t → Fin s → AcycDesc p r) (e0 : Fin t → ℤ) :
    List Bool :=
  pair (optimizerEnc W B a b) (pair (vecStr W (extZ g) s)
    (pair (listEnc (List.ofFn fun i => listEnc (List.ofFn fun j => (E i j).enc)))
      (vecStr W (extZ e0) t)))

/-- The polynomial rows of `E_0` given by descriptions. -/
noncomputable def descObs {r s t : ℕ} (E : Fin t → Fin s → AcycDesc p r) :
    Matrix (Fin t) (Fin s) (NCPoly (ZMod p) r) :=
  Matrix.of fun i j => (E i j).val

namespace OptData

variable {r s : ℕ} {F : Type*} [Fintype F] (P : OptData (ZMod p) r s F)

/-- **The output of the leading-data test**: `ℓ ≥ 1`; along `U_i(θ) = I_ℓ + θ(Z_i - I_ℓ)` over
`K = 𝔽_p[X]/(q)`, `det H_ℓ(θ) ≠ 0` has order `ℓ d` for the maximum `d` of `vol R - vol V`, with
leading coefficient `χ(θ) = χ_num/χ_den`, and `E_{0,ℓ}(θ) H_ℓ(θ)⁻¹ Σ_ℓ` has no negative terms and
reduction `C_Σ(θ) = C_num/C_den` entrywise. -/
def LeadSound {t : ℕ} (E0 : Matrix (Fin t) (Fin s) (NCPoly (ZMod p) r)) (e0 : Fin t → ℤ)
    {q : (ZMod p)[X]} [Fact (Irreducible q)] (ℓ : ℕ)
    (Z : Fin r → Matrix (Fin ℓ) (Fin ℓ) (AdjoinRoot q)) (χn χd : (AdjoinRoot q)[X])
    (Cn Cd : Fin t × Fin ℓ → Fin s × Fin ℓ → (AdjoinRoot q)[X]) : Prop :=
  0 < ℓ ∧ χd ≠ 0 ∧ (∀ u v, Cd u v ≠ 0) ∧ ∃ d : ℤ, P.IsMaxValue d ∧
    (P.thetaPencil Z).det ≠ 0 ∧ (P.thetaPencil Z).det.order = ℓ * d ∧
    (P.thetaPencil Z).det.coeff (ℓ * d) =
      algebraMap _ (RatFunc (AdjoinRoot q)) χn / algebraMap _ (RatFunc (AdjoinRoot q)) χd ∧
    ∀ u v, (∀ i < 0, ((P.thetaObs E0 e0 Z * (P.thetaPencil Z)⁻¹ *
        P.thetaSigma (K := AdjoinRoot q) (ℓ := ℓ)) u v).coeff i = 0) ∧
      ((P.thetaObs E0 e0 Z * (P.thetaPencil Z)⁻¹ *
        P.thetaSigma (K := AdjoinRoot q) (ℓ := ℓ)) u v).coeff 0 =
        algebraMap _ (RatFunc (AdjoinRoot q)) (Cn u v) /
          algebraMap _ (RatFunc (AdjoinRoot q)) (Cd u v)

end OptData

end Counting
