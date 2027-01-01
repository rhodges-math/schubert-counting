module

public import SchubertCounting.Paper.CountingBitStep3Probe
public import SchubertCounting.Paper.CountingBitStep2Bridge
public import SchubertCounting.Paper.CountingFixedJoinScalarOrdinaryModel
public import SchubertCounting.Paper.CountingFixedJoinScalarTensorTransfer
public import SchubertCounting.Paper.CountingScalarBlocksDefs

/-! # The setting of §8.4: two probe tuples, (8.27), (8.28) and (8.30)

Let `K` be a field, `m_F, m_G ≥ 1` and `s ≥ 1`.

* `T_X` is the tuple of Construction 7.36 with inputs `K, s, m_F + 1` (a `UniSquareData` with
  size bound `s` and `l = m_F`), of size `h_X`; `S_X = probeTuple T_X e_X` is its probe tuple
  (Construction 8.12), of size `p = (m_F + 2) h_X` (`probeSize`).
* `T_Y` is the tuple of Construction 7.36 with inputs `K, 2ps, m_G + 1`, of size `h_Y`;
  `S_Y = probeTuple T_Y e_Y`, of size `q = (m_G + 2) h_Y`.
* (8.27): `h_0 = h_X h_Y` (`pairH0`) and `b = ps` (`budget`).
* (8.28): for an affine pencil `A` of size `t` in `m_F + m_G` variables over `K` with
  coefficients `C` and exponents `α`, `A_α(S_X, S_Y)` is `pairPencil C α S_X S_Y`, the evaluation
  at `S_Y` of the pencil `fixedXPencil C α S_X` of size `pt` in the `m_G` variables of `𝖸`
  obtained by fixing `S_X` (coefficients `fixedXCoeffs`, rows numbered by `pairIndex`). With
  rows `((r, i), j)` it is
  `A_0 ⊗ Id_{pq} + ∑_i π^{α_i} A_i ⊗ S_{X,i} ⊗ Id_q + ∑_j π^{α_{m_F+j}} A_{m_F+j} ⊗ Id_p ⊗ S_{Y,j}`.
  At the generic second list it is `midPencil C α S_X h` over `K(𝖸)((π))`, and at both generic
  lists it is the matrix `scalarOrdinarySquare C α h h` of Theorem 6.12.
* (8.30): `firstListPencil C α Y` is the pencil `M` of size `t` over `E(π)` in the `m_F`
  variables of `𝖷`, where `Y_j ∈ E`: `M_0 = A_0 + ∑_j π^{α_{m_F+j}} A_{m_F+j} Y_j` and
  `M_i = π^{α_i} A_i`.
* `YAlgebra K m_F m_G h`: the division algebra `E` of Proposition 5.31 containing the generic
  matrices `𝖸_1, …, 𝖸_{m_G}`, with its splitting `E → Mat_h(Ω)`; the entries of `𝖷` are
  independent over `Ω` (`toGen`).
* `SquareFit D T s H`: `𝔅 = D` satisfies the hypotheses of §7.3 for the tuple `T`, in the form
  used there: a ring `𝔅_F ⊇ 𝔅`, free over `𝔅` on elements commuting with `𝔅`, for which the
  conclusion of Proposition 7.40 holds at `T` (`Preserve.SquareTest`).
-/

@[expose] public section

namespace Counting.ProbePair

open Matrix SkewFields FixedJoin Preserve CentralMultivar BitStep

noncomputable section

/-- The size `(m + 2) n` of the probe tuple of Construction 8.12 built from a tuple of `m`
matrices of size `n`: `p = (m_F + 2) h_X` and `q = (m_G + 2) h_Y`. -/
abbrev probeSize (m n : ℕ) : ℕ := (m + 2) * n

section Tuples

variable {K F L M : Type} [Field K] [Field F] [Field L] [Field M] [Fintype K]
  [Algebra K F] [Algebra F L] [Algebra F M] [Algebra L M] [Algebra K M]
  [Fintype F] [Finite L] [Finite M] [IsScalarTower F L M] {s mF mG : ℕ}

/-- **(8.27)**, second part: `b = ps`, with `p = (m_F + 2) h_X`. -/
abbrev budget (UX : UniSquareData K F L M s mF) : ℕ := probeSize mF UX.size * s

/-- **(8.27)**, first part: `h_0 = h_X h_Y`. -/
abbrev pairH0 {F' L' M' : Type} [Field F'] [Field L'] [Field M'] [Algebra K F'] [Algebra F' L']
    [Algebra F' M'] [Algebra L' M'] [Algebra K M'] (UX : UniSquareData K F L M s mF)
    (UY : UniSquareData K F' L' M' (2 * budget UX) mG) : ℕ :=
  UX.size * UY.size

/-- The probe tuple `S_X` of Construction 8.12 built from `T_X` (inputs `K, s, m_F + 1`) at the
basis index `e_X`; its size is `p = (m_F + 2) h_X`. -/
abbrev probeX (UX : UniSquareData K F L M s mF) (eX : Fin UX.size) :
    Fin mF → Matrix (Fin (probeSize mF UX.size)) (Fin (probeSize mF UX.size)) K :=
  probeTuple UX.tuple eX

/-- The probe tuple `S_Y` of Construction 8.12 built from `T_Y` (inputs `K, 2ps, m_G + 1`) at
the basis index `e_Y`; its size is `q = (m_G + 2) h_Y`. -/
abbrev probeY {F' L' M' : Type} [Field F'] [Field L'] [Field M'] [Algebra K F'] [Algebra F' L']
    [Algebra F' M'] [Algebra L' M'] [Algebra K M'] [Fintype F'] [Finite L']
    {UX : UniSquareData K F L M s mF}
    (UY : UniSquareData K F' L' M' (2 * budget UX) mG) (eY : Fin UY.size) :
    Fin mG → Matrix (Fin (probeSize mG UY.size)) (Fin (probeSize mG UY.size)) K :=
  probeTuple UY.tuple eY

end Tuples

section Pencils

variable {K : Type} [Field K] {mF mG t p q : ℕ}

/-- **(8.28) with `S_X` fixed**, coefficients with rows `(r, i)`: `N_0 = A_0 ⊗ Id_p +
∑_i π^{α_i} A_i ⊗ S_{X,i}` and `N_j = π^{α_{m_F+j}} A_{m_F+j} ⊗ Id_p`. -/
def fixedXCoeffs (C : Option (Fin mF ⊕ Fin mG) → Matrix (Fin t) (Fin t) K)
    (α : Fin mF ⊕ Fin mG → ℤ) (SX : Fin mF → Matrix (Fin p) (Fin p) K) :
    Option (Fin mG) → Matrix (Fin t × Fin p) (Fin t × Fin p) (Laur K) :=
  passiveXCoeffs (OrderPrice.valuedCoefficients C α) (optLetter SX)

/-- **(8.28) with `S_X` fixed**: the affine pencil `fixedXCoeffs` of size `pt` over `K(π)` in the
`m_G` variables of the second list, with the rows `(r, i)` numbered by `Fin (t p)`. -/
def fixedXPencil (C : Option (Fin mF ⊕ Fin mG) → Matrix (Fin t) (Fin t) K)
    (α : Fin mF ⊕ Fin mG → ℤ) (SX : Fin mF → Matrix (Fin p) (Fin p) K) :
    Option (Fin mG) → Matrix (Fin (t * p)) (Fin (t * p)) (Laur K) :=
  fun l => (fixedXCoeffs C α SX l).submatrix finProdFinEquiv.symm finProdFinEquiv.symm

/-- The rows `((r, i), j)` of `A_α(S_X, S_Y)` as rows `(⟨r, i⟩, j)` of the evaluation of the
pencil of size `pt` (`finProdFinEquiv` numbers the pairs `(r, i)`). -/
def pairIndex (t p q : ℕ) : (Fin t × Fin p) × Fin q ≃ Fin (t * p) × Fin q :=
  finProdFinEquiv.prodCongr (Equiv.refl _)

/-- **(8.28)**: `A_α(S_X, S_Y)` of size `tpq` over `K(π)`, rows `((r, i), j)` with `r ≤ t`,
`i ≤ p`, `j ≤ q`; it is the evaluation at `S_Y` of the pencil with `S_X` fixed. -/
def pairPencil (C : Option (Fin mF ⊕ Fin mG) → Matrix (Fin t) (Fin t) K)
    (α : Fin mF ⊕ Fin mG → ℤ) (SX : Fin mF → Matrix (Fin p) (Fin p) K)
    (SY : Fin mG → Matrix (Fin q) (Fin q) K) :
    Matrix ((Fin t × Fin p) × Fin q) ((Fin t × Fin p) × Fin q) (Laur K) :=
  (tensMat (fixedXPencil C α SX) (optLetter SY)).submatrix (pairIndex t p q) (pairIndex t p q)

/-- **(8.28) at the generic second list**: `A_α(S_X, 𝖸)` over `K(𝖸)((π))`, where `𝖸` consists
of `m_G` generic `h × h` matrices; rows `((r, i), y)`. -/
def midPencil (C : Option (Fin mF ⊕ Fin mG) → Matrix (Fin t) (Fin t) K)
    (α : Fin mF ⊕ Fin mG → ℤ) (SX : Fin mF → Matrix (Fin p) (Fin p) K) (h : ℕ) :
    Matrix ((Fin t × Fin p) × Fin h) ((Fin t × Fin p) × Fin h)
      (Laur (Frac K (FoldedPassiveVar mG h))) :=
  (genEval (fixedXPencil C α SX) h).submatrix (pairIndex t p h) (pairIndex t p h)

/-- **(8.30)**: the pencil `M` of size `t` over `E(π)` in the `m_F` variables of the first list,
for elements `Y_j` of a division ring `E ⊇ K`: `M_0 = A_0 + ∑_j π^{α_{m_F+j}} A_{m_F+j} Y_j` and
`M_i = π^{α_i} A_i`. -/
def firstListPencil {E : Type} [DivisionRing E] [Algebra K E]
    (C : Option (Fin mF ⊕ Fin mG) → Matrix (Fin t) (Fin t) K) (α : Fin mF ⊕ Fin mG → ℤ)
    (Y : Fin mG → E) : Option (Fin mF) → Matrix (Fin t) (Fin t) (Laur E) :=
  activeXCoeffs (OrderPrice.valuedCoefficients C α) Y

end Pencils

/-- **The division algebra `E` of Proposition 5.31 containing the second list.** A division
ring `E ⊇ K` with a splitting `E → Mat_h(Ω)` over a field `Ω`, sending `K` to scalar matrices,
and elements `Y_1, …, Y_{m_G}` of `E` whose split matrices are the generic matrices `𝖸_j`:
the field `K(𝖷, 𝖸)` of Theorem 6.12 embeds into `Ω(𝖷)` (`toGen`), sending the entries of `𝖷`
to independent indeterminates over `Ω` and those of `𝖸_j` to the entries of the split `Y_j`. -/
structure YAlgebra (K : Type) [Field K] (mF mG h : ℕ) where
  /-- The division algebra `E`. -/
  E : Type
  /-- `E` is a division ring. -/
  [divE : DivisionRing E]
  /-- `K` is central in `E`. -/
  [algE : Algebra K E]
  /-- The splitting field `Ω`. -/
  Ω : Type
  /-- `Ω` is a field. -/
  [fieldΩ : Field Ω]
  /-- The splitting `E → Mat_h(Ω)`. -/
  split : E →+* Matrix (Fin h) (Fin h) Ω
  /-- The inclusion `K → Ω`. -/
  const : K →+* Ω
  /-- `K` splits to scalar matrices. -/
  split_const : ∀ x, split (algebraMap K E x) = Matrix.scalar (Fin h) (const x)
  /-- The elements `Y_j ∈ E`. -/
  Y : Fin mG → E
  /-- The embedding `K(𝖷, 𝖸) → Ω(𝖷)`. -/
  toGen : TensorGenField K (Fin mF) (Fin mG) h h →+* RationalVarField Ω (FoldedPassiveVar mF h)
  /-- `toGen` extends `K → Ω`. -/
  toGen_const : ∀ x, toGen (algebraMap K _ x) = algebraMap Ω _ (const x)
  /-- The entries of `𝖷_i` go to independent indeterminates over `Ω`. -/
  toGen_first : ∀ i, (tensorGenericFirst K mF mG h h i).map toGen = genMatrix Ω mF h i
  /-- `𝖸_j` goes to the split matrix of `Y_j`. -/
  toGen_second : ∀ j,
    (tensorGenericSecond K mF mG h h j).map toGen = (split (Y j)).map (algebraMap Ω _)

attribute [instance] YAlgebra.divE YAlgebra.algE YAlgebra.fieldΩ

/-- **The hypotheses of §7.3 on `𝔅 = D` for the tuple `T`**, in the form used there: a division
ring `𝔅_F` containing `𝔅`, free over `𝔅` on elements commuting with `𝔅`, such that the
conclusion of Proposition 7.40 holds at `T` for pencils of size at most `s` and the generic
size `H`. -/
def SquareFit {K : Type*} [Field K] (D : Type) [DivisionRing D] [Algebra K D] {m n : ℕ}
    (T : Fin m → Matrix (Fin n) (Fin n) K) (s H : ℕ) : Prop :=
  ∃ (D₀ : Type) (_ : DivisionRing D₀) (e₀ : D →+* D₀), HasCentralBasis e₀ ∧ SquareTest e₀ T s H

end

end Counting.ProbePair
