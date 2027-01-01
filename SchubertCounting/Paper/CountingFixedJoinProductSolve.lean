module

public import SchubertCounting.Paper.CountingFixedJoinProductWindows
public import SchubertCounting.Paper.CountingJoinCongruenceBlocked
public import SchubertCounting.Paper.CountingFixedJoinOrderReadSpec
public import SchubertCounting.Paper.CountingFixedJoinSignedCosts

/-! # The coefficient solves for the two lists of a tensor pencil -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix

variable {ι κ : Type*} {E : Type} [Field E] [DecidableEq E] {hX hY N : ℕ}

section Target

variable {β : Type*} [DecidableEq β] {h q : ℕ}

/-- Row-major enumeration of `(Fin h × β) × Fin N`, through `eβ` on the middle factor. -/
def joinDomainIndex (eβ : Fin q ≃ β) :
    Fin ((h * q) * N) ≃ (Fin h × β) × Fin N :=
  coefficientProductIndex (coefficientProductIndex (Equiv.refl _) eβ) (Equiv.refl _)

/-- Row-major enumeration of `β × Fin N`, through `eβ` on the first factor. -/
def joinRangeIndex (eβ : Fin q ≃ β) : Fin (q * N) ≃ β × Fin N :=
  coefficientProductIndex eβ (Equiv.refl _)

/-- The finite congruence has a solution, and every solution gives the specified readback. -/
def FixedJoinReadback {R : Type} [Ring R] [Fintype ι] [Fintype β]
    (S : StoredJoinWindows ι R N h) (e : Fin h) (b : ℕ)
    (bits : Option ι → Bool) (Y : Option ι → Matrix β β R) (Z : Matrix (β × Fin N) β R) : Prop :=
  (∃ W, finiteJoinSystem S e bits Y * W = finiteJoinCols S e b) ∧
    ∀ W, finiteJoinSystem S e bits Y * W = finiteJoinCols S e b → finiteJoinReadback S e b * W = Z

variable [Fintype ι]

/-- A target tuple for a solve of the second list, with scalar coefficients. -/
def solveJoinWindow (S : StoredJoinWindows ι E N h) (e : Fin h) (b : ℕ)
    (bits : Option ι → Bool) (Y : Option ι → Matrix β β E) (eβ : Fin q ≃ β) :
    Matrix (β × Fin N) β E :=
  congruenceReadMatrix (joinDomainIndex eβ) (joinDomainIndex eβ) (joinRangeIndex eβ) eβ
    (finiteJoinSystem S e bits Y) (finiteJoinCols S e b) (finiteJoinReadback S e b)

/-- The solved window is the readback target. -/
theorem solveJoinWindow_eq [Fintype β] (S : StoredJoinWindows ι E N h) (e : Fin h) (b : ℕ)
    (bits : Option ι → Bool) (Y : Option ι → Matrix β β E) (eβ : Fin q ≃ β)
    (Z : Matrix (β × Fin N) β E) (hZ : FixedJoinReadback S e b bits Y Z) :
    solveJoinWindow S e b bits Y eβ = Z :=
  congruenceReadMatrix_eq _ _ _ _ _ _ _ _ hZ

variable {γ : Type} [Fintype γ] [DecidableEq γ] {g : ℕ}

/-- Regard a target tuple's entries as scalars on the passive factor. -/
def passiveLift (Y : Option ι → Matrix β β E) (l : Option ι) :
    Matrix β β (Matrix γ γ E) := (Y l).map (Matrix.scalar γ)

/-- A target tuple for a first-list solve, with matrix coefficients on the passive factor. -/
def solveJoinWindowBlocked (S : StoredJoinWindows ι (Matrix γ γ E) N h) (e : Fin h) (b : ℕ)
    (bits : Option ι → Bool) (Y : Option ι → Matrix β β E)
    (eβ : Fin q ≃ β) (eγ : Fin g ≃ γ) : Matrix (β × Fin N) β (Matrix γ γ E) :=
  congruenceReadBlocked (joinDomainIndex eβ) (joinDomainIndex eβ) (joinRangeIndex eβ) eβ eγ
    (finiteJoinSystem S e bits (passiveLift Y)) (finiteJoinCols S e b) (finiteJoinReadback S e b)

/-- The blocked solved window is the readback target. -/
theorem solveJoinWindowBlocked_eq [Fintype β]
    (S : StoredJoinWindows ι (Matrix γ γ E) N h) (e : Fin h) (b : ℕ)
    (bits : Option ι → Bool) (Y : Option ι → Matrix β β E) (eβ : Fin q ≃ β) (eγ : Fin g ≃ γ)
    (Z : Matrix (β × Fin N) β (Matrix γ γ E))
    (hZ : FixedJoinReadback S e b bits (passiveLift Y) Z) :
    solveJoinWindowBlocked S e b bits Y eβ eγ = Z :=
  congruenceReadBlocked_eq _ _ _ _ _ _ _ _ _ hZ

end Target

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Apply the second-list update separately to each first-factor output entry. -/
def updateYTables (TY : κ → Matrix (Fin hY) (Fin hY) E) (eY : Fin hY) (b : ℕ)
    (bits : Option κ → Bool) (T : ProductJoinTables ι κ E hX hY N) :
    ProductJoinTables ι κ E hX hY N :=
  fun p i j =>
    solveJoinWindow (yJoinWindows T p.1 i.1.1 j.1) eY b bits (joinPointTuple TY eY p.2)
      (p.2.finIndex hY) (i.1.2, i.2) j.2

/-- Apply the first-list update with the whole matrix on the fixed second factor. -/
def updateXTables (TX : ι → Matrix (Fin hX) (Fin hX) E) (eX : Fin hX) (b : ℕ)
    (bits : Option ι → Bool) (T : ProductJoinTables ι κ E hX hY N) :
    ProductJoinTables ι κ E hX hY N :=
  fun p i j =>
    solveJoinWindowBlocked (xJoinWindows T p.2) eX b bits (joinPointTuple TX eX p.1)
      (p.1.finIndex hX) (p.2.finIndex hY) (i.1.1, i.2) j.1 i.1.2 j.2

omit [Fintype ι] [DecidableEq ι] in
/-- Updating by the second list gives the readback targets. -/
theorem updateYTables_eq (TY : κ → Matrix (Fin hY) (Fin hY) E) (eY : Fin hY) (b : ℕ)
    (bits : Option κ → Bool) (T Z : ProductJoinTables ι κ E hX hY N)
    (hZ : ∀ p i j, FixedJoinReadback (yJoinWindows T p.1 i j) eY b bits (joinPointTuple TY eY p.2)
      (Matrix.of fun a c => Z p ((i, a.1), a.2) (j, c))) :
    updateYTables TY eY b bits T = Z := by
  funext p
  refine Matrix.ext fun i j => ?_
  exact congrArg (fun M : Matrix (p.2.Index hY × Fin N) (p.2.Index hY) E => M (i.1.2, i.2) j.2)
    (solveJoinWindow_eq _ _ _ _ _ _ _ (hZ p i.1.1 j.1))

omit [Fintype κ] [DecidableEq κ] in
/-- Updating by the first list gives the readback targets. -/
theorem updateXTables_eq (TX : ι → Matrix (Fin hX) (Fin hX) E) (eX : Fin hX) (b : ℕ)
    (bits : Option ι → Bool) (T Z : ProductJoinTables ι κ E hX hY N)
    (hZ : ∀ p, FixedJoinReadback (xJoinWindows T p.2) eX b bits
      (passiveLift (joinPointTuple TX eX p.1))
      (Matrix.of fun a c => Matrix.of fun i j => Z p ((a.1, i), a.2) (c, j))) :
    updateXTables TX eX b bits T = Z := by
  funext p
  refine Matrix.ext fun i j => ?_
  exact congrArg
    (fun M : Matrix (p.1.Index hX × Fin N) (p.1.Index hX)
      (Matrix (p.2.Index hY) (p.2.Index hY) E) => M (i.1.1, i.2) j.1 i.1.2 j.2)
    (solveJoinWindowBlocked_eq (xJoinWindows T p.2) eX b bits (joinPointTuple TX eX p.1)
      (p.1.finIndex hX) (p.2.finIndex hY) _ (hZ p))

/-- The signed scalar state at all pairs of constant tuple points. -/
abbrev ProductOrderState (ι κ : Type*) (E : Type) (hX hY N : ℕ) :=
  OrderDigitState E (ProductJoinIndex (ι := ι) (κ := κ) hX hY)
    (ProductJoinIndex (ι := ι) (κ := κ) hX hY) N

/-- Perform both concrete table updates for one digit, skipping empty lists. -/
def productOrderBit (TX : ι → Matrix (Fin hX) (Fin hX) E) (TY : κ → Matrix (Fin hY) (Fin hY) E)
    (eX : Fin hX) (eY : Fin hY) (b : ℕ) (signStep : Bool)
    (bitsX : ι → Bool) (bitsY : κ → Bool)
    (state : ProductOrderState ι κ E hX hY (6 * b)) :
        Option (ProductOrderState ι κ E hX hY (6 * b)) :=
  let correction : ℤ := if signStep then 1 else 0
  orderTwoListBit (JoinPoint.base, JoinPoint.base) b correction correction state
    (if Fintype.card κ = 0 then none
        else some (updateYTables TY eY b (fun l => l.elim signStep bitsY)))
    (if Fintype.card ι = 0 then none
        else some (updateXTables TX eX b (fun l => l.elim signStep bitsX)))

/-- Read the sign and then all ordinary binary digits from high to low. -/
def productOrderRun (TX : ι → Matrix (Fin hX) (Fin hX) E) (TY : κ → Matrix (Fin hY) (Fin hY) E)
    (eX : Fin hX) (eY : Fin hY) (b width : ℕ)
    (costX : ι → ℤ) (costY : κ → ℤ)
    (state : ProductOrderState ι κ E hX hY (6 * b)) :
        Option (ProductOrderState ι κ E hX hY (6 * b)) := do
  let signed ← productOrderBit TX TY eX eY b true
    (fun i => decide (0 ≤ costX i)) (fun j => decide (0 ≤ costY j)) state
  (List.range width).foldlM (fun current t =>
    productOrderBit TX TY eX eY b false
      (fun i => signedOrderBit width t (costX i))
          (fun j => signedOrderBit width t (costY j)) current)
    signed

end Counting.FixedJoin
