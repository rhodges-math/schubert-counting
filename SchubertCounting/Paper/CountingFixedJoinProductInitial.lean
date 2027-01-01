module

public import SchubertCounting.Paper.CountingFixedJoinProductSolve

/-! # The zero-cost supports and coefficient tables of a signed scalar solve -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix SkewFields FPLinearAlgebra CanonFP
open scoped Kronecker

variable {E : Type} [Field E] [DecidableEq E]

/-- Fullness of an ordinary square via the existing Gauss–Jordan elimination. -/
def squareFull {m : ℕ} (A : Matrix (Fin m) (Fin m) E) : Bool :=
  decide (rowStart (gjRun m m (padRect A)) m m = m)

/-- The fullness test holds exactly for invertible squares. -/
theorem squareFull_eq_true {m : ℕ} (A : Matrix (Fin m) (Fin m) E) :
    squareFull A = true ↔ IsUnit A := by
  have ht : toMat (padRect A) m m = A :=
    Matrix.ext fun i j => by simp [toMat, padRect]
  have hr := rank_toMat_eq (padRect A) m m
  rw [ht] at hr
  have h := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin] at h
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  rw [squareFull, decide_eq_true_eq, ← hr, isUnit_iff_mulVec_eq_zero]
  constructor
  · intro hA x hx
    have h0 : Module.finrank E (LinearMap.ker A.mulVecLin) = 0 := by omega
    have hk := Submodule.finrank_eq_zero.mp h0
    have hm : x ∈ LinearMap.ker
        A.mulVecLin := by simpa only [LinearMap.mem_ker, Matrix.mulVecLin_apply] using hx
    simpa [hk] using hm
  · intro hA
    have hk : LinearMap.ker A.mulVecLin = ⊥ := LinearMap.ker_eq_bot'.mpr hA
    rw [hk, finrank_bot, add_zero] at h
    exact h

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {s hX hY : ℕ}

/-- Evaluate the two groups on their separate tensor factors at a pair of table points. -/
def productJoinLetter (TX : ι → Matrix (Fin hX) (Fin hX) E) (TY : κ → Matrix (Fin hY) (Fin hY) E)
    (eX : Fin hX) (eY : Fin hY) (p : JoinPoint ι × JoinPoint κ) :
    Option (ι ⊕ κ) → Matrix (ProductJoinIndex hX hY p) (ProductJoinIndex hX hY p) E
  | none => 1
  | some (.inl i) => joinPointTuple TX eX p.1 (some i) ⊗ₖ 1
  | some (.inr j) => 1 ⊗ₖ joinPointTuple TY eY p.2 (some j)

/-- The zero-cost square at one pair of constant substitution points. -/
def productJoinPencil (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) E)
    (TX : ι → Matrix (Fin hX) (Fin hX) E) (TY : κ → Matrix (Fin hY) (Fin hY) E)
    (eX : Fin hX) (eY : Fin hY) (p : JoinPoint ι × JoinPoint κ) :
    Matrix (Fin s × ProductJoinIndex hX hY p) (Fin s × ProductJoinIndex hX hY p) E :=
  tensMat C (productJoinLetter TX TY eX eY p)

/-- The row-major enumeration of the index set of a pair of join points. -/
def productJoinIndexEnum (p : JoinPoint ι × JoinPoint κ) :
    Fin (p.1.size hX * p.2.size hY) ≃ ProductJoinIndex hX hY p :=
  coefficientProductIndex (p.1.finIndex hX) (p.2.finIndex hY)

/-- At the pair of base substitutions, test fullness with an ordinary rank computation. -/
def productBaseFull (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) E)
    (TX : ι → Matrix (Fin hX) (Fin hX) E) (TY : κ → Matrix (Fin hY) (Fin hY) E)
    (eX : Fin hX) (eY : Fin hY) : Bool :=
  let p : JoinPoint ι × JoinPoint κ := (.base, .base)
  let e := coefficientProductIndex (Equiv.refl (Fin s))
      (productJoinIndexEnum (hX := hX) (hY := hY) p)
  squareFull ((productJoinPencil C TX TY eX eY p).submatrix e e)

/-- The base fullness test holds exactly when the pencil at the base pair is invertible. -/
theorem productBaseFull_eq_true (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) E)
    (TX : ι → Matrix (Fin hX) (Fin hX) E) (TY : κ → Matrix (Fin hY) (Fin hY) E)
    (eX : Fin hX) (eY : Fin hY) :
    productBaseFull C TX TY eX eY = true ↔
        IsUnit (productJoinPencil C TX TY eX eY (.base, .base)) := by
  let p : JoinPoint ι × JoinPoint κ := (.base, .base)
  let e := coefficientProductIndex (Equiv.refl (Fin s))
      (productJoinIndexEnum (hX := hX) (hY := hY) p)
  let A := productJoinPencil C TX TY eX eY p
  change squareFull (A.submatrix e e) = true ↔ IsUnit A
  rw [squareFull_eq_true]
  exact isUnit_map_iff (Matrix.reindexRingEquiv E e.symm) A

/-- The affine border for the requested row and common column. -/
def productOrderBorder (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) E) (u v : Fin s → E) :
    Option (ι ⊕ κ) → Matrix (Fin (s + 1)) (Fin (s + 1)) E := fun l =>
  (fromBlocks (C l) (l.elim (Matrix.of fun i (_ : Fin 1) => v i) (fun _ => 0))
    (l.elim (Matrix.of fun (_ : Fin 1) j => u j) (fun _ => 0))
    (0 : Matrix (Fin 1) (Fin 1) E)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

/-- Compute the zero-cost matrix output with the common right-hand columns. -/
def productZeroOutput (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) E)
    (TX : ι → Matrix (Fin hX) (Fin hX) E) (TY : κ → Matrix (Fin hY) (Fin hY) E)
    (eX : Fin hX) (eY : Fin hY) (u v : Fin s → E) (p : JoinPoint ι × JoinPoint κ) :
    Matrix (ProductJoinIndex hX hY p) (ProductJoinIndex hX hY p) E :=
  let e := productJoinIndexEnum (hX := hX) (hY := hY) p
  let f := coefficientProductIndex (Equiv.refl (Fin s)) e
  congruenceReadMatrix f f e e (productJoinPencil C TX TY eX eY p) (repeatCol v) (repeatRow u)

/-- The zero-cost output is the repeated row times the inverse of the pencil times the repeated
column. -/
theorem productZeroOutput_eq (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) E)
    (TX : ι → Matrix (Fin hX) (Fin hX) E) (TY : κ → Matrix (Fin hY) (Fin hY) E)
    (eX : Fin hX) (eY : Fin hY) (u v : Fin s → E) (p : JoinPoint ι × JoinPoint κ)
    (A : (Matrix (Fin s × ProductJoinIndex hX hY p) (Fin s × ProductJoinIndex hX hY p) E)ˣ)
    (hA : A.val = productJoinPencil C TX TY eX eY p) :
    productZeroOutput C TX TY eX eY u v p = repeatRow u * A.inv * repeatCol v := by
  unfold productZeroOutput
  refine congruenceReadMatrix_eq _ _ _ _ _ _ _ _ ⟨⟨A.inv * repeatCol v, ?_⟩, ?_⟩
  · rw [← hA, ← Matrix.mul_assoc, A.val_inv, Matrix.one_mul]
  · intro X hX
    have he : X = A.inv * repeatCol v := by
      rw [← hX, ← hA, ← Matrix.mul_assoc, A.inv_val, Matrix.one_mul]
    rw [he, Matrix.mul_assoc]

/-- At zero costs the tables consist of the constant solved coefficient and trailing zeros. -/
def productOrderInitial (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) E)
    (TX : ι → Matrix (Fin hX) (Fin hX) E) (TY : κ → Matrix (Fin hY) (Fin hY) E)
    (eX : Fin hX) (eY : Fin hY) (u v : Fin s → E) (b : ℕ) :
    ProductOrderState ι κ E hX hY (6 * b) where
  order := 0
  table p i j := if i.2.val = 0 then productZeroOutput C TX TY eX eY u v p i.1 j else 0

/-- The initial state represents the zero-cost outputs at order zero. -/
theorem productOrderInitial_represents (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) E)
    (TX : ι → Matrix (Fin hX) (Fin hX) E) (TY : κ → Matrix (Fin hY) (Fin hY) E)
    (eX : Fin hX) (eY : Fin hY) (u v : Fin s → E) (b : ℕ) :
    (productOrderInitial C TX TY eX eY u v b).Represents 0
      (fun p => (productZeroOutput C TX TY eX eY u v p).map (MNSeries.C : E →+* Laur E)) := by
  refine ⟨rfl, ?_⟩
  funext p
  refine Matrix.ext fun i j => ?_
  change (if i.2.val = 0 then productZeroOutput C TX TY eX eY u v p i.1 j else 0) =
    coeffL (piPow (-(0 : ℤ)) * MNSeries.C (productZeroOutput C TX TY eX eY u v p i.1 j)) i.2.val
  rw [neg_zero, piPow_zero, one_mul, coeffL_C]
  simp only [Int.natCast_eq_zero]

/-- Test the common square and each row border, and run the signed digit loop on nonzero outputs. -/
def productScalarOrders (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) E)
    (TX : ι → Matrix (Fin hX) (Fin hX) E) (TY : κ → Matrix (Fin hY) (Fin hY) E)
    (eX : Fin hX) (eY : Fin hY) (width : ℕ) (costX : ι → ℤ) (costY : κ → ℤ)
    (v : Fin s → E) (rs : List (Fin s → E)) : Option (List (WithTop ℤ)) := do
  if productBaseFull C TX TY eX eY then
    rs.mapM fun u =>
      if productBaseFull (productOrderBorder C u v) TX TY eX eY then
        let b := 2 * hX * s
        let initial := productOrderInitial C TX TY eX eY u v b
        (productOrderRun TX TY eX eY b width costX costY initial).map fun state => ↑state.order
      else some ⊤
  else none

end Counting.FixedJoin
