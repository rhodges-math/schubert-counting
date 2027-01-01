
module

public import SchubertCounting.Paper.CountingFixedJoinProductTableSpec

/-! # Exact packed reads for the two product joins -/

@[expose] public section

namespace Counting.FixedJoin

open FPLinearAlgebra Matrix

variable (F : FieldCode)
variable {z : List Bool} {l r hX hY N : ℕ}

/-- Apply a map to every entry of the stored base, individual and simultaneous join windows. -/
def mapStoredJoinWindows {ι : Type*} {E K : Type} {h N : ℕ}
    (f : E → K) (S : StoredJoinWindows ι E N h) : StoredJoinWindows ι K N h :=
  ⟨S.base.map f, fun p => (S.individual p).map f, S.simultaneous.map f⟩

/-- Enumerate the passive block of the first-list source data. -/
def ordinalFirstWindows (S : ProductJoinTables (Fin l) (Fin r) (F.K z) hX hY N)
    (y : JoinPoint (Fin r)) :
    StoredJoinWindows (Fin l) (Matrix (Fin (y.size hY)) (Fin (y.size hY)) (F.K z)) N hX :=
  mapStoredJoinWindows (fun M : Matrix (y.Index hY) (y.Index hY) (F.K z) =>
    M.submatrix (y.finIndex hY) (y.finIndex hY)) (xJoinWindows S y)

/-- Use singleton passive blocks to supply a single second-list source problem. -/
def ordinalSecondWindows (S : ProductJoinTables (Fin l) (Fin r) (F.K z) hX hY N)
    (x : JoinPoint (Fin l)) (i j : Fin (x.size hX)) :
    StoredJoinWindows (Fin r) (Matrix (Fin 1) (Fin 1) (F.K z)) N hY :=
  mapStoredJoinWindows (Matrix.scalar (Fin 1))
      (yJoinWindows S x (x.finIndex hX i) (x.finIndex hX j))

/-- Enumerate the constant substitution matrices at one join point. -/
def ordinalJoinTuple {K : Type*} [Field K] {l h : ℕ} (T : Fin l → Matrix (Fin h) (Fin h) K)
    (e : Fin h) (p : JoinPoint (Fin l)) (k : Option (Fin l)) :
    Matrix (Fin (p.size h)) (Fin (p.size h)) K :=
  (joinPointTuple T e p k).submatrix (p.finIndex h) (p.finIndex h)

private theorem scalarOne_diag (a : F.K z) (u : Fin 1) : Matrix.scalar (Fin 1) a u u = a := by
  rw [Matrix.scalar_apply, Matrix.diagonal_apply_eq]

/-- The encoded first-list solve realizes the prescribed finite readback at each product point. -/
theorem firstProductJoinReadS_enc
    (S : ProductJoinTables (Fin l) (Fin r) (F.K z) hX hY N)
    (TX : Fin l → Matrix (Fin hX) (Fin hX) (F.K z))
    (eX : Fin hX) (eY : Fin hY) (x : JoinPoint (Fin l)) (y : JoinPoint (Fin r))
    (b : ℕ) (bits : List Bool) (bit : Option (Fin l) → Bool)
    (hBits : ∀ k : Fin (l + 1), (bits[k.val]?.getD false) = bit (finSuccEquiv l k))
    (O : Matrix (Fin (x.size hX) × Fin N) (Fin (x.size hX))
      (Matrix (Fin (y.size hY)) (Fin (y.size hY)) (F.K z)))
    (hO :
      let W := ordinalFirstWindows F S y
      let A := finiteJoinSystem W eX bit
          (fun p => (ordinalJoinTuple TX eX x p).map (Matrix.scalar _))
      let B := finiteJoinCols (β := Fin (x.size hX)) W eX b
      let C := finiteJoinReadback (β := Fin (x.size hX)) W eX b
      (∃ V, A * V = B) ∧ ∀ V, A * V = B → C * V = O) :
    firstProductJoinReadS F z (productTablesCode F S) (FPNormRank.subCode F z l hX TX) bits
      (productShapeOf (l := l) (r := r) eX eY) x.codeIndex y.codeIndex N b =
      blockedJoinWindowCode F O := by
  unfold firstProductJoinReadS
  rw [show (productShapeOf (l := l) (r := r) eX eY).firstSolve x.codeIndex y.codeIndex N b =
    ⟨l, hX, x.size hX, y.size hY, N, eX.val, b⟩ by
      simp only [productShapeOf, ProductJoinCodeShape.firstSolve, joinPointSizeS_eq]]
  refine blockedJoinReadS_enc F (S := ordinalFirstWindows F S y) (bit := bit)
    (T := ordinalJoinTuple TX eX x) ?_ O hO
  refine ⟨?_, ?_, ?_, ?_, hBits⟩


  · intro i t j u v
    exact firstProductJoinWindowsS_entry F S eX eY x y b .base i j t u v
  · intro p i t j u v
    have hr := firstProductJoinWindowsS_entry F S eX eY x y b (.individual p) i j t u v
    rw [joinLeftCopy_individual, joinRightCopy_individual] at hr
    exact hr
  · intro i t j u v
    have hr := firstProductJoinWindowsS_entry F S eX eY x y b .simultaneous i j t u v
    rw [joinLeftCopy_simultaneous, joinRightCopy_simultaneous] at hr
    exact hr
  · intro k i j
    exact joinTupleCodeS_read F TX (baseTupleEntryS_subCode F TX) eX x k i j


/-- The encoded second-list solve realizes the prescribed finite readback at one first entry. -/
theorem secondProductJoinReadS_enc
    (S : ProductJoinTables (Fin l) (Fin r) (F.K z) hX hY N)
    (TY : Fin r → Matrix (Fin hY) (Fin hY) (F.K z))
    (eX : Fin hX) (eY : Fin hY) (x : JoinPoint (Fin l)) (y : JoinPoint (Fin r))
    (i j : Fin (x.size hX)) (b : ℕ) (bits : List Bool) (bit : Option (Fin r) → Bool)
    (hBits : ∀ k : Fin (r + 1), (bits[k.val]?.getD false) = bit (finSuccEquiv r k))
    (O : Matrix (Fin (y.size hY) × Fin N) (Fin (y.size hY)) (Matrix (Fin 1) (Fin 1) (F.K z)))
    (hO :
      let W := ordinalSecondWindows F S x i j
      let A := finiteJoinSystem W eY bit
          (fun p => (ordinalJoinTuple TY eY y p).map (Matrix.scalar _))
      let B := finiteJoinCols (β := Fin (y.size hY)) W eY b
      let C := finiteJoinReadback (β := Fin (y.size hY)) W eY b
      (∃ V, A * V = B) ∧ ∀ V, A * V = B → C * V = O) :
    secondProductJoinReadS F z (productTablesCode F S) (FPNormRank.subCode F z r hY TY) bits
      (productShapeOf (l := l) (r := r) eX eY) x.codeIndex y.codeIndex N b i.val j.val =
      blockedJoinWindowCode F O := by
  unfold secondProductJoinReadS
  rw [show (productShapeOf (l := l) (r := r) eX eY).secondSolve y.codeIndex N b =
    ⟨r, hY, y.size hY, 1, N, eY.val, b⟩ by
      simp only [productShapeOf, ProductJoinCodeShape.secondSolve, joinPointSizeS_eq]]
  refine blockedJoinReadS_enc F (S := ordinalSecondWindows F S x i j) (bit := bit)
    (T := ordinalJoinTuple TY eY y) ?_ O hO
  refine ⟨?_, ?_, ?_, ?_, hBits⟩


  · intro a t c u v
    have huv : u = v := Subsingleton.elim _ _
    subst v
    have hr := secondProductJoinWindowsS_entry F S eX eY x y b i j .base a c t u u
    exact hr.trans (congrArg (F.enc z) (scalarOne_diag F _ u).symm)
  · intro p a t c u v
    have huv : u = v := Subsingleton.elim _ _
    subst v
    have hr := secondProductJoinWindowsS_entry F S eX eY x y b i j (.individual p) a c t u u
    rw [joinLeftCopy_individual, joinRightCopy_individual] at hr
    exact hr.trans (congrArg (F.enc z) (scalarOne_diag F _ u).symm)
  · intro a t c u v
    have huv : u = v := Subsingleton.elim _ _
    subst v
    have hr := secondProductJoinWindowsS_entry F S eX eY x y b i j .simultaneous a c t u u
    rw [joinLeftCopy_simultaneous, joinRightCopy_simultaneous] at hr
    exact hr.trans (congrArg (F.enc z) (scalarOne_diag F _ u).symm)
  · intro k a c
    exact joinTupleCodeS_read F TY (baseTupleEntryS_subCode F TY) eY y k a c

end Counting.FixedJoin
