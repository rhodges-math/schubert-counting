module

public import SchubertCounting.Paper.CountingFixedJoinProductUpdateSpec
public import SchubertCounting.Paper.CountingFixedJoinReadbackEquiv

/-! # Readback of the serialized product updates in the original join coordinates -/

@[expose] public section

namespace Counting.FixedJoin

open FPLinearAlgebra Matrix

variable (F : FieldCode)
variable {z : List Bool} {l r hX hY N : ℕ}

private theorem reindex_scalar {q : ℕ} {β : Type*} [Fintype β] [DecidableEq β]
    (e : Fin q ≃ β) (a : F.K z) :
    Matrix.reindexRingEquiv (F.K z) e.symm (Matrix.scalar β a) = Matrix.scalar (Fin q) a := by
  ext i j : 1
  change Matrix.scalar β a (e i) (e j) = _
  simp only [Matrix.scalar_apply, Matrix.diagonal_apply, e.injective.eq_iff]

private theorem scalar_one_entry (a : F.K z) (i j : Fin 1) : Matrix.scalar (Fin 1) a i j = a := by
  rw [show j = i from Subsingleton.elim _ _, Matrix.scalar_apply, Matrix.diagonal_apply_eq]

private noncomputable def scalarOneEquiv (z : List Bool) :
    F.K z ≃+* Matrix (Fin 1) (Fin 1) (F.K z) :=
  RingEquiv.ofBijective (Matrix.scalar (Fin 1)) ⟨fun a b e => by
    simpa only [scalar_one_entry F] using congrFun (congrFun e (0 : Fin 1)) (0 : Fin 1), by
    intro A
    refine ⟨A 0 0, Matrix.ext fun i j => ?_⟩
    rw [scalar_one_entry F, show i = 0 from Subsingleton.elim _ _, show j = 0 from
        Subsingleton.elim _ _]⟩

/-- The first-list packet follows from readback in the original product coordinates. -/
theorem firstProductUpdateS_of_readbacks
    (S O : ProductJoinTables (Fin l) (Fin r) (F.K z) hX hY N)
    (TX : Fin l → Matrix (Fin hX) (Fin hX) (F.K z)) (eX : Fin hX) (eY : Fin hY)
    (b : ℕ) (bits : List Bool) (bit : Option (Fin l) → Bool)
    (hBits : ∀ k : Fin (l + 1), (bits[k.val]?.getD false) = bit (finSuccEquiv l k))
    (hO : ∀ (x : JoinPoint (Fin l)) (y : JoinPoint (Fin r)),
      FixedJoinReadback (xJoinWindows S y) eX b bit (passiveLift (joinPointTuple TX eX x))
        (fun i j a c => O (x, y) ((i.1, a), i.2) (j, c))) :
    firstProductUpdateS F z (productTablesCode F S) (FPNormRank.subCode F z l hX TX) bits
      (productShapeOf (l := l) (r := r) eX eY) N b = productTablesCode F O := by
  refine firstProductUpdateS_of_reads F S O _ bits eX eY b fun x y => ?_
  refine firstProductJoinReadS_enc F S TX eX eY x y b bits bit hBits _ ?_
  let f := Matrix.reindexRingEquiv (F.K z) (y.finIndex hY).symm
  let q := x.finIndex hX
  let T := passiveLift (γ := y.Index hY) (joinPointTuple TX eX x)
  let Z : Matrix (x.Index hX × Fin N) (x.Index hX) (Matrix (y.Index hY) (y.Index hY) (F.K z)) :=
    fun i j a c => O (x, y) ((i.1, a), i.2) (j, c)
  have h := (fixedJoinReadback_map_reindex_iff f q (xJoinWindows S y) eX b bit T Z).mpr (hO x y)
  have hT : (fun p => ((T p).submatrix q q).map f.toRingHom) =
      fun p => (ordinalJoinTuple TX eX x p).map (Matrix.scalar (Fin (y.size hY))) := by
    funext p
    refine Matrix.ext fun i j => ?_
    change f (Matrix.scalar (y.Index hY) (ordinalJoinTuple TX eX x p i j)) = _
    exact reindex_scalar F (y.finIndex hY) _
  rw [hT] at h
  exact h

/-- The second-list packet follows from readback in the original product coordinates. -/
theorem secondProductUpdateS_of_readbacks
    (S O : ProductJoinTables (Fin l) (Fin r) (F.K z) hX hY N)
    (TY : Fin r → Matrix (Fin hY) (Fin hY) (F.K z)) (eX : Fin hX) (eY : Fin hY)
    (b : ℕ) (bits : List Bool) (bit : Option (Fin r) → Bool)
    (hBits : ∀ k : Fin (r + 1), (bits[k.val]?.getD false) = bit (finSuccEquiv r k))
    (hO : ∀ (x : JoinPoint (Fin l)) (y : JoinPoint (Fin r)) (i j : x.Index hX),
      FixedJoinReadback (yJoinWindows S x i j) eY b bit (joinPointTuple TY eY y)
        (fun a c => O (x, y) ((i, a.1), a.2) (j, c))) :
    secondProductUpdateS F z (productTablesCode F S) (FPNormRank.subCode F z r hY TY) bits
      (productShapeOf (l := l) (r := r) eX eY) N b = productTablesCode F O := by
  refine secondProductUpdateS_of_reads F S O _ bits eX eY b fun x y i j => ?_
  refine secondProductJoinReadS_enc F S TY eX eY x y i j b bits bit hBits _ ?_
  let f := scalarOneEquiv F z
  let q := y.finIndex hY
  let a := x.finIndex hX i
  let c := x.finIndex hX j
  let T := joinPointTuple TY eY y
  let Z : Matrix (y.Index hY × Fin N) (y.Index hY) (F.K z) := fun u v =>
      O (x, y) ((a, u.1), u.2) (c, v)
  have h := (fixedJoinReadback_map_reindex_iff f q (yJoinWindows S x a c) eY b bit T
      Z).mpr (hO x y a c)
  have hZ : ((Z.submatrix (joinReadbackEquiv N q) q).map f.toRingHom) =
      ordinalSecondOutput F O x y i j := by
    refine Matrix.ext fun u v => Matrix.ext fun t t' => ?_
    change Matrix.scalar (Fin 1) (O (x, y) ((a, q u.1), u.2) (c, q v)) t t' = _
    exact scalar_one_entry F _ _ _
  rw [hZ] at h
  exact h

end Counting.FixedJoin
