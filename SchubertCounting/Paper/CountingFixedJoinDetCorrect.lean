module

public import SchubertCounting.Paper.CountingFixedJoinDetExtension
public import SchubertCounting.Paper.CountingOrderDigitDelete

/-! # Correctness of accumulating determinant orders on nested squares -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix SkewFields

variable {E : Type} [Field E] [DecidableEq E]
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {D : Type*} [DivisionRing D]
variable {s hX hY : ℕ}

variable (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) E)
  (TX : ι → Matrix (Fin hX) (Fin hX) E) (TY : κ → Matrix (Fin hY) (Fin hY) E)
  (eX : Fin hX) (eY : Fin hY) (width : ℕ) (costX : ι → ℤ) (costY : κ → ℤ)

/-- Every proper full prefix can be extended by the algorithm's finite search. -/
def ProductPrefixSearchSpec : Prop :=
  ∀ {j} (pre : OrderPrefix s j), j < s →
    Function.Injective pre.row → Function.Injective pre.col →
    productBaseFull (pre.coefficients C) TX TY eX eY = true →
    ∃ p, selectFullPrefix pre C TX TY eX eY = some p

/-- The generic block evaluations of the full prefixes give the search certificate when
each candidate that fails the full test satisfies the tensor rank gap. -/
theorem productPrefixSearchSpec_of_rankGap {J S : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    [DivisionRing S] (B : Matrix (Fin s × J) (Fin s × J) S)
    (hB : IsUnit B)
    (hPrefix : ∀ {j} (pre : OrderPrefix s j),
      Function.Injective pre.row → Function.Injective pre.col →
      productBaseFull (pre.coefficients C) TX TY eX eY = true → IsUnit (pre.blocks B))
    (hGap : ∀ {j} (pre : OrderPrefix s (j + 1)),
      Function.Injective pre.row → Function.Injective pre.col →
      productBaseFull (pre.coefficients C) TX TY eX eY = false →
      rightRank (pre.blocks B) ≤ j * Fintype.card J) :
    ProductPrefixSearchSpec C TX TY eX eY := by
  intro j pre hj hr hc hp
  apply selectFullPrefix_exists_of_rankGap pre B hj hB (hPrefix pre hr hc hp) C TX TY eX eY
  intro p hp' hf
  obtain ⟨hr', hc'⟩ := pre.extend_injective hr hc hp'
  exact hGap _ hr' hc' hf

/-- The base test detects generic fullness and the singleton scalar query gives the
Laurent order of the last inverse entry. Both statements are for the chosen tuples. -/
structure ProductDetOrderModel (A : Matrix (Fin s) (Fin s) (Laur D)) : Prop where
  full : ∀ {j} (pre : OrderPrefix s j),
    Function.Injective pre.row → Function.Injective pre.col →
    (productBaseFull (pre.coefficients C) TX TY eX eY = true ↔
      IsUnit (A.submatrix pre.row pre.col))
  scalar : ∀ {j} (pre : OrderPrefix s (j + 1)),
    Function.Injective pre.row → Function.Injective pre.col →
    ∀ (I : Matrix (Fin (j + 1)) (Fin (j + 1)) (Laur D)),
    A.submatrix pre.row pre.col * I = 1 →
    let v : Fin (j + 1) → E := Pi.single (Fin.last j) 1
    productScalarOrders (pre.coefficients C) TX TY eX eY width costX costY v [v] =
      some [ordL (I (Fin.last j) (Fin.last j))]

private theorem orderPrefix_detOrder_extend {j : ℕ} (pre : OrderPrefix s j)
    (p : Fin s × Fin s) (A : Matrix (Fin s) (Fin s) (Laur D)) {d : ℤ}
    (hpre : IsOrdDet (A.submatrix pre.row pre.col) d)
    (I : Matrix (Fin (j + 1)) (Fin (j + 1)) (Laur D))
    (hI : A.submatrix (pre.extend p).row (pre.extend p).col * I = 1) :
    I (Fin.last j) (Fin.last j) ≠ 0 ∧
      IsOrdDet (A.submatrix (pre.extend p).row (pre.extend p).col)
        (d - ordZ (I (Fin.last j) (Fin.last j))) := by
  let e : Fin j ⊕ Fin 1 ≃ Fin (j + 1) := finSumFinEquiv
  let X := A.submatrix (pre.extend p).row (pre.extend p).col
  have he : X.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl) = A.submatrix pre.row pre.col := by
    refine Matrix.ext fun i l => ?_
    change A ((pre.extend p).row i.castSucc) ((pre.extend p).col l.castSucc) = _
    simp only [OrderPrefix.extend, Fin.snoc_castSucc, Matrix.submatrix_apply]
  have hm : IsOrdDet (X.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)) d := by rwa [he]
  have hStep := detOrder_delete_entry hI e e hm
  change I (Fin.last j) (Fin.last j) ≠ 0 ∧
    detOrder X = ((d - ordZ (I (Fin.last j) (Fin.last j)) : ℤ) : WithTop ℤ) at hStep
  have hX := mul_eq_one_comm.mp hI
  obtain ⟨d', hd'⟩ := exists_isOrdDet
    (show IsUnit X from ⟨⟨X, I, hI, hX⟩, rfl⟩)
  have hd := WithTop.coe_eq_coe.mp ((detOrder_eq_finite hd').symm.trans hStep.2)
  exact ⟨hStep.1, hd ▸ hd'⟩

/-- Every computed prefix has distinct indices and its accumulated integer is its
intrinsic Laurent determinant order. -/
theorem productDetOrderLoop_correct (A : Matrix (Fin s) (Fin s) (Laur D))
    (hModel : ProductDetOrderModel C TX TY eX eY width costX costY A)
    (hSearch : ProductPrefixSearchSpec C TX TY eX eY) (j : ℕ) (hj : j ≤ s) :
    ∃ (pre : OrderPrefix s j) (d : ℤ),
      productDetOrderLoop C TX TY eX eY width costX costY j = some (pre, d) ∧
      Function.Injective pre.row ∧ Function.Injective pre.col ∧
      IsOrdDet (A.submatrix pre.row pre.col) d := by
  classical
  induction j with
  | zero =>
      let pre : OrderPrefix s 0 := ⟨Fin.elim0, Fin.elim0⟩
      have hEmpty : A.submatrix pre.row pre.col = 1 := Matrix.ext fun i _ => Fin.elim0 i
      refine ⟨pre, 0, rfl, fun i _ _ => Fin.elim0 i, fun i _ _ => Fin.elim0 i, ?_⟩
      rw [hEmpty]
      exact isIntUnit_one.isOrdDet
  | succ j ih =>
      obtain ⟨pre, d, hRun, hr, hc, hD⟩ := ih (Nat.le_of_succ_le hj)
      have hFull := (hModel.full pre hr hc).mpr hD.isUnit
      obtain ⟨p, hp⟩ := hSearch pre (Nat.lt_of_succ_le hj) hr hc hFull
      obtain ⟨hNew, hFull'⟩ := selectFullPrefix_full pre C TX TY eX eY hp
      obtain ⟨hr', hc'⟩ := pre.extend_injective hr hc hNew
      let next := pre.extend p
      obtain ⟨u, hu⟩ := (hModel.full next hr' hc').mp hFull'
      let I : Matrix (Fin (j + 1)) (Fin (j + 1)) (Laur D) := ↑u⁻¹
      have hI : A.submatrix next.row next.col * I = 1 := by
        rw [← hu]
        exact u.mul_inv
      obtain ⟨hn, hD'⟩ := orderPrefix_detOrder_extend pre p A hD I hI
      let v : Fin (j + 1) → E := Pi.single (Fin.last j) 1
      have hQuery : productScalarOrders (next.coefficients C) TX TY eX eY width costX costY v [v] =
          some [(ordZ (I (Fin.last j) (Fin.last j)) : WithTop ℤ)] := by
        rw [← ordL_of_ne hn]
        exact hModel.scalar next hr' hc' I hI
      refine ⟨next, d - ordZ (I (Fin.last j) (Fin.last j)), ?_, hr', hc', hD'⟩
      rw [productDetOrderLoop, hRun]
      change (do
        let p' ← selectFullPrefix pre C TX TY eX eY
        let next' := pre.extend p'
        let orders ← productScalarOrders (next'.coefficients C) TX TY eX eY width costX costY v [v]
        match orders with
        | [x] => x.recTopCoe none fun z => some (next', d - z)
        | _ => none) = _
      rw [hp]
      change (do
        let orders ← productScalarOrders (next.coefficients C) TX TY eX eY width costX costY v [v]
        match orders with
        | [x] => x.recTopCoe none fun z => some (next, d - z)
        | _ => none) = _
      rw [hQuery]
      rfl

/-- The typed determinant algorithm succeeds and returns the intrinsic generic order,
including infinity in the singular case. -/
theorem productDetOrder_correct (A : Matrix (Fin s) (Fin s) (Laur D))
    (hModel : ProductDetOrderModel C TX TY eX eY width costX costY A)
    (hSearch : productBaseFull C TX TY eX eY = true → ProductPrefixSearchSpec C TX TY eX eY) :
    productDetOrder C TX TY eX eY width costX costY = some (detOrder A) := by
  let whole : OrderPrefix s s := ⟨id, id⟩
  have hTest : productBaseFull C TX TY eX eY = true ↔ IsUnit A := by
    exact hModel.full whole Function.injective_id Function.injective_id
  cases hBase : productBaseFull C TX TY eX eY
  · have hA : ¬ IsUnit A := by
      intro hA
      rw [hBase] at hTest
      exact Bool.false_ne_true (hTest.mpr hA)
    rw [detOrder_eq_top_iff.mpr hA]
    exact productDetOrder_eq_top_of_singular C TX TY eX eY width costX costY hBase
  · obtain ⟨pre, d, hRun, hr, hc, hd⟩ :=
      productDetOrderLoop_correct C TX TY eX eY width costX costY A hModel (hSearch hBase) s le_rfl
    let er := Equiv.ofBijective pre.row (Finite.injective_iff_bijective.mp hr)
    let ec := Equiv.ofBijective pre.col (Finite.injective_iff_bijective.mp hc)
    have hOrder : detOrder A = (d : WithTop ℤ) :=
      (detOrder_submatrix_independent A er ec).symm.trans (detOrder_eq_finite hd)
    simp [productDetOrder, hBase, hRun, hOrder]

end Counting.FixedJoin
