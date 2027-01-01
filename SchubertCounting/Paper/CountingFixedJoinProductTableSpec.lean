
module

public import SchubertCounting.Paper.CountingFixedJoinProductUpdateCode

/-! # Mathematical interpretation of the padded product table codes -/

@[expose] public section

namespace Counting.FixedJoin

open FPLinearAlgebra LinearProgramming Matrix

/-- The join points as `Option (Option (Fin l))`: `none` is the base, `some none` the
simultaneous join, and `some (some i)` the individual join at `i`. -/
def optionJoinPoint (l : ℕ) : Option (Option (Fin l)) ≃ JoinPoint (Fin l) where
  toFun
    | none => .base
    | some none => .simultaneous
    | some (some i) => .individual i
  invFun
    | .base => none
    | .simultaneous => some none
    | .individual i => some (some i)
  left_inv q := by cases q with
    | none => rfl
    | some q => cases q <;> rfl
  right_inv q := by cases q <;> rfl

/-- Enumerate the base, each individual join, and the simultaneous join in their coded order. -/
def JoinPoint.codeEquiv (l : ℕ) : Fin (l + 2) ≃ JoinPoint (Fin l) :=
  (finSuccEquiv (l + 1)).trans ((Equiv.optionCongr finSuccEquivLast).trans (optionJoinPoint l))

/-- The coded position of a join point is its code index. -/
theorem JoinPoint.codeEquiv_symm_val {l : ℕ} (p : JoinPoint (Fin l)) :
    ((JoinPoint.codeEquiv l).symm p).val = p.codeIndex := by
  cases p <;> simp [JoinPoint.codeEquiv, optionJoinPoint, JoinPoint.codeIndex,
    ← Equiv.optionCongr_symm, Equiv.optionCongr_apply]

/-- The two constant tuple sizes and pivots, with the letters numbered by finite ordinals. -/
def productShapeOf {l r hX hY : ℕ} (eX : Fin hX) (eY : Fin hY) : ProductJoinCodeShape :=
  ⟨l, r, hX, hY, eX.val, eY.val⟩

private theorem joinPoint_size_le {ι : Type*} (p : JoinPoint ι) (h : ℕ) : p.size h ≤ h + h := by
  cases p <;> simp [JoinPoint.size]


variable (F : FieldCode)

variable {z : List Bool} {l r hX hY N : ℕ}

/-- Row-major enumeration of the pairs of join points, each in its coded order. -/
def productPointEnum (l r : ℕ) : Fin ((l + 2) * (r + 2)) ≃
    (JoinPoint (Fin l) × JoinPoint (Fin r)) :=
  coefficientProductIndex (JoinPoint.codeEquiv l) (JoinPoint.codeEquiv r)

/-- Row-major enumeration of the output indices at a pair of join points, each factor in
its ordered enumeration. -/
def productFactorEnum (hX hY : ℕ) (p : JoinPoint (Fin l) × JoinPoint (Fin r)) :
    Fin (p.1.size hX * p.2.size hY) ≃ ProductJoinIndex hX hY p :=
  coefficientProductIndex (p.1.finIndex hX) (p.2.finIndex hY)

private theorem productEnum_symm_val {a b : ℕ} {A B : Type*} (e : Fin a ≃ A) (f : Fin b ≃ B)
    (i : A) (j : B) :
    ((coefficientProductIndex e f).symm (i, j)).val = (e.symm i).val * b + (f.symm j).val := by
  change (f.symm j).val + b * (e.symm i).val = _
  ac_rfl

private theorem productFactorEnum_index (p : JoinPoint (Fin l) × JoinPoint (Fin r))
    (i : Fin (p.1.size hX)) (a : Fin (p.2.size hY)) :
    productFactorEnum hX hY p (finProdFinEquiv (i, a)) =
        (p.1.finIndex hX i, p.2.finIndex hY a) := by
  unfold productFactorEnum coefficientProductIndex
  rw [Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl


/-- Extend a product window to the largest square, using zeros in the extra rows and columns. -/
def paddedProductWindow (S : ProductJoinTables (Fin l) (Fin r) (F.K z) hX hY N)
    (p : JoinPoint (Fin l) × JoinPoint (Fin r)) :
    Matrix (Fin ((hX + hX) * (hY + hY)) × Fin N) (Fin ((hX + hX) * (hY + hY))) (F.K z) :=
  Matrix.of fun i j =>
    if h : i.1.val < p.1.size hX * p.2.size hY ∧ j.val < p.1.size hX * p.2.size hY then
      S p (productFactorEnum hX hY p ⟨i.1.val, h.1⟩, i.2)
        (productFactorEnum hX hY p ⟨j.val, h.2⟩)
    else 0

/-- The normalized product tables in point order and in their fixed padded slots. -/
def productTablesCode (S : ProductJoinTables (Fin l) (Fin r) (F.K z) hX hY N) : List Bool :=
  coeffTablesCode F (fun p => paddedProductWindow F S (productPointEnum l r p))


/-- Reading a valid product coefficient recovers the original coefficient at the named point. -/
theorem productCoeffEntryS_enc (S : ProductJoinTables (Fin l) (Fin r) (F.K z) hX hY N)
    (eX : Fin hX) (eY : Fin hY) (x : JoinPoint (Fin l)) (y : JoinPoint (Fin r))
    (i j : Fin (x.size hX)) (a c : Fin (y.size hY)) (t : Fin N) :
    productCoeffEntryS F z (productTablesCode F S) (productShapeOf (l := l) (r := r) eX eY)
      x.codeIndex y.codeIndex N i.val a.val t.val j.val c.val =
      F.enc z (S (x, y) ((x.finIndex hX i, y.finIndex hY a), t)
        (x.finIndex hX j, y.finIndex hY c)) := by
  let k := (productPointEnum l r).symm (x, y)
  have hk : k.val = x.codeIndex * (r + 2) + y.codeIndex := by
    simp only [k, productPointEnum, productEnum_symm_val, JoinPoint.codeEquiv_symm_val]
  have hsizes : x.size hX * y.size hY ≤ (hX + hX) * (hY + hY) :=
    Nat.mul_le_mul (joinPoint_size_le x hX) (joinPoint_size_le y hY)
  let ii := finProdFinEquiv (i, a)
  let jj := finProdFinEquiv (j, c)
  let I := Fin.castLE hsizes ii
  let J := Fin.castLE hsizes jj
  have hi : I.val = i.val * y.size hY + a.val := by change a.val + _ * i.val = _; ac_rfl
  have hj : J.val = j.val * y.size hY + c.val := by change c.val + _ * j.val = _; ac_rfl
  unfold productCoeffEntryS productTablesCode
  simp only [productShapeOf, ProductJoinCodeShape.capacity, joinPointSizeS_eq]
  rw [← hk, ← hi, ← hj, coeffTableSlotS_enc F _ k, coeffWindowCode_entry F _ I t J,
    show productPointEnum l r k = (x, y) from (productPointEnum l r).apply_symm_apply (x, y)]
  have hvalid : I.val < x.size hX * y.size hY ∧ J.val < x.size hX * y.size hY := ⟨ii.isLt, jj.isLt⟩
  simp only [paddedProductWindow, Matrix.of_apply, dite_eq_left hvalid]
  change F.enc z (S (x, y) (productFactorEnum hX hY (x, y) ii, t)
    (productFactorEnum hX hY (x, y) jj)) = _
  rw [productFactorEnum_index, productFactorEnum_index]


/-- Select a row in the left copy, or in the base when there is no join. -/
def joinLeftCopy {ι : Type*} (p : JoinPoint ι) (i : Fin hX) : Fin (p.size hX) :=
  match p with
  | .base => i
  | .individual _ => i.castAdd hX
  | .simultaneous => i.castAdd hX

/-- Select a column in the right copy, or in the base when there is no join. -/
def joinRightCopy {ι : Type*} (p : JoinPoint ι) (j : Fin hX) : Fin (p.size hX) :=
  match p with
  | .base => j
  | .individual _ => Fin.natAdd hX j
  | .simultaneous => Fin.natAdd hX j

/-- A column of the left copy keeps its index. -/
@[simp] theorem joinLeftCopy_val {ι : Type*} (p : JoinPoint ι) (i : Fin hX) :
    (joinLeftCopy p i).val = i.val := by cases p <;> rfl

/-- A column of the right copy has the coded right-column index. -/
theorem joinRightCopy_val (p : JoinPoint (Fin l)) (j : Fin hX) :
    (joinRightCopy p j).val = productJoinRightColS hX p.codeIndex j.val := by
  cases p <;> simp [joinRightCopy, productJoinRightColS, JoinPoint.codeIndex] <;> omega

/-- At an individual join, the left copy is the first summand. -/
theorem joinLeftCopy_individual (p : Fin l) (i : Fin hX) :
    (JoinPoint.individual p).finIndex hX (joinLeftCopy (.individual p) i) = Sum.inl i :=
  finSumFinEquiv.symm_apply_apply (Sum.inl i)

/-- At an individual join, the right copy is the second summand. -/
theorem joinRightCopy_individual (p : Fin l) (i : Fin hX) :
    (JoinPoint.individual p).finIndex hX (joinRightCopy (.individual p) i) = Sum.inr i :=
  finSumFinEquiv.symm_apply_apply (Sum.inr i)

/-- At the simultaneous join, the left copy is the first summand. -/
theorem joinLeftCopy_simultaneous (i : Fin hX) :
    (JoinPoint.simultaneous (ι := Fin l)).finIndex hX (joinLeftCopy .simultaneous i) = Sum.inl i :=
  finSumFinEquiv.symm_apply_apply (Sum.inl i)

/-- At the simultaneous join, the right copy is the second summand. -/
theorem joinRightCopy_simultaneous (i : Fin hX) :
    (JoinPoint.simultaneous (ι := Fin l)).finIndex hX (joinRightCopy .simultaneous i) = Sum.inr i :=
  finSumFinEquiv.symm_apply_apply (Sum.inr i)


/-- The first-list source packer reads the base block or the upper-right join block. -/
theorem firstProductJoinWindowsS_entry
    (S : ProductJoinTables (Fin l) (Fin r) (F.K z) hX hY N) (eX : Fin hX) (eY : Fin hY)
    (x : JoinPoint (Fin l)) (y : JoinPoint (Fin r)) (b : ℕ)
    (p : JoinPoint (Fin l)) (i j : Fin hX) (t : Fin N) (u v : Fin (y.size hY)) :
    let d := productShapeOf (l := l) (r := r) eX eY
    let E : JoinSolveShape := ⟨l, hX, x.size hX, y.size hY, N, eX.val, b⟩
    joinWindowEntryS F z (firstProductJoinWindowsS F z (productTablesCode F S) d
      x.codeIndex y.codeIndex N b) E p.codeIndex i.val t.val j.val u.val v.val =
      F.enc z (S (p, y) ((p.finIndex hX (joinLeftCopy p i), y.finIndex hY u), t)
        (p.finIndex hX (joinRightCopy p j), y.finIndex hY v)) := by
  intro d E
  let win := fun p i t j u v => productCoeffEntryS F z (productTablesCode F S) d p y.codeIndex
    N i u t (productJoinRightColS hX p j) v
  have hShape : d.firstSolve x.codeIndex y.codeIndex N b = E := by
    simp only [d, E, productShapeOf, ProductJoinCodeShape.firstSolve, joinPointSizeS_eq]
  change joinWindowEntryS F z (writeJoinWindowsS F z (d.firstSolve x.codeIndex y.codeIndex N b) win)
    E p.codeIndex i.val t.val j.val u.val v.val = _
  rw [hShape]
  let k := (JoinPoint.codeEquiv l).symm p
  have hk : k.val = p.codeIndex := JoinPoint.codeEquiv_symm_val p
  have h := productCoeffEntryS_enc F S eX eY p y (joinLeftCopy p i) (joinRightCopy p j) u v t
  simp only [joinLeftCopy_val, joinRightCopy_val, ← hk] at h
  change win k.val i.val t.val j.val u.val v.val = _ at h
  have hlen : (win k.val i.val t.val j.val u.val v.val).length = F.w z :=
    (congrArg List.length h).trans (F.length_enc _ _)
  rw [← hk]
  exact (writeJoinWindowsS_read F z E win k i j t u v hlen).trans h


/-- A second-list packer reads the corresponding blocks at a selected first-factor entry. -/
theorem secondProductJoinWindowsS_entry
    (S : ProductJoinTables (Fin l) (Fin r) (F.K z) hX hY N) (eX : Fin hX) (eY : Fin hY)
    (x : JoinPoint (Fin l)) (y : JoinPoint (Fin r)) (b : ℕ) (i j : Fin (x.size hX))
    (p : JoinPoint (Fin r)) (a c : Fin hY) (t : Fin N) (u v : Fin 1) :
    let d := productShapeOf (l := l) (r := r) eX eY
    let E : JoinSolveShape := ⟨r, hY, y.size hY, 1, N, eY.val, b⟩
    joinWindowEntryS F z (secondProductJoinWindowsS F z (productTablesCode F S) d
      x.codeIndex y.codeIndex N b i.val j.val) E p.codeIndex a.val t.val c.val u.val v.val =
      F.enc z (S (x, p) ((x.finIndex hX i, p.finIndex hY (joinLeftCopy p a)), t)
        (x.finIndex hX j, p.finIndex hY (joinRightCopy p c))) := by
  intro d E
  let win := fun p a t c (_ _ : ℕ) => productCoeffEntryS F z (productTablesCode F S) d x.codeIndex p
    N i.val a t j.val (productJoinRightColS hY p c)
  have hShape : d.secondSolve y.codeIndex N b = E := by
    simp only [d, E, productShapeOf, ProductJoinCodeShape.secondSolve, joinPointSizeS_eq]
  change joinWindowEntryS F z (writeJoinWindowsS F z (d.secondSolve y.codeIndex N b) win)
    E p.codeIndex a.val t.val c.val u.val v.val = _
  rw [hShape]
  let k := (JoinPoint.codeEquiv r).symm p
  have hk : k.val = p.codeIndex := JoinPoint.codeEquiv_symm_val p
  have h := productCoeffEntryS_enc F S eX eY x p i j (joinLeftCopy p a) (joinRightCopy p c) t
  simp only [joinLeftCopy_val, joinRightCopy_val, ← hk] at h
  change win k.val a.val t.val c.val u.val v.val = _ at h
  have hlen : (win k.val a.val t.val c.val u.val v.val).length = F.w z :=
    (congrArg List.length h).trans (F.length_enc _ _)
  rw [← hk]
  exact (writeJoinWindowsS_read F z E win k a c t u v hlen).trans h


/-- Packing a point from its scalar entries gives the corresponding padded window. -/
theorem writeProductPointS_enc
    (S : ProductJoinTables (Fin l) (Fin r) (F.K z) hX hY N) (eX : Fin hX) (eY : Fin hY)
    (x : JoinPoint (Fin l)) (y : JoinPoint (Fin r)) (entry : ℕ → ℕ → ℕ → ℕ → ℕ → List Bool)
    (he : ∀ (i j : Fin (x.size hX)) (a c : Fin (y.size hY)) (t : Fin N),
      entry i.val a.val t.val j.val c.val =
        F.enc z (S (x, y) ((x.finIndex hX i, y.finIndex hY a), t)
          (x.finIndex hX j, y.finIndex hY c))) :
    writeProductPointS F z (productShapeOf (l := l) (r := r) eX eY) x.codeIndex
        y.codeIndex N entry =
      coeffWindowCode F (paddedProductWindow F S (x, y)) := by
  let R := (hX + hX) * (hY + hY)
  let m := x.size hX
  let n := y.size hY
  unfold writeProductPointS
  simp only [productShapeOf, ProductJoinCodeShape.capacity, joinPointSizeS_eq]
  conv_rhs => unfold coeffWindowCode congruenceMatrixCode FieldCode.matEnc
  refine List.flatMap_congr fun q hq => ?_
  let v : Fin ((R * N) * R) := ⟨q, List.mem_range.mp hq⟩
  let ij : Fin (R * N) × Fin R := finProdFinEquiv.symm v
  let dt : Fin R × Fin N := finProdFinEquiv.symm ij.1
  change fitTo (F.w z)
    (if dt.1.val < m * n ∧ ij.2.val < m * n then
      entry (dt.1.val / n) (dt.1.val % n) dt.2.val (ij.2.val / n) (ij.2.val % n)
      else F.zero z) = F.enc z (CanonFP.padRect _ ij.1.val ij.2.val)
  simp only [CanonFP.padRect, Matrix.submatrix_apply, Equiv.refl_apply]
  have hbounds : ij.1.val < (hX + hX) * (hY + hY) * N ∧
      ij.2.val < (hX + hX) * (hY + hY) := ⟨ij.1.isLt, ij.2.isLt⟩
  rw [dite_eq_left hbounds]
  change _ = F.enc z (paddedProductWindow F S (x, y) dt ij.2)
  unfold paddedProductWindow
  simp only [Matrix.of_apply]
  by_cases hh : dt.1.val < m * n ∧ ij.2.val < m * n
  · let ia : Fin m × Fin n := finProdFinEquiv.symm ⟨dt.1.val, hh.1⟩
    let jc : Fin m × Fin n := finProdFinEquiv.symm ⟨ij.2.val, hh.2⟩
    rw [ite_eq_left hh, dite_eq_left hh]
    have hi : finProdFinEquiv ia = ⟨dt.1.val, hh.1⟩ := finProdFinEquiv.apply_symm_apply _
    have hj : finProdFinEquiv jc = ⟨ij.2.val, hh.2⟩ := finProdFinEquiv.apply_symm_apply _
    rw [← hi, ← hj, productFactorEnum_index, productFactorEnum_index]
    have hEntry := he ia.1 jc.1 ia.2 jc.2 dt.2
    exact (congrArg (fitTo (F.w z)) hEntry).trans (fitTo_of_length (F.length_enc _ _))
  · rw [ite_eq_right hh, dite_eq_right hh, F.zero_eq, fitTo_of_length (F.length_enc _ _)]

/-- Packing the grid of point windows gives the mathematical product-state encoding. -/
theorem writeProductPointsS_enc
    (S : ProductJoinTables (Fin l) (Fin r) (F.K z) hX hY N) (eX : Fin hX) (eY : Fin hY)
    (point : ℕ → ℕ → List Bool)
    (he : ∀ (x : JoinPoint (Fin l)) (y : JoinPoint (Fin r)),
      point x.codeIndex y.codeIndex = coeffWindowCode F (paddedProductWindow F S (x, y))) :
    writeProductPointsS F z (productShapeOf (l := l) (r := r) eX eY) N point =
      productTablesCode F S := by
  unfold writeProductPointsS productTablesCode coeffTablesCode
  simp only [productShapeOf, ProductJoinCodeShape.points, ProductJoinCodeShape.capacity]
  refine List.flatMap_congr fun t ht => ?_
  have hb := List.mem_range.mp ht
  rw [dite_eq_left hb]
  let v : Fin ((l + 2) * (r + 2)) := ⟨t, hb⟩
  let p := productPointEnum l r v
  let ij := finProdFinEquiv.symm v
  have hx : p.1.codeIndex = ij.1.val := by
    change (JoinPoint.codeEquiv l ij.1).codeIndex = _
    rw [← JoinPoint.codeEquiv_symm_val, Equiv.symm_apply_apply]
  have hy : p.2.codeIndex = ij.2.val := by
    change (JoinPoint.codeEquiv r ij.2).codeIndex = _
    rw [← JoinPoint.codeEquiv_symm_val, Equiv.symm_apply_apply]
  change fitTo _ (point ij.1.val ij.2.val) = coeffWindowCode F (paddedProductWindow F S p)
  rw [← hx, ← hy, he p.1 p.2]
  exact fitTo_of_length (coeffWindowCode_length F _)


/-- Slot zero contains the point where both tuples are at their bases. -/
theorem productTablesCode_base (S : ProductJoinTables (Fin l) (Fin r) (F.K z) hX hY N) :
    coeffTableSlotS F z (productTablesCode F S) ((hX + hX) * (hY + hY))
      ((hX + hX) * (hY + hY)) N 0 =
      coeffWindowCode F (paddedProductWindow F S (.base, .base)) := by
  let k := (productPointEnum l r).symm (JoinPoint.base, JoinPoint.base)
  have hk : k.val = 0 := by
    simp only [k, productPointEnum, productEnum_symm_val, JoinPoint.codeEquiv_symm_val,
      JoinPoint.codeIndex, zero_mul, zero_add]
  unfold productTablesCode
  rw [← hk, coeffTableSlotS_enc F _ k,
    show productPointEnum l r k = (.base, .base) from (productPointEnum l r).apply_symm_apply _]

/-- Padding preserves the existence of a nonzero coefficient at a given degree. -/
theorem paddedProductWindow_nonzero
    (S : ProductJoinTables (Fin l) (Fin r) (F.K z) hX hY N)
    (p : JoinPoint (Fin l) × JoinPoint (Fin r)) (t : Fin N)
    (h : ∃ i j, S p (i, t) j ≠ 0) :
    ∃ i j, paddedProductWindow F S p (i, t) j ≠ 0 := by
  obtain ⟨i, j, h⟩ := h
  let E := productFactorEnum hX hY p
  have hle := Nat.mul_le_mul (joinPoint_size_le p.1 hX) (joinPoint_size_le p.2 hY)
  let a := E.symm i
  let c := E.symm j
  refine ⟨Fin.castLE hle a, Fin.castLE hle c, ?_⟩
  unfold paddedProductWindow
  rw [Matrix.of_apply]
  have hvalid : (Fin.castLE hle a, t).1.val < p.1.size hX * p.2.size hY ∧
      (Fin.castLE hle c).val < p.1.size hX * p.2.size hY := ⟨a.isLt, c.isLt⟩
  rw [dite_eq_left hvalid]
  change S p (E a, t) (E c) ≠ 0
  rwa [show E a = i from E.apply_symm_apply _, show E c = j from E.apply_symm_apply _]

/-- Padding preserves an entirely zero coefficient slice. -/
theorem paddedProductWindow_zero_at
    (S : ProductJoinTables (Fin l) (Fin r) (F.K z) hX hY N)
    (p : JoinPoint (Fin l) × JoinPoint (Fin r)) (t : Fin N)
    (h : ∀ i j, S p (i, t) j = 0) :
    ∀ i j, paddedProductWindow F S p (i, t) j = 0 := by
  intro i j
  unfold paddedProductWindow
  rw [Matrix.of_apply]
  split_ifs
  · exact h _ _
  · rfl

end Counting.FixedJoin
