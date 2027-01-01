module

public import SchubertCounting.SkewFields.Pencil
public import SchubertCounting.SkewFields.Closure
public import SchubertCounting.SkewFields.Deletion

/-! # The rank of an affine pencil over the free skew field

The affine rank formula: for an affine pencil `A = B₀ + ∑ᵢ Bᵢ Uᵢ` with coefficient matrices
over `k`, the nullity of `A` over `k((F))` is the maximum over subspaces `L ⊆ kⁿ` of
`dim L - dim ∑ⱼ Bⱼ L` (`SkewFields.isGreatest_rightNullity_series`), for every choice of costs. The
same holds over the rational closure (`SkewFields.isGreatest_rightNullity_closure`), in particular
over `𝔻`. The maximum is attained at the span `L` of the coefficient vectors of
kernel columns: the kernel lies in `L 𝒩` (`SkewFields.mem_spanCol_of_coeffVec`), applying `J_{Uᵢ}`
to `A f = 0` gives `A J f = -Bᵢ f(ε)` (`SkewFields.delCol_mulVec`), and the constant term gives
`B₀ L ⊆ ∑ᵢ Bᵢ L` (`SkewFields.coeffVec_mulVec`).
-/

@[expose] public section

namespace SkewFields

open Module MulOpposite

variable {k ι : Type*} [Field k] [LinearOrder ι] [WellFoundedLT ι] {a : ι → ℤ}

section Letters

/-- The free group coordinate of the series field at costs `a`. -/
def costProj (a : ι → ℤ) : FreeProj ι (CostGroup ι a) := FreeProj.self CostGroup.toFreeGroup

/-- The group element of the letter `Uᵢ`. -/
def costLetter (a : ι → ℤ) (i : ι) : CostGroup ι a := CostGroup.ofFreeGroup a (FreeGroup.of i)

omit [LinearOrder ι] [WellFoundedLT ι] in
/-- The letter `(i, true)` of the free group coordinate is `Uᵢ`. -/
theorem costProj_letter (i : ι) : (costProj a).letter (i, true) = costLetter a i := rfl

omit [LinearOrder ι] [WellFoundedLT ι] in
/-- The free group coordinate at costs `a` is trivial only at the identity. -/
theorem costProj_π_eq_one {g : CostGroup ι a} : (costProj a).π g = 1 ↔ g = 1 :=
  MulEquiv.map_eq_one_iff CostGroup.toFreeGroup

/-- The variable `Uᵢ` of the series field is the series of the group element `Uᵢ`. -/
theorem U_eq_of (i : ι) : SeriesField.U (k := k) a i = MNSeries.of (costLetter a i) := rfl

/-- Coefficients of a finite sum of series are the sums of the coefficients. -/
theorem coeff_finsetSum {α : Type*} (s : Finset α) (f : α → SeriesField k ι a)
    (g : CostGroup ι a) : (∑ x ∈ s, f x).coeff g = ∑ x ∈ s, (f x).coeff g :=
  map_sum (MNSeries.coeffHom g) f s

/-- Multiplication by a constant `c` multiplies every coefficient by `c`. -/
theorem coeff_algebraMap_mul (c : k) (f : SeriesField k ι a) (g : CostGroup ι a) :
    (algebraMap k (SeriesField k ι a) c * f).coeff g = c * f.coeff g := by
  rw [MNSeries.algebraMap_apply, MNSeries.coeff_single_mul, inv_one, one_mul]

/-- The restriction of a series to the identity of the free group is its constant term. -/
theorem restrictFree_one (f : SeriesField k ι a) :
    restrictFree (costProj a) 1 f = algebraMap k _ (f.coeff 1) := by
  ext g
  rw [coeff_restrictFree, MNSeries.algebraMap_apply, MNSeries.coeff_single]
  by_cases h : g = 1
  · rw [ite_eq_left (costProj_π_eq_one.mpr h), ite_eq_left h, h]
  · rw [ite_eq_right (mt costProj_π_eq_one.mp h), ite_eq_right h]

/-- The deletion operator `J_{Uᵢ}` as an additive map. -/
noncomputable def delU (a : ι → ℤ) (i : ι) : SeriesField k ι a →+ SeriesField k ι a where
  toFun := deleteLast (costProj a) (i, true)
  map_zero' := by ext g; simp [coeff_deleteLast]
  map_add' f h := by
    ext g
    simp only [coeff_deleteLast, MNSeries.coeff_add]
    split_ifs <;> simp

/-- The coefficients of `J_{Uᵢ} f`: zero at elements ending in `Uᵢ⁻¹`, and `f(g Uᵢ)` otherwise. -/
theorem coeff_delU (i : ι) (f : SeriesField k ι a) (g : CostGroup ι a) :
    (delU a i f).coeff g = if EndsIn (costProj a) g (letterInv (i, true)) then 0
      else f.coeff (g * costLetter a i) := rfl

/-- `J_{Uᵢ}` commutes with multiplication by constants. -/
theorem delU_algebraMap_mul (i : ι) (c : k) (f : SeriesField k ι a) :
    delU a i (algebraMap k _ c * f) = algebraMap k _ c * delU a i f := by
  ext g
  rw [coeff_algebraMap_mul, coeff_delU, coeff_delU, coeff_algebraMap_mul]
  split_ifs <;> simp

/-- The deletion identity for a generator: `J_{Uᵢ}(Uⱼ f) = Uⱼ J_{Uᵢ} f + 1_{i = j} f(ε)`. -/
theorem delU_U_mul (i j : ι) (f : SeriesField k ι a) :
    delU a i (SeriesField.U a j * f) =
      SeriesField.U a j * delU a i f + if j = i then algebraMap k _ (f.coeff 1) else 0 := by
  have h := deleteLast_letter_mul (costProj a) (i, true) (j, true) f
  have hn : (j, true) ≠ letterInv (i, true) := by simp [letterInv]
  rw [ite_eq_right hn, sub_zero, restrictFree_one] at h
  simp only [Prod.mk.injEq, and_true] at h
  change deleteLast (costProj a) (i, true) (MNSeries.of ((costProj a).letter (j, true)) * f) =
    MNSeries.of ((costProj a).letter (j, true)) * deleteLast (costProj a) (i, true) f + _
  rw [← h, add_sub_cancel]

end Letters

section Columns

variable [Fintype ι] {m n : Type*} [Fintype m] [Fintype n]

/-- The coefficient vector of a column at a group element. -/
def coeffVec (f : n → SeriesField k ι a) (g : CostGroup ι a) : n → k := fun y => (f y).coeff g

/-- `J_{Uᵢ}` applied to a column entry by entry. -/
noncomputable def delCol (i : ι) (f : n → SeriesField k ι a) : n → SeriesField k ι a :=
  fun y => delU a i (f y)

omit [Fintype ι] [Fintype m] [Fintype n] in
/-- The coefficient vectors of `J_{Uᵢ}` applied to a column, by the coefficient formula of `J_{Uᵢ}`.
-/
theorem coeffVec_delCol (i : ι) (f : n → SeriesField k ι a) (g : CostGroup ι a) :
    coeffVec (delCol i f) g = if EndsIn (costProj a) g (letterInv (i, true)) then 0
      else coeffVec f (g * costLetter a i) := by
  ext y
  simp only [coeffVec, delCol, coeff_delU]
  split_ifs <;> rfl

omit [Fintype m] in
/-- The coefficients of `A f`: `(A f)(g) = B₀ f(g) + ∑ᵢ Bᵢ f(Uᵢ⁻¹ g)`. -/
theorem coeffVec_mulVec (B : Option ι → Matrix m n k) (f : n → SeriesField k ι a)
    (g : CostGroup ι a) :
    coeffVec ((evalPencil B (SeriesField.U a)).mulVec f) g =
      (B none).mulVec (coeffVec f g) +
        ∑ i, (B (some i)).mulVec (coeffVec f ((costLetter a i)⁻¹ * g)) := by
  ext x
  simp only [coeffVec, Matrix.mulVec, dotProduct, evalPencil, Matrix.of_apply, add_mul,
    Finset.sum_mul, mul_assoc, coeff_finsetSum, MNSeries.coeff_add, coeff_algebraMap_mul,
    U_eq_of, MNSeries.coeff_of_mul, Finset.sum_add_distrib, Pi.add_apply, Finset.sum_apply]
  rw [Finset.sum_comm]

omit [Fintype m] in
/-- `J_{Uᵢ}` applied to `A f`: `J (A f) = A (J f) + Bᵢ f(ε)`. -/
theorem delCol_mulVec (B : Option ι → Matrix m n k) (i : ι) (f : n → SeriesField k ι a) :
    delCol i ((evalPencil B (SeriesField.U a)).mulVec f) =
      (evalPencil B (SeriesField.U a)).mulVec (delCol i f) +
        constCol ((B (some i)).mulVec (coeffVec f 1)) := by
  ext x
  simp only [delCol, Matrix.mulVec, dotProduct, evalPencil, Matrix.of_apply, map_sum, add_mul,
    Finset.sum_mul, mul_assoc, map_add, delU_algebraMap_mul, delU_U_mul, mul_add,
    Finset.sum_add_distrib, Pi.add_apply, constCol, coeffVec, map_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  abel_nf

omit [Fintype ι] [Fintype m] in
/-- The right kernel of a matrix is closed under right multiplication of columns by a series. -/
theorem mem_rightKer_mul {A : Matrix m n (SeriesField k ι a)} {f : n → SeriesField k ι a}
    (hf : f ∈ rightKer A) (h : SeriesField k ι a) : (fun y => f y * h) ∈ rightKer A :=
  (rightKer A).smul_mem (op h) hf

/-- The span `L` of the coefficient vectors at `ε` of the kernel columns of the pencil. -/
noncomputable def kerSpace (B : Option ι → Matrix m n k) : Submodule k (n → k) :=
  Submodule.span k {v | ∃ f ∈ rightKer (evalPencil B (SeriesField.U (k := k) a)),
    coeffVec f 1 = v}

omit [Fintype m] in
/-- Every coefficient vector of a kernel column lies in `L`: move it to `ε` by a right factor. -/
theorem coeffVec_mem_kerSpace (B : Option ι → Matrix m n k) {f : n → SeriesField k ι a}
    (hf : f ∈ rightKer (evalPencil B (SeriesField.U a))) (g : CostGroup ι a) :
    coeffVec f g ∈ kerSpace (a := a) B := by
  refine Submodule.subset_span ⟨_, mem_rightKer_mul hf (MNSeries.of g⁻¹), ?_⟩
  ext y
  show (f y * MNSeries.of g⁻¹).coeff 1 = (f y).coeff g
  rw [MNSeries.coeff_mul_of, one_mul, inv_inv]

omit [Fintype ι] [Fintype m] in
/-- A column all of whose coefficient vectors lie in `L` belongs to `L 𝒩`. -/
theorem mem_spanCol_of_coeffVec (L : Submodule k (n → k)) (f : n → SeriesField k ι a)
    (hf : ∀ g, coeffVec f g ∈ L) : f ∈ spanCol L := by
  classical
  obtain ⟨p, hp⟩ := L.subtype.exists_leftInverse_of_injective L.ker_subtype
  let b := Module.finBasis k L
  let c : Fin (finrank k L) → (n → k) →ₗ[k] k := fun j => (b.coord j).comp p
  let γ : Fin (finrank k L) → SeriesField k ι a := fun j =>
    ∑ y, f y * algebraMap k _ (c j (Pi.single y 1))
  have key : f = ∑ j, op (γ j) • constCol (b j : n → k) := by
    ext x : 1
    refine MNSeries.ext (funext fun g => ?_)
    have hv : ∀ j, c j (coeffVec f g) = ∑ y, (f y).coeff g * c j (Pi.single y 1) := fun j => by
      conv_lhs => rw [LinearMap.pi_apply_eq_sum_univ (c j) (coeffVec f g)]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [smul_eq_mul]
      congr 2
      ext z
      simp [Pi.single_apply, eq_comm]
    have hp' : p (coeffVec f g) = ⟨coeffVec f g, hf g⟩ :=
      LinearMap.congr_fun hp ⟨coeffVec f g, hf g⟩
    have hsum := congrArg (fun z : L => (z : n → k) x) (b.sum_repr (p (coeffVec f g)))
    simp only [hp', Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at hsum
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul_unop, unop_op, constCol,
      coeff_algebraMap_mul, coeff_finsetSum, γ]
    rw [show (f x).coeff g = coeffVec f g x from rfl, ← hsum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm]
    congr 1
    rw [← Module.Basis.coord_apply]
    rw [← hp']
    change c j (coeffVec f g) = _
    rw [hv j]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [MNSeries.algebraMap_apply, MNSeries.coeff_mul_single, inv_one, mul_one]
  rw [key]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (constCol_mem_spanCol (b j).2)

end Columns

section Formula

variable [Fintype ι] {m n : Type*} [Fintype m] [Fintype n]

/-- The constant columns whose image lies in a given right subspace. -/
def colPreimage {E : Type*} [DivisionRing E] [Algebra k E] (M : Submodule Eᵐᵒᵖ (m → E)) :
    Submodule k (m → k) where
  carrier := {w | (constCol w : m → E) ∈ M}
  add_mem' {v w} hv hw := by
    change (constCol (v + w) : m → E) ∈ M
    rw [constCol_add]
    exact M.add_mem hv hw
  zero_mem' := by
    change (constCol 0 : m → E) ∈ M
    rw [constCol_zero]
    exact M.zero_mem
  smul_mem' c v hv := by
    change (constCol (c • v) : m → E) ∈ M
    rw [constCol_smul]
    exact M.smul_mem _ hv

omit [Fintype m] in
/-- The kernel of the pencil lies in the column span of the space `L` of coefficient vectors. -/
theorem rightKer_le_spanCol_kerSpace (B : Option ι → Matrix m n k) :
    rightKer (evalPencil B (SeriesField.U (k := k) a)) ≤ spanCol (kerSpace (a := a) B) :=
  fun f hf => mem_spanCol_of_coeffVec _ f (coeffVec_mem_kerSpace B hf)

omit [Fintype m] in
/-- `J_{Uᵢ}` maps kernel columns of the pencil into the column span of `L`. -/
theorem delCol_mem_spanCol (B : Option ι → Matrix m n k) {f : n → SeriesField k ι a}
    (hf : f ∈ rightKer (evalPencil B (SeriesField.U a))) (i : ι) :
    delCol i f ∈ spanCol (kerSpace (a := a) B) := by
  refine mem_spanCol_of_coeffVec _ _ fun g => ?_
  rw [coeffVec_delCol]
  split_ifs
  · exact Submodule.zero_mem _
  · exact coeffVec_mem_kerSpace B hf _

omit [Fintype m] in
/-- `A (L 𝒩)` contains `(∑ⱼ Bⱼ L) 𝒩` for the span `L` of the kernel coefficient vectors. -/
theorem spanCol_pencilImage_le (B : Option ι → Matrix m n k) :
    spanCol (pencilImage B (kerSpace (a := a) B)) ≤
      (spanCol (kerSpace (a := a) B)).map
        (mulVecRight (evalPencil B (SeriesField.U (k := k) a))) := by
  generalize hM : (spanCol (kerSpace (a := a) B)).map
    (mulVecRight (evalPencil B (SeriesField.U (k := k) a))) = M
  have hsome : ∀ i, kerSpace (a := a) B ≤ (colPreimage M).comap (B (some i)).mulVecLin := by
    intro i
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨f, hf, rfl⟩
    have h := delCol_mulVec B i f
    rw [mem_rightKer.mp hf] at h
    have h0 : delCol i (0 : m → SeriesField k ι a) = 0 := by
      ext y : 1
      exact map_zero (delU a i)
    rw [h0] at h
    have hc : (constCol ((B (some i)).mulVec (coeffVec f 1)) : m → SeriesField k ι a) =
        -(evalPencil B (SeriesField.U a)).mulVec (delCol i f) := by
      rw [eq_neg_iff_add_eq_zero, add_comm, ← h]
    show (constCol ((B (some i)).mulVec (coeffVec f 1)) : m → SeriesField k ι a) ∈ M
    rw [hc]
    rw [← hM]
    exact Submodule.neg_mem _ ⟨_, delCol_mem_spanCol B hf i, rfl⟩
  have hnone : kerSpace (a := a) B ≤ (colPreimage M).comap (B none).mulVecLin := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨f, hf, rfl⟩
    have h := coeffVec_mulVec B f 1
    rw [mem_rightKer.mp hf] at h
    have h0 : coeffVec (0 : m → SeriesField k ι a) 1 = 0 := rfl
    rw [h0] at h
    have hc : (B none).mulVec (coeffVec f 1) =
        -∑ i, (B (some i)).mulVec (coeffVec f ((costLetter a i)⁻¹ * 1)) := by
      rw [eq_neg_iff_add_eq_zero, ← h]
    show (B none).mulVecLin (coeffVec f 1) ∈ colPreimage M
    rw [Matrix.mulVecLin_apply, hc]
    apply Submodule.neg_mem
    apply Submodule.sum_mem
    intro i _
    have := hsome i (coeffVec_mem_kerSpace B hf ((costLetter a i)⁻¹ * 1))
    rwa [Submodule.mem_comap, Matrix.mulVecLin_apply] at this
  have hle : pencilImage B (kerSpace (a := a) B) ≤ colPreimage M :=
    iSup_le fun j => Submodule.map_le_iff_le_comap.mpr (by
      cases j with
      | none => exact hnone
      | some i => exact hsome i)
  rw [spanCol, Submodule.span_le]
  rintro _ ⟨w, hw, rfl⟩
  exact hle hw

/-- The affine rank formula over `k((F))` at costs `a`: the nullity of `A = B₀ + ∑ᵢ Bᵢ Uᵢ` is the
maximum of `dim L - dim ∑ⱼ Bⱼ L` over subspaces `L ⊆ kⁿ`. -/
theorem isGreatest_rightNullity_series (B : Option ι → Matrix m n k) :
    IsGreatest {d : ℤ | ∃ L : Submodule k (n → k), d = finrank k L - finrank k (pencilImage B L)}
      (rightNullity (evalPencil B (SeriesField.U (k := k) a))) :=
  ⟨⟨kerSpace (a := a) B, rightNullity_evalPencil_eq B _ _ (rightKer_le_spanCol_kerSpace B)
      (spanCol_pencilImage_le B)⟩,
    by rintro _ ⟨L, rfl⟩; exact le_rightNullity_evalPencil B _ L⟩

omit [Fintype ι] [Fintype m] [Fintype n] in
/-- Constants lie in the rational closure. -/
theorem algebraMap_mem_rationalClosure (c : k) :
    algebraMap k (SeriesField k ι a) c ∈ rationalClosure k ι a :=
  Subfield.subset_closure (Or.inl ⟨c, rfl⟩)

omit [Fintype ι] [Fintype m] [Fintype n] in
/-- The variables `Uᵢ` lie in the rational closure. -/
theorem U_mem_rationalClosure (i : ι) : SeriesField.U (k := k) a i ∈ rationalClosure k ι a :=
  Subfield.subset_closure (Or.inr ⟨i, rfl⟩)

/-- The rational closure is a `k`-algebra. -/
noncomputable instance : Algebra k (rationalClosure k ι a) :=
  RingHom.toAlgebra' ((algebraMap k (SeriesField k ι a)).codRestrict _
    algebraMap_mem_rationalClosure) fun c x => Subtype.ext (Algebra.commutes c x.1)

/-- The letter `Uᵢ` in the rational closure. -/
noncomputable def closureU (a : ι → ℤ) (i : ι) : rationalClosure k ι a :=
  ⟨SeriesField.U a i, U_mem_rationalClosure i⟩

omit [Fintype m] [Fintype n] in
/-- The pencil evaluated at the letters of the rational closure maps to the pencil evaluated at the
variables of the series field. -/
theorem evalPencil_closureU_map (B : Option ι → Matrix m n k) :
    (evalPencil B (closureU (k := k) a)).map ((↑) : rationalClosure k ι a → SeriesField k ι a) =
      evalPencil B (SeriesField.U a) := by
  refine Matrix.ext fun x y => ?_
  change (rationalClosure k ι a).subtype (_ + _) = _
  rw [map_add, map_sum]
  simp only [map_mul]
  rfl

/-- The affine rank formula over the rational closure at costs `a` (over `𝔻` for `a = 0`). -/
theorem isGreatest_rightNullity_closure (B : Option ι → Matrix m n k) :
    IsGreatest {d : ℤ | ∃ L : Submodule k (n → k), d = finrank k L - finrank k (pencilImage B L)}
      (rightNullity (evalPencil B (closureU (k := k) a))) := by
  rw [← rightNullity_map_subtype (rationalClosure k ι a), evalPencil_closureU_map]
  exact isGreatest_rightNullity_series B

end Formula

end SkewFields
