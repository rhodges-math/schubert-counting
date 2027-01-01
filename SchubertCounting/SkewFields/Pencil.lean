module

public import SchubertCounting.SkewFields.RightRank
public import Mathlib.Algebra.Algebra.Basic

/-! # Affine pencils and constant subspaces

An affine pencil `A = B₀ + ∑ᵢ Bᵢ Uᵢ` has constant coefficient matrices `B j` over a
field `k`,
indexed by `j : Option ι` (`none` for `B₀`). It is evaluated at letters `X : ι → E` in any division
ring `E` that is a `k`-algebra (`SkewFields.evalPencil`). For a subspace `L ⊆ kⁿ` let `L E` be the
right span of `L` in `Eⁿ` (`SkewFields.spanCol`) and `∑ⱼ Bⱼ L` the image subspace
(`SkewFields.pencilImage`). Then `dim (L E) = dim L` (`SkewFields.finrank_spanCol`), the pencil
maps `L E` into `(∑ⱼ Bⱼ L) E`, and so the nullity of `A` is at least `dim L - dim ∑ⱼ Bⱼ L`
(`SkewFields.le_rightNullity_evalPencil`): the upper bound for the rank in the affine rank
formula.
Equality holds when the kernel lies in `L E` and `A (L E)` is all of `(∑ⱼ Bⱼ L) E`
(`SkewFields.rightNullity_evalPencil_eq`).
-/

@[expose] public section

namespace SkewFields

open Module MulOpposite

/-- Linear independence over a field `k` gives right linear independence over `kᵐᵒᵖ`. -/
theorem linearIndependent_op_of_field {k : Type*} [Field k] {m ι : Type*} [Fintype ι]
    {v : ι → m → k} (hv : LinearIndependent k v) : LinearIndependent kᵐᵒᵖ v := by
  rw [Fintype.linearIndependent_iff] at hv ⊢
  intro g hg i
  have h := hv (fun j => unop (g j)) (by
    rw [← hg]
    refine Finset.sum_congr rfl fun j _ => ?_
    ext x
    simp [smul_eq_mul_unop, mul_comm])
  simpa using congrArg op (h i)

variable {k E : Type*} [Field k] [DivisionRing E] [Algebra k E]
  {ι m n : Type*} [Fintype ι] [Fintype m] [Fintype n]

/-- Constant columns: a column over `k` viewed in `Eⁿ`. -/
def constCol (v : n → k) : n → E := fun y => algebraMap k E (v y)

omit [Fintype ι] [Fintype m] [Fintype n] in
/-- Constant columns are additive. -/
theorem constCol_add (v w : n → k) : (constCol (v + w) : n → E) = constCol v + constCol w := by
  ext y; simp [constCol]

omit [Fintype ι] [Fintype m] [Fintype n] in
/-- Constant columns commute with scalars, acting on the right through `E`. -/
theorem constCol_smul (c : k) (v : n → k) :
    (constCol (c • v) : n → E) = op (algebraMap k E c) • constCol v := by
  ext y
  simp [constCol, smul_eq_mul_unop, mul_comm c]

omit [Fintype ι] [Fintype m] [Fintype n] in
/-- The constant column of zero is zero. -/
theorem constCol_zero : (constCol (0 : n → k) : n → E) = 0 := by
  ext y; simp [constCol]

/-- The right span `L E` of a subspace `L ⊆ kⁿ`. -/
def spanCol (L : Submodule k (n → k)) : Submodule Eᵐᵒᵖ (n → E) :=
  Submodule.span Eᵐᵒᵖ (constCol '' (L : Set (n → k)))

omit [Fintype ι] [Fintype m] [Fintype n] in
/-- The constant column of a vector in the span of `s` lies in the right span of the constant
columns of `s`. -/
theorem constCol_mem_span {s : Set (n → k)} {w : n → k} (hw : w ∈ Submodule.span k s) :
    (constCol w : n → E) ∈ Submodule.span Eᵐᵒᵖ (constCol '' s) := by
  induction hw using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => rw [constCol_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [constCol_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [constCol_smul]; exact Submodule.smul_mem _ _ hx

omit [Fintype ι] [Fintype m] [Fintype n] in
/-- The constant column of a vector of `L` lies in `L E`. -/
theorem constCol_mem_spanCol {L : Submodule k (n → k)} {w : n → k} (hw : w ∈ L) :
    (constCol w : n → E) ∈ spanCol L :=
  Submodule.subset_span ⟨w, hw, rfl⟩

omit [Fintype ι] [Fintype m] [Fintype n] in
/-- Constant columns independent over `k` stay right independent over `E`. -/
theorem linearIndependent_constCol {κ : Type*} [Fintype κ] {v : κ → n → k}
    (hv : LinearIndependent k v) :
    LinearIndependent Eᵐᵒᵖ (fun j => (constCol (v j) : n → E)) :=
  linearIndependent_map_of_smul_eq (algebraMap k E) Algebra.smul_def
    (linearIndependent_op_of_field hv)

/-- The right span of a subspace has the same dimension. -/
theorem finrank_spanCol (L : Submodule k (n → k)) :
    finrank Eᵐᵒᵖ (spanCol (E := E) L) = finrank k L := by
  let b := Module.finBasis k L
  have hli : LinearIndependent k (fun j => (b j : n → k)) :=
    b.linearIndependent.map' L.subtype (Submodule.ker_subtype _)
  have heq : spanCol (E := E) L =
      Submodule.span Eᵐᵒᵖ (Set.range fun j => (constCol (b j : n → k) : n → E)) := by
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨w, hw, rfl⟩
      have hw' : w ∈ Submodule.span k (Set.range fun j => (b j : n → k)) := by
        have h2 := Submodule.mem_map_of_mem (f := L.subtype) (b.mem_span ⟨w, hw⟩)
        rw [Submodule.map_span, ← Set.range_comp] at h2
        exact h2
      have := constCol_mem_span (E := E) hw'
      rwa [← Set.range_comp] at this
    · exact Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨_, (b j).2, rfl⟩)
  rw [heq, finrank_span_eq_card (linearIndependent_constCol hli), Fintype.card_fin]

/-- The pencil `B₀ + ∑ᵢ Bᵢ Xᵢ`, evaluated at letters in `E`. -/
def evalPencil (B : Option ι → Matrix m n k) (X : ι → E) : Matrix m n E :=
  Matrix.of fun x y => algebraMap k E (B none x y) + ∑ i, algebraMap k E (B (some i) x y) * X i

/-- The image subspace `∑ⱼ Bⱼ L`. -/
def pencilImage (B : Option ι → Matrix m n k) (L : Submodule k (n → k)) : Submodule k (m → k) :=
  ⨆ j, L.map (B j).mulVecLin

omit [Fintype m] in
/-- The pencil applied to a constant column: `B₀ w + ∑ᵢ (B_i w) Xᵢ`. -/
theorem mulVec_constCol (B : Option ι → Matrix m n k) (X : ι → E) (w : n → k) :
    (evalPencil B X).mulVec (constCol w) =
      constCol ((B none).mulVec w) + ∑ i, op (X i) • constCol ((B (some i)).mulVec w) := by
  ext x
  simp only [Matrix.mulVec, dotProduct, evalPencil, Matrix.of_apply, constCol, Pi.add_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul_unop, unop_op, map_sum, map_mul, add_mul,
    Finset.sum_add_distrib, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y _ => ?_
  rw [mul_assoc, mul_assoc, Algebra.commutes (w y) (X i)]

omit [Fintype m] in
/-- The pencil maps `L E` into `(∑ⱼ Bⱼ L) E`. -/
theorem map_spanCol_le (B : Option ι → Matrix m n k) (X : ι → E) (L : Submodule k (n → k)) :
    (spanCol L).map (mulVecRight (evalPencil B X)) ≤ spanCol (pencilImage B L) := by
  rw [spanCol, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
  have hmem : ∀ j, (constCol ((B j).mulVec w) : m → E) ∈ spanCol (pencilImage B L) := fun j =>
    constCol_mem_spanCol (Submodule.mem_iSup_of_mem j ⟨w, hw, rfl⟩)
  rw [SetLike.mem_coe, mulVecRight_apply, mulVec_constCol]
  exact Submodule.add_mem _ (hmem none)
    (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hmem (some i)))

/-- The upper bound of the affine rank formula: the nullity is at least `dim L - dim ∑ⱼ Bⱼ L`. -/
theorem le_rightNullity_evalPencil (B : Option ι → Matrix m n k) (X : ι → E)
    (L : Submodule k (n → k)) :
    (finrank k L : ℤ) - finrank k (pencilImage B L) ≤ rightNullity (evalPencil B X) := by
  set A := evalPencil B X
  set N := spanCol (E := E) L
  set φ := (mulVecRight A).domRestrict N
  have h1 := LinearMap.finrank_range_add_finrank_ker φ
  have h2 : finrank Eᵐᵒᵖ (LinearMap.range φ) ≤ finrank k (pencilImage B L) := by
    rw [← finrank_spanCol (E := E) (pencilImage B L), LinearMap.range_domRestrict]
    exact Submodule.finrank_mono (map_spanCol_le B X L)
  have h3 : finrank Eᵐᵒᵖ (LinearMap.ker φ) ≤ rightNullity A := by
    let g : LinearMap.ker φ →ₗ[Eᵐᵒᵖ] rightKer A :=
      (N.subtype.comp (LinearMap.ker φ).subtype).codRestrict (rightKer A) fun x => by
        have := x.2
        rw [LinearMap.mem_ker, LinearMap.domRestrict_apply] at this
        exact this
    refine LinearMap.finrank_le_finrank_of_injective (f := g) fun x y h => ?_
    have := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext this)
  have h4 : finrank Eᵐᵒᵖ N = finrank k L := finrank_spanCol L
  omega

/-- The equality case: if the kernel lies in `L E` and `A (L E)` contains `(∑ⱼ Bⱼ L) E`, the nullity
is `dim L - dim ∑ⱼ Bⱼ L`. -/
theorem rightNullity_evalPencil_eq (B : Option ι → Matrix m n k) (X : ι → E)
    (L : Submodule k (n → k)) (hker : rightKer (evalPencil B X) ≤ spanCol L)
    (himg : spanCol (pencilImage B L) ≤ (spanCol L).map (mulVecRight (evalPencil B X))) :
    (rightNullity (evalPencil B X) : ℤ) = finrank k L - finrank k (pencilImage B L) := by
  set A := evalPencil B X
  set N := spanCol (E := E) L
  set φ := (mulVecRight A).domRestrict N
  have h1 := LinearMap.finrank_range_add_finrank_ker φ
  have h2 : finrank Eᵐᵒᵖ (LinearMap.range φ) = finrank k (pencilImage B L) := by
    rw [← finrank_spanCol (E := E) (pencilImage B L), LinearMap.range_domRestrict,
      le_antisymm (map_spanCol_le B X L) himg]
  have h3 : rightNullity A ≤ finrank Eᵐᵒᵖ (LinearMap.ker φ) := by
    let g : rightKer A →ₗ[Eᵐᵒᵖ] LinearMap.ker φ :=
      ((rightKer A).subtype.codRestrict N fun x => hker x.2).codRestrict (LinearMap.ker φ)
        fun x => by
          rw [LinearMap.mem_ker, LinearMap.domRestrict_apply]
          exact x.2
    refine LinearMap.finrank_le_finrank_of_injective (f := g) fun x y h => ?_
    have := congrArg (fun z : LinearMap.ker φ => ((z : N) : n → E)) h
    exact Subtype.ext this
  have h4 : finrank Eᵐᵒᵖ N = finrank k L := finrank_spanCol L
  have h5 : (finrank k L : ℤ) - finrank k (pencilImage B L) ≤ rightNullity A :=
    le_rightNullity_evalPencil B X L
  omega

end SkewFields
