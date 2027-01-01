module

public import SchubertCounting.Paper.CountingCyclicTextDivision
public import Mathlib.Algebra.Central.Defs
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.RingTheory.TensorProduct.Maps

/-! # Lemma 5.27: the cyclic division algebra `𝒟` and its splitting

* `textMatrixBasis`: the matrices `D(a₁^i) S^j` form a `K`-basis of `Mat_h(K)`, and
  `isUnit_textBasisCoeff`: the `h² × h²` matrix of their entries is invertible.
* `textCoord_fixed`: the `K`-coordinates of an element of `𝒟` in this basis lie in `F`.
* `cycTextBasis`: the `F`-basis `D(a₁^i) S^j` of `𝒟`; `finrank_cycText`: `dim_F 𝒟 = h²`.
* `cycText_isCentral`: the center of `𝒟` is `F`.
* `cyclic_division_text` (Lemma 5.27) and `cyclicSplit` (Lemma 5.27, the isomorphism
  `𝒟 ⊗_F K ≅ Mat_h(K)`, `A ⊗ c ↦ cA`).
-/

@[expose] public section

namespace Counting.CyclicText

open Matrix TensorProduct

variable (k : Type) [Field k] (m : ℕ) (T : Type)

local notation "K" => CycField k m T
local notation "F" => CycFixed k m T
local notation "Mat" => Matrix (Fin (m + 1)) (Fin (m + 1)) (CycField k m T)
local notation "𝒟" => cycText k m T
local notation "Idx" => Fin (m + 1) × Fin (m + 1)

/-- (Lemma 5.27.) The matrices `D(a₁^i) S^j` form a `K`-basis of `Mat_h(K)`. -/
noncomputable def textMatrixBasis : Module.Basis Idx K Mat :=
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_textBasis k m T)
    (by rw [Module.finrank_matrix, Module.finrank_self, Fintype.card_prod, mul_one])

/-- The basis vectors of `Mat_h(K)` are the matrices `D(a₁^i) S^j`. -/
theorem textMatrixBasis_apply (ij : Idx) : textMatrixBasis k m T ij = textBasis k m T ij := by
  simp [textMatrixBasis]

/-- The `h² × h²` matrix whose column `ij` lists the entries of `D(a₁^i) S^j`. -/
noncomputable def textBasisCoeff : Matrix Idx Idx K :=
  Matrix.of fun pq ij => textBasis k m T ij pq.1 pq.2

/-- Its columns are linearly independent, so it is invertible. -/
theorem isUnit_textBasisCoeff : IsUnit (textBasisCoeff k m T) := by
  rw [← linearIndependent_col_iff_isUnit]
  have h := (linearIndependent_textBasis k m T).map'
    (LinearEquiv.curry K K (Fin (m + 1)) (Fin (m + 1))).symm.toLinearMap
    (LinearEquiv.ker _)
  convert h using 1
  funext ij pq
  rfl

/-- (Lemma 5.27, descent.) The `K`-coordinates of an element of `𝒟` in the basis
`D(a₁^i) S^j` are fixed by `σ`. -/
theorem textCoord_fixed {X : Mat} (hX : X ∈ cycText k m T) (r : Idx) :
    cycAut k m T ((textMatrixBasis k m T).repr X r) = (textMatrixBasis k m T).repr X r := by
  set b := textMatrixBasis k m T
  set c := b.repr X
  have hsum : ∑ r, c r • textBasis k m T r = X := by
    have h := b.sum_repr X
    simp only [b, textMatrixBasis_apply] at h
    exact h
  have hmap : X.map (cycInv k m T) = ∑ r, cycInv k m T (c r) •
      (textBasis k m T r).map (cycInv k m T) := by
    rw [← hsum]
    ext p q
    simp [Matrix.sum_apply, map_sum, map_mul]
  have hS : shiftS k m T * (X - ∑ r, cycInv k m T (c r) • textBasis k m T r) = 0 := by
    rw [Matrix.mul_sub, (mem_cycText k m T).mp hX, hmap, Finset.sum_mul, Matrix.mul_sum,
      sub_eq_zero]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, (mem_cycText k m T).mp (textBasis_mem k m T r)]
  have hX' := (isUnit_shiftS k m T).mul_left_cancel (hS.trans (Matrix.mul_zero _).symm)
  rw [sub_eq_zero, ← hsum, ← sub_eq_zero, ← Finset.sum_sub_distrib] at hX'
  simp only [← sub_smul] at hX'
  have h0 := Fintype.linearIndependent_iff.mp (linearIndependent_textBasis k m T) _ hX' r
  rw [sub_eq_zero] at h0
  exact ((cycInv_eq_self k m T _).mp h0.symm)

/-- The basis matrices as elements of `𝒟`. -/
noncomputable def textBasisElt (ij : Idx) : 𝒟 := ⟨textBasis k m T ij, textBasis_mem k m T ij⟩

/-- The matrices `D(a₁^i) S^j` are linearly independent over `F` in `𝒟`. -/
theorem linearIndependent_textBasisElt : LinearIndependent F (textBasisElt k m T) := by
  apply LinearIndependent.of_comp (cycText k m T).val.toLinearMap
  exact (linearIndependent_textBasis k m T).restrict_scalars' (R := F)

/-- The matrices `D(a₁^i) S^j` span `𝒟` over `F`. -/
theorem span_textBasisElt : ⊤ ≤ Submodule.span F (Set.range (textBasisElt k m T)) := by
  rintro X -
  have hX : (X : Mat) = ∑ r, ((textMatrixBasis k m T).repr X r) • textBasis k m T r := by
    have h := (textMatrixBasis k m T).sum_repr X
    simp only [textMatrixBasis_apply] at h
    exact h.symm
  let c : Idx → F := fun r => ⟨(textMatrixBasis k m T).repr X r,
    (mem_cycFixed_iff k m T _).mpr (textCoord_fixed k m T X.2 r)⟩
  have hX2 : X = ∑ r, c r • textBasisElt k m T r := by
    apply Subtype.ext
    rw [hX, AddSubmonoidClass.coe_finsetSum]
    rfl
  rw [hX2]
  exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)

/-- (Lemma 5.27.) The `F`-basis `D(a₁^i) S^j`, `0 ≤ i, j < h`, of `𝒟`. -/
noncomputable def cycTextBasis : Module.Basis Idx F 𝒟 :=
  Module.Basis.mk (linearIndependent_textBasisElt k m T) (span_textBasisElt k m T)

/-- The basis vectors of `𝒟` are the matrices `D(a₁^i) S^j`. -/
theorem cycTextBasis_apply (ij : Idx) : (cycTextBasis k m T ij : Mat) =
    diagD k m T (aVar k m T 0 ^ (ij.1 : ℕ)) * shiftS k m T ^ (ij.2 : ℕ) := by
  simp [cycTextBasis, textBasisElt, textBasis]

/-- `𝒟` is finite-dimensional over `F`. -/
instance : FiniteDimensional F 𝒟 := Module.Finite.of_basis (cycTextBasis k m T)

/-- `dim_F 𝒟 = h²`. -/
theorem finrank_cycText : Module.finrank F 𝒟 = (m + 1) ^ 2 := by
  rw [Module.finrank_eq_card_basis (cycTextBasis k m T), Fintype.card_prod, Fintype.card_fin, sq]

private theorem const_of_succ {d : Fin (m + 1) → K} (h : ∀ q, d (q + 1) = d q) (p : Fin (m + 1)) :
    d p = d 0 := by
  induction p using Fin.induction with
  | zero => rfl
  | succ i ih => rw [← Fin.coeSucc_eq_succ, h, ih]

/-- (Lemma 5.27.) The center of `𝒟` is `F`. -/
theorem cycText_isCentral : Algebra.IsCentral F 𝒟 where
  out X hX := by
    rw [Subalgebra.mem_center_iff] at hX
    have hD := congrArg Subtype.val (hX ⟨_, diagD_mem k m T (aVar k m T 0)⟩)
    have hS := congrArg Subtype.val (hX ⟨_, shiftS_mem k m T⟩)
    simp only [Subalgebra.coe_mul] at hD hS
    have hdiag : (X : Mat) = diagonal fun p => (X : Mat) p p := by
      ext p q
      by_cases hpq : p = q
      · subst hpq
        simp
      · have h1 := congrFun (congrFun hD p) q
        rw [diagD, diagonal_mul, mul_diagonal, pow_val_apply_aVar, pow_val_apply_aVar] at h1
        have h2 : (aVar k m T p - aVar k m T q) * (X : Mat) p q = 0 := by
          rw [sub_mul, h1, mul_comm, sub_self]
        rw [diagonal_apply_ne _ hpq]
        exact (mul_eq_zero.mp h2).resolve_left
          (sub_ne_zero.mpr fun h => hpq (aVar_injective k m T h))
    rw [hdiag] at hS
    have hconst := const_of_succ k m T ((shiftS_mul_diagonal_iff k m T _ _).mp hS)
    have hc : (X : Mat) = diagonal fun _ => (X : Mat) 0 0 := by
      rw [hdiag]
      exact congrArg diagonal (funext hconst)
    have hmem := X.2
    rw [hc, diagonal_mem_cycText_iff] at hmem
    have hF : (X : Mat) 0 0 ∈ F :=
      (mem_cycFixed_iff k m T _).mpr ((cycInv_eq_self k m T _).mp (hmem 0))
    refine Algebra.mem_bot.mpr ⟨⟨_, hF⟩, Subtype.ext ?_⟩
    refine Eq.trans ?_ hc.symm
    rfl

/-- **Lemma 5.27.** `𝒟` is a central division algebra of degree `h` over `F` (the division
ring structure is `cycText.instDivisionRing`), with `F`-basis `D(a₁^i) S^j`, `0 ≤ i, j < h`. -/
theorem cyclic_division_text : Algebra.IsCentral F 𝒟 ∧ Module.finrank F 𝒟 = (m + 1) ^ 2 ∧
    ∀ ij : Idx, (cycTextBasis k m T ij : Mat) =
      diagD k m T (aVar k m T 0 ^ (ij.1 : ℕ)) * shiftS k m T ^ (ij.2 : ℕ) :=
  ⟨cycText_isCentral k m T, finrank_cycText k m T, cycTextBasis_apply k m T⟩

/-- The map `K ⊗_F 𝒟 → Mat_h(K)`, `c ⊗ A ↦ cA`, as a `K`-algebra homomorphism. -/
noncomputable def cyclicSplitHom : K ⊗[F] 𝒟 →ₐ[K] Mat :=
  Algebra.TensorProduct.lift (Algebra.ofId K Mat) (cycText k m T).val
    fun c X => show Commute (Algebra.ofId K Mat c) ((cycText k m T).val X) from
      Algebra.commute_algebraMap_left c _

/-- The map `K ⊗_F 𝒟 → Mat_h(K)` sends `c ⊗ A` to `cA`. -/
theorem cyclicSplitHom_tmul (c : K) (A : 𝒟) : cyclicSplitHom k m T (c ⊗ₜ A) = c • (A : Mat) := by
  rw [cyclicSplitHom, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply, Algebra.smul_def]
  rfl

/-- The map `K ⊗_F 𝒟 → Mat_h(K)`, `c ⊗ A ↦ cA`, is bijective. -/
theorem cyclicSplitHom_bijective : Function.Bijective (cyclicSplitHom k m T) := by
  have h : (cyclicSplitHom k m T).toLinearMap = ((Algebra.TensorProduct.basis K
      (cycTextBasis k m T)).equiv (textMatrixBasis k m T) (Equiv.refl Idx)).toLinearMap := by
    refine (Algebra.TensorProduct.basis K (cycTextBasis k m T)).ext fun r => ?_
    rw [AlgHom.toLinearMap_apply, LinearEquiv.coe_toLinearMap, Module.Basis.equiv_apply,
      Equiv.refl_apply, textMatrixBasis_apply, Algebra.TensorProduct.basis_apply,
      cyclicSplitHom_tmul, one_smul, cycTextBasis_apply]
    rfl
  have h2 : ⇑(cyclicSplitHom k m T) = ⇑((Algebra.TensorProduct.basis K
      (cycTextBasis k m T)).equiv (textMatrixBasis k m T) (Equiv.refl Idx)) :=
    congrArg DFunLike.coe h
  rw [h2]
  exact LinearEquiv.bijective _

/-- **Lemma 5.27**, with the scalars written on the left: `K ⊗_F 𝒟 ≅ Mat_h(K)` as
`K`-algebras, `c ⊗ A ↦ cA`. -/
noncomputable def cyclicSplitLeft : K ⊗[F] 𝒟 ≃ₐ[K] Mat :=
  AlgEquiv.ofBijective (cyclicSplitHom k m T) (cyclicSplitHom_bijective k m T)

/-- **Lemma 5.27.** The natural map `Φ : 𝒟 ⊗_F K → Mat_h(K)`, `A ⊗ c ↦ cA`, is an isomorphism
(of `F`-algebras; it is `K`-linear for `K` acting on the right factor, `cyclicSplit_tmul`). -/
noncomputable def cyclicSplit : 𝒟 ⊗[F] K ≃ₐ[F] Mat :=
  (Algebra.TensorProduct.comm F 𝒟 K).trans ((cyclicSplitLeft k m T).restrictScalars F)

/-- The isomorphism `𝒟 ⊗_F K → Mat_h(K)` sends `A ⊗ c` to `cA`. -/
theorem cyclicSplit_tmul (A : 𝒟) (c : K) : cyclicSplit k m T (A ⊗ₜ c) = c • (A : Mat) := by
  simp [cyclicSplit, cyclicSplitLeft, cyclicSplitHom_tmul]

end Counting.CyclicText
