module

public import SchubertCounting.Paper.CountingFullDifferentialCornerValues
public import SchubertCounting.Paper.CountingFullDifferentialLeadingPivots

/-! # The leading minors of a row-reordered Monge target -/

@[expose] public section

namespace Counting

open Matrix Finset

variable {n s m : ℕ} {K Γ V : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] [AddCommGroup V]

private theorem fin_le_strictMono (r : Fin s → Fin n) (hr : StrictMono r) (i : Fin s) :
    i.val ≤ (r i).val := by
  suffices h : ∀ j, ∀ hj : j < s, j ≤ (r ⟨j, hj⟩).val from h i.val i.isLt
  intro j
  induction j with
  | zero => exact fun _ => Nat.zero_le _
  | succ j ih =>
    intro h
    have hj : j < s := Nat.lt_of_succ_lt h
    have hlt : r ⟨j, hj⟩ < r ⟨j + 1, h⟩ :=
      hr (show (⟨j, hj⟩ : Fin s) < ⟨j + 1, h⟩ from Nat.lt_succ_self j)
    exact Nat.succ_le_of_lt ((ih hj).trans_lt hlt)

/-- A square using arbitrary distinct rows and the first columns has nonzero
determinant. Its valuation lies in the lattice of lower target values. -/
theorem monge_prefixColumnMinor_value_mem (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    {g : Matrix (Fin n) (Fin n) K} (hg : IsMongeTarget ν g)
    (f : Fin s → Fin n) (hf : Function.Injective f) (hs : s ≤ n) :
    let A := g.submatrix f (Fin.castLE hs)
    A.det ≠ 0 ∧ ψ (val0 ν A.det) ∈ AddSubgroup.closure
      (Set.range (fun e : LowerPos n => ψ (val0 ν (g e.row e.col)))) := by
  classical
  intro A
  let F : Fin s ↪ Fin n := ⟨f, hf⟩
  let J := (univ : Finset (Fin s)).map F
  have hJ : J.card = s := by simp [J]
  let e := J.orderIsoOfFin hJ
  let r := J.orderEmbOfFin hJ
  let u (i : Fin s) : J := ⟨f i, mem_map.mpr ⟨i, mem_univ i, rfl⟩⟩
  have hU : Function.Bijective u := by
    refine ⟨fun i j hij => hf (congrArg Subtype.val hij), ?_⟩
    intro x
    obtain ⟨i, _, hi⟩ := mem_map.mp x.property
    exact ⟨i, Subtype.ext hi⟩
  let π : Equiv.Perm (Fin s) := (Equiv.ofBijective u hU).trans e.toEquiv.symm
  have hπ (i : Fin s) : r (π i) = f i := by
    change (e (e.symm (u i))).val = (u i).val
    rw [e.apply_symm_apply]
  let B := g.submatrix r (Fin.castLE hs)
  have hA : A = B.submatrix π id := by
    ext i j
    change g (f i) (Fin.castLE hs j) = g (r (π i)) (Fin.castLE hs j)
    rw [hπ]
  have hAvail (i : Fin s) : Fin.castLE hs i ≤ r i := fin_le_strictMono r r.strictMono i
  have hMin := isUniqueLeast_square_diagonal ν hg r.strictMono (Fin.strictMono_castLE hs) hAvail
  have hB : B.det ≠ 0 := det_ne_zero_of_unique hMin
  have hEntry (i : Fin s) : g (r i) (Fin.castLE hs i) ≠ 0 := hg.ne_zero _ _ (hAvail i)
  have hBval : val0 ν B.det = ∑ i, val0 ν (g (r i) (Fin.castLE hs i)) := by
    apply WithTop.coe_inj.mp
    rw [coe_val0 ν hB, (val_det_sub_lt hMin).2, WithTop.coe_sum]
    exact Finset.sum_congr rfl fun i _ => (coe_val0 ν (hEntry i)).symm
  have hSign : (π.sign : K) ≠ 0 := by
    rcases Int.units_eq_one_or π.sign with h | h <;> simp [h]
  have hvSign : val0 ν (π.sign : K) = 0 := by
    rcases Int.units_eq_one_or π.sign with h | h <;> simp [h, val0_neg, val0_one]
  refine ⟨?_, ?_⟩
  · rw [hA, Matrix.det_permute]
    exact mul_ne_zero hSign hB
  · rw [hA, Matrix.det_permute, val0_mul ν hSign hB, hvSign, zero_add, hBval, map_sum]
    apply AddSubgroup.sum_mem
    intro i _
    exact AddSubgroup.subset_closure ⟨LowerPos.mk (r i) (Fin.castLE hs i) (hAvail i), rfl⟩

/-- Every leading minor in any row order is nonzero and has its value in the
original Monge target lattice. -/
theorem monge_reordered_leadingMinor_value_mem (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (A : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ) (hT : IsMongeTarget ν A.val)
    (ρ : Equiv.Perm (Fin (m + 1))) (s : ℕ) (hs : s ≤ m + 1) :
    let B := (permMatrixUnit K (m + 1) ρ)⁻¹ * A
    (leadingPivotSquare B.val s hs).det ≠ 0 ∧
      ψ (val0 ν (leadingPivotSquare B.val s hs).det) ∈ AddSubgroup.closure
        (Set.range (fun e : LowerPos (m + 1) => ψ (val0 ν (A.val e.row e.col)))) := by
  intro B
  have he : leadingPivotSquare B.val s hs =
      A.val.submatrix (ρ ∘ Fin.castLE hs) (Fin.castLE hs) := by
    ext i j
    change ((permMatrixUnit K (m + 1) ρ)⁻¹ * A).val (Fin.castLE hs i) (Fin.castLE hs j) = _
    rw [← map_inv]
    change ((permBlock ρ⁻¹ : Matrix (Fin (m + 1)) (Fin (m + 1)) K) * A.val)
      (Fin.castLE hs i) (Fin.castLE hs j) = _
    rw [permBlock_mul_apply]
    rfl
  rw [he]
  exact monge_prefixColumnMinor_value_mem ν ψ hT _ (ρ.injective.comp (Fin.castLE_injective _)) hs

end Counting
