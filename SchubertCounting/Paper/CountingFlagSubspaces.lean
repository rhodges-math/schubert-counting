module

public import SchubertCounting.Paper.CountingMarshRietschChart
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # The subspaces of a flag given by a matrix

Over a division ring `D`, column vectors form a right `D`-vector space, that is, a module over
`Dᵐᵒᵖ`. The flag `X E•` has `k`-dimensional subspace `F_k = Span_D {f_1, …, f_k}` spanned by
the first `k` columns of `X`. Two invertible matrices represent the same flag exactly when all
these subspaces agree (`sameFlag_iff_flagSubspace_eq`).
-/

@[expose] public section

namespace Counting

open Matrix

variable {n : ℕ} {D : Type*} [DivisionRing D]

/-- The subspace `F_k` of the flag `X E•`: the right `D`-span of the first `k` columns of
`X`. -/
def flagSubspace (X : Matrix (Fin n) (Fin n) D) (k : ℕ) : Submodule Dᵐᵒᵖ (Fin n → D) :=
  Submodule.span Dᵐᵒᵖ {v | ∃ c : Fin n, c.val < k ∧ v = fun a => X a c}

private theorem column_mul_eq (X M : Matrix (Fin n) (Fin n) D) (c : Fin n) :
    (fun a => (X * M) a c) = ∑ b, MulOpposite.op (M b c) • fun a => X a b := by
  funext a
  simp only [Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op]

/-- `F_k(XM) ⊆ F_{k'}(X)` when the first `k` columns of `M` vanish in the rows `≥ k'`. -/
theorem flagSubspace_mul_le {X M : Matrix (Fin n) (Fin n) D} {k k' : ℕ}
    (h : ∀ a c : Fin n, c.val < k → k' ≤ a.val → M a c = 0) :
    flagSubspace (X * M) k ≤ flagSubspace X k' := by
  refine Submodule.span_le.mpr ?_
  rintro v ⟨c, hc, rfl⟩
  rw [column_mul_eq]
  refine Submodule.sum_mem _ fun b _ => ?_
  by_cases hb : b.val < k'
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, hb, rfl⟩)
  · rw [h b c hc (not_lt.mp hb), MulOpposite.op_zero, zero_smul]
    exact Submodule.zero_mem _

/-- Conversely, when `X` has a left inverse, `F_k(XM) ⊆ F_{k'}(X)` forces the first `k`
columns of `M` to vanish in the rows `≥ k'`. -/
theorem eq_zero_of_flagSubspace_mul_le {X Xi M : Matrix (Fin n) (Fin n) D} (hX : Xi * X = 1)
    {k k' : ℕ} (h : flagSubspace (X * M) k ≤ flagSubspace X k') {a c : Fin n} (hc : c.val < k)
    (ha : k' ≤ a.val) : M a c = 0 := by
  have key : ∀ v ∈ flagSubspace X k', ∑ b, Xi a b * v b = 0 := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨d, hd, rfl⟩ := hv
      have hda : a ≠ d := fun h => by rw [h] at ha; omega
      have := congrFun (congrFun hX a) d
      rwa [Matrix.mul_apply, Matrix.one_apply_ne hda] at this
    | zero => simp
    | add v w _ _ hv hw =>
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hv, hw, add_zero]
    | smul m v _ hv =>
      simp only [Pi.smul_apply, MulOpposite.smul_eq_mul_unop, ← mul_assoc, ← Finset.sum_mul, hv,
        zero_mul]
  have h1 := key _ (h (Submodule.subset_span ⟨c, hc, rfl⟩))
  rwa [← Matrix.mul_apply, ← Matrix.mul_assoc, hX, Matrix.one_mul] at h1

/-- An invertible upper triangular matrix over a division ring has invertible diagonal entries:
right multiplication preserves the rows supported on a final interval and restricts to an
automorphism of that finite-dimensional space. -/
theorem inUpperBorel_of_upper_unit {A : Matrix (Fin n) (Fin n) D} (hA : IsUnit A)
    (hUp : IsUpper A) : InUpperBorel A := by
  refine ⟨hUp, fun i => isUnit_iff_ne_zero.mpr ?_⟩
  obtain ⟨B, rfl⟩ := hA
  let S : Submodule D (Fin n → D) :=
    { carrier := {x | ∀ k, k < i → x k = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := by
        intro x y hx hy k hk
        change x k + y k = 0
        rw [hx k hk, hy k hk, add_zero]
      smul_mem' := by
        intro a x hx k hk
        change a * x k = 0
        rw [hx k hk, mul_zero] }
  let f : S →ₗ[D] S := (B.val.vecMulLinear.comp S.subtype).codRestrict S (fun x k hk => by
    change (x.val ᵥ* B.val) k = 0
    rw [Matrix.vecMul, dotProduct]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j < i
    · rw [show x.val j = 0 from x.property j hj, zero_mul]
    · rw [hUp j k (hk.trans_le (le_of_not_gt hj)), mul_zero])
  have hInj : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    have he : x.val ᵥ* B.val = y.val ᵥ* B.val := congrArg Subtype.val h
    calc
      x.val = (x.val ᵥ* B.val) ᵥ* B.inv := by
        rw [Matrix.vecMul_vecMul, B.val_inv, Matrix.vecMul_one]
      _ = (y.val ᵥ* B.val) ᵥ* B.inv := congrArg (· ᵥ* B.inv) he
      _ = y.val := by rw [Matrix.vecMul_vecMul, B.val_inv, Matrix.vecMul_one]
  let e : S := ⟨Pi.single i 1, fun k hk => Pi.single_eq_of_ne hk.ne _⟩
  obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective.mp hInj) e
  have hi : (x.val ᵥ* B.val) i = 1 := by
    have h := congrFun (congrArg Subtype.val hx) i
    change (x.val ᵥ* B.val) i = (Pi.single i (1 : D) : Fin n → D) i at h
    simpa only [Pi.single_eq_same] using h
  have hm : (x.val ᵥ* B.val) i = x.val i * B.val i i := by
    rw [Matrix.vecMul, dotProduct, Finset.sum_eq_single i]
    · intro j _ hj
      rcases lt_or_gt_of_ne hj with h | h
      · rw [show x.val j = 0 from x.property j h, zero_mul]
      · rw [hUp j i h, mul_zero]
    · simp
  exact fun h => zero_ne_one (by simpa only [hm, h, mul_zero] using hi)

/-- Representatives of the same flag have the same subspaces. -/
theorem SameFlag.flagSubspace_eq {X Y : Matrix (Fin n) (Fin n) D} (h : SameFlag X Y) (k : ℕ) :
    flagSubspace Y k = flagSubspace X k := by
  obtain ⟨B, hB, rfl⟩ := h
  obtain ⟨Bi, hBi, -, hBBi⟩ := hB.exists_inv
  refine le_antisymm (flagSubspace_mul_le fun a c hc ha => hB.1 a c (by omega)) ?_
  calc flagSubspace X k = flagSubspace (X * B * Bi) k := by
        rw [Matrix.mul_assoc, hBBi, Matrix.mul_one]
    _ ≤ flagSubspace (X * B) k := flagSubspace_mul_le fun a c hc ha => hBi.1 a c (by omega)

/-- Two invertible matrices represent the same flag exactly when all their subspaces agree. -/
theorem sameFlag_iff_flagSubspace_eq {X Y : Matrix (Fin n) (Fin n) D} (hX : IsUnit X)
    (hY : IsUnit Y) : SameFlag X Y ↔ ∀ k, flagSubspace Y k = flagSubspace X k := by
  refine ⟨fun h => h.flagSubspace_eq, fun h => ?_⟩
  obtain ⟨u, rfl⟩ := hX
  set Ui : Matrix (Fin n) (Fin n) D := (u⁻¹ : (Matrix (Fin n) (Fin n) D)ˣ).val
  have h1 : Ui * u = 1 := Units.inv_mul u
  have hM : (u : Matrix (Fin n) (Fin n) D) * (Ui * Y) = Y := by
    rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
  refine ⟨Ui * Y, inUpperBorel_of_upper_unit ((Units.isUnit u⁻¹).mul hY) fun a c hca => ?_,
    hM.symm⟩
  refine eq_zero_of_flagSubspace_mul_le h1 (k := c.val + 1) (k' := c.val + 1)
    ?_ (Nat.lt_succ_self _) hca
  rw [hM, h]

/-- A matrix of an upper orbit `B⁺P_σB⁺` is invertible. -/
theorem InUpperOrbit.isUnit {σ : Equiv.Perm (Fin n)} {X : Matrix (Fin n) (Fin n) D}
    (h : InUpperOrbit σ X) : IsUnit X := by
  obtain ⟨b₁, b₂, hb₁, hb₂, rfl⟩ := h
  have hu {b : Matrix (Fin n) (Fin n) D} (hb : InUpperBorel b) : IsUnit b := by
    obtain ⟨b', -, h1, h2⟩ := hb.exists_inv
    exact ⟨⟨b, b', h2, h1⟩, rfl⟩
  have hP : IsUnit (permBlock σ : Matrix (Fin n) (Fin n) D) :=
    ⟨⟨permBlock σ, permBlock σ⁻¹, by rw [permBlock_mul, mul_inv_cancel, permBlock_one],
      by rw [permBlock_mul, inv_mul_cancel, permBlock_one]⟩, rfl⟩
  exact ((hu hb₁).mul hP).mul (hu hb₂)

/-- Upper orbits are unions of flags. -/
theorem InUpperOrbit.of_sameFlag {σ : Equiv.Perm (Fin n)} {X Y : Matrix (Fin n) (Fin n) D}
    (h : InUpperOrbit σ X) (hXY : SameFlag X Y) : InUpperOrbit σ Y := by
  obtain ⟨b₁, b₂, hb₁, hb₂, rfl⟩ := h
  obtain ⟨B, hB, rfl⟩ := hXY
  exact ⟨b₁, b₂ * B, hb₁, hb₂.mul hB, by simp only [Matrix.mul_assoc]⟩

end Counting
