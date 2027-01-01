module

public import SchubertCounting.Paper.CountingThirdFlagFactor
public import SchubertCounting.Paper.CountingTriangleLatticeIndices

/-! # Opposition, the third flag, and the three-flag value basis -/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals BruhatIntervals.TypeA

variable {n : ℕ}

/-- Opposite flags give the normalized reversing factorization over a division ring. -/
theorem opposite_exists_thirdFlag_factor {D : Type*} [DivisionRing D] (T : Matrix (Fin n) (Fin n) D)
    (hT : InUpperOrbit Fin.revPerm T) :
    ∃ U τ V : Matrix (Fin n) (Fin n) D, IsUpperUni U ∧ IsDiagUnit τ ∧ IsUpperUni V ∧
      T = U * permBlock Fin.revPerm * τ * V := by
  obtain ⟨B, C, hB, hC, he⟩ := hT
  have hBu := hB.1
  have hCu := hC.1
  have hBd (k : Fin n) := (hB.2 k).ne_zero
  have hCd (k : Fin n) := (hC.2 k).ne_zero
  obtain ⟨D', hD', hDP⟩ := diag_mul_permBlock (Q := D)
    (D := Matrix.diagonal fun k => B k k)
    ⟨fun r c h => Matrix.diagonal_apply_ne _ h, fun k => by
      rw [Matrix.diagonal_apply_eq]; exact (hBd k).isUnit⟩ Fin.revPerm
  refine ⟨B * Matrix.diagonal fun k => (B k k)⁻¹, D' * Matrix.diagonal fun k => C k k,
    (Matrix.diagonal fun k => (C k k)⁻¹) * C, ⟨fun r c h => ?_, fun k => ?_⟩,
    ⟨fun r c h => ?_, fun k => ?_⟩, ⟨fun r c h => ?_, fun k => ?_⟩, ?_⟩
  · rw [Matrix.mul_diagonal, hBu r c h, zero_mul]
  · rw [Matrix.mul_diagonal, mul_inv_cancel₀ (hBd k)]
  · rw [Matrix.mul_diagonal, hD'.1 r c h, zero_mul]
  · rw [Matrix.mul_diagonal]
    exact (hD'.2 k).mul (hCd k).isUnit
  · rw [Matrix.diagonal_mul, hCu r c h, mul_zero]
  · rw [Matrix.diagonal_mul, inv_mul_cancel₀ (hCd k)]
  · have hB' : B = (B * Matrix.diagonal fun k => (B k k)⁻¹) * Matrix.diagonal fun k => B k k := by
      ext r c
      rw [Matrix.mul_diagonal, Matrix.mul_diagonal, mul_assoc, inv_mul_cancel₀ (hBd c), mul_one]
    have hC' : C = (Matrix.diagonal fun k => C k k) *
        ((Matrix.diagonal fun k => (C k k)⁻¹) * C) := by
      ext r c
      rw [Matrix.diagonal_mul, Matrix.diagonal_mul, ← mul_assoc, mul_inv_cancel₀ (hCd r),
        one_mul]
    rw [he]
    conv_lhs => rw [hB', hC']
    rw [Matrix.mul_assoc _ (Matrix.diagonal fun k => B k k), hDP]
    simp only [Matrix.mul_assoc]

/-- The third flag in the opposite coordinates, including both representatives. -/
theorem thirdFlag_position {D : Type*} [DivisionRing D] {a a' : Equiv.Perm (Fin n)}
    {T U τ V A B b : Matrix (Fin n) (Fin n) D}
    (hU : IsUpperUni U) (hτ : IsDiagUnit τ) (hV : IsUpperUni V)
    (hT : T = U * permBlock Fin.revPerm * τ * V)
    (hA : InUpperOrbit a A) (hB : InUpperOrbit a' B) (hb : InUpperBorel b)
    (hAB : A = T * B * b) :
    ∃ C : Matrix (Fin n) (Fin n) D, InRichardson a (Fin.revPerm * a') C ∧ U * C = A ∧
      C = permBlock Fin.revPerm * τ * V * B * b := by
  obtain ⟨C, hC, he⟩ := inRichardson_thirdFlag hU hτ hV hT hA hB hb hAB
  have hR : U * (permBlock Fin.revPerm * τ * V * B * b) = A := by
    rw [hAB, hT]
    simp only [Matrix.mul_assoc]
  obtain ⟨Ui, _, hl, _⟩ := hU.inUpperBorel.exists_inv
  have h := congrArg (Ui * ·) (he.trans hR.symm)
  exact ⟨C, hC, he, by simpa only [← Matrix.mul_assoc, hl, Matrix.one_mul] using h⟩

/-- The unique normalized factorization reports the third Richardson flag for every pair. -/
theorem opposite_third_flag {D : Type*} [DivisionRing D] {T : Matrix (Fin n) (Fin n) D}
    (hT : InUpperOrbit Fin.revPerm T) :
    ∃ U τ V : Matrix (Fin n) (Fin n) D, IsUpperUni U ∧ IsDiagUnit τ ∧ IsUpperUni V ∧
      T = U * permBlock Fin.revPerm * τ * V ∧
      (∀ U' τ' V' : Matrix (Fin n) (Fin n) D, IsUpperUni U' → IsDiagUnit τ' → IsUpperUni V' →
        T = U' * permBlock Fin.revPerm * τ' * V' → U = U' ∧ τ = τ' ∧ V = V') ∧
      ∀ {a a' : Equiv.Perm (Fin n)} {A B b : Matrix (Fin n) (Fin n) D},
        InUpperOrbit a A → InUpperOrbit a' B → InUpperBorel b → A = T * B * b →
        ∃ C : Matrix (Fin n) (Fin n) D, InRichardson a (Fin.revPerm * a') C ∧ U * C = A ∧
          C = permBlock Fin.revPerm * τ * V * B * b := by
  obtain ⟨U, τ, V, hU, hτ, hV, he⟩ := opposite_exists_thirdFlag_factor T hT
  refine ⟨U, τ, V, hU, hτ, hV, he, ?_, ?_⟩
  · intro U' τ' V' hU' hτ' hV' he'
    exact thirdFlag_factor_unique hU hU' hτ hτ' hV hV' (he.symm.trans he')
  · exact fun hA hB hb hAB => thirdFlag_position hU hτ hV he hA hB hb hAB

section Span

variable {m : ℕ} {D Γ V : Type*}
  [DivisionRing D] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [AddCommGroup V] [Module ℚ V]

/-- An independent strictly Monge target is in the reversing upper orbit. -/
theorem monge_upperOrbit_rev (ν : AddValuation D (WithTop Γ)) (ψ : Γ →+ V)
    {g : Matrix (Fin (m + 1)) (Fin (m + 1)) D} (hgl : ∀ i j, i < j → g i j = 0)
    (hgz : ∀ i j, j ≤ i → g i j ≠ 0)
    (hm : IsStrictMongeValue (fun e : LowerPos (m + 1) => val0 ν (g e.row e.col)))
    (hi : LinearIndependent ℚ (fun e : LowerPos (m + 1) => ψ (val0 ν (g e.row e.col)))) :
    InUpperOrbit Fin.revPerm g := by
  obtain ⟨A⟩ := exists_mongeTargetLift ν ψ hgl hgz hm hi
  refine ⟨A.left.val, A.diagonal.val * A.right.val, A.leftUni.inUpperBorel,
    A.diagUnit.inUpperBorel.mul A.rightUni.inUpperBorel, ?_⟩
  have h : g = A.left.val * permBlock Fin.revPerm * A.diagonal.val * A.right.val :=
    A.target_eq.symm.trans (congrArg Units.val A.matrix_eq)
  exact h.trans (Matrix.mul_assoc _ _ _)

/-- The opposite target and the three open charts, with their rational basis of values. -/
theorem monge_three_flag_span (ν : AddValuation D (WithTop Γ)) (ψ : Γ →+ V)
    {u v w : Equiv.Perm (Fin (m + 1))}
    (hbal : (permutationCoxeterSystem (m + 1)).length w =
      (permutationCoxeterSystem (m + 1)).length u + (permutationCoxeterSystem (m + 1)).length v)
    {g : Matrix (Fin (m + 1)) (Fin (m + 1)) D}
    (hgl : ∀ i j, i < j → g i j = 0) (hgz : ∀ i j, j ≤ i → g i j ≠ 0)
    (hm : IsStrictMongeValue (fun e : LowerPos (m + 1) => val0 ν (g e.row e.col)))
    (hi : LinearIndependent ℚ (fun e : LowerPos (m + 1) => ψ (val0 ν (g e.row e.col)))) :
    InUpperOrbit Fin.revPerm g ∧
      ∀ {F G b : Matrix (Fin (m + 1)) (Fin (m + 1)) D},
        InRichardson (Fin.revPerm * u) (Fin.revPerm * w) F →
        InRichardson (Fin.revPerm * v) (Fin.revPerm * w) G → InUpperBorel b →
        g * G = F * b → Nonempty (ThreeFlagSpanData ν ψ u v w g F G) :=
  ⟨monge_upperOrbit_rev ν ψ hgl hgz hm hi, fun hF hG hb he =>
    exists_threeFlagSpan ν ψ hbal hgl hgz hm hi hF hG hb he⟩

end Span

section Lattices

variable {m : ℕ} {D Γ V : Type*}
  [Field D] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [AddCommGroup V] [Module ℚ V]

end Lattices

end Counting
