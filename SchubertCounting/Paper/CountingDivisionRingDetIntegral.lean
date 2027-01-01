module

public import SchubertCounting.Paper.CountingDivisionRingDetBlockOrder
public import SchubertCounting.Paper.CountingDivisionRingValuationResidue
public import SchubertCounting.Paper.CountingIndependenceMap

/-! # Integral determinant order and invertible reduction -/

@[expose] public section

namespace Counting

open Matrix

variable {D Γ : Type*} [DivisionRing D] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ]

variable (ν : AddValuation D (WithTop Γ))

local notation "𝒪" => ν.toValuation.integer
local notation "inc" => ν.toValuation.integer.subtype
local notation "red" => divisionRingReduce ν

private theorem perm_mul_isUnit_iff {R : Type*} [Ring R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (σ τ : Equiv.Perm (Fin n)) :
    IsUnit (permBlock σ * A * permBlock τ) ↔ IsUnit A := by
  let P (π : Equiv.Perm (Fin n)) : (Matrix (Fin n) (Fin n) R)ˣ :=
    ⟨permBlock π, permBlock π⁻¹, by rw [permBlock_mul, mul_inv_cancel, permBlock_one],
      by rw [permBlock_mul, inv_mul_cancel, permBlock_one]⟩
  change IsUnit ((P σ).val * A * (P τ).val) ↔ IsUnit A
  rw [Units.isUnit_mul_units, Units.isUnit_units_mul]

private theorem integralPivot_eliminate {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝒪) (ha : (A 0 0 : D) ≠ 0)
    (hmin : ∀ i j, ν (A 0 0 : D) ≤ ν (A i j : D)) :
    ∃ Z : Matrix (Fin n) (Fin n) 𝒪,
      divisionRingDetOrder ν (A.map inc) = ν (A 0 0 : D) + divisionRingDetOrder ν (Z.map inc) ∧
      (IsUnit (A.map red) ↔ IsUnit (red (A 0 0)) ∧ IsUnit (Z.map red)) := by
  let a := A 0 0
  let b (j : Fin n) := A 0 j.succ
  let c (i : Fin n) := A i.succ 0
  let J := A.submatrix Fin.succ Fin.succ
  let u (j : Fin n) : 𝒪 :=
    ⟨(a : D)⁻¹ * (b j : D), divisionRingInteger_inv_mul ν ha (hmin 0 j.succ)⟩
  let v (i : Fin n) : 𝒪 :=
    ⟨(c i : D) * (a : D)⁻¹, divisionRingInteger_mul_inv ν ha (hmin i.succ 0)⟩
  let Z : Matrix (Fin n) (Fin n) 𝒪 := Matrix.of fun i j => J i j - c i * u j
  have hb (j : Fin n) : a * u j = b j := by
    apply Subtype.ext
    change (a : D) * ((a : D)⁻¹ * (b j : D)) = b j
    rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]
  have hc (i : Fin n) : v i * a = c i := by
    apply Subtype.ext
    change ((c i : D) * (a : D)⁻¹) * (a : D) = c i
    rw [mul_assoc, inv_mul_cancel₀ ha, mul_one]
  have hA : LeadingBlock.matrix a b c J = A := LeadingBlock.rebuild A
  refine ⟨Z, ?_, ?_⟩
  · have hm := congrArg (fun X : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝒪 => X.map inc) hA
    rw [LeadingBlock.map] at hm
    rw [← hm]
    exact LeadingBlock.detOrder_eliminate ν ha (inc ∘ b) (inc ∘ c) (inc ∘ u) (inc ∘ v) (J.map inc)
      (fun j => congrArg (fun x : 𝒪 => (x : D)) (hb j))
      (fun i => congrArg (fun x : 𝒪 => (x : D)) (hc i))
  · let L := LeadingBlock.matrix (1 : 𝒪) 0 v 1
    let E := LeadingBlock.matrix (1 : 𝒪) u 0 1
    have hFac : A = L * LeadingBlock.matrix a 0 0 Z * E :=
      hA.symm.trans (LeadingBlock.elimination_factor a b c u v J hb hc)
    have hL : IsUnit L := by
      obtain ⟨F, _, hFL, hLF⟩ := (LeadingBlock.lowerUni v isLowerUni_one).exists_lowerUni_inv
      exact ⟨⟨L, F, hLF, hFL⟩, rfl⟩
    have hE : IsUnit E := by
      obtain ⟨F, _, hFE, hEF⟩ := (LeadingBlock.upperBorel isUnit_one u inUpperBorel_one).exists_inv
      exact ⟨⟨E, F, hEF, hFE⟩, rfl⟩
    obtain ⟨Lr, hLr⟩ := hL.map (divisionRingReduce ν).mapMatrix
    obtain ⟨Er, hEr⟩ := hE.map (divisionRingReduce ν).mapMatrix
    change Lr.val = L.map red at hLr
    change Er.val = E.map red at hEr
    have hMapped : A.map red = L.map red * (LeadingBlock.matrix a 0 0 Z).map red * E.map red := by
      simpa only [Matrix.map_mul] using
        congrArg (fun X : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝒪 => X.map red) hFac
    rw [hMapped, ← hLr, ← hEr, Units.isUnit_mul_units, Units.isUnit_units_mul, LeadingBlock.map]
    have h0 : red ∘ (0 : Fin n → 𝒪) = (0 : Fin n → divisionRingResidue ν) := by
      funext i
      exact map_zero red
    rw [h0, LeadingBlock.isUnit_diagonal_iff]

/-- An integral matrix has nonnegative determinant order, and its order is zero
exactly when reduction to the residue ring is invertible. -/
theorem divisionRingDetOrder_integral {n : ℕ} (A : Matrix (Fin n) (Fin n) 𝒪) :
    0 ≤ divisionRingDetOrder ν (A.map inc) ∧
      (divisionRingDetOrder ν (A.map inc) = 0 ↔ IsUnit (A.map red)) := by
  classical
  induction n with
  | zero =>
    rw [divisionRingDetOrder_empty]
    exact ⟨le_rfl, iff_of_true rfl (isUnit_of_subsingleton _)⟩
  | succ n ih =>
    by_cases hZero : A = 0
    · subst A
      have hing : ¬ IsUnit (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) D) := not_isUnit_zero
      have hred : ¬ IsUnit (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) (divisionRingResidue ν)) :=
          not_isUnit_zero
      simp only [Matrix.map_zero _ (map_zero _)]
      rw [(divisionRingDetOrder_eq_top_iff ν _).mpr hing]
      exact ⟨le_top, iff_of_false WithTop.top_ne_zero hred⟩
    · let f (p : Fin (n + 1) × Fin (n + 1)) := ν (A p.1 p.2 : D)
      obtain ⟨p, _, hp⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
      have hpAll (i j : Fin (n + 1)) : ν (A p.1 p.2 : D) ≤ ν (A i j : D) :=
        hp (i, j) (Finset.mem_univ _)
      have hpNe : (A p.1 p.2 : D) ≠ 0 := by
        intro hz
        apply hZero
        apply Matrix.ext
        intro i j
        apply Subtype.ext
        change (A i j : D) = 0
        have hh := hpAll i j
        rw [hz, ν.map_zero] at hh
        by_contra h
        exact (ν.ne_top_iff.mpr h) (top_le_iff.mp hh)
      let σ := Equiv.swap 0 p.1
      let τ := Equiv.swap 0 p.2
      let B := permBlock σ * A * permBlock τ
      have hEntry (i j : Fin (n + 1)) : B i j = A (σ.symm i) (τ j) := by
        change (permBlock σ * A * permBlock τ : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝒪) i j = _
        rw [mul_permBlock_apply, permBlock_mul_apply]
      have hB0 : B 0 0 = A p.1 p.2 := by
        rw [hEntry]
        simp [σ, τ]
      have hBmin (i j : Fin (n + 1)) : ν (B 0 0 : D) ≤ ν (B i j : D) := by
        rw [hB0, hEntry]
        exact hpAll _ _
      obtain ⟨Z, hOrder, hReduce⟩ := integralPivot_eliminate ν B (by rwa [hB0]) hBmin
      obtain ⟨hZnonneg, hZunit⟩ := ih Z
      have hMap (S : Type _) [Ring S] (g : 𝒪 →+* S) :
          B.map g = permBlock σ * A.map g * permBlock τ := by
        simp only [B, Matrix.map_mul, permBlock_map_hom]
      have hPermOrder : divisionRingDetOrder ν (B.map inc) =
          divisionRingDetOrder ν (A.map inc) := by
        rw [hMap, divisionRingDetOrder_mul, divisionRingDetOrder_mul, divisionRingDetOrder_perm,
          divisionRingDetOrder_perm, zero_add, add_zero]
      have hPermUnit : IsUnit (B.map red) ↔ IsUnit (A.map red) := by
        rw [hMap]
        exact perm_mul_isUnit_iff _ σ τ
      have hBnonneg : 0 ≤ ν (B 0 0 : D) := (B 0 0).property
      rw [← hPermOrder, hOrder, ← hPermUnit, hReduce, divisionRingReduce_isUnit_iff, ← hZunit]
      refine ⟨add_nonneg hBnonneg hZnonneg, ⟨fun h => ?_, ?_⟩⟩
      · exact ⟨le_antisymm ((le_add_of_nonneg_right hZnonneg).trans_eq h) hBnonneg,
          le_antisymm ((le_add_of_nonneg_left hBnonneg).trans_eq h) hZnonneg⟩
      · rintro ⟨h, h'⟩
        rw [h, h', zero_add]

end Counting
