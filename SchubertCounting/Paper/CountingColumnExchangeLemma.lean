module

public import SchubertCounting.Paper.CountingColumnExchangeForms

/-! # Lemma 4.23: exchanging two adjacent columns of a Bruhat normal form

Indices are zero-based: the letter `j` exchanges columns `j` and `j + 1`.
-/

@[expose] public section

namespace Counting

open Matrix

variable {m : ℕ} {D Γ V : Type*} [DivisionRing D] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] [AddCommGroup V]

local notation "U" => (Matrix (Fin (m + 1)) (Fin (m + 1)) D)ˣ

namespace LowerBruhatForm

/-- **Lemma 4.23.** Let `A = L P_ρ B` be in Bruhat normal form over a valued division ring.
Exchanging columns `j` and `j + 1` of `A` affects only the pivot valuations of rows `ρ(j)` and
`ρ(j + 1)`.
(i) If `ρ(j) < ρ(j + 1)` and `B_{j,j+1} ≠ 0`, put `t₋ = B_{j+1,j+1} B_{j,j+1}⁻¹`. The pair in
positions `ρ(j), ρ(j + 1)` of `d_id(A)` changes by `R_{ν(t₋)}`, the other entries are fixed, and
`A P_{s_j} = L P_ρ y_j(t₋) B' = L (I + t₋ E_{ρ(j+1),ρ(j)}) P_ρ B'`.
(ii) Otherwise `d_id(A P_{s_j}) = d_id(A)`, and with `t₊ = B_{j,j+1} B_{j+1,j+1}⁻¹`,
`A P_{s_j} = L P_ρ x_j(t₊) P_{s_j} B' = L (I + t₊ E_{ρ(j),ρ(j+1)}) P_{ρ s_j} B'`.
In both cases the last factorization is a Bruhat normal form `G` of `A P_{s_j}`, so `B'` is
invertible upper triangular. -/
theorem column_exchange {A : U} (F : LowerBruhatForm A) (ν : AddValuation D (WithTop Γ))
    (ψ : Γ →+ V) (j : Fin m) :
    let l := letterLeft (n := m + 1) j
    let r := letterRight (n := m + 1) j
    let s := adjSwap (n := m + 1) j
    let tm := F.upper.val r r * (F.upper.val l r)⁻¹
    let tp := F.upper.val l r * (F.upper.val r r)⁻¹
    let a := divisionRingOrderedPivotValues ν ψ A 1
    let b := divisionRingOrderedPivotValues ν ψ (A * permMatrixUnit D (m + 1) s) 1
    (F.perm l < F.perm r → F.upper.val l r ≠ 0 →
      (b (F.perm l), b (F.perm r)) = pivotReflect (ψ (val0 ν tm)) (a (F.perm l), a (F.perm r)) ∧
        (∀ k, k ≠ F.perm l → k ≠ F.perm r → b k = a k) ∧
        ∃ G : LowerBruhatForm (A * permMatrixUnit D (m + 1) s),
          G.perm = F.perm ∧ G.lower.val = F.lower.val * shear (F.perm r) (F.perm l) tm ∧
          A.val * permBlock s = F.lower.val * permBlock F.perm * shear r l tm * G.upper.val ∧
          A.val * permBlock s =
            F.lower.val * shear (F.perm r) (F.perm l) tm * permBlock F.perm * G.upper.val) ∧
    (¬ (F.perm l < F.perm r ∧ F.upper.val l r ≠ 0) →
      b = a ∧
        ∃ G : LowerBruhatForm (A * permMatrixUnit D (m + 1) s), G.perm = F.perm * s ∧
          G.lower.val = F.lower.val * shear (F.perm l) (F.perm r) tp ∧
          A.val * permBlock s =
            F.lower.val * permBlock F.perm * shear l r tp * permBlock s * G.upper.val ∧
          A.val * permBlock s =
            F.lower.val * shear (F.perm l) (F.perm r) tp * permBlock (F.perm * s) * G.upper.val) :=
  ⟨fun hρ hB => F.column_exchange_omission ν ψ j hρ hB,
    fun h => F.column_exchange_selection ν ψ j h⟩

end LowerBruhatForm

end Counting
