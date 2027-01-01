module

public import SchubertCounting.Paper.CountingTriangleLatticeDivisionCompatibility
public import SchubertCounting.Paper.CountingTriangleLatticeColumnBlocks

/-! # The three arrows of the exchange square in the omission case

In the proof of Lemma 4.28, when exchanging columns `j, j + 1` of `A = L P_ρ B` is an
omission with `ρ(j) = i` and `ρ(j + 1) = i + 1`, the top, left and bottom arrows of the
exchange square (4.27) act by the reflections (4.29), and `L'_{i+1,i} = L_{i+1,i} + t_-`.
-/

@[expose] public section

namespace Counting

open Matrix

variable {m : ℕ} {D Γ V : Type*} [DivisionRing D] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] [AddCommGroup V]

local notation "U" => (Matrix (Fin (m + 1)) (Fin (m + 1)) D)ˣ

namespace LowerBruhatForm

/-- **(4.29).** Let `A = L P_ρ B` be in Bruhat normal form with `ρ(j) = i`,
`ρ(j + 1) = i + 1` and `B_{j,j+1} ≠ 0`, and put `t_- = B_{j+1,j+1} B_{j,j+1}⁻¹`. Write
`𝐚, 𝐛` for the pivot valuations of rows `i, i + 1` of `A` in the orders `id, s_i`, and
`𝐚^{(j)}, 𝐛^{(j)}` for those of `A P_{s_j}`. Then `A P_{s_j} = L' P_ρ B'` in Bruhat normal
form with `L'_{i+1,i} = L_{i+1,i} + t_-`, and
`𝐛 = R_{ν(L_{i+1,i})} 𝐚`, `𝐚^{(j)} = R_{ν(t_-)} 𝐚`, `𝐛^{(j)} = R_{ν(L'_{i+1,i})} 𝐚^{(j)}`. -/
theorem exchange_arrows {A : U} (B : LowerBruhatForm A) (ν : AddValuation D (WithTop Γ))
    (ψ : Γ →+ V) (i j : Fin m)
    (hL : B.perm (letterLeft (n := m + 1) j) = letterLeft (n := m + 1) i)
    (hR : B.perm (letterRight (n := m + 1) j) = letterRight (n := m + 1) i)
    (hne : B.upper.val (letterLeft (n := m + 1) j) (letterRight (n := m + 1) j) ≠ 0) :
    let l := letterLeft (n := m + 1) i
    let r := letterRight (n := m + 1) i
    let s := adjSwap (n := m + 1) i
    let Q := permMatrixUnit D (m + 1) (adjSwap (n := m + 1) j)
    let tm := B.upper.val (letterRight (n := m + 1) j) (letterRight (n := m + 1) j) *
      (B.upper.val (letterLeft (n := m + 1) j) (letterRight (n := m + 1) j))⁻¹
    let a := divisionRingOrderedPivotValues ν ψ A 1
    let b := divisionRingOrderedPivotValues ν ψ A s
    let a' := divisionRingOrderedPivotValues ν ψ (A * Q) 1
    let b' := divisionRingOrderedPivotValues ν ψ (A * Q) s
    ∃ G : LowerBruhatForm (A * Q), G.perm = B.perm ∧
      G.lower.val r l = B.lower.val r l + tm ∧
      (b l, b r) = valuedPivotReflect ν ψ (B.lower.val r l) (a l, a r) ∧
      (a' l, a' r) = valuedPivotReflect ν ψ tm (a l, a r) ∧
      (b' l, b' r) = valuedPivotReflect ν ψ (G.lower.val r l) (a' l, a' r) := by
  classical
  intro l r s Q tm a b a' b'
  let L := letterLeft (n := m + 1) j
  let R := letterRight (n := m + 1) j
  have hlt : B.perm L < B.perm R := by
    rw [hL, hR]
    exact letterLeft_lt_letterRight (n := m + 1) i
  have hrat : upperColumnRatio B.upper j ≠ 0 :=
    mul_ne_zero hne (inv_ne_zero (B.upperBorel.2 R).ne_zero)
  have htm : (upperColumnRatio B.upper j)⁻¹ = tm := inv_upperColumnRatio_eq B.upper j
  obtain ⟨G, hG, hlow, η, e, heL, heR⟩ := B.column_omit ν ψ j hlt hrat
  have hp (u v : Fin (m + 1)) (h : B.perm v = u) : B.perm.symm u = v := by
    rw [← h, Equiv.symm_apply_apply]
  have hasc : B.perm.symm l < B.perm.symm r := by
    rw [hp l L hL, hp r R hR]
    exact letterLeft_lt_letterRight (n := m + 1) j
  have hascG : G.perm.symm l < G.perm.symm r := by rw [hG]; exact hasc
  have ha : a = B.pivotValues ν ψ := B.gaussianValues_one ν ψ
  have ha'G : a' = G.pivotValues ν ψ := G.gaussianValues_one ν ψ
  have hq : tm ≠ 0 := htm ▸ inv_ne_zero hrat
  have hlow' : G.lower.val r l = B.lower.val r l + tm := by
    rw [hlow, hL, hR, mul_shear_entry, ite_eq_left rfl, B.lowerUni.2, one_mul, htm]
  refine ⟨G, hG, hlow', ?_, ?_, ?_⟩
  · rw [ha, (B.divisionRing_row_exchange_pivots ν ψ i).2, ite_eq_left hasc]
  · rw [ha'G, ha, valuedPivotReflect, ite_eq_right hq]
    apply Prod.ext
    · have he := e.left_xi
      rw [heL, heR, hL, hR, htm] at he
      exact he
    · have he := e.right_xi
      rw [heL, heR, hL, hR, htm] at he
      exact he
  · rw [ha'G, (G.divisionRing_row_exchange_pivots ν ψ i).2, ite_eq_left hascG]

end LowerBruhatForm

end Counting
