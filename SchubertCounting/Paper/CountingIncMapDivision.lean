module

public import SchubertCounting.Paper.CountingIncMapDef
public import SchubertCounting.Paper.CountingThirdFlag

/-! # The incidence condition over a division ring ((2.10) and (4.1))

Let `D` be a division ring and `K` a field with `D` a `K`-algebra (for instance the center of
`D`). A complete flag in `D^n` is represented by an invertible matrix whose first `i` columns span
its `i`th subspace; two matrices `A`, `A'` represent the same flag exactly when `A' = A b` with
`b ∈ B⁺`. The flags `F• = L_F P_z E•` and `G• = L_G P_z E•` are represented by `L_F P_z` and
`L_G P_z`, and `F• = g G•` says that `g L_G P_z = L_F P_z b` for some `b ∈ B⁺`.

* `mem_range_prW_iff`: `im(pr_w)` consists of the lower triangular matrices vanishing outside
  `I_w`.
* `mem_range_incMap_iff_lex`: `g ∈ im(ι)` if and only if `lex(g) ∈ im(Inc^𝔄)`, over any unital
  algebra.
* `flag_eq_iff_mem_range_incMap`: **(2.10) and (4.1)**: for `g ∈ B⁻`, `F• = g G•` if and only if
  `g = L_F S L_G⁻¹` for some `S ∈ im(pr_w)`, that is, `g ∈ im(ι_{L_F,L_G})`.
* `division_incidence`: **(4.1)**, both equivalences.
-/

@[expose] public section

namespace Counting.IncMap

open Matrix Incidence

noncomputable section

variable {n : ℕ} {K 𝔄 : Type*} [Field K] [Ring 𝔄] [Algebra K 𝔄] {z : Equiv.Perm (Fin n)}

/-- `im(pr_w)` consists of the lower triangular matrices whose entries outside `I_w` vanish. -/
theorem mem_range_prW_iff (S : lowerSpace K 𝔄 n) :
    S ∈ LinearMap.range (prW K 𝔄 z) ↔ ∀ i j, ¬ z.symm i ≤ z.symm j → S.1 i j = 0 := by
  constructor
  · intro hS i j h
    exact range_prW_apply ⟨S, hS⟩ h
  · intro h
    refine ⟨S, Subtype.ext (Matrix.ext fun i j => ?_)⟩
    rw [prW_apply]
    split_ifs with hij
    · rfl
    · exact (h i j hij).symm

/-- `g ∈ im(ι)` if and only if `lex(g) ∈ im(Inc^𝔄)`. -/
theorem mem_range_incMap_iff_lex {LF LG : Matrix (Fin n) (Fin n) 𝔄} (hF : IsLowerUni LF)
    (hG : IsLowerUni LG) (g : lowerSpace K 𝔄 n) :
    g ∈ LinearMap.range (incMap K 𝔄 z LF LG hF hG) ↔
      lex K 𝔄 g ∈ LinearMap.range (incA K 𝔄 z LF LG) := by
  constructor
  · rintro ⟨S, rfl⟩
    exact ⟨lexOn K 𝔄 (posW z) S.1, incA_lexOn hF hG S⟩
  · rintro ⟨s, hs⟩
    refine ⟨supported s, lex_injective ?_⟩
    rw [← incA_lexOn hF hG, lexOn_supported, hs]

variable {D : Type*} [DivisionRing D] [Algebra K D]

/-- **(2.10) and (4.1).** Let `L_F, L_G` be lower unitriangular over a division ring and let
`g ∈ B⁻`. The flags `F• = L_F P_z E•` and `G• = L_G P_z E•` satisfy `F• = g G•`, that is
`g L_G P_z = L_F P_z b` for some `b ∈ B⁺`, if and only if `g = L_F S L_G⁻¹` for some
`S ∈ im(pr_w)`, that is `g ∈ im(ι_{L_F,L_G})`. -/
theorem flag_eq_iff_mem_range_incMap {LF LG : Matrix (Fin n) (Fin n) D} (hF : IsLowerUni LF)
    (hG : IsLowerUni LG) (g : lowerSpace K D n) (hg : ∀ i, g.1 i i ≠ 0) :
    (∃ b : Matrix (Fin n) (Fin n) D, InUpperBorel b ∧
        g.1 * (LG * permBlock z) = LF * permBlock z * b) ↔
      g ∈ LinearMap.range (incMap K D z LF LG hF hG) := by
  let Y := Ring.inverse LG
  have hY : IsLowerUni Y := lowerUni_ringInverse hG
  have hYG : Y * LG = 1 := Ring.inverse_mul_cancel _ (isUnit_lowerUni hG)
  have hFu := isUnit_lowerUni hF
  constructor
  · rintro ⟨b, hb, hgb⟩
    let Fi := Ring.inverse LF
    have hFi : IsLowerUni Fi := lowerUni_ringInverse hF
    have hFiF : Fi * LF = 1 := Ring.inverse_mul_cancel _ hFu
    have hFFi : LF * Fi = 1 := Ring.mul_inverse_cancel _ hFu
    let S : lowerSpace K D n := ⟨Fi * g.1 * LG, lower_mul (lower_mul hFi.1 g.2) hG.1⟩
    have hSP : S.1 * permBlock z = permBlock z * b := by
      change Fi * g.1 * LG * permBlock z = _
      calc
        _ = Fi * (g.1 * (LG * permBlock z)) := by simp only [Matrix.mul_assoc]
        _ = (Fi * LF) * permBlock z * b := by rw [hgb]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [hFiF, Matrix.one_mul]
    have hS : S ∈ LinearMap.range (prW K D z) := by
      rw [mem_range_prW_iff]
      intro i j hij
      have h := congrFun (congrFun hSP i) (z.symm j)
      rw [mul_permBlock_apply, permBlock_mul_apply, Equiv.apply_symm_apply] at h
      rw [h]
      exact hb.1 _ _ (not_le.mp hij)
    refine ⟨⟨S, hS⟩, Subtype.ext ?_⟩
    change LF * (Fi * g.1 * LG) * Y = g.1
    calc
      _ = (LF * Fi) * g.1 * (LG * Y) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hFFi, Ring.mul_inverse_cancel _ (isUnit_lowerUni hG), Matrix.one_mul,
        Matrix.mul_one]
  · rintro ⟨S, hS⟩
    let c : Matrix (Fin n) (Fin n) D := fun i j => S.1.1 (z i) (z j)
    have hgS : g.1 = LF * S.1.1 * Y := (congrArg Subtype.val hS).symm
    have hdiag (k : Fin n) : g.1 k k = S.1.1 k k := by
      rw [hgS, lower_mul_diag (lower_mul hF.1 S.1.2) hY.1, lower_mul_diag hF.1 S.1.2, hF.2,
        hY.2, one_mul, mul_one]
    have hSc : S.1.1 * permBlock z = permBlock z * c := by
      ext i j
      rw [mul_permBlock_apply, permBlock_mul_apply]
      simp [c]
    refine ⟨c, ⟨fun i j hij => ?_, fun k => ?_⟩, ?_⟩
    · refine range_prW_apply S ?_
      simpa using hij
    · exact isUnit_iff_ne_zero.mpr (by simpa [c, ← hdiag] using hg (z k))
    · calc
        _ = LF * S.1.1 * (Y * LG) * permBlock z := by rw [hgS]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [hYG, Matrix.mul_one, Matrix.mul_assoc, hSc, ← Matrix.mul_assoc]

/-- **(4.1).** For lower unitriangular `L_F, L_G` over a division ring `D` and `g ∈ B⁻`:
`F• = g G• ⟺ g ∈ im(ι_{L_F,L_G}) ⟺ lex(g) ∈ im(Inc^D)`. -/
theorem division_incidence {LF LG : Matrix (Fin n) (Fin n) D} (hF : IsLowerUni LF)
    (hG : IsLowerUni LG) (g : lowerSpace K D n) (hg : ∀ i, g.1 i i ≠ 0) :
    ((∃ b : Matrix (Fin n) (Fin n) D, InUpperBorel b ∧
        g.1 * (LG * permBlock z) = LF * permBlock z * b) ↔
      g ∈ LinearMap.range (incMap K D z LF LG hF hG)) ∧
    (g ∈ LinearMap.range (incMap K D z LF LG hF hG) ↔
      lex K D g ∈ LinearMap.range (incA K D z LF LG)) :=
  ⟨flag_eq_iff_mem_range_incMap hF hG g hg, mem_range_incMap_iff_lex hF hG g⟩

end

end Counting.IncMap
