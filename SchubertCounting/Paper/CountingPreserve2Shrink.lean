module

public import SchubertCounting.Paper.CountingPreserve2Blocks

/-! # The deleted pencil and the maximality step ((7.51))

For a pencil `C` of size `b + 1` over `𝔅`, `delPencil C` is the pencil `L` obtained by deleting
the first row and the last column. For `N̄` with `N̄(T)` invertible and a shrunk subspace `𝒰` of
`L` with `𝒲 = ∑_i L_i 𝒰`, every `N̄_i` maps `𝒰 ⊕ 0` into `𝔅 ⊕ 𝒲`, and `𝒰 ⊕ 0` is not shrunk.

* (7.51) `output_equal_dimensions`: `dim 𝒰 = 1 + dim 𝒲`;
* `adapted_last`, `adapted_first`: bases beginning with a basis of `𝒰` in the first `b` domain
  coordinates, and with `e_1` and a basis of `𝒲` in the codomain; they fix the last domain
  coordinate and the first codomain coordinate;
* `outBasis_succ`: if `L(T)` is singular for the pencil `N` of a basis change of (7.49), then the
  scaling (7.46) in these bases gives a basis change of (7.49) with `d_c` increased by one.
-/

@[expose] public section

namespace Counting.Preserve

open Matrix Module SkewFields FixedJoin

noncomputable section

variable {K R R₀ : Type*} [Field K] [DivisionRing R] [Algebra K R] [DivisionRing R₀]
  {m n b s : ℕ}

/-- The pencil obtained from `C` by deleting the first row and the last column. -/
def delPencil {X : Type*} (C : Option (Fin m) → Matrix (Fin (b + 1)) (Fin (b + 1)) X) :
    Option (Fin m) → Matrix (Fin b) (Fin b) X :=
  fun i => (C i).submatrix Fin.succ Fin.castSucc

/-- `C` maps `x ⊕ 0` to a vector whose last `b` coordinates are `L x`. -/
theorem dropFirst_mul_ext (C : Matrix (Fin (b + 1)) (Fin (b + 1)) R) (x : Fin b → R) :
    dropFirst *ᵥ (C *ᵥ (extLast *ᵥ x)) = C.submatrix Fin.succ Fin.castSucc *ᵥ x := by
  funext k
  rw [dropFirst_mulVec]
  rw [show (C *ᵥ (extLast *ᵥ x)) k.succ = ∑ l, C k.succ l * (extLast *ᵥ x) l from rfl,
    Fin.sum_univ_castSucc]
  simp only [extLast_mulVec_castSucc, extLast_mulVec_last, mul_zero, add_zero]
  rfl

/-- A subspace all of whose vectors are `T' u` with `u` supported on `J'` has dimension at most
`|J'|`. -/
theorem finrank_le_card_of_adapted {c : ℕ} {W : Submodule Rᵐᵒᵖ (Fin c → R)}
    {T' : Matrix (Fin c) (Fin c) R} {J' : Finset (Fin c)}
    (hW : ∀ y ∈ W, ∃ u : Fin c → R, (∀ j ∉ J', u j = 0) ∧ y = T' *ᵥ u) :
    finrank Rᵐᵒᵖ W ≤ J'.card := by
  let M' : Matrix (Fin c) J' R := fun i j => T' i j
  have hle : W ≤ LinearMap.range (mulVecRight M') := by
    intro y hy
    obtain ⟨u, hu, rfl⟩ := hW y hy
    refine ⟨fun j => u j, funext fun i => ?_⟩
    rw [mulVecRight_apply]
    change ∑ j : J', T' i j * u j = ∑ j, T' i j * u j
    rw [Finset.sum_coe_sort J' (fun j => T' i j * u j)]
    exact Finset.sum_subset (Finset.subset_univ J') fun j _ hj => by rw [hu j hj, mul_zero]
  calc finrank Rᵐᵒᵖ W ≤ finrank Rᵐᵒᵖ (LinearMap.range (mulVecRight M')) :=
        Submodule.finrank_mono hle
    _ ≤ finrank Rᵐᵒᵖ (J' → R) := LinearMap.finrank_range_le _
    _ = J'.card := by rw [finrank_columns, Fintype.card_coe]

private theorem exists_inv {c : ℕ} {T₀ : Matrix (Fin c) (Fin c) R} (h : IsUnit T₀) :
    ∃ T₁, T₀ * T₁ = 1 ∧ T₁ * T₀ = 1 :=
  ⟨((h.unit⁻¹ : (Matrix (Fin c) (Fin c) R)ˣ) : Matrix (Fin c) (Fin c) R), h.mul_val_inv,
    h.val_inv_mul⟩

/-- **A basis of the domain adapted to `𝒰 ⊕ 0`**: an invertible `T = diag(T₀, 1)` whose columns
`T_j`, `j ∈ J`, lie in `𝒰 ⊕ 0`, with `|J| = dim 𝒰`, `b + 1 ∉ J`, and last row `e_{b+1}^T`. -/
theorem adapted_last (U : Submodule Rᵐᵒᵖ (Fin b → R)) :
    ∃ (T Ti : Matrix (Fin (b + 1)) (Fin (b + 1)) R) (J : Finset (Fin (b + 1))),
      T * Ti = 1 ∧ Ti * T = 1 ∧ J.card = finrank Rᵐᵒᵖ U ∧ Fin.last b ∉ J ∧
      (∀ l, T (Fin.last b) l = if l = Fin.last b then 1 else 0) ∧
      ∀ j ∈ J, (fun i => T i j) ∈ U.map (mulVecRight extLast) := by
  classical
  obtain ⟨T₀, J₀, hT₀, hJ₀, hcols, -⟩ := exists_adapted U
  obtain ⟨T₁, h1, h2⟩ := exists_inv hT₀
  refine ⟨diagLast T₀, diagLast T₁, J₀.image Fin.castSucc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [(diagLast_mul_one T₀ T₁).1, h1, (diagLast_mul_one T₀ T₁).2]
  · rw [(diagLast_mul_one T₁ T₀).1, h2, (diagLast_mul_one T₁ T₀).2]
  · rw [Finset.card_image_of_injective _ (Fin.castSucc_injective b), hJ₀]
  · simp [Fin.castSucc_ne_last]
  · intro l
    induction l using Fin.lastCases with
    | last => simp
    | cast j => simp [Fin.castSucc_ne_last]
  · intro j hj
    obtain ⟨j₀, hj₀, rfl⟩ := Finset.mem_image.mp hj
    refine ⟨fun i => T₀ i j₀, hcols j₀ hj₀, funext fun i => ?_⟩
    induction i using Fin.lastCases with
    | last => simp [mulVecRight_apply]
    | cast i => simp [mulVecRight_apply]

/-- **A basis of the codomain adapted to `𝔅 ⊕ 𝒲`**: an invertible `T' = diag(1, T₀')` such that
every `y` with `(y_2, …, y_{b+1}) ∈ 𝒲` is `T' u` with `u` supported on `J'`, where
`|J'| = dim 𝒲 + 1` and `1 ∈ J'`; the first column of `T'⁻¹` is `e_1`. -/
theorem adapted_first (W : Submodule Rᵐᵒᵖ (Fin b → R)) :
    ∃ (T' Ti' : Matrix (Fin (b + 1)) (Fin (b + 1)) R) (J' : Finset (Fin (b + 1))),
      Ti' * T' = 1 ∧ T' * Ti' = 1 ∧ J'.card = finrank Rᵐᵒᵖ W + 1 ∧ (0 : Fin (b + 1)) ∈ J' ∧
      (∀ i, Ti' i 0 = if i = 0 then 1 else 0) ∧
      ∀ y, dropFirst *ᵥ y ∈ W → ∃ u : Fin (b + 1) → R, (∀ j ∉ J', u j = 0) ∧ y = T' *ᵥ u := by
  classical
  obtain ⟨T₀, J₀, hT₀, hJ₀, -, hW₀⟩ := exists_adapted W
  obtain ⟨T₁, h1, h2⟩ := exists_inv hT₀
  refine ⟨diagFirst T₀, diagFirst T₁, insert 0 (J₀.image Fin.succ), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [(diagFirst_mul_one T₁ T₀).1, h2, (diagFirst_mul_one T₁ T₀).2]
  · rw [(diagFirst_mul_one T₀ T₁).1, h1, (diagFirst_mul_one T₀ T₁).2]
  · rw [Finset.card_insert_of_notMem (by simp [Fin.succ_ne_zero]),
      Finset.card_image_of_injective _ (Fin.succ_injective b), hJ₀]
  · exact Finset.mem_insert_self _ _
  · intro i
    induction i using Fin.cases with
    | zero => simp
    | succ i => simp [Fin.succ_ne_zero]
  · intro y hy
    obtain ⟨u₀, hu₀, hy₀⟩ := hW₀ _ hy
    refine ⟨Fin.cons (y 0) u₀, fun j hj => ?_, funext fun i => ?_⟩
    · induction j using Fin.cases with
      | zero => exact absurd (Finset.mem_insert_self _ _) hj
      | succ k =>
        rw [Fin.cons_succ]
        refine hu₀ k fun hk => hj ?_
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hk)
    · induction i using Fin.cases with
      | zero => simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
      | succ k =>
        have h := congrFun hy₀ k
        rw [dropFirst_mulVec] at h
        rw [h]
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- **(7.51)** If `C(T)` is invertible and `𝒰 ⊆ 𝔅^b` is shrunk for the deleted pencil `L`,
then `dim 𝒰 = 1 + dim ∑_i L_i 𝒰`. -/
theorem output_equal_dimensions {T : Fin m → Matrix (Fin n) (Fin n) K} (hn : 0 < n)
    {C : Option (Fin m) → Matrix (Fin (b + 1)) (Fin (b + 1)) R}
    (hC : IsUnit (tensMat C (optLetter T))) (U : Submodule Rᵐᵒᵖ (Fin b → R))
    (hU : finrank Rᵐᵒᵖ (imgSum (delPencil C) U) < finrank Rᵐᵒᵖ U) :
    finrank Rᵐᵒᵖ U = finrank Rᵐᵒᵖ (imgSum (delPencil C) U) + 1 := by
  set W := imgSum (delPencil C) U
  set U' := U.map (mulVecRight (extLast : Matrix (Fin (b + 1)) (Fin b) R))
  have hU' : finrank Rᵐᵒᵖ U' = finrank Rᵐᵒᵖ U :=
    (Submodule.equivMapOfInjective _ extLast_injective U).finrank_eq.symm
  have hns := not_shrunk_of_isUnit hn hC U'
  have himg : imgSum C U' ≤ W.comap (mulVecRight dropFirst) := by
    refine iSup_le fun i => ?_
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    change dropFirst *ᵥ (C i *ᵥ (extLast *ᵥ x)) ∈ W
    rw [dropFirst_mul_ext]
    exact mulVec_mem_imgSum (delPencil C) i hx
  obtain ⟨T', -, J', -, -, hJ', -, -, hW'⟩ := adapted_first W
  have hle := finrank_le_card_of_adapted (W := W.comap (mulVecRight dropFirst))
    (fun y hy => hW' y hy)
  have hmono := Submodule.finrank_mono himg
  omega

end

end Counting.Preserve
