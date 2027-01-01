module

public import SchubertCounting.Paper.CountingValueLatticeBackstepSpan
public import SchubertCounting.Paper.CountingPerturbCornerTau
public import SchubertCounting.Paper.CountingResidueLabelExponent
public import SchubertCounting.Paper.CountingPerturbCyclicRot

/-! # The lower values of the inverse target -/

@[expose] public section

namespace Counting

open Matrix Finset

variable {n : ℕ} {K Γ : Type*} [Field K]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- Square matrices of size `n` over the field `K`. -/
abbrev Mat := Matrix (Fin n) (Fin n) K

private def reverseTranspose (M : Mat (n := n) (K := K)) : Mat (n := n) (K := K) :=
  fun i j => M j.rev i.rev

private theorem reverseTranspose_mul (M S : Mat (n := n) (K := K)) :
    reverseTranspose (M * S) = reverseTranspose S * reverseTranspose M := by
  ext i j
  change (M * S) j.rev i.rev = (reverseTranspose S * reverseTranspose M) i j
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp Fin.revPerm]
  apply Finset.sum_congr rfl
  intro k _
  simp only [reverseTranspose, Fin.revPerm_apply, mul_comm]

private theorem reverseTranspose_upperUni {M : Mat (n := n) (K := K)} (hM : IsUpperUni M) :
    IsUpperUni (reverseTranspose M) :=
  ⟨fun _ _ hij => hM.1 _ _ (Fin.rev_lt_rev.2 hij), fun i => hM.2 i.rev⟩

private theorem reverseTranspose_monge (ν : AddValuation K (WithTop Γ))
    {M : Mat (n := n) (K := K)} (hM : IsMongeTarget ν M) :
    IsMongeTarget ν (reverseTranspose M) where
  zero i j hij := hM.zero _ _ (Fin.rev_lt_rev.2 hij)
  ne_zero i j hij := hM.ne_zero _ _ (Fin.rev_le_rev.2 hij)
  monge i j k l hjl hli hik := by
    simpa only [reverseTranspose, add_comm] using
      hM.monge l.rev k.rev j.rev i.rev (Fin.rev_lt_rev.2 hik)
        (Fin.rev_le_rev.2 hli) (Fin.rev_lt_rev.2 hjl)

private def naturalEntryValue (ν : AddValuation K (WithTop Γ)) (T : Mat (n := n) (K := K))
    (i j : ℕ) : Γ :=
  if h : j ≤ i ∧ i < n then val0 ν (T ⟨i, h.2⟩ ⟨j, h.1.trans_lt h.2⟩) else 0

private theorem naturalEntryValue_apply (ν : AddValuation K (WithTop Γ)) (T : Mat (n := n) (K := K))
    (i j : Fin n) (hij : j ≤ i) :
    naturalEntryValue ν T i.val j.val = val0 ν (T i j) := by
  have h : j.val ≤ i.val ∧ i.val < n := ⟨hij, i.isLt⟩
  simp only [naturalEntryValue, dite_eq_left h]

private theorem strictMongeNat_entryValue (ν : AddValuation K (WithTop Γ))
    {T : Mat (n := n) (K := K)} (hT : IsMongeTarget ν T) :
    StrictMongeNat n (naturalEntryValue ν T) := by
  intro i j k l hjl hli hik hkn
  let I : Fin n := ⟨i, hik.trans hkn⟩
  let J : Fin n := ⟨j, (hjl.trans_le hli).trans (hik.trans hkn)⟩
  let K₀ : Fin n := ⟨k, hkn⟩
  let L : Fin n := ⟨l, hli.trans_lt (hik.trans hkn)⟩
  have hJI : J ≤ I := hjl.le.trans hli
  have hLK : L ≤ K₀ := hli.trans hik.le
  have hLI : L ≤ I := hli
  have hJK : J ≤ K₀ := hJI.trans hik.le
  change naturalEntryValue ν T I.val J.val + naturalEntryValue ν T K₀.val L.val <
    naturalEntryValue ν T I.val L.val + naturalEntryValue ν T K₀.val J.val
  rw [naturalEntryValue_apply ν T I J hJI, naturalEntryValue_apply ν T K₀ L hLK,
    naturalEntryValue_apply ν T I L hLI, naturalEntryValue_apply ν T K₀ J hJK]
  have h := hT.monge I J K₀ L hjl hli hik
  rw [← coe_val0 ν (hT.ne_zero _ _ hJI), ← coe_val0 ν (hT.ne_zero _ _ hLK),
    ← coe_val0 ν (hT.ne_zero _ _ hLI), ← coe_val0 ν (hT.ne_zero _ _ hJK),
    ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_lt_coe] at h
  exact h

private theorem upperInverse_values (ν : AddValuation K (WithTop Γ))
    {T W : Mat (n := n) (K := K)} (hT : IsMongeTarget ν T) (hW : IsUpperUni W)
    (hWT : ∀ r c : Fin n, c.val + r.val + 1 < n → (W * T) r c = 0)
    (r s : Fin n) (hrs : r ≤ s) :
    W r s ≠ 0 ∧
      val0 ν (W r s) =
        rotVal n (naturalEntryValue ν T) r.val s.val -
          naturalEntryValue ν T (n - 1 - s.val) (n - 1 - s.val) := by
  let k := n - 1 - r.val
  have hk : r.val + k + 1 = n := by dsimp [k]; omega
  let x : Fin (k + 1) := ⟨s.val - r.val, by dsimp [k]; omega⟩
  obtain ⟨hw, hval⟩ := val_invU_row hT r hk (fun z hz => hW.1 r z hz) (hW.2 r)
    (fun c hc => hWT r c (by omega)) x
  have hRx : rowsFrom r hk x = s := Fin.ext (by dsimp [rowsFrom, x]; omega)
  rw [hRx] at hw hval
  let w := naturalEntryValue ν T
  have hA : ∑ y : Fin k, ν (T (rowsFrom r hk y.succ) (colsTo (by omega) y.castSucc)) =
      ((∑ y : Fin k, w (r.val + 1 + y.val) y.val : Γ) : WithTop Γ) := by
    rw [WithTop.coe_sum]
    refine sum_congr rfl fun y _ => ?_
    let i := rowsFrom r hk y.succ
    let j := colsTo (n := n) (by omega) y.castSucc
    have hj : j ≤ i := by change y.val ≤ r.val + (y.val + 1); omega
    change ν (T i j) = ↑(w (r.val + 1 + y.val) y.val)
    have hi : i.val = r.val + 1 + y.val := by dsimp [i, rowsFrom]; omega
    rw [← hi]
    exact (coe_val0 ν (hT.ne_zero _ _ hj)).symm.trans
      (congrArg (fun a : Γ => (a : WithTop Γ)) (naturalEntryValue_apply ν T i j hj)).symm
  have hC : ∑ y : Fin k, ν (T (rowsFrom r hk (x.succAbove y)) (colsTo (by omega) y.castSucc)) =
      ((∑ y : Fin k, w (r.val + (x.succAbove y).val) y.val : Γ) : WithTop Γ) := by
    rw [WithTop.coe_sum]
    refine sum_congr rfl fun y _ => ?_
    let i := rowsFrom r hk (x.succAbove y)
    let j := colsTo (n := n) (by omega) y.castSucc
    have hj : j ≤ i := (le_succAbove_val x y).trans (Nat.le_add_left _ _)
    change ν (T i j) = ↑(w i.val j.val)
    exact (coe_val0 ν (hT.ne_zero _ _ hj)).symm.trans
      (congrArg (fun a : Γ => (a : WithTop Γ)) (naturalEntryValue_apply ν T i j hj)).symm
  rw [hA, hC, ← coe_val0 ν hw, ← WithTop.coe_add, WithTop.coe_inj] at hval
  refine ⟨hw, ?_⟩
  rw [eq_sub_of_add_eq hval, sum_succAbove_sub, rotVal]
  have hxs : r.val + x.val = s.val := by dsimp [x]; omega
  rw [hxs, add_sub_cancel_left]

/-- The lower entries of the inverse target have strictly Monge values over any field. -/
theorem backwardRotation_strictMonge
    (ν : AddValuation K (WithTop Γ)) {g U Λ V : Mat (n := n) (K := K)}
    (hg : IsMongeTarget ν g) (hFac : IsFactor g U Λ V) :
    IsMongeTarget ν (backwardRotationTarget g U) := by
  let W := reverseTranspose (Ring.inverse V)
  let T := reverseTranspose g
  let B := backwardRotationTarget g U
  let w := naturalEntryValue ν T
  obtain ⟨Λi, hΛi, hΛr, hΛl⟩ := IsDiagUnit.exists_inv hFac.2.1
  have hΛ : Ring.inverse Λ = Λi := ring_inverse_eq hΛr hΛl
  have hW := reverseTranspose_upperUni hFac.2.2.1.ringInverse.1
  have hT := reverseTranspose_monge ν hg
  have hWT (r c : Fin n) (h : c.val + r.val + 1 < n) : (W * T) r c = 0 := by
    change (reverseTranspose (Ring.inverse V) * reverseTranspose g) r c = 0
    rw [← reverseTranspose_mul]
    rw [show g * Ring.inverse V = U * permBlock Fin.revPerm * Λ by
      rw [hFac.2.2.2, Matrix.mul_assoc _ V, hFac.2.2.1.ringInverse.2.2, Matrix.mul_one]]
    rw [reverseTranspose, mul_diag_apply hFac.2.1.1, mul_permBlock_apply]
    rw [Fin.revPerm_apply, Fin.rev_rev]
    have hr : r < c.rev := by rw [Fin.lt_def, Fin.val_rev]; omega
    rw [hFac.1.1 _ _ hr, zero_mul]
  have hLower := backwardRotation_lower hFac
  have hB (i j : Fin n) (h : j ≤ i) :
      B i j ≠ 0 ∧ val0 ν (B i j) = rotVal n w j.val i.val +
        (-w (n - 1 - i.val) (n - 1 - i.val) + val0 ν (Λi j.rev j.rev)) := by
    obtain ⟨hn, hv⟩ := upperInverse_values ν hT hW hWT j i h
    have he : B i j = W j i * Λi j.rev j.rev := by
      change backwardRotationTarget g U i j = _
      rw [backwardRotation_eq_inverse_factors hFac, hΛ, rev_conj_apply, mul_diag_apply hΛi]
      rfl
    have hOne := congrFun (congrFun hΛr j.rev) j.rev
    change (Λ * Λi) j.rev j.rev = _ at hOne
    rw [mul_diag_apply hΛi, Matrix.one_apply_eq] at hOne
    have hΛn := right_ne_zero_of_mul_eq_one hOne
    refine ⟨he.symm ▸ mul_ne_zero hn hΛn, ?_⟩
    rw [he, val0_mul ν hn hΛn, hv]
    abel
  refine ⟨hLower, fun i j hij => (hB i j hij).1, fun i j k l hjl hli hik => ?_⟩
  have hJI := hjl.le.trans hli
  have hLK := hli.trans hik.le
  have hJK := hJI.trans hik.le
  rw [← coe_val0 ν (hB i j hJI).1, ← coe_val0 ν (hB k l hLK).1,
    ← coe_val0 ν (hB i l hli).1, ← coe_val0 ν (hB k j hJK).1,
    ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_lt_coe,
    (hB i j hJI).2, (hB k l hLK).2, (hB i l hli).2, (hB k j hJK).2]
  have hx := rotVal_monge (strictMongeNat_entryValue ν hT) hjl hli hik k.isLt
  have hr : rotVal n w j.val i.val + rotVal n w l.val k.val <
      rotVal n w l.val i.val + rotVal n w j.val k.val := by
    simpa only [w, add_comm] using hx
  calc
    _ = rotVal n w j.val i.val + rotVal n w l.val k.val +
        (-w (n - 1 - i.val) (n - 1 - i.val) - w (n - 1 - k.val) (n - 1 - k.val) +
          val0 ν (Λi j.rev j.rev) + val0 ν (Λi l.rev l.rev)) := by abel
    _ < rotVal n w l.val i.val + rotVal n w j.val k.val +
        (-w (n - 1 - i.val) (n - 1 - i.val) - w (n - 1 - k.val) (n - 1 - k.val) +
          val0 ν (Λi j.rev j.rev) + val0 ν (Λi l.rev l.rev)) := add_lt_add_left hr _
    _ = _ := by abel

section Independence

variable [Module ℚ Γ]

private theorem naturalEntryValue_mem_span (ν : AddValuation K (WithTop Γ))
    (T : Mat (n := n) (K := K)) (i j : ℕ) :
    naturalEntryValue ν T i j ∈
      Submodule.span ℚ (Set.range fun e : LowerPos n => val0 ν (T e.row e.col)) := by
  by_cases h : j ≤ i ∧ i < n
  · rw [naturalEntryValue, dite_eq_left h]
    exact Submodule.subset_span ⟨LowerPos.mk ⟨i, h.2⟩ ⟨j, h.1.trans_lt h.2⟩ h.1, rfl⟩
  · rw [naturalEntryValue, dite_eq_right h]
    exact Submodule.zero_mem _

private theorem oppositeDiagonal_value_mem_span (ν : AddValuation K (WithTop Γ))
    {T U τ V : Mat (n := n) (K := K)} (hT : IsMongeTarget ν T) (hFac : IsFactor T U τ V)
    (i : Fin n) :
    val0 ν (τ i i) ∈ Submodule.span ℚ (Set.range fun e : LowerPos n => val0 ν (T e.row e.col)) := by
  classical
  let S := Submodule.span ℚ (Set.range fun e : LowerPos n => val0 ν (T e.row e.col))
  let k := i.val
  have hk : k + 1 ≤ n := i.isLt
  let R := botRows (k + 1) hk
  let c := leftCols (k + 1) hk
  let M := T.submatrix R c
  obtain ⟨ρ, hρ⟩ := exists_isUniqueLeast_corner hT (k + 1) hk
  have hDetNZ : M.det ≠ 0 := det_ne_zero_of_unique hρ
  have hEntry (j : Fin (k + 1)) : M (ρ j) j ≠ 0 := by
    intro he
    have hProd : ∏ j, M (ρ j) j = 0 := Finset.prod_eq_zero (mem_univ j) he
    have h := val_prod_eq_sum (v := ν) M ρ
    rw [hProd, ν.map_zero] at h
    exact hρ.1 h.symm
  have hDet : val0 ν M.det ∈ S := by
    have h := (val_det_sub_lt hρ).2
    change ν M.det = matchCost ν M ρ at h
    rw [← coe_val0 ν hDetNZ, matchCost, show (∑ j, ν (M (ρ j) j)) =
        ((∑ j, val0 ν (M (ρ j) j) : Γ) : WithTop Γ) by
          rw [WithTop.coe_sum]; exact sum_congr rfl fun j _ => (coe_val0 ν (hEntry j)).symm,
      WithTop.coe_inj] at h
    rw [h]
    refine S.sum_mem fun j _ => ?_
    exact Submodule.subset_span ⟨LowerPos.mk (R (ρ j)) (c j)
      (by by_contra hh; exact hEntry j (hT.zero _ _ (lt_of_not_ge hh))), rfl⟩
  have hAdjEq : M.adjugate (Fin.last k) 0 =
      (borderSq T R c).adjugate (Fin.last k) 0 := by
    rw [adjugate_eq_sum, adjugate_eq_sum]
    refine sum_congr rfl fun π _ => congrArg ((Equiv.Perm.sign π : K) * ·) ?_
    refine prod_congr rfl fun j hj => ?_
    change T (R (π j)) (c j) = borderSq T R c (π j) j
    rw [borderSq, ite_eq_right (ne_of_mem_erase hj)]
  have hAvail (j : Fin k) : c j.castSucc ≤ R ((0 : Fin (k + 1)).succAbove j) := by
    rw [Fin.succAbove_zero]
    change j.val ≤ n - (k + 1) + (j.val + 1)
    omega
  have hAvailNZ (j : Fin k) := hT.ne_zero _ _ (hAvail j)
  have hAdjVal := val_adj_border hT (botRows_strictMono hk) (leftCols_strictMono hk) 0 hAvailNZ
  change ν ((borderSq T R c).adjugate (Fin.last k) 0) =
    ∑ j : Fin k, ν (T (R ((0 : Fin (k + 1)).succAbove j)) (c j.castSucc)) at hAdjVal
  rw [← hAdjEq] at hAdjVal
  have hAdjNZ : M.adjugate (Fin.last k) 0 ≠ 0 := by
    intro he
    rw [he, ν.map_zero] at hAdjVal
    exact sum_val_ne_top (v := ν) _ (fun j _ => hAvailNZ j) hAdjVal.symm
  have hAdj : val0 ν (M.adjugate (Fin.last k) 0) ∈ S := by
    rw [← coe_val0 ν hAdjNZ, show (∑ j : Fin k,
        ν (T (R ((0 : Fin (k + 1)).succAbove j)) (c j.castSucc))) =
        ((∑ j : Fin k, val0 ν (T (R ((0 : Fin (k + 1)).succAbove j)) (c j.castSucc)) : Γ) :
          WithTop Γ) by
          rw [WithTop.coe_sum]; exact sum_congr rfl fun j _ => (coe_val0 ν (hAvailNZ j)).symm,
      WithTop.coe_inj] at hAdjVal
    rw [hAdjVal]
    exact S.sum_mem fun j _ => Submodule.subset_span ⟨LowerPos.mk _ _ (hAvail j), rfl⟩
  have hInv : M⁻¹ (Fin.last k) 0 = M.adjugate (Fin.last k) 0 / M.det := by
    rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul,
      div_eq_mul_inv, mul_comm]
  have hτ := corner_inv_scalar hT hFac.1 hFac.2.1 hFac.2.2.1 hFac.2.2.2 hk
  change M⁻¹ (Fin.last k) 0 * τ i i = 1 at hτ
  have hVal := congrArg (val0 ν) hτ
  rw [val0_mul ν (left_ne_zero_of_mul_eq_one hτ) (hFac.2.1.2 i).ne_zero, val0_one, hInv,
    val0_div_eq ν hAdjNZ hDetNZ] at hVal
  rw [eq_neg_of_add_eq_zero_right hVal]
  exact S.neg_mem (S.sub_mem hAdj hDet)

/-- The inverse target preserves independence of the lower entry values. -/
theorem backwardRotation_values_independent
    (ν : AddValuation K (WithTop Γ)) {g U τ V : Mat (n := n) (K := K)}
    (hg : IsMongeTarget ν g) (hFac : IsFactor g U τ V)
    (hω : LinearIndependent ℚ (fun e : LowerPos n => val0 ν (g e.row e.col))) :
    LinearIndependent ℚ
      (fun e : LowerPos n => val0 ν (backwardRotationTarget g U e.row e.col)) := by
  let J : Mat (n := n) (K := K) := permBlock Fin.revPerm
  let D : Mat (n := n) (K := K) := diagonal fun j => g j j
  let Di : Mat (n := n) (K := K) := diagonal fun j => (g j j)⁻¹
  let U' := J * (Ring.inverse g * D) * J
  let W := Ring.inverse U'
  let B := backwardRotationTarget g U
  let β (e : LowerPos n) := val0 ν (B e.row e.col)
  let S := Submodule.span ℚ (Set.range β)
  have hB := backwardRotation_strictMonge ν hg hFac
  have hFB : IsFactor B U' Di U :=
    backwardRotation_opposite_factor hFac.1 hg.zero (fun j => hg.ne_zero j j le_rfl)
  have hW := hFB.1.ringInverse.1
  have hWB (r c : Fin n) (h : c.val + r.val + 1 < n) : (W * B) r c = 0 := by
    have hEq : W * B = J * (Di * U) := by
      rw [hFB.2.2.2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        hFB.1.ringInverse.2.1, Matrix.one_mul, Matrix.mul_assoc]
    rw [hEq, permBlock_mul_apply]
    change (diagonal (fun i => (g i i)⁻¹) * U) r.rev c = _
    rw [Matrix.diagonal_mul,
      hFac.1.1 _ _ (show c < r.rev by rw [Fin.lt_def, Fin.val_rev]; omega), mul_zero]
  have hD (i : Fin n) : val0 ν (g i i) ∈ S := by
    have h := oppositeDiagonal_value_mem_span ν hB hFB i
    change val0 ν (Di i i) ∈ S at h
    simp only [Di, Matrix.diagonal_apply_eq, val0_inv ν (hg.ne_zero i i le_rfl)] at h
    exact neg_neg (val0 ν (g i i)) ▸ S.neg_mem h
  have hJ : J * J = 1 := permBlock_rev_mul_self
  have hgU : IsUnit g := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isLowerTriangular g hg.zero, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hg.ne_zero i i le_rfl
  have hGU : (g * J) * U' = D * J := by
    change (g * J) * (J * (Ring.inverse g * D) * J) = _
    calc
      _ = (g * (J * J) * Ring.inverse g) * D * J := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hJ, Matrix.mul_one, Ring.mul_inverse_cancel g hgU, Matrix.one_mul]
  have hG : g = D * (J * W * J) := by
    calc
      g = ((g * J) * (U' * W)) * J := by
        rw [hFB.1.ringInverse.2.2, Matrix.mul_one, Matrix.mul_assoc, hJ, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, hGU]; simp only [Matrix.mul_assoc]
  have hspan (e : LowerPos n) : val0 ν (g e.row e.col) ∈ S := by
    obtain ⟨hNZ, hVal⟩ := upperInverse_values ν hB hW hWB e.row.rev e.col.rev
      (Fin.rev_le_rev.2 e.col_le_row)
    have hInv : val0 ν (W e.row.rev e.col.rev) ∈ S := by
      rw [hVal, rotVal, add_sub_cancel_left]
      exact S.sum_mem fun i _ => S.sub_mem (naturalEntryValue_mem_span ν B _ _)
        (naturalEntryValue_mem_span ν B _ _)
    have hEntry : g e.row e.col = g e.row e.row * W e.row.rev e.col.rev := by
      calc
        _ = (D * (J * W * J)) e.row e.col := congrArg (fun M : Mat => M e.row e.col) hG
        _ = _ := by
          change (diagonal (fun j => g j j) * (J * W * J)) e.row e.col = _
          rw [Matrix.diagonal_mul, rev_conj_apply]
    rw [hEntry, val0_mul ν (hg.ne_zero _ _ le_rfl) hNZ]
    exact S.add_mem (hD _) hInv
  have hLE : Submodule.span ℚ (Set.range fun e : LowerPos n => val0 ν (g e.row e.col)) ≤ S :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr hspan)
  have : Module.Finite ℚ S := Module.Finite.span_of_finite _ (Set.finite_range β)
  have hDim := Submodule.finrank_mono hLE
  rw [finrank_span_eq_card hω] at hDim
  exact linearIndependent_iff_card_le_finrank_span.mpr hDim

omit [Module ℚ Γ] in
/-- On a Monge target, the finite lower entry valuations satisfy the strict Monge inequalities. -/
theorem strictMongeValue_of_isMongeTarget (ν : AddValuation K (WithTop Γ))
    {T : Mat (n := n) (K := K)} (hT : IsMongeTarget ν T) :
    IsStrictMongeValue (fun e : LowerPos n => val0 ν (T e.row e.col)) := by
  intro i k j l hjl hli hik
  have h := strictMongeNat_entryValue ν hT i.val j.val k.val l.val hjl hli hik k.isLt
  rw [naturalEntryValue_apply ν T i j (hjl.le.trans hli),
    naturalEntryValue_apply ν T k l (hli.trans hik.le), naturalEntryValue_apply ν T i l hli,
    naturalEntryValue_apply ν T k j ((hjl.le.trans hli).trans hik.le)] at h
  exact h

variable {m : ℕ}

/-- The inverse three-flag frame exists at every independent strictly Monge target. -/
theorem ThreeFlagSpanData.exists_backstep
    {ν : AddValuation K (WithTop Γ)} {u v w : Equiv.Perm (Fin (m + 1))}
    {g F G b : Mat (n := m + 1) (K := K)}
    (data : ThreeFlagSpanData ν (AddMonoidHom.id Γ) u v w g F G)
    (hbal : (BruhatIntervals.TypeA.permutationCoxeterSystem (m + 1)).length w =
      (BruhatIntervals.TypeA.permutationCoxeterSystem (m + 1)).length u +
        (BruhatIntervals.TypeA.permutationCoxeterSystem (m + 1)).length v)
    (hg : IsMongeTarget ν g)
    (hω : LinearIndependent ℚ (fun e : LowerPos (m + 1) => val0 ν (g e.row e.col)))
    (hb : InUpperBorel b) (he : g * G = F * b) :
    Nonempty (ThreeFlagSpanData ν (AddMonoidHom.id Γ) (Fin.revPerm * w) u (Fin.revPerm * v)
      (backwardRotationTarget g data.target.left.val)
      (permBlock Fin.revPerm * data.secondPath.repr)
        (data.target.left.inv * data.firstPath.repr)) := by
  let A := data.target
  let B := backwardRotationTarget g A.left.val
  have hFac : IsFactor g A.left.val A.diagonal.val A.right.val :=
    ⟨A.leftUni, A.diagUnit, A.rightUni, A.target_eq.symm.trans (congrArg Units.val A.matrix_eq)⟩
  have hB := backwardRotation_strictMonge ν hg hFac
  have hM := strictMongeValue_of_isMongeTarget ν hB
  exact data.exists_backstep_of_target_values hbal hb he hM
    (backwardRotation_values_independent ν hg hFac hω)

end Independence

end Counting
