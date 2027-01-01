module

public import SchubertCounting.Paper.CountingFixedJoinScalarOrdinary
public import SchubertCounting.Paper.CountingFixedJoinDetBinarySpec

/-! # The public signed scalar-order statement -/

@[expose] public section

namespace Counting.FixedJoin

open Complexity FPLinearAlgebra LinearProgramming Matrix SkewFields

noncomputable section

variable (B : FoldedFieldTable) {G R N : List Bool → ℕ}
  (hG : UnaryFn G) (hR : UnaryFn R) (hN : UnaryFn N)

/-- Read the signed costs with an additional sign bit, including the most negative
two's-complement word at the original input width. -/
def productScalarRawS (z A rows v CX CY : List Bool) (s W count : ℕ) : List Bool :=
  if s = 0 then
    let U := scalarProductWordWidth (FoldedTupleShape.pairJoinShape B hG hR hN z) s (W + 1)
    [true] ++ (List.range count).flatMap (fun _ => [true, false] ++ word U 0)
  else productScalarComputedS B hG hR hN z A rows v
    (productDetCostExtendS CX W 0 (G z)) (productDetCostExtendS CY W 0 (R z)) s W count

/-- Each inverse query of the empty square has zero output and infinite order. -/
theorem productScalarRawS_empty (z A rows v CX CY : List Bool) (W count : ℕ) :
    productScalarRawS B hG hR hN z A rows v CX CY 0 W count =
      productScalarOrdersCode (scalarProductWordWidth (FoldedTupleShape.pairJoinShape B hG hR hN z)
        0 (W + 1)) (some (List.replicate count ⊤)) := by
  have hRange : (List.range count).map (fun _ => (⊤ : WithTop ℤ)) = List.replicate count ⊤ := by
    simp only [List.map_const', List.length_range]
  rw [productScalarRawS, ite_eq_left rfl, productScalarOrdersCode, ← hRange, List.flatMap_map]
  rfl

/-- The signed batch tests ordinary generic fullness at every multiple of the
computed size. For a full pencil it encodes the least Laurent entry order of
each selected inverse block, with an invertible initial matrix for each
nonzero block. The normalized determinant order is independent of the size. -/
theorem productScalarRawS_correct (z : List Bool) (hv : B.Valid z) {s h : ℕ}
    (hNPos : 0 < N z) (hsN : s ≤ N z) (hh : 0 < h) (hH : productScalarH0 B hG hR hN z ∣ h)
    (C : Option (Fin (G z) ⊕ Fin (R z)) → Matrix (Fin s) (Fin s) (B.code.K z))
    (W : ℕ) (CX CY : List Bool) (v : Fin s → B.code.K z) (rows : List (Fin s → B.code.K z)) :
    let a := Sum.elim (fun i : Fin (G z) => wordInt (blockOf W CX i.val))
      (fun j : Fin (R z) => wordInt (blockOf W CY j.val))
    let packet := productScalarRawS B hG hR hN z (productAffineCode B.code C)
      (productRowsCode B.code rows) (productVectorCode B.code v) CX CY s W rows.length
    let U := scalarProductWordWidth (FoldedTupleShape.pairJoinShape B hG hR hN z) s (W + 1)
    let O := scalarOrdinarySquare C a h h
    let K := TensorGenField (B.code.K z) (Fin (G z)) (Fin (R z)) h h
    (packet.headD false = true ↔ IsUnit O) ∧
    normalizedDetOrder (h * h) (detOrder O) =
      WithTop.map (fun d : ℤ => (d : ℚ)) (detOrder (twoGroupCostedPencil C a)) ∧
    ∀ (A : (Matrix ((Fin s × Fin h) × Fin h) ((Fin s × Fin h) × Fin h) (Laur K))ˣ),
      A.val = O →
      let output := fun u : Fin s → B.code.K z =>
        scalarTensorOutput (algebraMap (B.code.K z) K ∘ u) (algebraMap (B.code.K z) K ∘ v) (A⁻¹).val
      let order := fun u => Finset.univ.inf fun ij : ((Unit × Fin h) × Fin h) ×
          ((Unit × Fin h) × Fin h) =>
        ordL (output u ij.1 ij.2)
      packet = productScalarOrdersCode U (some (rows.map order)) ∧
        ∀ u, ExactScalarProfile (output u) (order u) ∧
          (∀ d : ℤ, order u = ↑d → Fits U d) := by
  dsimp only
  by_cases hzero : s = 0
  · subst s
    let k := B.code.K z
    let a := Sum.elim (fun i : Fin (G z) => wordInt (blockOf W CX i.val))
      (fun j : Fin (R z) => wordInt (blockOf W CY j.val))
    let E := TensorGenField k (Fin (G z)) (Fin (R z)) h h
    let Q := scalarOrdinarySquare C a h h
    let packet := productScalarRawS B hG hR hN z (productAffineCode B.code C)
      (productRowsCode B.code rows) (productVectorCode B.code v) CX CY 0 W rows.length
    let U := scalarProductWordWidth (FoldedTupleShape.pairJoinShape B hG hR hN z) 0 (W + 1)
    have hPkt : packet = productScalarOrdersCode U (some (List.replicate rows.length ⊤)) :=
      productScalarRawS_empty B hG hR hN _ _ _ _ _ _ _ _
    have hQ : IsUnit Q := by
      have hEq : Q = 1 := Matrix.ext fun i _ => Fin.elim0 i.1.1
      rw [hEq]
      exact isUnit_one
    refine ⟨?_, ?_, ?_⟩
    · change packet.headD false = true ↔ IsUnit Q
      rw [hPkt]
      exact iff_of_true rfl hQ
    · have hDet := (productScalarOrdinaryStable B hG hR hN z hv hNPos hsN hh hH C a).1
      rw [hDet, normalizedDetOrder_scale (Nat.mul_pos hh hh)]
    · intro A _
      let O (u : Fin 0 → k) :=
          scalarTensorOutput (algebraMap k E ∘ u) (algebraMap k E ∘ v) (A⁻¹).val
      let d (u : Fin 0 → k) :=
        Finset.univ.inf fun ij : ((Unit × Fin h) × Fin h) × ((Unit × Fin h) × Fin h) =>
            ordL (O u ij.1 ij.2)
      have hUniv : (Finset.univ : Finset ((Fin 0 × Fin h) × Fin h)) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun i _ => Fin.elim0 i.1.1
      have hO (u) : O u = 0 := by
        refine Matrix.ext fun i j => ?_
        simp only [O, scalarTensorOutput, Matrix.mul_apply, hUniv, Finset.sum_empty,
            Matrix.zero_apply]
      have hd (u) : d u = ⊤ := by simp [d, hO u, ordL]
      have hRows : rows.map d = List.replicate rows.length ⊤ :=
        (List.map_congr_left (fun u _ => hd u)).trans (by simp only [List.map_const'])
      change packet = productScalarOrdersCode U (some (rows.map d)) ∧ _
      refine ⟨hPkt.trans (congrArg (fun L => productScalarOrdersCode U (some L)) hRows.symm), ?_⟩
      intro u
      exact ⟨Or.inl ⟨hd u, hO u⟩, fun _ he => (WithTop.top_ne_coe ((hd u).symm.trans he)).elim⟩
  have hs : 0 < s := Nat.pos_of_ne_zero hzero
  let k := B.code.K z
  let aX : ℕ → ℤ := fun i => wordInt (blockOf W CX i)
  let aY : ℕ → ℤ := fun i => wordInt (blockOf W CY i)
  let a := Sum.elim (fun i : Fin (G z) => aX i.val) (fun j : Fin (R z) => aY j.val)
  let U := scalarProductWordWidth (FoldedTupleShape.pairJoinShape B hG hR hN z) s (W + 1)
  have hX (i : Fin (G z)) : Fits (W + 1) (aX i.val) := by
    simpa only [aX, length_blockOf] using productDetCost_fits_extra (blockOf W CX i.val)
  have hY (j : Fin (R z)) : Fits (W + 1) (aY j.val) := by
    simpa only [aY, length_blockOf] using productDetCost_fits_extra (blockOf W CY j.val)
  have ⟨hFail, hFull⟩ :=
      productScalarComputedS_correct B hG hR hN z hv hs hsN C W aX aY hX hY v rows
  have ⟨hDet, hProf⟩ := productScalarOrdinaryStable B hG hR hN z hv hNPos hsN hh hH C a
  have hTest : IsUnit (scalarOrdinarySquare C a h h) ↔ IsUnit (twoGroupCostedPencil C a) := by
    apply not_iff_not.mp
    rw [← detOrder_eq_top_iff, ← detOrder_eq_top_iff, hDet]
    change scaleDetOrder (h * h) (detOrder (twoGroupCostedPencil C a)) =
      scaleDetOrder (h * h) (⊤ : WithTop ℤ) ↔ detOrder (twoGroupCostedPencil C a) = ⊤
    exact (scaleDetOrder_injective_of_pos (Nat.mul_pos hh hh)).eq_iff
  let packet := productScalarRawS B hG hR hN z (productAffineCode B.code C)
    (productRowsCode B.code rows) (productVectorCode B.code v) CX CY s W rows.length
  have hPacket : packet = productScalarComputedS B hG hR hN z (productAffineCode B.code C)
      (productRowsCode B.code rows) (productVectorCode B.code v)
      (vecStr (W + 1) aX (G z)) (vecStr (W + 1) aY (R z)) s W rows.length := by
    simp only [packet, productScalarRawS, productDetCostExtendS, hs.ne', ite_false,
        Nat.zero_add, aX, aY]
  refine ⟨?_, ?_, ?_⟩
  · change packet.headD false = true ↔ IsUnit (scalarOrdinarySquare C a h h)
    rw [hTest]
    by_cases h : IsUnit (twoGroupCostedPencil C a)
    · rw [hPacket.trans (hFull h).1]
      simp [productScalarOrdersCode, h]
    · rw [hPacket.trans (hFail h)]
      simp [h]
  · rw [hDet, normalizedDetOrder_scale (Nat.mul_pos hh hh)]
  · intro A hA
    let E := TensorGenField k (Fin (G z)) (Fin (R z)) h h
    let O (u : Fin s → k) := scalarTensorOutput (algebraMap k E ∘ u) (algebraMap k E ∘ v) (A⁻¹).val
    let d (u : Fin s → k) :=
      Finset.univ.inf fun ij : ((Unit × Fin h) × Fin h) × ((Unit × Fin h) × Fin h) =>
          ordL (O u ij.1 ij.2)
    let _ : Nonempty (Fin h) := ⟨⟨0, hh⟩⟩
    have he (u : Fin s → k) : d u = productScalarIntrinsicOrder C a u v :=
      (hProf u v A hA).min_eq
    have hC := hFull (hTest.mp (hA ▸ A.isUnit))
    refine ⟨(hPacket.trans hC.1).trans (congrArg (fun L => productScalarOrdersCode U (some L))
      (List.map_congr_left fun u _ => (he u).symm)), ?_⟩
    intro u
    have hu : ExactScalarProfile (O u) (productScalarIntrinsicOrder C a u v) := hProf u v A hA
    rw [← he u] at hu
    exact ⟨hu, fun d hd => hC.2 u d ((he u).symm.trans hd)⟩

end

end Counting.FixedJoin
