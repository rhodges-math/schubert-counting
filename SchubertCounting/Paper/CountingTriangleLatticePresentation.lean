module

public import SchubertCounting.Paper.CountingTriangleLatticeIdentity
public import SchubertCounting.Paper.CountingTriangleLatticeRepresentatives
public import SchubertCounting.Paper.CountingTriangleLatticeTargetBridge

/-! # The integral tensor presentation from the three distinguished charts -/

@[expose] public section

namespace Counting

open Matrix
open scoped TensorProduct

variable {ι V : Type*} [AddCommGroup V]

/-- The two increment lists of a pivot trace contain one pair per omission. -/
theorem PivotTrace.length_eq {a b : ι → V} {p q : List V} (t : PivotTrace a b p q) :
    p.length = q.length := by
  induction t with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- Viewing the positions of a list as a finite type preserves its integral span. -/
theorem chartIntegralSpan_eq_closure_get (p : List V) :
    chartIntegralSpan p = AddSubgroup.closure (Set.range p.get) := by
  unfold chartIntegralSpan
  congr 1
  ext v
  exact List.mem_iff_get

private theorem chartIntegralSpan_append_ofFn {n : ℕ} (p : List V) (a : Fin n → V) :
    chartIntegralSpan (p ++ List.ofFn a) = chartIntegralSpan p ⊔
      AddSubgroup.closure (Set.range a) := by
  have h : {v | v ∈ p ++ List.ofFn a} = {v | v ∈ p} ∪ Set.range a := by
    ext v
    simp [List.mem_ofFn]
  rw [chartIntegralSpan, h, AddSubgroup.closure_union]
  rfl

variable [Module ℚ V]

private noncomputable def listPair (p q : List V) : V ⊗[ℚ] V :=
  (List.zipWith (fun u v => u ⊗ₜ[ℚ] v) p q).sum

private theorem listPair_append {p q : List V} (h : p.length = q.length) (r s : List V) :
    listPair (p ++ r) (q ++ s) = listPair p q + listPair r s := by
  induction p generalizing q with
  | nil => cases q <;> simp_all [listPair]
  | cons x p ih =>
      cases q with
      | nil => simp at h
      | cons y q =>
          have h' : p.length = q.length := by simpa using h
          simpa only [listPair, List.cons_append, List.zipWith_cons_cons, List.sum_cons,
            ← add_assoc] using congrArg (fun t => x ⊗ₜ[ℚ] y + t) (ih h')

private theorem listPair_neg_right (p q : List V) :
    listPair p (q.map Neg.neg) = -listPair p q := by
  induction p generalizing q with
  | nil => simp [listPair]
  | cons x p ih =>
      cases q with
      | nil => simp [listPair]
      | cons y q =>
          simp only [listPair, List.map_cons, List.zipWith_cons_cons, List.sum_cons,
            TensorProduct.tmul_neg, neg_add] at ih ⊢
          rw [ih]

private theorem listPair_ofFn {n : ℕ} (a b : Fin n → V) :
    listPair (List.ofFn a) (List.ofFn b) = pivotPairing a b := by
  have h : List.zipWith (fun u v => u ⊗ₜ[ℚ] v) (List.ofFn a) (List.ofFn b) =
      List.ofFn (fun i => a i ⊗ₜ[ℚ] b i) := by
    apply List.ext_getElem
    · simp
    · intro i _ _
      simp
  unfold listPair pivotPairing
  rw [h, List.sum_ofFn]

variable {m : ℕ} {K Γ : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ]

local notation "U" => (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ

/-- The two lists in the triangle formula pair to the target tensor and each generate
the lattice of the three omission lists and the opposite diagonal. -/
theorem ThreeFlagSpanData.exists_triangle_tensorLists
    {ν : AddValuation K (WithTop Γ)} {ψ : Γ →+ V} {u v w : Equiv.Perm (Fin (m + 1))}
    {g F G b : Matrix (Fin (m + 1)) (Fin (m + 1)) K} (D : ThreeFlagSpanData ν ψ u v w g F G)
    (hb : InUpperBorel b) (he : g * G = F * b) (hgl : ∀ i j, i < j → g i j = 0)
    (hgd : ∀ i, g i i ≠ 0) :
    let t := threeFlagValueList ν ψ D.firstPath D.secondPath D.thirdPath D.target.diagonal.val
    ∃ p q : List V, p.length = t.length ∧ p.length = q.length ∧
      chartIntegralSpan p = chartIntegralSpan t ∧ chartIntegralSpan q = chartIntegralSpan t ∧
      D.target.tensor + rowDiagTensor ν ψ g g =
        (List.zipWith (fun u v => u ⊗ₜ[ℚ] v) p q).sum := by
  intro t
  obtain ⟨X₀, C_F, C_G, C_H, hX, hCF, hCG, hCH, hF, hG, hH⟩ :=
    D.exists_normalized_triangle hb he
  let A := D.target
  let B := A.diagonal * A.right
  let σ := Fin.revPerm * v
  let R := permMatrixUnit K (m + 1) Fin.revPerm * B
  let X := X₀ * permMatrixUnit K (m + 1) σ
  let δ := matrixDiagonalValues ν ψ A.target
  let d (Y : U) := matrixPivotValues ν ψ Y
  let opp := matrixDiagonalValues ν ψ B ∘ Fin.revPerm
  let x := chartOmissionValues ν ψ D.firstPath.steps D.firstPath.coeff
  let y := chartOmissionValues ν ψ D.secondPath.steps D.secondPath.coeff
  let z := chartOmissionValues ν ψ D.thirdPath.steps D.thirdPath.coeff
  have htF : (A.target * X).val = D.firstPath.repr * C_F.val := hF
  have htG : X.val = D.secondPath.repr * C_G.val := hG
  have htH : (R * X).val = D.thirdPath.repr * C_H.val := hH
  obtain ⟨ηF, trF, hTF⟩ := D.firstPath.exists_omission_tensor_of_repr ν ψ hCF htF
  obtain ⟨ηG, trG, hTG⟩ := D.secondPath.exists_omission_tensor_of_repr ν ψ hCG htG
  obtain ⟨ηH, trH, hTH⟩ := D.thirdPath.exists_omission_tensor_of_repr ν ψ hCH htH
  have hfactor : A.target = A.left * R := by
    rw [A.matrix_eq]
    simp only [R, B, mul_assoc]
  have hB : InUpperBorel B.val := A.diagUnit.inUpperBorel.mul A.rightUni.inUpperBorel
  have hgL (i j) (hij : i < j) : A.target.val i j = 0 := by
    rw [A.target_eq]
    exact hgl i j hij
  have hgD (i) : A.target.val i i ≠ 0 := by
    rw [A.target_eq]
    exact hgd i
  obtain ⟨h0, hδ, hs, ho⟩ := matrixTriangle_pivot_endpoints
    ν ψ hfactor A.leftUni hB hX hgL hgD σ
  rw [h0] at trG
  rw [hs] at trF
  rw [ho] at trH
  obtain ⟨hp, hq⟩ := triangle_generators_eq trG trF trH (congrFun hδ)
  let p := x ++ (y ++ (z ++ List.ofFn δ))
  let q := ηF.map Neg.neg ++ (ηG ++ (ηH ++ List.ofFn (d (A.target * X))))
  have hp' : chartIntegralSpan p = triangleGenerators x y z δ := by
    simpa only [p, triangleGenerators, ← List.append_assoc] using
      chartIntegralSpan_append_ofFn (x ++ y ++ z) δ
  have hq' : chartIntegralSpan q =
      triangleGenerators (ηF.map Neg.neg) ηG ηH (d (A.target * X)) := by
    simpa only [q, triangleGenerators, ← List.append_assoc] using
      chartIntegralSpan_append_ofFn (ηF.map Neg.neg ++ ηG ++ ηH) (d (A.target * X))
  let diagValues := matrixDiagonalValues ν ψ A.diagonal
  have hOpp : opp = diagValues ∘ Fin.revPerm := by
    funext i
    simp only [opp, diagValues, Function.comp_apply, matrixDiagonalValues, B, Units.val_mul,
      IsUpper.mul_apply_self A.diagUnit.inUpperBorel.1 A.rightUni.1, A.rightUni.2, mul_one]
  have ht : triangleGenerators x y z opp = chartIntegralSpan t := by
    rw [triangleGenerators, hOpp, Set.range_comp,
      Set.range_eq_univ.mpr Fin.revPerm.surjective, Set.image_univ]
    change chartIntegralSpan (x ++ y ++ z) ⊔ AddSubgroup.closure (Set.range diagValues) =
      chartIntegralSpan (x ++ (y ++ (z ++ List.ofFn diagValues)))
    simpa only [List.append_assoc] using
      (chartIntegralSpan_append_ofFn (x ++ y ++ z) diagValues).symm
  have hx : x.length = ηF.length := trF.length_eq
  have hy : y.length = ηG.length := trG.length_eq
  have hz : z.length = ηH.length := trH.length_eq
  refine ⟨p, q, ?_, ?_, hp'.trans (hp.trans ht), hq'.trans (hq.trans ht), ?_⟩
  · simp only [p, t, threeFlagValueList, x, y, z, List.length_append, List.length_ofFn]
  · simp only [p, q, List.length_append, List.length_map, List.length_ofFn, hx, hy, hz]
  have hT := matrixExchangeTensor_triangle ν ψ hfactor A.leftUni hB hX hgL hgD (insertionWord σ)
  dsimp only at hT
  rw [wordPerm_insertionWord] at hT
  change matrixExchangeTensor ν ψ A.target + pivotPairing δ δ =
    matrixExchangeTensor ν ψ (A.target * X) - matrixExchangeTensor ν ψ X -
      matrixExchangeTensor ν ψ (R * X) + pivotPairing δ (d (A.target * X)) at hT
  rw [← A.tensor_eq_exchangeTensor ν ψ, hTF, hTG, hTH] at hT
  have hgDiag : rowDiagTensor ν ψ g g = pivotPairing δ δ :=
    congrArg (fun M => rowDiagTensor ν ψ M M) A.target_eq.symm
  rw [hgDiag, hT]
  change -listPair x ηF - -listPair y ηG - -listPair z ηH +
    pivotPairing δ (d (A.target * X)) = listPair p q
  have hx' : x.length = (ηF.map Neg.neg).length := by rwa [List.length_map]
  rw [show p = x ++ (y ++ (z ++ List.ofFn δ)) from rfl,
    show q = ηF.map Neg.neg ++ (ηG ++ (ηH ++ List.ofFn (d (A.target * X)))) from rfl,
    listPair_append hx', listPair_append hy, listPair_append hz, listPair_neg_right,
    listPair_ofFn]
  abel

end Counting
