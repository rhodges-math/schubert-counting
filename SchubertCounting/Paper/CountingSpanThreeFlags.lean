module

public import SchubertCounting.Paper.CountingSpanFlagTensor
public import SchubertCounting.Paper.CountingSpanFlagDimension
public import SchubertCounting.Paper.CountingValuedChartUpper

/-! # The three-flag span proposition over a valued division ring -/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals BruhatIntervals.TypeA

variable {m : ℕ} {K Γ V : Type*} [DivisionRing K] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] [AddCommGroup V] [Module ℚ V]

/-- An upper triangular matrix with nonzero diagonal, viewed as a matrix unit. -/
private noncomputable def flagBorelUnit
    (B : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (hB : InUpperBorel B) :
    (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ :=
  ⟨B, hB.exists_inv.choose, hB.exists_inv.choose_spec.2.2, hB.exists_inv.choose_spec.2.1⟩

/-- Chart parameters and transition data for the three-flag span proposition. -/
structure ThreeFlagSpanData (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (u v w : Equiv.Perm (Fin (m + 1)))
    (g F G : Matrix (Fin (m + 1)) (Fin (m + 1)) K) where
  /-- Opposite triangular factors of the target and its full-rank tensor. -/
  target : MongeTargetLift ν ψ g
  /-- The chart path of the first flag. -/
  firstPath : DeodharPath K (Fin.revPerm * u) (Fin.revPerm * w)
  /-- The chart path of the second flag. -/
  secondPath : DeodharPath K (Fin.revPerm * v) (Fin.revPerm * w)
  /-- The chart path of the third flag. -/
  thirdPath : DeodharPath K (Fin.revPerm * u) (Fin.revPerm * (Fin.revPerm * v))
  /-- The upper transition to the original first representative. -/
  firstRight : Matrix (Fin (m + 1)) (Fin (m + 1)) K
  /-- The upper transition to the original second representative. -/
  secondRight : Matrix (Fin (m + 1)) (Fin (m + 1)) K
  /-- The upper transition to the third representative in the first chart coordinates. -/
  thirdRight : Matrix (Fin (m + 1)) (Fin (m + 1)) K
  /-- The first transition is upper triangular with nonzero diagonal. -/
  firstRightBorel : InUpperBorel firstRight
  /-- The second transition is upper triangular with nonzero diagonal. -/
  secondRightBorel : InUpperBorel secondRight
  /-- The third transition is upper triangular with nonzero diagonal. -/
  thirdRightBorel : InUpperBorel thirdRight
  /-- The first path represents the original first flag. -/
  first_eq : F = firstPath.repr * firstRight
  /-- The second path represents the original second flag. -/
  second_eq : G = secondPath.repr * secondRight
  /-- The third flag is obtained from the first flag by the inverse of the left target factor. -/
  third_eq : target.left.val * (thirdPath.repr * thirdRight) = firstPath.repr
  /-- The first chart has no descents. -/
  first_stays : firstPath.steps.count .down = 0
  /-- The second chart has no descents. -/
  second_stays : secondPath.steps.count .down = 0
  /-- The third chart has no descents. -/
  third_stays : thirdPath.steps.count .down = 0
  /-- The omission values and the opposite diagonal values are independent. -/
  independent : LinearIndependent ℚ
    (threeFlagValueList ν ψ firstPath secondPath thirdPath target.diagonal.val).get
  /-- The full list of values spans precisely the target value space. -/
  span_eq : Submodule.span ℚ (Set.range fun e : LowerPos (m + 1) => ψ (val0 ν (g e.row e.col))) =
    Submodule.span ℚ
      (Set.range (threeFlagValueList ν ψ firstPath secondPath thirdPath target.diagonal.val).get)

/-- Independent strictly Monge target values force three descent-free charts and are spanned
by their omission values together with the opposite diagonal. -/
theorem exists_threeFlagSpan (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    {u v w : Equiv.Perm (Fin (m + 1))}
    (hbal : (permutationCoxeterSystem (m + 1)).length w =
      (permutationCoxeterSystem (m + 1)).length u + (permutationCoxeterSystem (m + 1)).length v)
    {g F G b : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    (hgl : ∀ i j, i < j → g i j = 0) (hgz : ∀ i j, j ≤ i → g i j ≠ 0)
    (hm : IsStrictMongeValue (fun e : LowerPos (m + 1) => val0 ν (g e.row e.col)))
    (hi : LinearIndependent ℚ (fun e : LowerPos (m + 1) => ψ (val0 ν (g e.row e.col))))
    (hF : InRichardson (Fin.revPerm * u) (Fin.revPerm * w) F)
    (hG : InRichardson (Fin.revPerm * v) (Fin.revPerm * w) G)
    (hb : InUpperBorel b) (he : g * G = F * b) :
    Nonempty (ThreeFlagSpanData ν ψ u v w g F G) := by
  obtain ⟨A⟩ := exists_mongeTargetLift ν ψ hgl hgz hm hi
  obtain ⟨f, bF, hbF, hf⟩ := exists_deodharPath hF
  obtain ⟨y, bG, hbG, hy⟩ := exists_deodharPath hG
  obtain ⟨FF, hFF⟩ := f.exists_flagLift ν ψ
  obtain ⟨GG, hGG⟩ := y.exists_flagLift ν ψ
  let U₁ := flagBorelUnit bF hbF
  let U₂ := flagBorelUnit bG hbG
  let U₃ := flagBorelUnit b hb
  let B := U₁ * U₃ * U₂⁻¹
  have hB : InUpperBorel B.val := (hbF.mul hb).mul hbG.unit_inv_mem
  have h₃ : A.target * GG.repr = FF.repr * B := by
    have h₃' : A.target * GG.repr * U₂ = FF.repr * U₁ * U₃ := Units.ext (by
      simp only [Units.val_mul, A.target_eq, hGG, hFF]
      change g * y.repr * bG = f.repr * bF * b
      simpa only [hf, hy, Matrix.mul_assoc] using he)
    apply mul_right_cancel (b := U₂)
    rw [h₃']
    simp [B, mul_assoc]
  have hA : g = A.left.val * permBlock Fin.revPerm * A.diagonal.val * A.right.val :=
    A.target_eq.symm.trans (congrArg Units.val A.matrix_eq)
  have hpre : f.repr = g * y.repr * B.inv := by
    have hu : FF.repr = A.target * GG.repr * B⁻¹ := by
      rw [h₃, mul_assoc, mul_inv_cancel, mul_one]
    have hh := congrArg Units.val hu
    change FF.repr.val = A.target.val * GG.repr.val * B.inv at hh
    rwa [hFF, A.target_eq, hGG] at hh
  obtain ⟨C, hC, hAC⟩ := inRichardson_thirdFlag A.leftUni A.diagUnit A.rightUni hA
    f.inRichardson.1 y.inRichardson.1 hB.unit_inv_mem hpre
  obtain ⟨z, bH, hbH, hz⟩ := exists_deodharPath hC
  obtain ⟨HH, hHH⟩ := z.exists_flagLift ν ψ
  let U₄ := flagBorelUnit bH hbH
  let B₁ := U₄⁻¹
  let B₂ := U₄ * B
  have hB₁ : InUpperBorel B₁.val := hbH.unit_inv_mem
  have hB₂ : InUpperBorel B₂.val := hbH.mul hB
  have h₁' : A.left * HH.repr * U₄ = FF.repr := Units.ext (by
    simp only [Units.val_mul, hHH, hFF]
    change A.left.val * z.repr * bH = f.repr
    rw [Matrix.mul_assoc, ← hz, hAC])
  have h₁ : A.left * HH.repr = FF.repr * B₁ := by
    rw [← h₁']
    simp [B₁, mul_assoc]
  have h₂ : permMatrixUnit K (m + 1) Fin.revPerm * A.diagonal * A.right * GG.repr =
      HH.repr * B₂ := by
    apply mul_left_cancel (a := A.left)
    calc
      _ = A.target * GG.repr := by rw [A.matrix_eq]; simp only [mul_assoc]
      _ = FF.repr * B := h₃
      _ = _ := by rw [← h₁']; simp only [B₂, mul_assoc]
  have h₃'' : A.target * GG.repr = FF.repr * (B₁ * B₂) := by
    rw [h₃]
    simp [B₁, B₂, ← mul_assoc]
  let p := threeFlagValueList ν ψ f y z A.diagonal.val
  let S := Submodule.span ℚ (Set.range p.get)
  have hp {x : V} (hx : x ∈ p) : x ∈ S :=
    Submodule.subset_span (List.mem_iff_get.mp hx)
  have hf' (x : V) (hx : x ∈ chartOmissionValues ν ψ f.steps f.coeff) : x ∈ S :=
    hp (List.mem_append_left _ hx)
  have hy' (x : V) (hx : x ∈ chartOmissionValues ν ψ y.steps y.coeff) : x ∈ S :=
    hp (List.mem_append_right _ (List.mem_append_left _ hx))
  have hz' (x : V) (hx : x ∈ chartOmissionValues ν ψ z.steps z.coeff) : x ∈ S :=
    hp (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hx)))
  have hΛ : RowDiagValuesIn ν ψ S A.diagonal.val := by
    intro j
    exact hp (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_ofFn.mpr ⟨j, rfl⟩))))
  have ht := chartFlag_tensor_mem FF GG HH A hgl (fun i => hgz i i le_rfl)
    hB₁ hB₂ hf' hy' hz' hΛ h₁ h₂ h₃''
  obtain ⟨hdF, hdG, hdH, hli, hs⟩ := threeFlagValueList_dimension ν ψ hbal f y z A.diagonal.val
    _ hi (A.target_values_mem ht)
  exact ⟨⟨A, f, y, z, bF, bG, bH, hbF, hbG, hbH, hf, hy, by rw [← hz, hAC],
    hdF, hdG, hdH, hli, hs⟩⟩

end Counting
