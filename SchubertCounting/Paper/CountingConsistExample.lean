module

public import SchubertCounting.Paper.CountingLabelFiberExample
public import SchubertCounting.Paper.CountingConsistDef

/-! # A consistent label whose fiber contains a nonsolution (Example 2.45)

For `w = (213, 132; 231)`, `L_F = Id + x E₃₁` and `L_G = Id + y E₃₂`, the anchor equations are
`g₃₁ = x g₁₁` and `g₃₃ = -y⁻¹ g₃₂` (`ex1_chart_solution_iff`), and the label `L` with blocks
`{11,31}, {21}, {22}, {32,33}` and `𝓔 = diag(1,-1)` is `ex1ChartLabel`.

* `ex1ScaledTarget c g`: the matrix `h` obtained from `g` by replacing `g₃₁` with `c g₃₁`.
* `ex_label`: **Example 2.45**.
-/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals.TypeA

variable {k K : Type} [Field k] [Field K] [Algebra k K]
variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

private theorem ex1_bruhatA : (permutationCoxeterSystem 3).BruhatLE ex1Z ex1A := by
  rw [permutation_bruhat_iff_ranks]
  decide

private theorem ex1_bruhatA' : (permutationCoxeterSystem 3).BruhatLE ex1Z ex1A' := by
  rw [permutation_bruhat_iff_ranks]
  decide

/-- A lower triangular matrix with nonzero diagonal lies in `im Inc(q)` exactly when `q` is a
chart solution for it. -/
theorem ex1_mem_range_iff (H : Matrix (Fin 3) (Fin 3) K) (hH : IsLowerTri H)
    (hd : ∀ i, H i i ≠ 0) (q : Fin (numParams ex1A ex1A' ex1Z) → K) (hq : ∀ i, q i ≠ 0) :
    (fun e : LowerPos 3 => H e.row e.col) ∈
        LinearMap.range (paramMatrix ex1A ex1A' ex1Z q).mulVecLin ↔
      ChartSolution ex1A ex1A' ex1Z H q := by
  rw [chartSolution_iff ex1_bruhatA ex1_bruhatA' hH hd]
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨hq, s, fun e => (congrFun hs e).symm⟩
  · rintro ⟨-, s, hs⟩
    exact ⟨s, funext fun e => (hs e).symm⟩

/-- The matrix obtained from `g` by replacing `g₃₁` with `c g₃₁`. -/
def ex1ScaledTarget (c : K) (T : Matrix (Fin 3) (Fin 3) K) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j => if i = 2 ∧ j = 0 then c * T i j else T i j

/-- **Example 2.45.** For `w = (213, 132; 231)` and a lower triangular `g` with nonzero entries,
`q = (x, y) = (g₃₁/g₁₁, -g₃₂/g₃₃)` is a solution, so `L` is consistent; it has weight one. For
`λ ∈ 𝕜^× ∖ {1}`, the pair `(λx, y)` lies in `Par_ω(L)`, the matrix `h` obtained from `g` by
replacing `g₃₁` with `λ g₃₁` lies in `im Inc(λx, y)` while `g` does not, and the entries of `h`
have the valuations of those of `g`. -/
theorem ex_label (ν : AddValuation K (WithTop Γ)) (T : Matrix (Fin 3) (Fin 3) K)
    (hT : IsLowerTri T) (hg : ∀ e : LowerPos 3, T e.row e.col ≠ 0)
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0) (l : k) (hl0 : l ≠ 0) (hl1 : l ≠ 1) :
    let x := T 2 0 / T 0 0
    let y := -T 2 1 / T 2 2
    let c := algebraMap k K l
    let H := ex1ScaledTarget c T
    let ParL := PrescribedLabelFiber ν ex1ChartLabel (fun e : LowerPos 3 => T e.row e.col)
    (ChartSolution ex1A ex1A' ex1Z T (ex1ExampleParams x y) ∧
      IsConsistentLabel ex1A ex1A' ex1Z ν ex1ChartLabel T ∧ ex1ChartLabel.weight = 1) ∧
    ∃ q' : ParL, q'.1 = ex1ExampleParams (c * x) y ∧
      (fun e : LowerPos 3 => H e.row e.col) ∈
        LinearMap.range (paramMatrix ex1A ex1A' ex1Z q'.1).mulVecLin ∧
      (fun e : LowerPos 3 => T e.row e.col) ∉
        LinearMap.range (paramMatrix ex1A ex1A' ex1Z q'.1).mulVecLin ∧
      ∀ p : LowerPos 3, ν (H p.row p.col) = ν (T p.row p.col) := by
  intro x y c H ParL
  have hc0 : c ≠ 0 := (map_ne_zero_iff _ (algebraMap k K).injective).mpr hl0
  have hc1 : c ≠ 1 := fun h => hl1 ((algebraMap k K).injective (h.trans (map_one _).symm))
  have hcv : ν c = 0 := hConst l hl0
  obtain ⟨q, q', hqv, hq'v, hsol, hnsol⟩ :=
    ex_label_scaled_fiber ν T hT hg (Units.mk0 c hc0) hc1 hcv
  have hd (i : Fin 3) : T i i ≠ 0 := hg (LowerPos.mk i i le_rfl)
  have h00 : T 0 0 ≠ 0 := hd 0
  have h22 : T 2 2 ≠ 0 := hd 2
  have hx : x ≠ 0 := div_ne_zero (hg ex1Pos31) h00
  have hy : y ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hg ex1Pos32)) h22
  have hH (i j : Fin 3) (h : ¬ (i = 2 ∧ j = 0)) : H i j = T i j := by
    change (if i = 2 ∧ j = 0 then c * T i j else T i j) = T i j
    simp only [h, ite_false]
  have hH20 : H 2 0 = c * T 2 0 := by
    change (if (2 : Fin 3) = 2 ∧ (0 : Fin 3) = 0 then c * T 2 0 else T 2 0) = _
    simp only [and_self, ite_true]
  have hLow : IsLowerTri H := fun i j hij => by
    rw [hH i j fun h => by rw [h.1, h.2] at hij; exact absurd hij (by decide)]
    exact hT i j hij
  have hDiag (i : Fin 3) : ¬ (i = 2 ∧ i = 0) := fun h => absurd (h.1.symm.trans h.2) (by decide)
  have hHd (i : Fin 3) : H i i ≠ 0 := by
    rw [hH i i (hDiag i)]
    exact hd i
  have hHsol : ChartSolution ex1A ex1A' ex1Z H (ex1ExampleParams (c * x) y) := by
    rw [ex1_chart_solution_iff H hLow hHd (mul_ne_zero hc0 hx) hy]
    refine ⟨?_, ?_⟩
    · rw [hH20, hH 0 0 (hDiag 0), mul_assoc, div_mul_cancel₀ _ h00]
    · rw [hH 2 1 (by decide), hH 2 2 (by decide)]
      change T 2 1 = -(-T 2 1 / T 2 2) * T 2 2
      rw [neg_mul, div_mul_cancel₀ _ h22, neg_neg]
  refine ⟨⟨hqv ▸ hsol, ⟨q, fun e => T e.row e.col,
      (ex1_mem_range_iff T hT hd q.1 q.2.1).mpr hsol, fun _ => rfl⟩,
    ex1_example_label_weight⟩, q', hq'v, ?_, ?_, fun p => ?_⟩
  · exact (ex1_mem_range_iff H hLow hHd q'.1 q'.2.1).mpr (hq'v ▸ hHsol)
  · exact fun h => hnsol ((ex1_mem_range_iff T hT hd q'.1 q'.2.1).mp h)
  · by_cases hp : p.row = 2 ∧ p.col = 0
    · rw [hp.1, hp.2, hH20, ν.map_mul, hcv, zero_add]
    · rw [hH _ _ hp]

end Counting
