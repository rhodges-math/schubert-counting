module

public import SchubertCounting.Paper.CountingResidueRecoverAnchors
public import SchubertCounting.Paper.CountingResidueAnchorMinimum
public import SchubertCounting.Paper.CountingVectorsCostsInt

/-! # Recovering a bounded exponent row from a chart solution -/

@[expose] public section

namespace Counting

open BruhatIntervals.TypeA MvPolynomial Submodule

variable {n : ℕ} {a a' z : Equiv.Perm (Fin n)}
variable {Γ k K : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Module ℚ Γ]
  [Field k] [Field K] [Algebra k K]
local notation "σ" => Fin (numParams a a' z)

/-- At a nonanchor position, the difference of the lowest numerator and denominator
exponents realizes the target-to-anchor value difference. Its entries are bounded
by the size of the anchor minor. -/
theorem exists_recovered_exponent_row
    (ν : AddValuation K (WithTop Γ)) (L : Label n (numParams a a' z))
    (hc : Fintype.card L.Anchor = Fintype.card (AllowedPos z))
    (hz : (permutationCoxeterSystem n).BruhatLE z a)
    (hz' : (permutationCoxeterSystem n).BruhatLE z a')
    (T : Matrix (Fin n) (Fin n) K) (hT : ∀ r c, r < c → T r c = 0)
    (hTn : ∀ e : LowerPos n, T e.row e.col ≠ 0) (q : σ → K) (hq : ChartSolution a a' z T q)
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0)
    (hInd : LinearIndependent ℚ (Sum.elim
      (fun j : AllowedPos z => val0 ν (T (anchorRows z L j).row (anchorRows z L j).col))
      (fun i => val0 ν (q i))))
    (e : LowerPos n)
    (hAnchor : L.anchor (L.anchor e) = L.anchor e)
    (hCoset : val0 ν (T e.row e.col) - val0 ν (T (L.anchor e).row (L.anchor e).col) ∈
      span ℚ (Set.range fun i => val0 ν (q i))) :
    ∃ row : σ → ℤ, (L.anchor e = e → row = 0) ∧
      (∀ i, |row i| ≤ Fintype.card (AllowedPos z)) ∧
      val0 ν (T e.row e.col) - val0 ν (T (L.anchor e).row (L.anchor e).col) =
        ∑ j, row j • val0 ν (q j) := by
  classical
  by_cases he : L.anchor e = e
  · exact ⟨0, fun _ => rfl, by simp, by simp [he]⟩
  let J := anchorRows z L
  let g (e : LowerPos n) := T e.row e.col
  let D := anchorDetOver a a' z k L
  let N := cramerNumOver a a' z k L e
  let c (j : AllowedPos z) := aeval q (N j) / aeval q D
  obtain ⟨j₀, hj₀⟩ := exists_anchorRows hc hAnchor
  have hW : LinearIndependent ℚ (fun i => val0 ν (q i)) := hInd.comp Sum.inr Sum.inr_injective
  have hD : aeval q D ≠ 0 := anchor_det_ne_of_chart_solution ν L hz hz' T hT hTn q hq hConst hInd
  have hRows := (chartSolution_iff_cramerOver hz hz' hT
    (fun i => hTn (LowerPos.mk i i le_rfl)) L hq.1 hD).mp hq
  have hNot : e ∉ Set.range J := by
    rintro ⟨j, rfl⟩
    exact he (anchor_anchorRows hc j)
  have hSum : ∑ j, c j * g (J j) = g e := by
    apply mul_right_cancel₀ hD
    rw [Finset.sum_mul, mul_comm (g e)]
    refine (Finset.sum_congr rfl fun j _ => ?_).trans (hRows e hNot).symm
    change (aeval q (N j) / aeval q D) * g (J j) * aeval q D = _
    rw [mul_right_comm, div_mul_cancel₀ _ hD]
  have hF (j : AllowedPos z) : c j ∈ IntermediateField.adjoin k (Set.range q) :=
    (IntermediateField.mem_adjoin_range_iff k q (c j)).mpr ⟨N j, D, rfl⟩
  have hC : val0 ν (g e) - val0 ν ((g ∘ J) j₀) ∈ span ℚ (Set.range fun i => val0 ν (q i)) := by
    change val0 ν (g e) - val0 ν (g (J j₀)) ∈ _
    rw [show J j₀ = L.anchor e from hj₀]
    exact hCoset
  obtain ⟨hu, -⟩ := normalized_anchor_sum_values ν q (g ∘ J) hq.1 (fun j => hTn (J j))
    hConst hInd (hTn e) j₀ hC c hF hSum
  have hN : aeval q (N j₀) ≠ 0 := by
    intro h
    change ν (((aeval q (N j₀) / aeval q D) * g (J j₀)) / g e) = 0 at hu
    rw [h, zero_div, zero_mul, zero_div, ν.map_zero] at hu
    exact WithTop.top_ne_zero hu
  have hDp : D ≠ 0 := fun h => hD (by rw [h, map_zero])
  have hNp : N j₀ ≠ 0 := fun h => hN (by rw [h, map_zero])
  obtain ⟨d, hd, -, vd, -⟩ := exists_aeval_monomial_value ν (AddMonoidHom.id Γ) hConst hq.1 hW hDp
  obtain ⟨m, hm, -, vm, -⟩ := exists_aeval_monomial_value ν (AddMonoidHom.id Γ) hConst hq.1 hW hNp
  let row (j : σ) := (m j : ℤ) - (d j : ℤ)
  have hZ : val0 ν (((aeval q (N j₀) / aeval q D) * g (J j₀)) / g e) = 0 := by
    change ν (((aeval q (N j₀) / aeval q D) * g (J j₀)) / g e) = 0 at hu
    rw [val0, hu]
    rfl
  rw [val0_div_eq ν (mul_ne_zero (div_ne_zero hN hD) (hTn (J j₀))) (hTn e),
    val0_mul ν (div_ne_zero hN hD) (hTn (J j₀)), val0_div_eq ν hN hD] at hZ
  have hVal : val0 ν (g e) - val0 ν (g (J j₀)) = val0 ν (aeval q (N j₀)) - val0 ν (aeval q D) := by
    calc
      val0 ν (g e) - val0 ν (g (J j₀)) =
        (val0 ν (aeval q (N j₀)) - val0 ν (aeval q D)) -
          (val0 ν (aeval q (N j₀)) - val0 ν (aeval q D) +
            val0 ν (g (J j₀)) - val0 ν (g e)) := by abel
      _ = _ := by rw [hZ, sub_zero]
  rw [show J j₀ = L.anchor e from hj₀, vd, vm] at hVal
  refine ⟨row, fun h => (he h).elim, fun i => ?_, ?_⟩
  · have hdZ : d ∈ (anchorDetZ a a' z L).support :=
      support_map_subset (Int.castRingHom k) _ hd
    have hmZ : m ∈ (cramerNumZ a a' z L e j₀).support :=
      support_map_subset (Int.castRingHom k) _ hm
    have hDB := exp_le_of_mem a a' z (Set.mem_insert _ _) hdZ i
    have hNB := exp_le_of_mem a a' z (Set.mem_insert_of_mem _ ⟨(e, j₀), rfl⟩) hmZ i
    change |(m i : ℤ) - d i| ≤ _
    rw [abs_le]
    constructor <;> omega
  · change val0 ν (g e) - val0 ν (g (L.anchor e)) = ∑ j, row j • val0 ν (q j)
    simpa only [row, sub_smul, natCast_zsmul, Finset.sum_sub_distrib] using hVal

end Counting
