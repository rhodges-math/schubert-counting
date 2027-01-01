module

public import SchubertCounting.Paper.CountingGenericCountGraphSupport
public import SchubertCounting.Paper.CountingCyclicScalarCharZero

/-! # Characteristic-independent labels for an arbitrary valued coefficient field -/

@[expose] public section

namespace Counting

open BruhatIntervals.TypeA Matrix GaussSeries

variable {n b : ℕ} {k K : Type} [Field k] [Field K] [Algebra k K]
variable (u v w : Equiv.Perm (Fin n))

local notation "α" => (Fin.revPerm * u)
local notation "α′" => (Fin.revPerm * v)
local notation "ζ" => (Fin.revPerm * w)
local notation "Lab" => Label n (numParams α α′ ζ)
local notation "Q" => Fin (numParams α α′ ζ)

private theorem labelCarriesValues_realPriority
    (δ : ℝ) (ω : LowerPos n → Fin b → ℚ) (L : Lab) (hL : L.IsLabel ζ) :
    LabelCarriesValues L (realPriority δ b ∘ ω) (realPriority δ b ∘ L.values ω) := by
  intro e
  by_cases he : L.anchor e = e
  · simp [Function.comp_apply, he, hL.row_anchor e he]
  simp only [Function.comp_apply]
  rw [← map_sub, ← Label.rowVal_values hL ω he, rowVal, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, Int.cast_smul_eq_zsmul]

/-- Realizing the finite priority comparisons over any coefficient field gives the
same consistent labels as the rational lexicographic test. -/
theorem valuationConsistentLabels_eq_of_priority [IsAlgClosed K]
    (hbal : (permutationCoxeterSystem n).length w =
      (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
    (hu : (permutationCoxeterSystem n).BruhatLE u w)
    (hv : (permutationCoxeterSystem n).BruhatLE v w)
    (ν : AddValuation K (WithTop ℝ)) (T : Matrix (Fin n) (Fin n) K)
    (hTn : ∀ e : LowerPos n, T e.row e.col ≠ 0)
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0)
    (δ : ℝ) (ω : LowerPos n → Fin b → ℚ) (hω : LinearIndependent ℚ ω) (hδ : Transcendental ℚ δ)
    (hm : IsStrictMongeValue (realPriority δ b ∘ ω))
    (hTarget : (fun e : LowerPos n => val0 ν (T e.row e.col)) = realPriority δ b ∘ ω)
    (hCompat : ∀ L, L.IsLabel ζ →
      (RealLabelConsistent α α′ ζ δ ω L ↔ IsConsistent α α′ ζ ω L)) :
    valuationConsistentLabels (a := α) (a' := α′) (z := ζ) (k := k) ν T =
        consistentLabels α α′ ζ ω := by
  classical
  let Ω := realPriority δ b ∘ ω
  have hI : LinearIndependent ℚ Ω :=
      hω.map' _ (LinearMap.ker_eq_bot.mpr (realPriority_injective hδ b))
  have hl (L : Lab) (hL : L.IsLabel ζ) (r : Q → K) (hr : ∀ i, r i ≠ 0)
      (hc : LabelCarriesValues L (fun e => val0 ν (T e.row e.col)) (fun i => val0 ν (r i))) :
      LabelConsistentAt (k := k) ν L hL T r ↔ IsConsistent α α′ ζ ω L := by
    let W := realPriority δ b ∘ L.values ω
    let A := Ω ∘ anchorRows ζ L
    have hw : (fun i => val0 ν (r i)) = W := by
      apply label_values_eq_of_carries hL Ω
      · change LabelCarriesValues L (realPriority δ b ∘ ω) (fun i => val0 ν (r i))
        rw [← hTarget]
        exact hc
      · exact labelCarriesValues_realPriority u v w δ ω L hL
    have hGraph := labelConsistentAt_iff_scalarMinGraphTest ν L hL T hTn r hr hConst
      (hTarget.symm ▸ hI) hc
    change LabelConsistentAt (k := k) ν L hL T r ↔ ScalarMinGraphTest
      (weightedGaussFrac (zeroConstantValuation (K := k)) (gaussCosts (Sum.elim
        (fun i => val0 ν (r i)) ((fun e : LowerPos n => val0 ν (T e.row e.col)) ∘ anchorRows ζ L))))
      ((scalarGraphInc α α′ ζ).map (scalarIntegralGraphMap α α′ ζ)) (anchorRows ζ L)
      ((fun e : LowerPos n => val0 ν (T e.row e.col)) ∘ anchorRows ζ L)
          (fun e => val0 ν (T e.row e.col))
      at hGraph
    rw [hTarget, hw] at hGraph
    refine hGraph.trans ?_
    rcases CharP.exists' k with hzero | ⟨p, hp, hchar⟩
    · let : CharZero k := hzero
      let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact (scalarCyclicMinTest_iff_integral (F := k) u v w L W A Ω).symm.trans
        ((scalarCyclicMinTest_iff_at_zero (F := k) u v w 2 L W A Ω).trans
          ((scalarGraphTestAtZero_iff_realConsistent α α′ ζ 2 δ ω L hL hω hδ).trans
              (hCompat L hL)))
    · let : Fact p.Prime := hp
      let : CharP k p := hchar
      exact (scalarMinGraphTest_iff_reduced (F := k) p α α′ ζ L W A Ω).trans
        (primeGraphTest_iff_consistent p u v w hbal (bruhatLE_rev_mul_iff.mpr hu)
          (bruhatLE_rev_mul_iff.mpr hv) δ ω L hL hω hδ hm (hCompat L hL))
  ext L
  rw [mem_valuationConsistentLabels, mem_consistentLabels]
  constructor
  · rintro ⟨hL, r, hr, hc, ht⟩
    exact ⟨hL, (hl L hL r hr hc).mp ht⟩
  · rintro ⟨hL, ht⟩
    obtain ⟨r, hr, hc⟩ := exists_label_scaling_tuple ν L hL (fun e => T e.row e.col) hTn
    exact ⟨hL, r, hr, hc, (hl L hL r hr hc).mpr ht⟩

end Counting

