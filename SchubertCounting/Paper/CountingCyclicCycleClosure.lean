module

public import SchubertCounting.Paper.CountingCyclicDiagonalLabels
public import SchubertCounting.Paper.CountingCyclicRotateCharts

/-! # Diagonally related chart pairs carry the same label -/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals.TypeA SeriesFields IterPuiseux

variable {n b : ℕ} {a a' z : Equiv.Perm (Fin n)}

local notation "ℓ" => numParams a a' z
local notation "K" => IterPuiseux b

/-- Multiplication of both representatives by a diagonal gives the flag pair
of the conjugated parameters. -/
theorem chartFlagPair_diagonal_conjugate
    (ha : (permutationCoxeterSystem n).BruhatLE z a)
    (ha' : (permutationCoxeterSystem n).BruhatLE z a')
    (d : Fin n → K) (hd : ∀ i, d i ≠ 0) (q : Fin ℓ → K) :
    SameFlagPair (chartFlagPair a a' z (diagonalChartParams a a' z d q))
      (diagonal d * (chartFlagPair a a' z q).1, diagonal d * (chartFlagPair a a' z q).2) := by
  let E := diagonal fun i => d (z i)
  have hE : InUpperBorel E := inUpperBorel_diagonal_units fun i => (hd (z i)).isUnit
  exact ⟨⟨E, hE, diagonalChartParams_firstMatrix ha d hd q⟩,
    ⟨E, hE, diagonalChartParams_secondMatrix ha' d hd q⟩⟩

/-- A diagonal conjugation of the target and both flags leaves the label
unchanged, allowing the chart indices to be propositionally equal. -/
theorem label_eq_of_diagRelated_chartPairs
    {A A' Z : Equiv.Perm (Fin n)} (haEq : A = a) (haEq' : A' = a') (hzEq : Z = z)
    {ω ω' : LowerPos n → Fin b → ℚ} {g g' : Matrix (Fin n) (Fin n) K}
    {L : Label n ℓ} {L' : Label n (numParams A A' Z)} {q : Fin ℓ → K}
    {q' : Fin (numParams A A' Z) → K}
    (hL : L.IsLabel z) (hL' : L'.IsLabel Z)
    (hω : LinearIndependent ℚ ω) (hω' : LinearIndependent ℚ ω')
    (ha : (permutationCoxeterSystem n).BruhatLE z a)
    (ha' : (permutationCoxeterSystem n).BruhatLE z a')
    (hdim : Fintype.card (AllowedPos z) + ℓ = numLower n)
    (hg : IsValuedTarget ω g) (hg' : IsValuedTarget ω' g')
    (hq : ChartSolution a a' z g q) (hq' : ChartSolution A A' Z g' q')
    (hVal : ∀ i, valVec b (q i) = L.values ω i) (hVal' : ∀ i, valVec b (q' i) = L'.values ω' i)
    (d : Fin n → K) (hd : ∀ i, d i ≠ 0)
    (hTarget : g' = diagonal d * g * diagonal (fun i => (d i)⁻¹))
    (hRep : SameFlagPair
      (diagonal d * (chartFlagPair a a' z q).1, diagonal d * (chartFlagPair a a' z q).2)
      (chartFlagPair A A' Z q')) : HEq L' L := by
  subst A A' Z
  let Ω (p : LowerPos n) := valVec b (d p.row) + ω p - valVec b (d p.col)
  let qd := diagonalChartParams a a' z d q
  have hgd : IsValuedTarget Ω g' := hTarget.symm ▸ hg.diagonal_conjugate d hd
  have hΩ : Ω = ω' := funext fun p => ((hgd.2 p).2).symm.trans (hg'.2 p).2
  have hqd : ChartSolution a a' z g' qd := hTarget.symm ▸ hq.diagonal_conjugate ha ha' d hd
  have hLd : ∀ i, valVec b (qd i) = L.values ω' i := by
    have hIndΩ : LinearIndependent ℚ Ω := hΩ.symm ▸ hω'
    have h := (chartSolution_diagonal_label hL hω ha ha' hdim hg hq hVal d hd hIndΩ).2
    change ∀ i, valVec b (qd i) = L.values Ω i at h
    rwa [hΩ] at h
  have hSame := chartFlagPair_params_eq ha ha' hqd.1 hq'.1
      ((chartFlagPair_diagonal_conjugate ha ha' d hd q).trans hRep)
  have hInd : LinearIndependent ℚ (fun i => valVec b (qd i)) :=
    (funext hLd).symm ▸ L.linearIndependent_values hL hω'
  let S := ValuedSolution.ofChart ha ha' hg' hqd hInd
  have hCard := S.card_anchor_cosetLabel hω' hdim
  have hLω : L.values ω' = S.W := (funext hLd).symm
  have hLω' : L'.values ω' = S.W := by
    funext i
    change L'.values ω' i = valVec b (qd i)
    rw [hSame, hVal' i]
  exact heq_of_eq ((ValuedSolution.eq_solutionLabel hCard hω' hdim hL' hLω').trans
    (ValuedSolution.eq_solutionLabel hCard hω' hdim hL hLω).symm)

end Counting
