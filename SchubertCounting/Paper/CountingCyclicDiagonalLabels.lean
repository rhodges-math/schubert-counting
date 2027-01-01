module

public import SchubertCounting.Paper.CountingCyclicDiagonalCharacters

/-! # The label is invariant under diagonal conjugation -/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals.TypeA SeriesFields IterPuiseux

variable {n b : ℕ} {a a' z : Equiv.Perm (Fin n)}

local notation "ℓ" => numParams a a' z
local notation "K" => IterPuiseux b

/-- Conjugating by an invertible diagonal shifts the parameter and target values
by their characters and preserves the label. -/
theorem chartSolution_diagonal_label
    {L : Label n ℓ} {ω : LowerPos n → Fin b → ℚ} {g : Matrix (Fin n) (Fin n) K} {q : Fin ℓ → K}
    (hL : L.IsLabel z) (hω : LinearIndependent ℚ ω)
    (ha : (permutationCoxeterSystem n).BruhatLE z a)
    (ha' : (permutationCoxeterSystem n).BruhatLE z a')
    (hdim : Fintype.card (AllowedPos z) + ℓ = numLower n)
    (hg : IsValuedTarget ω g) (hq : ChartSolution a a' z g q)
    (hW : ∀ i, valVec b (q i) = L.values ω i) (d : Fin n → K) (hd : ∀ i, d i ≠ 0)
    (hI :
        LinearIndependent ℚ (fun p : LowerPos n => valVec b (d p.row) + ω p - valVec b (d p.col))) :
    let Ω (p : LowerPos n) := valVec b (d p.row) + ω p - valVec b (d p.col)
    L ∈ consistentLabels a a' z Ω ∧
      ∀ i, valVec b (diagonalChartParams a a' z d q i) = L.values Ω i := by
  let Ω (p : LowerPos n) := valVec b (d p.row) + ω p - valVec b (d p.col)
  let qd := diagonalChartParams a a' z d q
  have hv : (fun i => valVec b (qd i)) = L.values Ω := by
    apply L.values_unique hL Ω
    intro e he
    funext j
    let δ (k : Fin n) := valVec b (d k) j
    let χ (i : Fin ℓ) := δ (parameterRoot a a' z i).1 - δ (parameterRoot a a' z i).2
    have hShift : (∑ i, (L.row e i : ℚ) * χ i) =
        (δ e.row - δ e.col) - (δ (L.anchor e).row - δ (L.anchor e).col) :=
      labelRow_diagonal_character hL hω ha ha' hdim hg hq hW δ he
    have hOld : (∑ i, (L.row e i : ℚ) * L.values ω i j) = ω e j - ω (L.anchor e) j := by
      simpa only [rowVal, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] using
        congrFun (L.rowVal_values hL ω he) j
    have hModify (i : Fin ℓ) : valVec b (qd i) j = L.values ω i j + χ i := by
      change valVec b (diagonalChartParams a a' z d q i) j = _
      rw [valVec_diagonalChartParams d hd q hq.1, hW i]
      simp only [Pi.add_apply, Pi.sub_apply, χ, δ]
      ring
    simp only [rowVal, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hModify, Pi.sub_apply]
    rw [show (∑ i, (L.row e i : ℚ) * (L.values ω i j + χ i)) =
        (∑ i, (L.row e i : ℚ) * L.values ω i j) + (∑ i, (L.row e i : ℚ) * χ i) by
      simp only [mul_add, Finset.sum_add_distrib], hOld, hShift]
    simp only [Ω, δ, Pi.add_apply, Pi.sub_apply]
    ring
  have hqd := hq.diagonal_conjugate ha ha' d hd
  have hgd := hg.diagonal_conjugate d hd
  have hInd : LinearIndependent ℚ (fun i => valVec b (qd i)) :=
      hv.symm ▸ L.linearIndependent_values hL hI
  let S := ValuedSolution.ofChart ha ha' hgd hqd hInd
  have hCard := S.card_anchor_cosetLabel hI hdim
  have hEq : L = S.solutionLabel hCard :=
    ValuedSolution.eq_solutionLabel hCard hI hdim hL hv.symm
  refine ⟨(mem_consistentLabels a a' z Ω).mpr ⟨hL, ?_⟩, fun i => congrFun hv i⟩
  rw [hEq]
  exact ValuedSolution.isConsistent_solutionLabel hCard hI hdim

end Counting
