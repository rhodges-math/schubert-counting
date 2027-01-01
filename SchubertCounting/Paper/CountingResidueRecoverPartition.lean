module

public import SchubertCounting.Paper.CountingResidueRecoverAnchors

/-! # Recovering the partition of a label from a chart solution (Lemma 3.1) -/

@[expose] public section

namespace Counting

open BruhatIntervals.TypeA Matrix Submodule

variable {n : ℕ} {a a' z : Equiv.Perm (Fin n)}
variable {Γ k K : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Module ℚ Γ]
  [Field k] [Field K] [Algebra k K]
local notation "σ" => Fin (numParams a a' z)

/-- **Lemma 3.1.** Let `q ∈ Sol_g(w)` have rationally independent parameter values `ν(q_i)`,
let `V` be their span over `ℚ`, and let `𝒫` be the partition of the lower triangular positions
with `p ∼ p'` if and only if `ω_p - ω_{p'} ∈ V`, recorded by the anchor (least element) of each
block. Then `𝒫` has exactly `M` blocks, the number of columns of `Inc(q)`, and the submatrix
`Inc_𝒜(q)` on the set `𝒜` of anchors of `𝒫` is invertible. The anchor values and the parameter
values are moreover rationally independent together, which is the form in which the proof
uses the count of blocks. -/
theorem chartSolution_recovers_partition (ν : AddValuation K (WithTop Γ))
    (hz : (permutationCoxeterSystem n).BruhatLE z a)
    (hz' : (permutationCoxeterSystem n).BruhatLE z a')
    (hdim : Fintype.card (AllowedPos z) + numParams a a' z = numLower n)
    (T : Matrix (Fin n) (Fin n) K) (hT : ∀ r c, r < c → T r c = 0)
    (hTn : ∀ e : LowerPos n, T e.row e.col ≠ 0)
    (hω : LinearIndependent ℚ (fun e : LowerPos n => val0 ν (T e.row e.col)))
    (q : σ → K) (hq : ChartSolution a a' z T q)
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0)
    (hW : LinearIndependent ℚ (fun i => val0 ν (q i))) :
    let ω := fun e : LowerPos n => val0 ν (T e.row e.col)
    let W := fun i => val0 ν (q i)
    let L := valueCosetLabel ω W
    (∀ e e' : LowerPos n, L.anchor e = L.anchor e' ↔ ω e - ω e' ∈ span ℚ (Set.range W)) ∧
      Fintype.card L.Anchor = Fintype.card (AllowedPos z) ∧
      IsUnit ((paramMatrix a a' z q).submatrix (anchorRows z L) id) ∧
      LinearIndependent ℚ (Sum.elim (ω ∘ anchorRows z L) W) := by
  intro ω W L
  obtain ⟨hCard, hInd⟩ := chartSolution_cosetLabel_anchors ν hz hz' hdim T hT hTn hω q hq hConst hW
  have hDet := anchor_det_ne_of_chart_solution ν L hz hz' T hT hTn q hq hConst hInd
  rw [aeval_anchorDetOver] at hDet
  exact ⟨fun e e' => cosetAnchor_eq_iff ω W, hCard,
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hDet), hInd⟩

end Counting
