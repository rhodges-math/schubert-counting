module

public import SchubertCounting.Paper.CountingResidueRecoverLabel
public import SchubertCounting.Paper.CountingConsistDef

/-! # Solutions carrying a label (Proposition 3.4) -/

@[expose] public section

namespace Counting

open BruhatIntervals.TypeA

variable {n : ℕ} {a a' z : Equiv.Perm (Fin n)}
variable {k K : Type} [Field k] [Field K] [Algebra k K]
variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Module ℚ Γ]
local notation "σ" => Fin (numParams a a' z)

omit [Module ℚ Γ] in
/-- A label carried by a chart solution is consistent (Definition 2.38), witnessed by the
solution itself and `h = g`. -/
theorem isConsistentLabel_of_carried (ν : AddValuation K (WithTop Γ))
    (hz : (permutationCoxeterSystem n).BruhatLE z a)
    (hz' : (permutationCoxeterSystem n).BruhatLE z a')
    (T : Matrix (Fin n) (Fin n) K) (hT : IsLowerTri T)
    (hTn : ∀ e : LowerPos n, T e.row e.col ≠ 0)
    (q : σ → K) (hq : ChartSolution a a' z T q) (L : Label n (numParams a a' z))
    (hCarry : LabelCarriesValues L (fun e : LowerPos n => val0 ν (T e.row e.col))
      (fun i => val0 ν (q i))) :
    IsConsistentLabel a a' z ν L T := by
  obtain ⟨hq0, s, hs⟩ :=
    (chartSolution_iff hz hz' hT (fun i => hTn (LowerPos.mk i i le_rfl))).mp hq
  exact ⟨⟨q, hq0, hCarry⟩, fun e => T e.row e.col, ⟨s, funext fun e => (hs e).symm⟩,
    fun _ => rfl⟩

/-- **Proposition 3.4.** A solution `q ∈ Sol_g(w)` carries a label if and only if its parameter
values `ν(q_1), …, ν(q_{ℓ(w)})` are linearly independent over `ℚ`. In that case `q` carries a
unique label, and that label is consistent. -/
theorem chartSolution_carries_label_iff (ν : AddValuation K (WithTop Γ))
    (hz : (permutationCoxeterSystem n).BruhatLE z a)
    (hz' : (permutationCoxeterSystem n).BruhatLE z a')
    (hdim : Fintype.card (AllowedPos z) + numParams a a' z = numLower n)
    (T : Matrix (Fin n) (Fin n) K) (hT : IsLowerTri T)
    (hTn : ∀ e : LowerPos n, T e.row e.col ≠ 0)
    (hω : LinearIndependent ℚ (fun e : LowerPos n => val0 ν (T e.row e.col)))
    (q : σ → K) (hq : ChartSolution a a' z T q)
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0) :
    let ω := fun e : LowerPos n => val0 ν (T e.row e.col)
    let W := fun i => val0 ν (q i)
    ((∃ L : Label n (numParams a a' z), L.IsLabel z ∧ LabelCarriesValues L ω W) ↔
        LinearIndependent ℚ W) ∧
      (LinearIndependent ℚ W →
        (∃! L : Label n (numParams a a' z), L.IsLabel z ∧ LabelCarriesValues L ω W) ∧
          ∀ L : Label n (numParams a a' z), L.IsLabel z → LabelCarriesValues L ω W →
            IsConsistentLabel a a' z ν L T) := by
  intro ω W
  have hExists (hW : LinearIndependent ℚ W) :
      ∃ L : Label n (numParams a a' z), L.IsLabel z ∧ LabelCarriesValues L ω W := by
    obtain ⟨L, ⟨hL, hCarry, -⟩, -⟩ :=
      (chartSolution_recovers_iff_independent (k := k) ν hz hz' hdim T hT hTn hω q hq
        hConst).mpr hW
    exact ⟨L, hL, hCarry⟩
  refine ⟨⟨fun ⟨L, hL, hCarry⟩ => ?_, hExists⟩, fun hW => ⟨?_, fun L _ hCarry =>
    isConsistentLabel_of_carried ν hz hz' T hT hTn q hq L hCarry⟩⟩
  · exact (Label.anchorParamValues_independent hL ω W hω hCarry).comp Sum.inr Sum.inr_injective
  · obtain ⟨L, hL, hCarry⟩ := hExists hW
    exact ⟨L, ⟨hL, hCarry⟩, fun L' ⟨hL', hCarry'⟩ =>
      label_eq_of_carries_same_values hL' hL ω W hω hCarry' hCarry⟩

end Counting
