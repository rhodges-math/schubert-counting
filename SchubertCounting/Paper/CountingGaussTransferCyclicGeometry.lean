module

public import SchubertCounting.Paper.CountingGaussTransferChart
public import SchubertCounting.Paper.CountingSpanChartValues
public import SchubertCounting.Paper.CountingGaussTransferBlockValues

/-!
# The flag span condition for cyclic incidence

The split target blocks measure the values of a genuine cyclic incidence.
The chart-span corollary applies to the latter, and the observed rows
contribute the anchor values directly.
-/

@[expose] public section

namespace Counting.Incidence

open Matrix BruhatIntervals.TypeA Set

variable {n : ℕ} {D : Type*} [DivisionRing D]
variable {u v w₀ : Equiv.Perm (Fin n)}
local notation "a" => Fin.revPerm * u
local notation "a′" => Fin.revPerm * v
local notation "z" => Fin.revPerm * w₀

/-- The joint list of the first parameters, the second parameters, and the anchors. -/
abbrev ChartAnchorVar (u v w₀ : Equiv.Perm (Fin n)) :=
  Fin (paramCount (Fin.revPerm * u) (Fin.revPerm * w₀)) ⊕
    Fin (paramCount (Fin.revPerm * v) (Fin.revPerm * w₀)) ⊕ AllowedPos (Fin.revPerm * w₀)

/-- An independent strictly Monge target contains the parameter and anchor
values in its rational span. -/
theorem span_of_supported_anchor_values
    (hbal : (permutationCoxeterSystem n).length w₀ =
      (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
    (ha : (permutationCoxeterSystem n).BruhatLE z a)
    (ha' : (permutationCoxeterSystem n).BruhatLE z a′)
    (ν : AddValuation D (WithTop ℝ))
    (x : Fin (paramCount a z) → D) (y : Fin (paramCount a′ z) → D)
    (s t : AllowedPos z → D) (obs : AllowedPos z → LowerPos n)
    (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0)
    {g : Matrix (Fin n) (Fin n) D}
    (hg : g = shearX a z (extendParams x) * supportedMatrix s * shearXInv a′ z (extendParams y))
    (hobs : ∀ i, g (obs i).row (obs i).col = t i)
    (hgz : ∀ e : LowerPos n, g e.row e.col ≠ 0)
    (hm : IsStrictMongeValue (fun e : LowerPos n => val0 ν (g e.row e.col)))
    (hi : LinearIndependent ℚ (fun e : LowerPos n => val0 ν (g e.row e.col))) :
    let β : ChartAnchorVar u v w₀ → ℝ :=
      Sum.elim (fun i => val0 ν (x i)) (Sum.elim (fun i => val0 ν (y i)) (fun i => val0 ν (t i)))
    Submodule.span ℚ (range β) ≤
        Submodule.span ℚ (range fun e : LowerPos n => val0 ν (g e.row e.col)) := by
  have hX := isLowerUni_shearX ha (extendParams x)
  have hY := isLowerUni_shearXInv ha' (extendParams y)
  have hgl (i j : Fin n) (hij : i < j) : g i j = 0 := by
    rw [hg]
    exact sandwich_lower hX hY s hij
  obtain ⟨B, hB, he⟩ := chart_relation_of_sandwich ha ha' (extendParams x) (extendParams y) s hg
    (fun i => hgz (LowerPos.mk i i le_rfl))
  have ⟨h₁, h₂⟩ := chart_values_in_target_span ν (AddMonoidHom.id ℝ) hbal ha ha' hgl
    (fun i j hij => hgz (LowerPos.mk i j hij)) hm hi hx hy hB he
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  rcases i with i | i
  · exact h₁ i
  rcases i with i | j
  · exact h₂ i
  · exact Submodule.subset_span ⟨obs j, congrArg (val0 ν) (hobs j)⟩

end Counting.Incidence
