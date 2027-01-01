module

public import SchubertCounting.Paper.CountingDifferentialUnique
public import SchubertCounting.Paper.CountingDifferentialForm

/-!
# A differential from spanning tangents

The linearized system `LinTangent` of the three charts is linear (`LinTangent.lincomb`), so it is
solved at every linear combination of solved target variations (`LinTangent.sum`). If the target
variations of a family of tangents span the lower matrices, the system has a solution at every
lower variation, and with the tangent isomorphisms at the local solutions (uniqueness) this
defines the differential `D` (`exists_isDiff_of_span`). In the proof of independence at every
solution the family is that of the `N` Euler derivations.
-/

@[expose] public section

namespace Counting

open Matrix

variable {R : Type*} [CommRing R] {n h : ℕ} {a a' z : Equiv.Perm (Fin n)}

/-- The linearized system is solved by the zero variations. -/
theorem linTangent_zero (p : ChartPoint R n h a a' z) : LinTangent p 0 0 := by
  have hA : p.dA 0 = 0 := by
    rw [ChartPoint.dA, show outX (0 : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R) =
      fun _ => 0 from funext fun k => by unfold outX; split_ifs <;> rfl, chartDiff_zero]
  have hB : p.dB 0 = 0 := by
    rw [ChartPoint.dB, show outY (0 : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R) =
      fun _ => 0 from funext fun k => by unfold outY; split_ifs <;> rfl, chartDiff_zero]
  have hC : p.dC 0 = 0 := by
    rw [ChartPoint.dC, show outZ (0 : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R) =
      fun _ => 0 from funext fun k => by unfold outZ; split_ifs <;> rfl, chartDiff_zero]
  have hτ : p.dTau 0 = 0 := by
    ext i j : 2; simp [ChartPoint.dTau, Matrix.diagonal_apply]
  refine ⟨0, 0, 0, 0, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl,
    ?_, ?_, ?_⟩
  · rw [hA, hB]; simp
  · rw [hA, hC]; simp
  · rw [hτ]; simp

/-- **The linearized system is solved at linear combinations** of solved variations. -/
theorem LinTangent.sum {p : ChartPoint R n h a a' z} {ι : Type*} (s : Finset ι) (c : ι → R)
    {δ : ι → Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)}
    {ξ : ι → Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R}
    (hξ : ∀ i ∈ s, LinTangent p (δ i) (ξ i)) :
    LinTangent p (∑ i ∈ s, c i • δ i) (fun j => ∑ i ∈ s, c i • ξ i j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact linTangent_zero p
  | insert i s hi ih =>
    have e := LinTangent.lincomb (c i) (hξ i (Finset.mem_insert_self i s))
      (ih fun k hk => hξ k (Finset.mem_insert_of_mem hk))
    simp only [Finset.sum_insert hi]
    exact e

/-- **A differential from spanning tangents**: if the target variations of a finite family of
solutions of the linearized system span the lower matrices, and the tangent isomorphisms at the
local solutions hold, then a differential `D` exists (`IsDiff`), and it takes the given values on
the family. -/
theorem exists_isDiff_of_span {p : ChartPoint R n h a a' z} (hpair : PairTangentIso p)
    (hupper : UpperTangentIso p) {ι : Type*} [Fintype ι]
    (δ : ι → Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R))
    (ξ : ι → Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R)
    (hξ : ∀ i, LinTangent p (δ i) (ξ i))
    (hspan : ∀ δT, IsLowerTri δT → ∃ c : ι → R, δT = ∑ i, c i • δ i) :
    ∃ D, IsDiff p D := by
  classical
  have hex : ∀ δT, IsLowerTri δT → ∃ ξ', LinTangent p δT ξ' := fun δT hl => by
    obtain ⟨c, rfl⟩ := hspan δT hl
    exact ⟨_, LinTangent.sum Finset.univ c fun i _ => hξ i⟩
  refine ⟨fun δT => if hT : ∃ ξ', LinTangent p δT ξ' then hT.choose else 0,
    ⟨fun δT hl => ?_, fun ξ' h' => LinTangent.eq_zero hpair hupper h'⟩⟩
  simp only [hex δT hl, dite_true]
  exact (hex δT hl).choose_spec

end Counting
