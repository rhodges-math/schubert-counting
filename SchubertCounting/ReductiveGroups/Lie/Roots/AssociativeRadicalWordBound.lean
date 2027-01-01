module

public import SchubertCounting.ReductiveGroups.Lie.Exponential.AssociativeRadicalNilpotence

/-!
# Associative Radical Word Bound

A uniform bound on mixed products from the radical bracket, independent of
the chosen factors. -/

@[expose] public section

noncomputable section
namespace ReductiveGroups
open LieModule

variable {K g A : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing g] [LieAlgebra K g] [Module.Finite K g]
  [Ring A] [Algebra K A] [FiniteDimensional K A]

attribute [local instance] LieRing.ofAssociativeRing

omit [CharZero K] [IsAlgClosed K] in
private theorem lieWord_mem_lowerCentralSeries
    {H M : Type*} [LieRing H] [LieAlgebra K H]
    [AddCommGroup M] [Module K M] [LieRingModule H M]
    (xs : List H) (m : M) :
    xs.foldr (fun (x : H) (v : M) => ⁅x, v⁆) m ∈
      LieModule.lowerCentralSeries K H M xs.length := by
  induction xs with
  | nil => simp only [List.foldr_nil, List.length_nil, LieModule.lowerCentralSeries_zero,
      LieSubmodule.mem_top]
  | cons x xs ih =>
      simpa only [List.foldr_cons, List.length_cons, LieModule.lowerCentralSeries_succ] using
        (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) ih)

end ReductiveGroups
