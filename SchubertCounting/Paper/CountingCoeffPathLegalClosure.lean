module

public import SchubertCounting.Paper.CountingCoeffPathSearchSpec
public import SchubertCounting.Paper.CountingCoeffPathWordLegal

/-!
# A stable seeded span contains every legal path

Every legal path has a terminal seed and then a sequence of legal prepends.
Closure under the factor operations therefore suffices for paths of any length.
-/

@[expose] public section

namespace Counting

open SkewFields SkewFP

private theorem coeffPathLetIdx_injective (g : ℕ) :
    Function.Injective (letIdx : Fin g × Bool → ℕ) := by
  intro x y he
  let i : Fin (2 * g) := ⟨_, letIdx_lt x⟩
  let j : Fin (2 * g) := ⟨_, letIdx_lt y⟩
  have h : i = j := Fin.ext he
  simpa only [i, j, letOf_letIdx] using
    congrArg (fun k : Fin (2 * g) => letOf k.val k.isLt) h

/-- The legal one-factor words are all enumerated as terminal seeds. -/
theorem coeffPathTerminal_memSeeds {h d : ℕ} (l : Fin (coeffPathAlphabet h d) × Bool)
    (hl : coeffPathWordLegal h d [l]) : [l] ∈ coeffPathSeedWords h d := by
  obtain ⟨hLo, hHi, -⟩ := (coeffPathWordLegal_append h d [] l).mp hl
  have hSize : coeffPathAlphabet h d = coeffPathTerminal h d + d * d := by
    unfold coeffPathAlphabet coeffPathTerminal
    simpa only [one_mul] using Nat.add_mul (h + 1) 1 (d * d)
  let i : Fin (d * d) := ⟨letIdx l - coeffPathTerminal h d, by omega⟩
  refine List.mem_ofFn.mpr ⟨i, ?_⟩
  unfold coeffPathSeedWord
  congr 1
  apply coeffPathLetIdx_injective
  rw [CanonFP.letIdx_letOf]
  change coeffPathTerminal h d + (letIdx l - coeffPathTerminal h d) = letIdx l
  omega

variable {R M : Type*} [DivisionRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
  {h d : ℕ}

local notation "Letter" => Fin (coeffPathAlphabet h d) × Bool
local notation "PathWord" => Word (Fin (coeffPathAlphabet h d))

omit [Module.Finite R M] in
/-- A stable span containing the terminal paths contains the values of every legal word. -/
theorem coeffPathWordLegal_mem_closed (ev : PathWord → M) (L : Letter → M →ₗ[R] M)
    (U : Submodule R M)
    (hSeed : coeffPathListSpan (R := R) ev (coeffPathSeedWords h d) ≤ U)
    (hClosed : coeffPathSpanStep L U = U)
    (hStep : ∀ l p, p ≠ [] → ev (l :: p) = L l (ev p))
    (p : PathWord) (hp : coeffPathWordLegal h d p) : ev p ∈ U := by
  have hMap (l : Letter) : U.map (L l) ≤ U := by
    have h : U.map (L l) ≤ coeffPathSpanStep L U :=
      (le_iSup (fun j => U.map (L j)) l).trans le_sup_right
    exact h.trans (le_of_eq hClosed)
  induction p with
  | nil => exact (coeffPathWordLegal_nil h d hp).elim
  | cons l p ih =>
    by_cases hEmpty : p = []
    · subst p
      exact hSeed (Submodule.subset_span ⟨[l], coeffPathTerminal_memSeeds l hp, rfl⟩)
    · obtain ⟨_, hLegal⟩ := (coeffPathWordLegal_cons h d p l hEmpty).mp hp
      rw [hStep l p hEmpty]
      exact hMap l (Submodule.mem_map_of_mem (ih hLegal))

end Counting
