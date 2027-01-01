module

public import SchubertCounting.Paper.CountingCoeffPathBasisRound

/-!
# Bounded closure of the retained path span

Each pass adds one possible factor. If the span has not stabilized then the
dimension strictly grows. A nonzero seed in a space of dimension at most n
therefore needs at most n minus one passes.
-/

@[expose] public section

namespace Counting

open SkewFields SkewFP CanonFP LinearProgramming Module

variable {R M : Type*} [DivisionRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
  {g d : ℕ}

/-- The subspaces obtained by successive path closure rounds. -/
def coeffPathClosureSpace (L : Fin g × Bool → M →ₗ[R] M) (V : Submodule R M) : ℕ → Submodule R M
  | 0 => V
  | i + 1 => coeffPathSpanStep L (coeffPathClosureSpace L V i)

/-- A round count at least one less than the ambient dimension reaches a fixed subspace. -/
theorem coeffPathClosureSpace_stable (L : Fin g × Bool → M →ₗ[R] M) (V : Submodule R M)
    (rounds : ℕ) (hDim : Module.finrank R M ≤ rounds + 1) :
    coeffPathSpanStep L (coeffPathClosureSpace L V rounds) = coeffPathClosureSpace L V rounds := by
  by_cases hV : V = ⊥
  · have hz (i : ℕ) : coeffPathClosureSpace L V i = ⊥ := by
      induction i with
      | zero => exact hV
      | succ i ih => simp [coeffPathClosureSpace, coeffPathSpanStep, ih]
    simp [hz, coeffPathSpanStep]
  · let U := coeffPathClosureSpace L V
    have hPos : 0 < finrank R (U 0) :=
        Nat.pos_of_ne_zero fun hz => hV (Submodule.finrank_eq_zero.mp hz)
    have hm (i : ℕ) : U i ≤ U (i + 1) := le_sup_left
    have hGrow (i : ℕ) : U i ≠ U (i + 1) → i + 1 ≤ finrank R (U i) := by
      induction i with
      | zero => exact fun _ => hPos
      | succ i ih =>
        intro h
        have hi : U i ≠ U (i + 1) := fun he => h (congrArg (coeffPathSpanStep L) he)
        have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (hm i) hi)
        exact (Nat.succ_le_succ (ih hi)).trans hlt
    by_contra h
    have he : U rounds ≠ U (rounds + 1) := fun he => h he.symm
    have hp := hGrow rounds he
    have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (hm rounds) he)
    have hm := Submodule.finrank_le (U (rounds + 1))
    omega

/-- The coded closure returns the mathematically iterated span, with one further
factor in the output words for each round. -/
theorem coeffPathBasisClosureS_independent (P : List (Word (Fin g))) (hP : P.length ≤ d)
    (start rounds : ℕ) (hCap : start + rounds ≤ d)
    (hLen : ∀ p ∈ P, p ≠ [] ∧ p.length ≤ start) (hDim : Module.finrank R M ≤ d)
    (ev : Word (Fin g) → M) (L : Fin g × Bool → M →ₗ[R] M)
    (hI : LinearIndependent R (evaluateCoeffPathList ev P))
    (hStep : ∀ l p, p ≠ [] → ev (l :: p) = L l (ev p))
    (testS : List Bool → List Bool → Bool)
    (hTest : ∀ B p, B.length ≤ d → (∀ w ∈ B, w.length ≤ d) → p.length ≤ d →
      LinearIndependent R (evaluateCoeffPathList ev B) →
      (testS (listCode g d B) (wordCode g d p) = true ↔ ev p ∉ coeffPathListSpan (R := R) ev B)) :
    ∃ B : List (Word (Fin g)), B.length ≤ d ∧
      coeffPathBasisClosureS g d rounds (listCode g d P) testS = listCode g d B ∧
      LinearIndependent R (evaluateCoeffPathList ev B) ∧
      coeffPathListSpan (R := R) ev B =
        coeffPathClosureSpace L (coeffPathListSpan (R := R) ev P) rounds ∧
      ∀ p ∈ B, p ≠ [] ∧ p.length ≤ start + rounds := by
  have key (i : ℕ) (hi : i ≤ rounds) :
      ∃ B : List (Word (Fin g)), B.length ≤ d ∧
        loopN (fun _ paths => coeffPathBasisRoundS g d paths testS) i (listCode g d P) =
            listCode g d B ∧
        LinearIndependent R (evaluateCoeffPathList ev B) ∧
        coeffPathListSpan (R := R) ev B =
            coeffPathClosureSpace L (coeffPathListSpan (R := R) ev P) i ∧
        ∀ p ∈ B, p ≠ [] ∧ p.length ≤ start + i := by
    induction i with
    | zero =>
      exact ⟨P, hP, rfl, hI, rfl, fun p hp => by simpa using hLen p hp⟩
    | succ i ih =>
      obtain ⟨B, hB, hCode, _, hSpan, hPaths⟩ := ih (by omega)
      have hLen' (p : Word (Fin g)) (hp : p ∈ B) : p.length < d := by
        have h := (hPaths p hp).2
        omega
      obtain ⟨T, hT, hTCode, hTI, hTSpan, hTmem⟩ :=
        coeffPathBasisRoundS_independent B hB hLen' hDim ev testS hTest
      refine ⟨T, hT, ?_, hTI, ?_, ?_⟩
      · rw [loopN_succ, hCode]
        exact hTCode
      · rw [hTSpan, coeffPathRoundCandidates_span B ev L (fun l p hp => hStep l p (hPaths p hp).1),
          hSpan, coeffPathClosureSpace]
      · intro p hp
        rcases (mem_coeffPathRoundCandidates B p).mp (hTmem p hp) with h | ⟨l, w, hw, rfl⟩
        · exact ⟨(hPaths p h).1, by have he := (hPaths p h).2; omega⟩
        · refine ⟨List.cons_ne_nil _ _, ?_⟩
          exact Nat.succ_le_succ (hPaths w hw).2
  obtain ⟨B, hB, hCode, hBI, hSpan, hPaths⟩ := key rounds le_rfl
  refine ⟨B, hB, ?_, hBI, hSpan, hPaths⟩
  change loopN (fun _ paths => coeffPathBasisRoundS g d paths testS) rounds
    (fitTo (d + 1 + d * (d * (2 * g + 1))) (listCode g d P)) = listCode g d B
  rwa [fitTo_of_length (length_listCode P hP)]

end Counting
