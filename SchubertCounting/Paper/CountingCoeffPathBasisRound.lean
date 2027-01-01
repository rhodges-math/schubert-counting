module

public import SchubertCounting.Paper.CountingCoeffPathBasisRun
public import SchubertCounting.Paper.CountingCoeffPathSeeds

/-!
# A closure round keeps the span of all one-step extensions

The scan may discard a dependent path before extension. Linearity guarantees that
its extensions remain in the span of the extensions of the retained paths.
-/

@[expose] public section

namespace Counting

open SkewFields SkewFP CanonFP OptFP LinearProgramming FPLinearAlgebra

variable {R M : Type*} [DivisionRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
  {g d : ℕ}

/-- The candidate at the old path index, or at the numbered one-step extension. -/
def coeffPathRoundCandidate {g : ℕ} (P : List (Word (Fin g))) (i : ℕ) : Word (Fin g) :=
  if i < P.length then P.getD i [] else completionCandW true P (i - P.length + 1)

private theorem coeffPathExtendIndex (P : List (Word (Fin g))) {j l : ℕ}
    (hj : j < P.length) (hl : l < 2 * g) :
    completionCandW true P (j * (2 * g) + l + 1) = letOf l hl :: P[j] := by
  have hsub : j * (2 * g) + l + 1 - 1 = j * (2 * g) + l := Nat.add_sub_cancel _ _
  obtain ⟨hd, hm⟩ := FieldCode.div_mod_pos (a := j) hl
  have hN : ¬ (j * (2 * g) + l + 1 = 0 ∨ g = 0) := by omega
  rw [completionCandW, ite_eq_left rfl, candW, dite_eq_right hN]
  simp [hsub, hd, hm, List.getElem?_eq_getElem hj]

/-- The finite candidate list consists of the old paths and each one-letter prepend. -/
def coeffPathRoundCandidates {g : ℕ} (P : List (Word (Fin g))) : List (Word (Fin g)) :=
  (List.range ((1 + 2 * g) * P.length)).map (coeffPathRoundCandidate P)

/-- The indexed enumeration has exactly the old paths and their one-step extensions. -/
theorem mem_coeffPathRoundCandidates (P : List (Word (Fin g))) (p : Word (Fin g)) :
    p ∈ coeffPathRoundCandidates P ↔
      p ∈ P ∨ ∃ l : Fin g × Bool, ∃ w ∈ P, p = l :: w := by
  unfold coeffPathRoundCandidates
  simp only [List.mem_map, List.mem_range]
  rw [Nat.add_mul, Nat.one_mul]
  constructor
  · rintro ⟨i, hi, rfl⟩
    unfold coeffPathRoundCandidate
    by_cases h : i < P.length
    · rw [ite_eq_left h, List.getD_eq_getElem _ _ h]
      exact Or.inl (List.getElem_mem h)
    · rw [ite_eq_right h]
      let q := i - P.length
      have hq : q < (2 * g) * P.length := by dsimp [q]; omega
      have hg : 0 < 2 * g := by
        by_contra hg
        have hz : 2 * g = 0 := by omega
        simp [hz] at hq
      let j := q / (2 * g)
      let l := q % (2 * g)
      have hj : j < P.length := div_lt_of_lt_mul' (by simpa only [mul_comm (2 * g)] using hq)
      have hl : l < 2 * g := Nat.mod_lt _ hg
      have he : i - P.length = j * (2 * g) + l := by
        change q = _
        calc
          q = q % (2 * g) + (2 * g) * (q / (2 * g)) := (Nat.mod_add_div q (2 * g)).symm
          _ = j * (2 * g) + l := by rw [Nat.add_comm, Nat.mul_comm]
      rw [he, coeffPathExtendIndex P hj hl]
      exact Or.inr ⟨_, _, List.getElem_mem hj, rfl⟩
  · rintro (hp | ⟨l, w, hw, rfl⟩)
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
      exact ⟨i, by omega, by simp [coeffPathRoundCandidate, hi]⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
      have hl := letIdx_lt l
      have hu : j * (2 * g) + letIdx l < (2 * g) * P.length := by
        rw [Nat.mul_comm (2 * g)]
        exact mk_lt_mul hj hl
      refine ⟨P.length + j * (2 * g) + letIdx l, by omega, ?_⟩
      unfold coeffPathRoundCandidate
      rw [ite_eq_right (by omega), show P.length + j * (2 * g) + letIdx l - P.length =
        j * (2 * g) + letIdx l by omega, coeffPathExtendIndex P hj hl, letOf_letIdx]

/-- The subspace after applying every one-letter linear transition once. -/
def coeffPathSpanStep (L : Fin g × Bool → M →ₗ[R] M) (V : Submodule R M) : Submodule R M :=
  V ⊔ ⨆ l, V.map (L l)

omit [Module.Finite R M] in
/-- The retained paths suffice to compute the entire next subspace. -/
theorem coeffPathRoundCandidates_span (P : List (Word (Fin g))) (ev : Word (Fin g) → M)
    (L : Fin g × Bool → M →ₗ[R] M)
    (hStep : ∀ l p, p ∈ P → ev (l :: p) = L l (ev p)) :
    coeffPathListSpan (R := R) ev (coeffPathRoundCandidates P) =
      coeffPathSpanStep L (coeffPathListSpan (R := R) ev P) := by
  unfold coeffPathListSpan coeffPathSpanStep
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨p, hp, rfl⟩
    rcases (mem_coeffPathRoundCandidates P p).mp hp with hp | ⟨l, w, hw, rfl⟩
    · exact Submodule.mem_sup_left (Submodule.subset_span (show ev p ∈ ev '' {p | p ∈ P}
        from ⟨p, hp, rfl⟩))
    · rw [hStep l w hw]
      have hw' : ev w ∈ Submodule.span R (ev '' {p | p ∈ P}) :=
        Submodule.subset_span ⟨w, hw, rfl⟩
      have he : (Submodule.span R (ev '' {p | p ∈ P})).map (L l) ≤
          ⨆ j, (Submodule.span R (ev '' {p | p ∈ P})).map (L j) :=
        le_iSup (fun j : Fin g × Bool => (Submodule.span R (ev '' {p | p ∈ P})).map (L j)) l
      exact Submodule.mem_sup_right (he (Submodule.mem_map_of_mem hw'))
  · refine sup_le ?_ (iSup_le fun l => ?_)
    · refine Submodule.span_mono ?_
      intro x hx
      obtain ⟨p, hp, hx⟩ := hx
      exact ⟨p, (mem_coeffPathRoundCandidates P p).mpr (Or.inl hp), hx⟩
    · refine (Submodule.map_span_le _ _ _).mpr ?_
      rintro _ ⟨p, hp, rfl⟩
      rw [← hStep l p hp]
      exact Submodule.subset_span ⟨l :: p, (mem_coeffPathRoundCandidates P _).mpr
        (Or.inr ⟨l, p, hp, rfl⟩), rfl⟩

/-- A round returns an independent span of precisely the listed candidates. -/
theorem coeffPathBasisRoundS_independent (P : List (Word (Fin g))) (hP : P.length ≤ d)
    (hLen : ∀ p ∈ P, p.length < d) (hDim : Module.finrank R M ≤ d)
    (ev : Word (Fin g) → M) (testS : List Bool → List Bool → Bool)
    (hTest : ∀ B p, B.length ≤ d → (∀ w ∈ B, w.length ≤ d) → p.length ≤ d →
      LinearIndependent R (evaluateCoeffPathList ev B) →
      (testS (listCode g d B) (wordCode g d p) = true ↔ ev p ∉ coeffPathListSpan (R := R) ev B)) :
    ∃ B : List (Word (Fin g)), B.length ≤ d ∧
      coeffPathBasisRoundS g d (listCode g d P) testS = listCode g d B ∧
      LinearIndependent R (evaluateCoeffPathList ev B) ∧
      coeffPathListSpan (R := R) ev B = coeffPathListSpan (R := R) ev (coeffPathRoundCandidates P) ∧
      ∀ p ∈ B, p ∈ coeffPathRoundCandidates P := by
  let C := coeffPathRoundCandidates P
  have hC : C.length = (1 + 2 * g) * P.length := by simp [C, coeffPathRoundCandidates]
  have hCodes (i : ℕ) (hi : i < C.length) :
      coeffPathBasisCandidateS g d (listCode g d P) i = wordCode g d C[i] := by
    have he : C[i] = coeffPathRoundCandidate P i := by simp [C, coeffPathRoundCandidates]
    rw [he, coeffPathBasisCandidateS, coeffPathRoundCandidate, uval_listCode P hP]
    split_ifs with h
    · exact wordAt_listCode P hP (h.trans_le hP)
    · apply completionCandS_spec true P hP hLen
      rw [hC, Nat.add_mul, one_mul] at hi
      unfold nCand
      omega
  have hLengths (p : Word (Fin g)) (hp : p ∈ C) : p.length ≤ d := by
    rcases (mem_coeffPathRoundCandidates P p).mp hp with hp | ⟨l, w, hw, rfl⟩
    · exact (hLen p hp).le
    · exact hLen w hw
  obtain ⟨B, hB, hCode, hI, hSpan, hMem⟩ := retainCoeffPathsS_spec C hDim ev
    (coeffPathBasisCandidateS g d (listCode g d P)) testS hCodes
      (fun B p hB hSub hp hI => hTest B p hB (fun w hw => hLengths w (hSub w hw))
        (hLengths p hp) hI)
  refine ⟨B, hB, ?_, hI, hSpan, hMem⟩
  simpa only [coeffPathBasisRoundS, uval_listCode P hP, ← hC] using hCode

end Counting
