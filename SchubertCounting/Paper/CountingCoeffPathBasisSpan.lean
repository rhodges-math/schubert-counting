module

public import SchubertCounting.Paper.CountingCoeffPathBasisScan
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Independence and span in a retained path list

The independence test retains original paths. Each discarded path is in the span of
the paths retained so far, so a scan preserves the span of its candidate list.
-/

@[expose] public section

namespace Counting

open SkewFields CanonFP FPNormRank OptFP

variable {R M A : Type*} [DivisionRing R] [AddCommGroup M] [Module R M]

/-- The span of the evaluated entries of a list of paths. -/
def coeffPathListSpan (ev : List A → M) (P : List (List A)) : Submodule R M :=
  Submodule.span R (ev '' {p | p ∈ P})

private theorem coeffPathListSpan_append (ev : List A → M) (P Q : List (List A)) :
    coeffPathListSpan (R := R) ev (P ++ Q) =
      coeffPathListSpan (R := R) ev P ⊔ coeffPathListSpan (R := R) ev Q := by
  unfold coeffPathListSpan
  have h : {p | p ∈ P ++ Q} = {p | p ∈ P} ∪ {p | p ∈ Q} := by
    ext p
    exact List.mem_append
  rw [h, Set.image_union, Submodule.span_union]

private theorem coeffPathListSpan_single (ev : List A → M) (p : List A) :
    coeffPathListSpan (R := R) ev [p] = Submodule.span R {ev p} := by
  unfold coeffPathListSpan
  congr 1
  ext x
  simp

private theorem coeffPathListSpan_of_fin (ev : List A → M) (P : List (List A)) :
    coeffPathListSpan (R := R) ev P =
        Submodule.span R (Set.range fun i : Fin P.length => ev P[i]) := by
  unfold coeffPathListSpan
  congr 1
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    exact ⟨⟨i, hi⟩, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨P[i], List.getElem_mem _, rfl⟩

/-- Evaluate a fixed finite enumeration of paths. -/
def evaluateCoeffPathList (ev : List A → M) (P : List (List A)) (i : Fin P.length) : M :=
  ev (P.get i)

private theorem coeffPathListIndependent_snoc (ev : List A → M) (P : List (List A)) (p : List A)
    (hP : LinearIndependent R (evaluateCoeffPathList ev P))
    (hp : ev p ∉ coeffPathListSpan (R := R) ev P) :
    LinearIndependent R (evaluateCoeffPathList ev (P ++ [p])) := by
  rw [coeffPathListSpan_of_fin] at hp
  have h : LinearIndependent R (Fin.snoc (fun i : Fin P.length => ev P[i]) (ev p)) :=
    linearIndependent_finSnoc.2 ⟨hP, hp⟩
  have hL : (P ++ [p]).length = P.length + 1 := by simp
  let e := finCongr hL
  apply (linearIndependent_equiv' e ?_).2 h
  funext i
  change Fin.snoc (α := fun _ : Fin (P.length + 1) => M)
    (fun i : Fin P.length => ev P[i]) (ev p) (e i) = ev (P ++ [p])[i]
  generalize he : e i = j
  have hi : i.val = j.val := by rw [← he]; rfl
  refine Fin.lastCases ?_ (fun k => ?_) j hi
  · intro hj
    have hp : P.length ≤ i.val := hj.symm.le
    rw [Fin.snoc_last]
    change ev p = ev ((P ++ [p])[(i : ℕ)])
    rw [List.getElem_append_right hp, List.getElem_singleton]
  · intro hj
    have hk : i.val < P.length := hj ▸ k.isLt
    rw [Fin.snoc_castSucc]
    change ev P[k] = ev ((P ++ [p])[(i : ℕ)])
    rw [List.getElem_append_left hk]
    congr 1
    exact (congrArg P.get (Fin.ext hj)).symm

/-- A retain scan preserves the span and keeps the selected paths independent. -/
theorem retainCoeffPaths_spec (ev : List A → M) (test : List (List A) → List A → Bool)
    (hTest : ∀ P p, test P p = true ↔ ev p ∉ coeffPathListSpan (R := R) ev P)
    (C P : List (List A)) (hP : LinearIndependent R (evaluateCoeffPathList ev P)) :
    LinearIndependent R (evaluateCoeffPathList ev (retainScan test P C)) ∧
      coeffPathListSpan (R := R) ev (retainScan test P C) =
          coeffPathListSpan (R := R) ev (P ++ C) := by
  induction C generalizing P with
  | nil => exact ⟨hP, by simp [retainScan]⟩
  | cons c C ih =>
    by_cases h : test P c = true
    · have he : retainScan test P (c :: C) = retainScan test (P ++ [c]) C := by
        rw [retainScan, ite_eq_left h]
      rw [he]
      obtain ⟨hI, hS⟩ := ih (P ++ [c]) (coeffPathListIndependent_snoc ev P c hP ((hTest P c).mp h))
      exact ⟨hI, by simpa only [List.append_assoc, List.singleton_append] using hS⟩
    · have hc : ev c ∈ coeffPathListSpan (R := R) ev P := not_not.mp ((hTest P c).not.mp h)
      have he : retainScan test P (c :: C) = retainScan test P C := by
        rw [retainScan, ite_eq_right h]
      rw [he]
      obtain ⟨hI, hS⟩ := ih P hP
      refine ⟨hI, hS.trans ?_⟩
      have hs : Submodule.span R {ev c} ≤ coeffPathListSpan (R := R) ev P := by
        refine Submodule.span_le.2 ?_
        intro x hx
        rw [Set.mem_singleton_iff.mp hx]
        exact hc
      have hsup : coeffPathListSpan (R := R) ev P ⊔ Submodule.span R {ev c} =
          coeffPathListSpan (R := R) ev P := le_antisymm (sup_le le_rfl hs) le_sup_left
      rw [show P ++ c :: C = (P ++ [c]) ++ C by simp, coeffPathListSpan_append,
        coeffPathListSpan_append, coeffPathListSpan_append, coeffPathListSpan_single, hsup]

end Counting
