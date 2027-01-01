module

public import SchubertCounting.SkewFields.CanonicalProj
public import SchubertCounting.SkewFields.CanonicalRounds
public import SchubertCounting.SkewFields.Hankel

/-! # Computing the full canonical form

Given any linear representation `(α, M, β)` of dimension `R`, `SkewFields.canonForm` computes
the full canonical representation of the function `w ↦ α M_w β` as follows:

1. compute a basis `c` of the suffix span (`SkewFields.suffixEch`), and compare reached rows
   `α M_w` by their values on `c` (restriction to the suffix span);
2. select the first independent rows among the words of length at most `j` for
   `j = 0, 1, …, R`: round `j + 1` sorts the empty word and the one-letter extensions of the
   words retained in round `j` (`SkewFields.roundCands`) and eliminates (`SkewFields.greedy`);
3. express the derivatives at the empty word and at the words `pᵢ ℓ` in the selected basis
   (`SkewFields.coords`), and evaluate `βⱼ = α M_{pⱼ} β`.

`SkewFields.canonForm_isFullCanon` proves that the output is the full canonical representation,
when the order is well founded on the prefixes with nonzero derivative (for instance for series
with well-ordered support). The canonical words have lengths less than their number, which is at
most `R`, so `R` rounds suffice.

Cost: each round eliminates at most `1 + |A| R` candidates of length `m ≤ R` (after sorting them
with `O(|A| R log(|A| R))` comparisons of words of length at most `R + 1`); the reached rows cost
`O(R³)` each from the row of the parent word. In all `O(|A|² R⁵)` field operations.
-/

@[expose] public section

namespace SkewFields

open Submodule Matrix Echelon

variable {A K : Type*} [Field K] [DecidableEq K] [DecidableEq A] {R : ℕ}

section Algorithm

variable (letters : List A) (r : List A → List A → Prop) [DecidableRel r]

/-- The candidates of the next round: the empty word and all one-letter extensions of the
retained words, without repetitions, sorted by the order. -/
def roundCands (T : List (List A)) : List (List A) :=
  List.mergeSort (([] :: T.flatMap fun p => letters.map fun ℓ => p ++ [ℓ]).dedup)
    (fun a b => decide (a = b ∨ r a b))

/-- The selection rounds, for given vectors of the words. -/
def canonRounds {m : ℕ} (vec : List A → Fin m → K) : ℕ → List (List A)
  | 0 => (greedy (fun q => (vec q, ())) [] [[]]).2
  | k + 1 => (greedy (fun q => (vec q, ())) [] (roundCands letters r (canonRounds vec k))).2

variable (α : Fin R → K) (M : A → Matrix (Fin R) (Fin R) K) (β : Fin R → K)

/-- The computed basis of the suffix span, as a family. -/
def suffixBasis : Fin ((suffixEch letters M β).map fun e => e.2.1).length → Fin R → K :=
  fun k => ((suffixEch letters M β).map fun e => e.2.1).get k

/-- The reached row at a word, restricted to the suffix span. -/
def projRow (w : List A) : Fin ((suffixEch letters M β).map fun e => e.2.1).length → K :=
  projMap (suffixBasis letters M β) (α ᵥ* (w.map M).prod)

/-- The canonical words: `R` rounds of selection. -/
def canonWordsOf : List (List A) :=
  canonRounds letters r (projRow letters α M β) R

/-- A linear representation (`SkewFields.LinRep`) with its state words. -/
structure CanonData (A K : Type*) where
  /-- The dimension. -/
  dim : ℕ
  /-- The state words. -/
  words : Fin dim → List A
  /-- The representation. -/
  rep : LinRep K A (Fin dim)

/-- The full canonical form of the function `w ↦ α M_w β`. -/
def canonForm : CanonData A K :=
  let ps := canonWordsOf letters r α M β
  let ys : Fin ps.length → _ := fun i => projRow letters α M β (ps.get i)
  { dim := ps.length
    words := ps.get
    rep :=
      { start := coords ys (projRow letters α M β [])
        trans := fun ℓ => Matrix.of fun i => coords ys (projRow letters α M β (ps.get i ++ [ℓ]))
        term := fun j => (α ᵥ* ((ps.get j).map M).prod) ⬝ᵥ β } }

end Algorithm

variable {letters : List A} {r : List A → List A → Prop} [DecidableRel r]

/-- The candidates of a round: the empty word and the one-letter extensions of the retained words.
-/
theorem mem_roundCands {T : List (List A)} {x : List A} :
    x ∈ roundCands letters r T ↔ x = [] ∨ ∃ p ∈ T, ∃ ℓ ∈ letters, x = p ++ [ℓ] := by
  simp only [roundCands, List.mem_mergeSort, List.mem_dedup, List.mem_cons, List.mem_flatMap,
    List.mem_map]
  constructor
  · rintro (rfl | ⟨p, hp, ℓ, hℓ, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨p, hp, ℓ, hℓ, rfl⟩
  · rintro (rfl | ⟨p, hp, ℓ, hℓ, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨p, hp, ℓ, hℓ, rfl⟩

/-- The candidates of a round are sorted strictly in the order `r`. -/
theorem pairwise_roundCands [IsStrictTotalOrder (List A) r] (T : List (List A)) :
    (roundCands letters r T).Pairwise r := by
  have hs := List.pairwise_mergeSort (le := fun a b => decide (a = b ∨ r a b))
    (fun a b c hab hbc => by
      simp only [decide_eq_true_eq] at hab hbc ⊢
      rcases hab with rfl | hab
      · exact hbc
      rcases hbc with rfl | hbc
      · exact Or.inr hab
      · exact Or.inr (_root_.trans hab hbc))
    (fun a b => by
      rcases trichotomous_of r a b with h | h | h <;> simp [h])
    (([] :: T.flatMap fun p => letters.map fun ℓ => p ++ [ℓ]).dedup)
  have hn : (roundCands letters r T).Nodup :=
    (List.mergeSort_perm _ _).nodup_iff.2 (List.nodup_dedup _)
  refine (hs.and hn).imp fun {a b} h => ?_
  obtain ⟨h1, h2⟩ := h
  simp only [decide_eq_true_eq] at h1
  exact h1.resolve_left h2

end SkewFields
