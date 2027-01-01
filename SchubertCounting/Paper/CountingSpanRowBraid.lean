module

public import SchubertCounting.Paper.CountingSpanRowSwap
public import SchubertCounting.Paper.CountingSpanTripleTensor

/-! # The adjacent braid relation for the matrix swap corrections -/

@[expose] public section

namespace Counting

open Matrix
open scoped TensorProduct

variable {n : ℕ} {K Γ V : Type*} [DivisionRing K] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] [AddCommGroup V] [Module ℚ V]

/-- The correction reads the two matrix rows in bottom-to-top order. -/
theorem rowSwapDelta_eq_pairTensor (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (A : Matrix (Fin n) (Fin n) K) (i : Fin (n - 1)) :
    rowSwapDelta ν ψ A i = rowPairTensor ν ψ (laterRowSpan A (letterRight i))
      (A.row (letterRight i)) (A.row (letterLeft i)) := rfl

/-- Adjacent swaps along the two braid paths add the same total tensor. -/
theorem rowSwapDelta_braid (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    {A : Matrix (Fin n) (Fin n) K} (hA : IsUnit A) (i j : Fin (n - 1))
    (hij : letterRight i = letterLeft j) :
    rowSwapDelta ν ψ A j + rowSwapDelta ν ψ (permBlock (adjSwap j) * A) i +
      rowSwapDelta ν ψ (permBlock (adjSwap i) * (permBlock (adjSwap j) * A)) j =
      rowSwapDelta ν ψ A i + rowSwapDelta ν ψ (permBlock (adjSwap i) * A) j +
        rowSwapDelta ν ψ (permBlock (adjSwap j) * (permBlock (adjSwap i) * A)) i := by
  let a := letterLeft i
  let b := letterRight i
  let c := letterRight j
  let I (G : Matrix (Fin n) (Fin n) K) := permBlock (adjSwap i) * G
  let J (G : Matrix (Fin n) (Fin n) K) := permBlock (adjSwap j) * G
  have hab : a < b := by simp [a, b, letterLeft, letterRight, Fin.lt_def]
  have hbc : b < c := by
    change letterRight i < letterRight j
    rw [hij]
    simp [letterLeft, letterRight, Fin.lt_def]
  have hac := hab.trans hbc
  have hmid (G : Matrix (Fin n) (Fin n) K) :
      laterRowSpan G b = laterRowSpan G c ⊔ Submodule.span K {G.row c} := by
    change laterRowSpan G (letterRight i) =
      laterRowSpan G (letterRight j) ⊔ Submodule.span K {G.row (letterRight j)}
    rw [hij, laterRowSpan_letterLeft]
  have htop (G : Matrix (Fin n) (Fin n) K) :
      laterRowSpan G a = laterRowSpan G b ⊔ Submodule.span K {G.row b} :=
    laterRowSpan_letterLeft G i
  have hra := row_not_mem_laterRowSpan hA a
  have hrb := row_not_mem_laterRowSpan hA b
  have hrc := row_not_mem_laterRowSpan hA c
  rw [htop, hmid] at hra
  rw [hmid] at hrb
  have hind : IndependentRows (laterRowSpan A c) [A.row c, A.row b, A.row a] :=
    ⟨hrc, hrb, hra, trivial⟩
  have hiSpace (G : Matrix (Fin n) (Fin n) K) :
      laterRowSpan (I G) c = laterRowSpan G c := laterRowSpan_adjSwap G i hac.ne'
  have hjSpace (G : Matrix (Fin n) (Fin n) K) :
      laterRowSpan (J G) c = laterRowSpan G c :=
    laterRowSpan_adjSwap G j (by rw [← hij]; exact hbc.ne')
  have hiA (G : Matrix (Fin n) (Fin n) K) : (I G).row a = G.row b := row_adjSwap_upper G i
  have hiB (G : Matrix (Fin n) (Fin n) K) : (I G).row b = G.row a := row_adjSwap_lower G i
  have hiC (G : Matrix (Fin n) (Fin n) K) : (I G).row c = G.row c :=
    row_adjSwap_of_ne G i hac.ne' hbc.ne'
  have hjA (G : Matrix (Fin n) (Fin n) K) : (J G).row a = G.row a :=
    row_adjSwap_of_ne G j (by rw [← hij]; exact hab.ne) hac.ne
  have hjB (G : Matrix (Fin n) (Fin n) K) : (J G).row b = G.row c := by
    change (J G).row (letterRight i) = _
    rw [hij]
    exact row_adjSwap_upper G j
  have hjC (G : Matrix (Fin n) (Fin n) K) : (J G).row c = G.row b := by
    change _ = G.row (letterRight i)
    rw [hij]
    exact row_adjSwap_lower G j
  simp only [rowSwapDelta_eq_pairTensor, ← hij]
  let T (G : Matrix (Fin n) (Fin n) K) (u v : Fin n) : V ⊗[ℚ] V :=
    rowPairTensor ν ψ (laterRowSpan G u) (G.row u) (G.row v)
  change T A c b + T (J A) b a + T (I (J A)) c b =
    T A b a + T (I A) c b + T (J (I A)) b a
  simp only [T, hmid, hiSpace, hjSpace, hiA, hiB, hiC, hjA, hjB, hjC]
  exact rowPairTensor_braid ν ψ hind

end Counting
