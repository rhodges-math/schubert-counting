module

public import SchubertCounting.Paper.CountingJoinCongruenceMatrixCode
public import SchubertCounting.Paper.CountingLatticeFlat

/-! # Solving coefficient systems with a passive matrix factor -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix

variable {E : Type*} [Field E] [DecidableEq E]
variable {a b p k s : ℕ} {A B P K S : Type*}

/-- Row-major enumeration for a pair of finite index sets. -/
def coefficientProductIndex (e : Fin a ≃ A) (f : Fin b ≃ B) : Fin (a * b) ≃ A × B :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr e f)

/-- Flatten the passive blocks, solve over the ground field, and restore the blocks. -/
def congruenceReadBlocked
    (ea : Fin a ≃ A) (eb : Fin b ≃ B) (ep : Fin p ≃ P) (ek : Fin k ≃ K) (es : Fin s ≃ S)
    (L : Matrix A B (Matrix S S E)) (B₀ : Matrix A K (Matrix S S E))
    (C : Matrix P B (Matrix S S E)) : Matrix P K (Matrix S S E) :=
  let W := congruenceReadMatrix (coefficientProductIndex ea es) (coefficientProductIndex eb es)
    (coefficientProductIndex ep es) (coefficientProductIndex ek es) (flatMat L)
        (flatMat B₀) (flatMat C)
  fun i j u v => W (i, u) (j, v)

omit [Field E] [DecidableEq E] in
private theorem flatMat_injective {l n : Type*} :
    Function.Injective (flatMat : Matrix l n (Matrix S S E) → Matrix (l × S) (n × S) E) := by
  intro L R h
  refine Matrix.ext fun i j => Matrix.ext fun u v => ?_
  exact congrArg (fun W : Matrix (l × S) (n × S) E => W (i, u) (j, v)) h

/-- Block flattening preserves solvability and the solution-independent readback. -/
theorem congruenceReadBlocked_eq [Fintype B] [Fintype S]
    (ea : Fin a ≃ A) (eb : Fin b ≃ B) (ep : Fin p ≃ P) (ek : Fin k ≃ K) (es : Fin s ≃ S)
    (L : Matrix A B (Matrix S S E)) (B₀ : Matrix A K (Matrix S S E))
    (C : Matrix P B (Matrix S S E)) (Z : Matrix P K (Matrix S S E))
    (h : (∃ X : Matrix B K (Matrix S S E), L * X = B₀) ∧
      ∀ X : Matrix B K (Matrix S S E), L * X = B₀ → C * X = Z) :
    congruenceReadBlocked ea eb ep ek es L B₀ C = Z := by
  obtain ⟨⟨X₀, hX₀⟩, hAll⟩ := h
  have hFlat : (∃ W, flatMat L * W = flatMat B₀) ∧
      ∀ W, flatMat L * W = flatMat B₀ → flatMat C * W = flatMat Z := by
    constructor
    · exact ⟨flatMat X₀, by rw [← flatMatBlk_mul, hX₀]⟩
    · intro W hW
      let X : Matrix B K (Matrix S S E) := fun i j u v => W (i, u) (j, v)
      have hX : L * X = B₀ := by
        apply flatMat_injective
        rw [flatMatBlk_mul]
        exact hW
      calc
        _ = flatMat (C * X) := (flatMatBlk_mul C X).symm
        _ = flatMat Z := by rw [hAll X hX]
  have he := congruenceReadMatrix_eq (coefficientProductIndex ea es) (coefficientProductIndex eb es)
    (coefficientProductIndex ep es) (coefficientProductIndex ek es)
    (flatMat L) (flatMat B₀) (flatMat C) (flatMat Z) hFlat
  exact flatMat_injective he

end Counting.FixedJoin
