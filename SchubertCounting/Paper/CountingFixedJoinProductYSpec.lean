module

public import SchubertCounting.Paper.CountingFixedJoinProductYSection
public import SchubertCounting.Paper.CountingFixedJoinEvaluation

/-! # Exact table readback for a scalar section of the second-list update -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix SkewFields

variable {E : Type} [Field E] {ι κ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] {s hX hY N : ℕ}

section Joins

variable (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) (Laur E))
  (TX : ι → Matrix (Fin hX) (Fin hX) E) (TY : κ → Matrix (Fin hY) (Fin hY) E)
  (eX : Fin hX) (eY : Fin hY) (x : JoinPoint ι)
  (u v : Fin s → Laur E) (a c : x.Index hX)
  (J : (Matrix (Fin (s * x.size hX) × Fin hY) (Fin (s * x.size hX) × Fin hY) (Laur E))ˣ)
  (hJ : J.val = tensMat (productYCoeffs C TX eX x) (optLetter TY))

include hJ

/-- The upper output of an individual Y join is the corresponding upper section of the
exact Laurent product. -/
theorem productYIndividual_upper (l : κ)
    (hProd : IsUnit (productLaurPencil C TX TY eX eY (x, .individual l))) :
    (productLaurOutput C TX TY eX eY u v (x, .individual l)).submatrix
        (fun i : Fin hY => (a, Sum.inl i)) (fun j : Fin hY => (c, Sum.inr j)) =
      upperOutput J (tensMat (productYCoeffs C TX eX x)
        (individual (some l) eY : _ → Matrix (Fin hY) (Fin hY) E))
        (productYEnd x a u) (productYEnd x c v) := by
  let B : Option κ → Matrix (Fin hY) (Fin hY) E := individual (some l) eY
  let A := evaluationJoinUnit J (tensMat (productYCoeffs C TX eX x) B)
  have hB (i : Option κ) : B i = i.elim 0 (individual l eY) := by
    cases i <;> simp [B, individual]
  have hA : A.val =
      tensMat (productYCoeffs C TX eX x) (joinPointTuple TY eY (.individual l)) := by
    unfold A
    rw [evaluationJoinUnit_val _ _ _ _ hJ]
    congr 1
    funext i
    change fromBlocks (optLetter TY i) (B i) 0 (optLetter TY i) =
      fromBlocks (optLetter TY i) (i.elim 0 (individual l eY)) 0 (optLetter TY i)
    rw [hB]
  have hOut := productYSection_output C TX TY eX eY x (.individual l) u v a c A hA hProd
  have hUpper := evaluationJoinUnit_upper J (tensMat (productYCoeffs C TX eX x) B)
    (productYEnd x a u) (productYEnd x c v)
  change (repeatRow (productYEnd x a u) * (A⁻¹).val * repeatCol (productYEnd x c v)).toBlocks₁₂ =
    _ at hUpper
  have he := congrArg (fun M : Matrix (Fin hY ⊕ Fin hY) (Fin hY ⊕ Fin hY) (Laur E) =>
    M.toBlocks₁₂) hOut
  exact he.symm.trans hUpper

/-- The upper output of a simultaneous Y join is the corresponding upper section of the
exact Laurent product. -/
theorem productYSimultaneous_upper
    (hProd : IsUnit (productLaurPencil C TX TY eX eY (x, .simultaneous))) :
    (productLaurOutput C TX TY eX eY u v (x, .simultaneous)).submatrix
        (fun i : Fin hY => (a, Sum.inl i)) (fun j : Fin hY => (c, Sum.inr j)) =
      upperOutput J (tensMat (productYCoeffs C TX eX x) (simultaneous TY eY))
        (productYEnd x a u) (productYEnd x c v) := by
  let A := evaluationJoinUnit J (tensMat (productYCoeffs C TX eX x) (simultaneous TY eY))
  have hA : A.val =
      tensMat (productYCoeffs C TX eX x) (joinPointTuple TY eY .simultaneous) :=
    evaluationJoinUnit_val _ _ _ _ hJ
  have hOut := productYSection_output C TX TY eX eY x .simultaneous u v a c A hA hProd
  have hUpper := evaluationJoinUnit_upper J
      (tensMat (productYCoeffs C TX eX x) (simultaneous TY eY))
    (productYEnd x a u) (productYEnd x c v)
  change (repeatRow (productYEnd x a u) * (A⁻¹).val * repeatCol (productYEnd x c v)).toBlocks₁₂ =
    _ at hUpper
  have he := congrArg (fun M : Matrix (Fin hY ⊕ Fin hY) (Fin hY ⊕ Fin hY) (Laur E) =>
    M.toBlocks₁₂) hOut
  exact he.symm.trans hUpper

end Joins

/-- The row and column order conditions for one scalar section of the Y update. -/
def YSectionOrderComparisons {m : ℕ} {β : Type*} [Fintype β] [DecidableEq β]
    (J : Matrix (Fin m × Fin hY) (Fin m × Fin hY) (Laur E))
    (A : Matrix (Fin m × β) (Fin m × β) (Laur E))
    (e : Fin hY) (b : ℕ) (u v : Fin m → Laur E) : Prop :=
  (∀ i : β, columnOrderDominates (rightSlice e (J * repeatCol v))
    ((piScale b (A * repeatCol v)).submatrix (fun j => (j, i)) id)) ∧
  (∀ i : β, rowOrderDominates (leftSlice e (repeatRow u * J))
    ((piScale b (repeatRow u * A)).submatrix id (fun j => (j, i))))

/-- The exact new coefficient window for one Y update follows from the scalar section's
order comparisons and integrality of the stored product outputs. -/
theorem productYTable_readback
    (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) (Laur E))
    (TX : ι → Matrix (Fin hX) (Fin hX) E) (TY : κ → Matrix (Fin hY) (Fin hY) E)
    (eX : Fin hX) (eY : Fin hY) (x : JoinPoint ι) (y : JoinPoint κ)
    (u v : Fin s → Laur E) (a c : x.Index hX)
    (bit : Option κ → Bool) (b : ℕ)
    (J : (Matrix (Fin (s * x.size hX) × Fin hY) (Fin (s * x.size hX) × Fin hY) (Laur E))ˣ)
    (A : (Matrix (Fin (s * x.size hX) × y.Index hY) (Fin (s * x.size hX) × y.Index hY) (Laur E))ˣ)
    (hJ : J.val = tensMat (productYCoeffs C TX eX x) (optLetter TY))
    (hA : A.val = tensMat (productYCoeffs (productYBitCoeffs bit C) TX eX x)
        (joinPointTuple TY eY y))
    (hOld : ∀ p : JoinPoint κ, IsUnit (productLaurPencil C TX TY eX eY (x, p)))
    (hNew : IsUnit (productLaurPencil (productYBitCoeffs bit C) TX TY eX eY (x, y)))
    (hInt : ∀ p : JoinPoint κ, IsIntMat (productLaurOutput C TX TY eX eY u v (x, p)))
    (hOrder : YSectionOrderComparisons (J⁻¹).val (A⁻¹).val eY b
      (productYEnd x a u) (productYEnd x c v)) :
    FixedJoinReadback
        (yJoinWindows (fun p => truncColumns N (productLaurOutput C TX TY eX eY u v p)) x a c)
      eY b bit (joinPointTuple TY eY y)
      (Matrix.of fun i j => truncColumns N
        (piScale (2 * (b : ℤ)) (productLaurOutput (productYBitCoeffs bit C) TX TY eX eY u v (x, y)))
          ((a, i.1), i.2) (c, j)) := by
  let O := productLaurOutput C TX TY eX eY u v
  let O' := productLaurOutput (productYBitCoeffs bit C) TX TY eX eY u v (x, y)
  let base : Matrix (Fin hY) (Fin hY) (Laur E) :=
    (O (x, .base)).submatrix (fun i => (a, i)) (fun j => (c, j))
  let letters (l : κ) : Matrix (Fin hY) (Fin hY) (Laur E) :=
    (O (x, .individual l)).submatrix (fun i => (a, Sum.inl i)) (fun j => (c, Sum.inr j))
  let sim : Matrix (Fin hY) (Fin hY) (Laur E) :=
    (O (x, .simultaneous)).submatrix (fun i => (a, Sum.inl i)) (fun j => (c, Sum.inr j))
  have hBase : base = repeatRow (productYEnd x a u) * (J⁻¹).val * repeatCol (productYEnd x c v) :=
    (productYSection_output C TX TY eX eY x .base u v a c J hJ (hOld .base)).symm
  have hLetters := fun l =>
      productYIndividual_upper C TX TY eX eY x u v a c J hJ l (hOld (.individual l))
  have hSim := productYSimultaneous_upper C TX TY eX eY x u v a c J hJ (hOld .simultaneous)
  have hA' := hA
  rw [productYCoeffs_bit] at hA'
  have hRead := finiteJoinSystem_spec (N := N) b bit (productYCoeffs C TX eX x) TY
    (fun l => joinPointTuple TY eY y (some l)) J A hJ
    (by
      have hOpt : optLetter (fun l => joinPointTuple TY eY y (some l)) =
          joinPointTuple TY eY y := by
        funext l
        cases l with
        | none => exact (joinPointTuple_none TY eY y).symm
        | some l => rfl
      rwa [hOpt])
    (productYEnd x a u) (productYEnd x c v) eY hOrder.1 hOrder.2
    (optLetter (fun l => joinPointTuple TY eY y (some l))) (fun _ _ _ => rfl)
    base letters sim hBase hLetters hSim
    (fun i j => hInt .base (a, i) (c, j))
    (fun l i j => hInt (.individual l) (a, Sum.inl i) (c, Sum.inr j))
    (fun i j => hInt .simultaneous (a, Sum.inl i) (c, Sum.inr j))
  have hOpt : optLetter (fun l => joinPointTuple TY eY y (some l)) = joinPointTuple TY eY y := by
    funext l
    cases l with
    | none => exact (joinPointTuple_none TY eY y).symm
    | some l => rfl
  rw [hOpt] at hRead
  have hOut := productYSection_output (productYBitCoeffs bit C) TX TY eX eY x y u v a c A hA hNew
  rw [hOut] at hRead
  exact hRead

end Counting.FixedJoin
