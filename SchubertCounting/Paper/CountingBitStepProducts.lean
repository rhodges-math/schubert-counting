module

public import SchubertCounting.Paper.CountingBitStepSetup

/-! # Reading the products from the table of outputs at the constant joins

The upper-right block of the output at a constant join `T(B)` is
`-(η_r ⊗ Id) A(T)⁻¹ (∑_i A_i ⊗ B_i) A(T)⁻¹ (η_c ⊗ Id)`, and the products `η_r R`, `C η_c`, `C A_i R`
are read from the table `(f(S) mod π^k)_S` of the outputs at the joins by the readback
`FixedJoin.contractedCoeffs`: the individual joins give `-C A_i R` and the simultaneous join gives
`C A_0 R - P f(T)`.
-/

@[expose] public section

namespace Counting.BitStep

open Matrix SkewFields FixedJoin Preserve CentralMultivar

noncomputable section

variable {D : Type} [DivisionRing D] {K : Type*} [Field K] [Algebra K D] {m a n : ℕ}

/-- The upper-right `n × n` block of a matrix indexed by `Fin (n + n)`. -/
def upperBlock {S : Type*} (M : Matrix (Fin (n + n)) (Fin (n + n)) S) : Matrix (Fin n) (Fin n) S :=
  Matrix.of fun i j => M (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inr j))

private theorem joinEquiv_inl (k : Fin a) (c : Fin n) :
    joinEquiv a n (Sum.inl (k, c)) = (k, finSumFinEquiv (Sum.inl c)) := rfl

private theorem joinEquiv_inr (k : Fin a) (c : Fin n) :
    joinEquiv a n (Sum.inr (k, c)) = (k, finSumFinEquiv (Sum.inr c)) := rfl

private theorem repeatRow_join (ηr : Fin a → Laur D) :
    (repeatRow ηr : Matrix (Fin (n + n)) (Fin a × Fin (n + n)) (Laur D)) =
      (fromBlocks (repeatRow ηr) 0 0 (repeatRow ηr)).submatrix finSumFinEquiv.symm
        (joinEquiv a n).symm := by
  refine Matrix.ext fun x y => ?_
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
  obtain ⟨t, rfl⟩ := (joinEquiv a n).surjective y
  rcases s with i | i <;> rcases t with ⟨k, c⟩ | ⟨k, c⟩ <;>
    simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply] <;>
    simp only [joinEquiv_inl, joinEquiv_inr, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, repeatRow, Matrix.of_apply,
      EmbeddingLike.apply_eq_iff_eq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ite_false]

private theorem repeatCol_join (ηc : Fin a → Laur D) :
    (repeatCol ηc : Matrix (Fin a × Fin (n + n)) (Fin (n + n)) (Laur D)) =
      (fromBlocks (repeatCol ηc) 0 0 (repeatCol ηc)).submatrix (joinEquiv a n).symm
        finSumFinEquiv.symm := by
  refine Matrix.ext fun x y => ?_
  obtain ⟨s, rfl⟩ := (joinEquiv a n).surjective x
  obtain ⟨t, rfl⟩ := finSumFinEquiv.surjective y
  rcases s with ⟨k, c⟩ | ⟨k, c⟩ <;> rcases t with i | i <;>
    simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply] <;>
    simp only [joinEquiv_inl, joinEquiv_inr, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, repeatCol, Matrix.of_apply,
      EmbeddingLike.apply_eq_iff_eq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ite_false]

/-- The upper-right block of the output at a constant join `T(B)` is the upper output of the
block triangular matrix `A(T), ∑_i A_i ⊗ B_i; 0, A(T)`. -/
theorem upperBlock_join (A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur D))
    (T B : Fin m → Matrix (Fin n) (Fin n) K)
    (u : (Matrix (Fin a × Fin n) (Fin a × Fin n) (Laur D))ˣ)
    (hu : u.val = tensMat A (optLetter T)) (ηr ηc : Fin a → Laur D) :
    upperBlock (tupOut A (constJoin T B) ηr ηc) =
      upperOutput u (tensMat A fun j => j.elim 0 B) ηr ηc := by
  let φ := Matrix.reindexRingEquiv (Laur D) (joinEquiv a n)
  let w := upperJoinUnit u (tensMat A fun j => j.elim 0 B)
  have hM : tensMat A (optLetter (constJoin T B)) = φ w.val := by
    have h := join_pencil A T B
    rw [← hu] at h
    change _ = (fromBlocks u.val _ 0 u.val).submatrix (joinEquiv a n).symm (joinEquiv a n).symm
    rw [← h, Matrix.submatrix_submatrix]
    simp
  have hI : Ring.inverse (tensMat A (optLetter (constJoin T B))) = φ (w⁻¹).val := by
    rw [hM]
    exact Ring.inverse_unit (Units.map φ.toMonoidHom w)
  refine Matrix.ext fun i j => ?_
  change (repeatRow ηr * Ring.inverse (tensMat A (optLetter (constJoin T B))) * repeatCol ηc :
    Matrix (Fin (n + n)) (Fin (n + n)) (Laur D)) (finSumFinEquiv (Sum.inl i))
      (finSumFinEquiv (Sum.inr j)) = _
  rw [hI, repeatRow_join, repeatCol_join]
  change ((fromBlocks (repeatRow ηr) 0 0 (repeatRow ηr)).submatrix finSumFinEquiv.symm
      (joinEquiv a n).symm * (w⁻¹).val.submatrix (joinEquiv a n).symm (joinEquiv a n).symm *
      (fromBlocks (repeatCol ηc) 0 0 (repeatCol ηc)).submatrix (joinEquiv a n).symm
        finSumFinEquiv.symm) _ _ = _
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rfl

private theorem individual_some (i : Fin m) (e : Fin n) :
    (fun j : Option (Fin m) => j.elim 0 (individual i e)) =
      (individual (K := K) (some i) e : Option (Fin m) → Matrix (Fin n) (Fin n) K) := by
  funext j
  cases j with
  | none => simp [individual]
  | some j => simp [individual]

private theorem simultaneous_eq (T : Fin m → Matrix (Fin n) (Fin n) K) (e : Fin n) :
    (fun j : Option (Fin m) => j.elim 0 (simUpper T e)) = simultaneous T e := by
  funext j
  cases j <;> rfl

/-- The readback of the products from the table: entry `none` is `C A_0 R` and entry `some i`
is `C A_i R`. -/
def tableRead (T : Fin m → Matrix (Fin n) (Fin n) K) (e : Fin n)
    (A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur D)) (ηr ηc : Fin a → Laur D) :
    Option (Fin m) → Matrix (Fin n) (Fin n) (Laur D) :=
  contractedCoeffs (tupOut A T ηr ηc)
    (fun i => upperBlock (tupOut A (constJoin T (individual i e)) ηr ηc))
    (upperBlock (tupOut A (constJoin T (simUpper T e)) ηr ηc)) e

/-- The table determines every product `C A_i R`, including `i = 0`. -/
theorem tableRead_eq (T : Fin m → Matrix (Fin n) (Fin n) K) (e : Fin n)
    (A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur D)) (hT : IsUnit (tensMat A (optLetter T)))
    (ηr ηc : Fin a → Laur D) (i : Option (Fin m)) :
    tableRead T e A ηr ηc i = colBlock A T ηr e * A i * rowBlock A T ηc e := by
  obtain ⟨u, hu⟩ := hT
  have h := contractedCoeffs_eq A T u hu ηr ηc e i
  have hb : tupOut A T ηr ηc = repeatRow ηr * (u⁻¹).val * repeatCol ηc := by
    rw [tupOut, outMat, ← hu, Ring.inverse_unit]
  unfold tableRead
  rw [hb]
  simp only [upperBlock_join A T _ u hu, individual_some, simultaneous_eq]
  rw [h, colBlock, rowBlock, ← hu, Ring.inverse_unit]

private theorem mul_add_sub_add {S : Type*} [Ring S] (c x y x' y' : S) :
    c * ((x + y) - (x' + y')) = c * (x - x') + c * (y - y') := by
  noncomm_ring

private theorem mul_neg_sub_neg {S : Type*} [Ring S] (c x x' : S) :
    c * (-x - -x') = -(c * (x - x')) := by
  noncomm_ring

/-- Congruences can be added. -/
theorem ModPi.add {k : ℤ} {X X' Y Y' : Matrix (Fin n) (Fin n) (Laur D)} (hX : ModPi k X X')
    (hY : ModPi k Y Y') : ModPi k (X + Y) (X' + Y') := by
  intro x y
  have e : piPow (-k) * ((X x y + Y x y) - (X' x y + Y' x y)) =
      piPow (-k) * (X x y - X' x y) + piPow (-k) * (Y x y - Y' x y) := mul_add_sub_add _ _ _ _ _
  change IsIntL (piPow (-k) * ((X x y + Y x y) - (X' x y + Y' x y)))
  rw [e]
  exact isIntL_add (hX x y) (hY x y)

/-- Congruences can be negated. -/
theorem ModPi.neg {k : ℤ} {X X' : Matrix (Fin n) (Fin n) (Laur D)} (hX : ModPi k X X') :
    ModPi k (-X) (-X') := by
  intro x y
  have e : piPow (-k) * (-X x y - -X' x y) = -(piPow (-k) * (X x y - X' x y)) :=
    mul_neg_sub_neg _ _ _
  change IsIntL (piPow (-k) * (-X x y - -X' x y))
  rw [e]
  exact isIntL_neg (hX x y)

/-- The readback is compatible with congruences modulo `π^k` of the table entries. -/
theorem contractedCoeffs_modPi {k : ℤ} {b b' : Matrix (Fin n) (Fin n) (Laur D)}
    {l l' : Fin m → Matrix (Fin n) (Fin n) (Laur D)} {c c' : Matrix (Fin n) (Fin n) (Laur D)}
    (hb : ModPi k b b') (hl : ∀ i, ModPi k (l i) (l' i)) (hc : ModPi k c c') (e : Fin n)
    (i : Option (Fin m)) :
    ModPi k (contractedCoeffs b l c e i) (contractedCoeffs b' l' c' e i) := by
  cases i with
  | none =>
    have hP : IsIntMat (Matrix.single e e (1 : Laur D)) := by
      intro x y
      rw [Matrix.single_apply]
      split_ifs
      · exact isIntL_one
      · exact isIntL_zero
    exact ModPi.add hc (ModPi.mul_left hP hb)
  | some i => exact ModPi.neg (hl i)

end

end Counting.BitStep
