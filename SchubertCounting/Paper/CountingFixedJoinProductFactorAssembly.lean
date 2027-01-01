module

public import SchubertCounting.Paper.CountingFixedJoinProductExactReadback

/-! # Scalar assembly of the first-list contraction at a passive point -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix SkewFields

variable {E γ : Type} [Field E] {ι β : Type*} [Fintype ι] [Fintype β] [DecidableEq β]
  {s h : ℕ}

/-- Repeat the row contraction on the active copies for each passive row. -/
noncomputable def passiveFactorLeft (F : γ → Matrix (Fin h) (Fin s) (Laur E)) :
    Matrix ((Fin h × β) × γ) (Fin s × β) (Laur E) :=
  Matrix.of fun i j => copyDiag (F i.2) i.1 j

/-- Repeat the column contraction on the active copies for each passive column. -/
noncomputable def passiveFactorRight (Q : γ → Matrix (Fin s) (Fin h) (Laur E)) :
    Matrix (Fin s × β) ((Fin h × β) × γ) (Laur E) :=
  Matrix.of fun i j => copyDiag (Q j.2) i j.1

/-- Use the row at the corresponding passive coordinate on each active copy. -/
noncomputable def passiveEndpointLeft (u : γ → Fin s → Laur E) :
    Matrix (β × γ) (Fin s × β) (Laur E) :=
  Matrix.of fun i j => repeatRow (u i.2) i.1 j

/-- Use the column at the corresponding passive coordinate on each active copy. -/
noncomputable def passiveEndpointRight (v : γ → Fin s → Laur E) :
    Matrix (Fin s × β) (β × γ) (Laur E) :=
  Matrix.of fun i j => repeatCol (v j.2) i j.1

/-- The product coefficient system and its ends are obtained by assembling the scalar
contractions at the passive row and column coordinates. -/
theorem passiveFactor_assembly
    (base : Matrix (Fin h × γ) (Fin h × γ) (Laur E))
    (letters : ι → Matrix (Fin h × γ) (Fin h × γ) (Laur E))
    (sim : Matrix (Fin h × γ) (Fin h × γ) (Laur E)) (e : Fin h)
    (C : Option ι → Matrix (Fin s) (Fin s) (Laur E)) (bit : Option ι → Bool)
    (Y : Option ι → Matrix β β E) (u v : γ → Fin s → Laur E)
    (F : γ → Matrix (Fin h) (Fin s) (Laur E)) (Q : γ → Matrix (Fin s) (Fin h) (Laur E))
    (hC : ∀ a c l, F a * C l * Q c =
      (passiveContracted base letters sim e l).submatrix (fun i => (i, a)) (fun j => (j, c)))
    (hV : ∀ a c i, (F a * replicateCol Unit (v c)) i () = base (i, a) (e, c))
    (hU : ∀ a c j, (replicateRow Unit (u a) * Q c) () j = base (e, a) (j, c)) :
    (passiveFactorLeft F * tensMat (fun i => piScale ((bit i).toNat : ℤ) (C i)) Y *
      passiveFactorRight Q = passiveJoinSystem base letters sim e bit Y) ∧
    passiveFactorLeft (β := β) F * passiveEndpointRight v = repeatPassiveCol base e ∧
    passiveEndpointLeft (β := β) u * passiveFactorRight Q = repeatPassiveRow base e := by
  refine ⟨?_, ?_, ?_⟩
  · refine Matrix.ext fun ⟨i, a⟩ ⟨j, c⟩ => ?_
    change (copyDiag (F a) * rectTensor (fun l => piScale ((bit l).toNat : ℤ) (C l)) Y *
      copyDiag (Q c) : Matrix (Fin h × β) (Fin h × β) (Laur E)) i j = _
    rw [copyDiag_bit_contract]
    simp only [rectTensor, passiveJoinSystem, passiveTensorLaur, Matrix.of_apply, piScale, hC,
      Matrix.submatrix_apply]
    rfl
  · refine Matrix.ext fun ⟨i, a⟩ ⟨j, c⟩ => ?_
    change (copyDiag (F a) * repeatCol (v c) : Matrix (Fin h × β) β (Laur E)) i j = _
    rw [copyDiag_mul_repeatCol]
    simp only [repeatCol, repeatPassiveCol, Matrix.of_apply, hV]
  · refine Matrix.ext fun ⟨i, a⟩ ⟨j, c⟩ => ?_
    change (repeatRow (u a) * copyDiag (Q c) : Matrix β (Fin h × β) (Laur E)) i j = _
    rw [repeatRow_mul_copyDiag]
    simp only [repeatRow, repeatPassiveRow, Matrix.of_apply, hU]

omit [Fintype β] [DecidableEq β] in
/-- Stored integral output tables give an integral scalar system at every passive point. -/
theorem passiveJoinSystem_integral
    (base : Matrix (Fin h × γ) (Fin h × γ) (Laur E))
    (letters : ι → Matrix (Fin h × γ) (Fin h × γ) (Laur E))
    (sim : Matrix (Fin h × γ) (Fin h × γ) (Laur E)) (e : Fin h)
    (bit : Option ι → Bool) (Y : Option ι → Matrix β β E)
    (hBase : IsIntMat base) (hLetters : ∀ l, IsIntMat (letters l)) (hSim : IsIntMat sim) :
    IsIntMat (passiveJoinSystem base letters sim e bit Y) := by
  intro i j
  apply isIntL_sum
  intro l _
  apply isIntL_mul _ (isIntL_C _)
  apply isIntL_mul (isIntL_piPow (Int.natCast_nonneg _))
  cases l with
  | none =>
    apply isIntL_add (hSim _ _)
    split_ifs
    · exact hBase _ _
    · exact isIntL_zero
  | some l => exact isIntL_neg (hLetters l _ _)

end Counting.FixedJoin
