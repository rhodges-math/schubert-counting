module

public import SchubertCounting.Paper.CountingCoeffPathBases

/-!
# Invisible states and targets

The common kernel of path rows describes target changes undetected by the output.
Its matching source is the kernel of the output row intersected with the preimages under
all coefficient matrices. At a full point the pencil maps copies of this source
isomorphically onto copies of the common target kernel.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix Module

variable {E F ι : Type*} [DivisionRing E] {n : ℕ}

/-- The right kernel of a row. -/
def rowKernel (u : Fin n → E) : Submodule Eᵐᵒᵖ (Fin n → E) :=
  rightKer (Matrix.of fun (_ : Unit) => u)

/-- Membership in the kernel of a row. -/
theorem mem_rowKernel (u x : Fin n → E) : x ∈ rowKernel u ↔ u ⬝ᵥ x = 0 := by
  unfold rowKernel
  rw [mem_rightKer]
  constructor
  · intro h
    exact congrFun h ()
  · intro h
    funext i
    cases i
    exact h

/-- The target vectors killed by every path row. -/
noncomputable def pathOutputKernel (C : F → Matrix (Fin n) (Fin n) E)
    (A : Matrix (Fin n × ι) (Fin n × ι) E) (u : Fin n → E) :
    Submodule Eᵐᵒᵖ (Fin n → E) :=
  ⨅ a : ι, ⨅ es : List (F × ι × ι), ⨅ b : ι, rowKernel (u ᵥ* affinePath C A a es b)

/-- Membership in the common kernel is vanishing of all scalar paths with that input. -/
theorem mem_pathOutputKernel (C : F → Matrix (Fin n) (Fin n) E)
    (A : Matrix (Fin n × ι) (Fin n × ι) E) (u x : Fin n → E) :
    x ∈ pathOutputKernel C A u ↔ ∀ a es b, affinePathValue C A u x a es b = 0 := by
  simp only [pathOutputKernel, Submodule.mem_iInf, mem_rowKernel, affinePathValue]

/-- The source vectors invisible to the output, with coefficient images invisible to every
path. -/
noncomputable def pathStateKernel (C : F → Matrix (Fin n) (Fin n) E)
    (A : Matrix (Fin n × ι) (Fin n × ι) E) (u : Fin n → E) :
    Submodule Eᵐᵒᵖ (Fin n → E) :=
  rowKernel u ⊓ (⨅ f, (pathOutputKernel C A u).comap (mulVecRight (C f)))

/-- Membership in the invisible source subspace. -/
theorem mem_pathStateKernel (C : F → Matrix (Fin n) (Fin n) E)
    (A : Matrix (Fin n × ι) (Fin n × ι) E) (u x : Fin n → E) :
    x ∈ pathStateKernel C A u ↔ u ⬝ᵥ x = 0 ∧ ∀ f, C f *ᵥ x ∈ pathOutputKernel C A u := by
  simp only [pathStateKernel, Submodule.mem_inf, Submodule.mem_iInf, mem_rowKernel,
    Submodule.mem_comap, mulVecRight_apply]

/-- Inverse copy blocks send the invisible target into the invisible source. -/
theorem map_pathOutputKernel_le (C : F → Matrix (Fin n) (Fin n) E)
    (A : Matrix (Fin n × ι) (Fin n × ι) E) (u : Fin n → E) (a b : ι) :
    (pathOutputKernel C A u).map (mulVecRight (copyBlock A a b)) ≤ pathStateKernel C A u := by
  rintro _ ⟨x, hx, rfl⟩
  have h := (mem_pathOutputKernel C A u x).mp hx
  refine (mem_pathStateKernel C A u _).2 ⟨?_, ?_⟩
  · rw [mulVecRight_apply, dotProduct_mulVec]
    exact h a [] b
  · intro f
    refine (mem_pathOutputKernel C A u _).2 fun a' es b' => ?_
    rw [affinePathValue, mulVecRight_apply, dotProduct_mulVec]
    exact (affinePathValue_join C A u x a' b' a b es [] f).symm.trans
      (h a' (es ++ [(f, b', a)]) b)

variable {K : Type*} [Field K] [Algebra K E] [Fintype F] [Fintype ι] [DecidableEq ι]

/-- The invisible source and target have equal dimension at a nonempty full tuple. -/
theorem finrank_pathKernels (C : F → Matrix (Fin n) (Fin n) E) (H : F → Matrix ι ι K)
    (u : Fin n → E) (A : (Matrix (Fin n × ι) (Fin n × ι) E)ˣ)
    (hA : (A : Matrix _ _ E) = tensMat C H) (hh : 0 < Fintype.card ι) :
    finrank Eᵐᵒᵖ (pathStateKernel C (↑A⁻¹ : Matrix (Fin n × ι) (Fin n × ι) E) u) =
      finrank Eᵐᵒᵖ (pathOutputKernel C (↑A⁻¹ : Matrix (Fin n × ι) (Fin n × ι) E) u) := by
  let X := pathStateKernel C (↑A⁻¹ : Matrix (Fin n × ι) (Fin n × ι) E) u
  let Y := pathOutputKernel C (↑A⁻¹ : Matrix (Fin n × ι) (Fin n × ι) E) u
  have hCV : imgSum C X ≤ Y := by
    refine iSup_le fun f => ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ((mem_pathStateKernel C _ u x).mp hx).2 f
  have hEq : (sliceSum ι X).map (mulVecRight (tensMat C H)) = sliceSum ι Y := by
    refine le_antisymm (map_sliceSum_tensMat_le C H hCV) ?_
    intro x hx
    refine ⟨(↑A⁻¹ : Matrix (Fin n × ι) (Fin n × ι) E) *ᵥ x, ?_, ?_⟩
    · exact map_sliceSum_of_copyBlock (↑A⁻¹ : Matrix (Fin n × ι) (Fin n × ι) E)
        (map_pathOutputKernel_le C _ u) ⟨x, hx, rfl⟩
    · rw [mulVecRight_apply, ← hA, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  have hinj : Function.Injective (mulVecRight (tensMat C H)) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    exact (isUnit_iff_mulVec_eq_zero _).mp (hA ▸ A.isUnit)
  have hf := (Submodule.equivMapOfInjective _ hinj (sliceSum ι X)).finrank_eq
  rw [hEq, finrank_sliceSum, finrank_sliceSum] at hf
  exact Nat.mul_left_cancel hh hf

end Counting
