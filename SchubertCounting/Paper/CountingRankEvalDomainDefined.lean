module

public import SchubertCounting.Paper.CountingRankEvalDomainGeneric
public import SchubertCounting.Paper.CountingRankEvalDomainExpr
public import SchubertCounting.Paper.CountingRankEvalPencil

/-!
# Definedness at generic matrices (for the common domain)

`exists_generic_defined`: from the common invertible evaluation (`CommonPencil`), finitely
many rational expressions defined over `𝔻` are all defined at the generic matrices of some size
`ℓ ≥ 1`. The bordered squares of all their inverses are invertible affine pencils
over `𝔻` (rank formula for affine pencils); a common invertible evaluation at some size `ℓ` gives
invertibility at the generic matrices of size `ℓ` (`isUnit_flat_generic`), and then every expression
is defined there (`exists_evalR_of_invNodes`).
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

/-- **The common domain**, definedness: finitely many expressions defined over `𝔻` are defined at
the generic matrices of some size `ℓ ≥ 1`. -/
theorem exists_generic_defined (hP : CommonPencil) {k : Type} [Field k] [Fintype k] {r : ℕ}
    {J : Type} [Fintype J] (g : J → RatExpr k (Fin r))
    (hg : ∀ j, ∃ x, (g j).Eval (constD k r) (letterD k r) x) :
    ∃ ℓ, 0 < ℓ ∧ ∀ j, ∃ y, (g j).Eval (algebraMap k (Matrix (Fin ℓ) (Fin ℓ) (GenField k r ℓ)))
      (genMatrix k r ℓ) y := by
  classical
  let f : (Σ j, Fin (invNodes (g j)).length) → RatExpr k (Fin r) :=
    fun p => (invNodes (g p.1)).get p.2
  let m : (Σ j, Fin (invNodes (g j)).length) → ℕ :=
    fun p => Fintype.card (RatExpr.Idx (.inv (f p)))
  let e : ∀ p, RatExpr.Idx (.inv (f p)) ≃ Fin (m p) := fun p => Fintype.equivFin _
  let B : (p : Σ j, Fin (invNodes (g j)).length) → Option (Fin r) →
      Matrix (Fin (m p)) (Fin (m p)) k :=
    fun p j => reindex (e p) (e p) (RatExpr.pen (.inv (f p)) j)
  have hB : ∀ p, IsUnit (evalPencil (B p) (letterD k r)) := fun p => by
    obtain ⟨x, hx⟩ := hg p.1
    have hu := isUnit_sysMat_of_eval (E := SkewD k r) (letterD k r) hx (f p) (List.get_mem _ _)
    rw [evalPencil_reindex]
    exact hu.map (reindexRingEquiv (SkewD k r) (e p))
  obtain ⟨ℓ, K, _, _, _, Z, hℓ, -, hZ⟩ := hP k r _ m B hB
  refine ⟨ℓ, hℓ, fun j => exists_evalR_of_invNodes kerCrit_matrix _ fun f' hf' => ?_⟩
  obtain ⟨q, rfl⟩ := List.mem_iff_get.mp hf'
  have h1 := isUnit_flat_generic (B ⟨j, q⟩) Z (by rw [← pencilAt_eq]; exact hZ ⟨j, q⟩)
  have h2 := isUnit_of_isUnit_flatMat h1
  rw [evalPencilR_reindex] at h2
  exact isUnit_of_isUnit_reindex (e ⟨j, q⟩) h2

end Counting
