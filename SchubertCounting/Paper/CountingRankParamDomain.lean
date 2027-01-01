module

public import SchubertCounting.Paper.CountingRankParam

/-!
# The common domain with parameters

Applying the argument to a direct sum gives the common domain assertion with parameters.

* `nodePencil g`: the bordered squares `(Q, -B; C, 0)` of all inverse nodes of finitely many
  expressions `g j`; they are invertible affine pencils over `𝔻` when the expressions are defined
  over `𝔻` (`Counting.isUnit_nodePencil`), and the expressions are defined at any matrices at which
  all these pencils are invertible (`Counting.defined_of_nodePencil`).
* `exists_param_defined`: finitely many expressions defined over `𝔻` are defined at the generic
  matrices of some size, for every field of constants of the field convention of the lattice
  optimizer.
* `CommonDomainParam`: the first assertion of the common domain over these fields, which follows
  from `CommonPencilParam` exactly as over a finite field.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

section Nodes

variable {k : Type} [Field k] {r : ℕ} {J : Type} (g : J → RatExpr k (Fin r))

/-- The inverse nodes of the expressions `g j`. -/
abbrev NodeIdx : Type := Σ j, Fin (invNodes (g j)).length

open Classical in
/-- The size of the bordered square of an inverse node. -/
noncomputable abbrev nodeSize (p : NodeIdx g) : ℕ :=
  Fintype.card (RatExpr.Idx (.inv ((invNodes (g p.1)).get p.2)))

open Classical in
/-- The bordered squares `(Q, -B; C, 0)` of the inverse nodes, as affine pencils. -/
noncomputable def nodePencil (p : NodeIdx g) :
    Option (Fin r) → Matrix (Fin (nodeSize g p)) (Fin (nodeSize g p)) k := fun j =>
  reindex (Fintype.equivFin _) (Fintype.equivFin _)
    (RatExpr.pen (.inv ((invNodes (g p.1)).get p.2)) j)

/-- The bordered squares of the inverse nodes of expressions defined over `𝔻` are invertible. -/
theorem isUnit_nodePencil (hg : ∀ j, ∃ x, (g j).Eval (constD k r) (letterD k r) x)
    (p : NodeIdx g) : IsUnit (evalPencil (nodePencil g p) (letterD k r)) := by
  classical
  obtain ⟨x, hx⟩ := hg p.1
  have hu := isUnit_sysMat_of_eval (E := SkewD k r) (letterD k r) hx
    ((invNodes (g p.1)).get p.2) (List.get_mem _ _)
  unfold nodePencil
  rw [evalPencil_reindex]
  exact hu.map (reindexRingEquiv (SkewD k r) (Fintype.equivFin _))

/-- The expressions are defined at any matrices at which all node pencils are invertible. -/
theorem defined_of_nodePencil {K : Type*} [Field K] [Algebra k K] {ℓ : ℕ}
    (W : Fin r → Matrix (Fin ℓ) (Fin ℓ) K) (hW : ∀ p, IsUnit (pencilAt (nodePencil g p) W))
    (j : J) : ∃ y, (g j).Eval (algebraMap k (Matrix (Fin ℓ) (Fin ℓ) K)) W y := by
  classical
  refine exists_evalR_of_invNodes kerCrit_matrix _ fun f' hf' => ?_
  obtain ⟨q, rfl⟩ := List.mem_iff_get.mp hf'
  have h1 : IsUnit (flatMat (evalPencilR (nodePencil g ⟨j, q⟩) W)) := by
    rw [← pencilAt_eq]
    exact hW ⟨j, q⟩
  have h2 := isUnit_of_isUnit_flatMat h1
  unfold nodePencil at h2
  rw [evalPencilR_reindex] at h2
  exact isUnit_of_isUnit_reindex _ h2

end Nodes

/-- **Definedness at generic matrices with parameters**: over a field of constants of the
field convention of the lattice optimizer, finitely many expressions defined over `𝔻` are defined at
the generic matrices of some size `ℓ ≥ 1`. -/
theorem exists_param_defined (hP : CommonPencilParam) {k : Type} [Field k] (hk : ParamField k)
    {r : ℕ} {J : Type} [Fintype J] (g : J → RatExpr k (Fin r))
    (hg : ∀ j, ∃ x, (g j).Eval (constD k r) (letterD k r) x) :
    ∃ ℓ, 0 < ℓ ∧ ∀ j, ∃ y, (g j).Eval (algebraMap k (Matrix (Fin ℓ) (Fin ℓ) (GenField k r ℓ)))
      (genMatrix k r ℓ) y := by
  classical
  obtain ⟨ℓ, K, _, _, _, Z, hℓ, -, hZ⟩ :=
    hP k hk r (NodeIdx g) (nodeSize g) (nodePencil g) (isUnit_nodePencil g hg)
  refine ⟨ℓ, hℓ, defined_of_nodePencil g _ fun p => ?_⟩
  rw [pencilAt_eq]
  exact isUnit_flat_generic _ Z (by rw [← pencilAt_eq]; exact hZ p)

/-- **The common domain**, first assertion, with parameters: over a field of constants of the
field convention of the lattice optimizer, finitely many rational expressions defined over `𝔻` admit
a simultaneous evaluation at generic matrices of some size `ℓ ≥ 1`, at which the ranks of the given
matrices of expressions are multiplied by `ℓ`. -/
def CommonDomainParam : Prop :=
  ∀ (k : Type) [Field k], ParamField k → ∀ (r : ℕ) (κ : Type) [Fintype κ] (m n : κ → ℕ)
    (E : (t : κ) → Matrix (Fin (m t)) (Fin (n t)) (RatExpr k (Fin r))),
    (∀ t i j, ∃ x, (E t i j).Eval (constD k r) (letterD k r) x) →
    ∃ ℓ : ℕ, 0 < ℓ ∧ CommonDomainAt ℓ E

end Counting
