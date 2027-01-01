module

public import SchubertCounting.ReductiveGroups.Roots.TypeA.GLnRoots
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import all TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Adjoint.RootSpace

/-!
# Simple roots of the general-linear root base

The coordinate-gap functional is positive on every positive root. A root of coordinate gap one
is indecomposable, so positive-root induction makes it simple. A root with larger gap splits
at an intermediate coordinate and cannot have simple-root height one.
-/

@[expose] public section

namespace ReductiveGroups.GLn

noncomputable section

open TauCeti.GeneralLinear

universe u
variable (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (n : ℕ)

private def coordinateHeight : (groupData K n).rootSystem.rootSpan ℤ →ₗ[ℤ] ℤ :=
  (Finsupp.linearCombination ℤ (fun i : ULift.{u} (Fin n) => -(i.down.val : ℤ))).comp
    (groupData K n).rootCharacterMap

private theorem coordinateHeight_root (a b : Fin n) (hab : a ≠ b) :
    coordinateHeight K n ((groupData K n).rootSystem.rootSpanMem ℤ (matrixRoot n a b hab)) =
      (b.val : ℤ) - a.val := by
  change Finsupp.linearCombination ℤ (fun i : ULift.{u} (Fin n) => -(i.down.val : ℤ))
    ((groupData K n).rootCharacterMap
      ((groupData K n).rootSystem.rootSpanMem ℤ (matrixRoot n a b hab))) = _
  rw [(groupData K n).rootCharacterMap_root, rootCharacter_matrixRoot]
  change Finsupp.linearCombination ℤ (fun i : ULift.{u} (Fin n) => -(i.down.val : ℤ))
    (Finsupp.single (ULift.up a) (1 : ℤ) - Finsupp.single (ULift.up b) 1) = _
  rw [map_sub, Finsupp.linearCombination_single, Finsupp.linearCombination_single]
  simp only [one_smul]
  omega

private theorem coordinateHeight_positive (r : (groupData K n).rootIndex)
    (hr : (groupData K n).rootBase.IsPos r) :
    0 < coordinateHeight K n ((groupData K n).rootSystem.rootSpanMem ℤ r) := by
  obtain ⟨⟨⟨a, b⟩, hab⟩, rfl⟩ := (matrixRootEquiv K n).surjective r
  change 0 < coordinateHeight K n
    ((groupData K n).rootSystem.rootSpanMem ℤ (matrixRoot n a b hab))
  rw [coordinateHeight_root]
  have hlt := (matrixRoot_positive n a b hab).mp hr
  change a.val < b.val at hlt
  omega

private theorem coordinateHeight_add (i j k : (groupData K n).rootIndex)
    (hk : (groupData K n).rootSystem.root k =
      (groupData K n).rootSystem.root i + (groupData K n).rootSystem.root j) :
    coordinateHeight K n ((groupData K n).rootSystem.rootSpanMem ℤ k) =
      coordinateHeight K n ((groupData K n).rootSystem.rootSpanMem ℤ i) +
        coordinateHeight K n ((groupData K n).rootSystem.rootSpanMem ℤ j) := by
  have hs : (groupData K n).rootSystem.rootSpanMem ℤ k =
      (groupData K n).rootSystem.rootSpanMem ℤ i +
        (groupData K n).rootSystem.rootSpanMem ℤ j := Subtype.ext hk
  exact (congrArg (coordinateHeight K n) hs).trans ((coordinateHeight K n).map_add _ _)

private theorem coordinateHeight_one_simple (r : (groupData K n).rootIndex)
    (hr : (groupData K n).rootBase.IsPos r)
    (hh : coordinateHeight K n ((groupData K n).rootSystem.rootSpanMem ℤ r) = 1) :
    r ∈ (groupData K n).rootBase.support := by
  have h := hr.induction_on_add
    (p := fun i => (groupData K n).rootBase.IsPos i ∧
      (coordinateHeight K n ((groupData K n).rootSystem.rootSpanMem ℤ i) = 1 →
        i ∈ (groupData K n).rootBase.support))
    (fun i hi => ⟨(groupData K n).rootBase.isPos_of_mem_support hi, fun _ => hi⟩)
    (by
      intro i j k hk hi hj
      refine ⟨hi.1.add ((groupData K n).rootBase.isPos_of_mem_support hj) hk, ?_⟩
      intro hheight
      have hiH := coordinateHeight_positive K n i hi.1
      have hjH := coordinateHeight_positive K n j ((groupData K n).rootBase.isPos_of_mem_support hj)
      have hsum := coordinateHeight_add K n i j k hk
      omega)
  exact h.2 hh

/-- The simple roots are exactly the adjacent coordinate differences. -/
theorem matrixRoot_simple (a b : Fin n) (hab : a ≠ b) :
    matrixRoot n a b hab ∈ (groupData K n).rootBase.support ↔ b.val = a.val + 1 := by
  constructor
  · intro hs
    have hpos := (groupData K n).rootBase.isPos_of_mem_support hs
    have hablt := (matrixRoot_positive n a b hab).mp hpos
    change a.val < b.val at hablt
    by_contra hnot
    let c : Fin n := ⟨a.val + 1, by have hb := b.isLt; omega⟩
    have hac : a < c := by change a.val < a.val + 1; omega
    have hcb : c < b := by change a.val + 1 < b.val; omega
    have hroot := matrixRoot_add K n a c b (ne_of_lt hac) (ne_of_lt hcb) hab
    have hsum := (groupData K n).rootBase.height_add hroot
    have hself := (groupData K n).rootBase.height_one_of_mem_support hs
    have hacH := ((groupData K n).rootBase.isPos_iff).mp
      ((matrixRoot_positive n a c (ne_of_lt hac)).mpr hac)
    have hcbH := ((groupData K n).rootBase.isPos_iff).mp
      ((matrixRoot_positive n c b (ne_of_lt hcb)).mpr hcb)
    omega
  · intro hgap
    apply coordinateHeight_one_simple K n (matrixRoot n a b hab)
    · apply (matrixRoot_positive n a b hab).mpr
      change a.val < b.val
      omega
    · rw [coordinateHeight_root]
      omega

/-- Indices below `n - 1` correspond to the pairs of distinct indices whose second entry follows
the first. -/
def adjacentPairEquiv (n : ℕ) : Fin (n - 1) ≃
    {p : {p : Fin n × Fin n // p.1 ≠ p.2} // p.val.2.val = p.val.1.val + 1} where
  toFun i := ⟨⟨(⟨i.val, by have hi := i.isLt; omega⟩,
    ⟨i.val + 1, by have hi := i.isLt; omega⟩), by
      intro h
      have heq := congrArg Fin.val h
      dsimp at heq
      omega⟩, rfl⟩
  invFun p := ⟨p.val.val.1.val, by
    have hb := p.val.val.2.isLt
    have hgap := p.property
    omega⟩
  left_inv _ := rfl
  right_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Fin.ext
      exact p.property.symm

/-- The standard zero-based simple indices are the simple-root indices, including the
empty general-linear groups. -/
def simpleRootEquiv : Fin (n - 1) ≃ (groupData K n).rootBase.support :=
  (adjacentPairEquiv n).trans ((matrixRootEquiv K n).subtypeEquiv
    (p := fun p => p.val.2.val = p.val.1.val + 1)
    (q := fun r => r ∈ (groupData K n).rootBase.support)
    (fun p => (matrixRoot_simple K n p.val.1 p.val.2 p.property).symm))

/-- In positive size, the simple root has the usual adjacent coordinate labels. -/
theorem simpleRootEquiv_succ (i : Fin n) :
    (simpleRootEquiv K (n + 1) i).val =
      matrixRoot (n + 1) i.castSucc i.succ (ne_of_lt i.castSucc_lt_succ) := rfl

end

end ReductiveGroups.GLn
