module

public import SchubertCounting.Paper.CountingCompletionBound
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Lean.Compiler.IR.CompilerM
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.GroupTheory.Perm.Support.Finset.Card
public import Mathlib.RingTheory.Finiteness.Lattice

/-!
# Coordinates on the old space

Linear-algebra steps for multiplication by a series in the old space.

* `Counting.exists_eval_coords`: on a finite-dimensional space `V` of functions, finitely many
  evaluations give coordinates: every `g ∈ V` is `∑ᵢ g(sᵢ) wᵢ` with fixed `wᵢ ∈ V`.
* `Counting.finsum_mem`: a pointwise finite sum of elements of `V` lies in `V` (the same linear
  combinations recover the sum at every suffix from the chosen evaluations).
* `Counting.mem_oldSpan_of_coeffL`: a function with values in `𝕜((z))` whose coefficient
  functions all lie in `V` lies in `K₀V` (coefficient by coefficient).
* `Counting.rank_span_le_of_rel`: if every linear relation among the `xᵢ` holds among the `yᵢ`,
  then the span of the `yᵢ` has rank at most that of the `xᵢ`.
* `Counting.rank_finset_sup_le`: the rank of a finite join is at most the sum of the ranks.
-/

@[expose] public section

universe u

namespace Counting

open SkewFields

section Coords

variable {X k : Type*} [Field k]

/-- The functions in `V` vanishing on `S`. -/
def kerOn (V : Submodule k (X → k)) (S : Finset X) : Submodule k (X → k) :=
  V ⊓ ⨅ x ∈ S, LinearMap.ker (LinearMap.proj x)

/-- Membership in `kerOn V S`. -/
theorem mem_kerOn {V : Submodule k (X → k)} {S : Finset X} {g : X → k} :
    g ∈ kerOn V S ↔ g ∈ V ∧ ∀ x ∈ S, g x = 0 := by
  simp [kerOn, Submodule.mem_iInf]

/-- Finitely many evaluations are injective on a finite-dimensional space of functions. -/
theorem exists_finset_eval_inj (V : Submodule k (X → k)) [FiniteDimensional k V] :
    ∃ S : Finset X, ∀ g ∈ V, (∀ x ∈ S, g x = 0) → g = 0 := by
  classical
  obtain ⟨S, -, hS⟩ := (measure fun S : Finset X => Module.finrank k (kerOn V S)).wf.has_min
    Set.univ ⟨∅, trivial⟩
  refine ⟨S, fun g hg hgS => ?_⟩
  by_contra hne
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hne
  have hle : kerOn V (insert x S) ≤ kerOn V S := fun h hh => by
    rw [mem_kerOn] at hh ⊢
    exact ⟨hh.1, fun y hy => hh.2 y (Finset.mem_insert_of_mem hy)⟩
  have hlt : kerOn V (insert x S) < kerOn V S := lt_of_le_of_ne hle fun e => hx (by
    have : g ∈ kerOn V (insert x S) := e ▸ mem_kerOn.2 ⟨hg, hgS⟩
    exact (mem_kerOn.1 this).2 x (Finset.mem_insert_self x S))
  have : FiniteDimensional k (kerOn V S) :=
    Submodule.finiteDimensional_of_le (inf_le_left : kerOn V S ≤ V)
  exact hS (insert x S) trivial (Submodule.finrank_lt_finrank_of_lt hlt)

/-- **Coordinates by evaluations**: every `g ∈ V` is `∑ᵢ g(sᵢ) wᵢ` for fixed `wᵢ ∈ V`. -/
theorem exists_eval_coords (V : Submodule k (X → k)) [FiniteDimensional k V] :
    ∃ (S : Finset X) (w : S → X → k), (∀ i, w i ∈ V) ∧
      ∀ g ∈ V, ∀ y, g y = ∑ i : S, g i * w i y := by
  classical
  obtain ⟨S, hS⟩ := exists_finset_eval_inj V
  let ev : V →ₗ[k] (S → k) := LinearMap.pi fun i => (LinearMap.proj (i : X)).comp V.subtype
  have hker : LinearMap.ker ev = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun g hg => Subtype.ext (hS g g.2 fun x hx => ?_)
    exact congrFun (LinearMap.mem_ker.1 hg) ⟨x, hx⟩
  obtain ⟨P, hP⟩ := ev.exists_leftInverse_of_injective hker
  refine ⟨S, fun i => (P (Pi.single i 1) : X → k), fun i => (P _).2, fun g hg y => ?_⟩
  have h1 : (⟨g, hg⟩ : V) = P (ev ⟨g, hg⟩) := (LinearMap.congr_fun hP _).symm
  have h2 : ev ⟨g, hg⟩ = ∑ i : S, g i • Pi.single i (1 : k) := by
    ext j
    simp [ev, Finset.sum_apply, Pi.single_apply]
  rw [h2, map_sum] at h1
  have := congrArg (fun v : V => (v : X → k) y) h1
  simpa [Submodule.coe_sum, Finset.sum_apply, map_smul] using this

/-- **A pointwise finite sum of functions in `V` lies in `V`.** -/
theorem finsum_mem (V : Submodule k (X → k)) [FiniteDimensional k V] {U : Type*} (c : U → k)
    (G : U → X → k) (hG : ∀ u, G u ∈ V)
    (hfin : ∀ x, (Function.support fun u => c u * G u x).Finite) :
    (fun x => ∑ᶠ u, c u * G u x) ∈ V := by
  obtain ⟨S, w, hw, hc⟩ := exists_eval_coords V
  have key : (fun x => ∑ᶠ u, c u * G u x) = ∑ i : S, (∑ᶠ u, c u * G u i) • w i := by
    funext y
    rw [Finset.sum_apply]
    have e : ∀ u, c u * G u y = ∑ i : S, c u * G u i * w i y := fun u => by
      rw [hc _ (hG u) y, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
    rw [finsum_congr e, finsum_sum_comm]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, finsum_mul' _ _ (hfin i)]
    · intro i _
      refine (hfin i).subset fun u hu => ?_
      simp only [Function.mem_support] at hu ⊢
      exact left_ne_zero_of_mul hu
  rw [key]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hw i)

omit [Field k] in
/-- **Membership in `K₀V` coefficient by coefficient.** -/
theorem mem_oldSpan_of_coeffL {A : Type*} [Field k] (V : Submodule k (List A → k))
    [FiniteDimensional k V] (h : List A → Laurent k) (hh : ∀ j, (fun x => coeffL (h x) j) ∈ V) :
    h ∈ oldSpan (K := k) V := by
  obtain ⟨S, w, hw, hc⟩ := exists_eval_coords V
  have key : h = ∑ i : S, h i • fun x => (MNSeries.C (algebraMap k k (w i x)) : Laurent k) := by
    funext x
    refine laur_ext fun j => ?_
    rw [Finset.sum_apply, coeffL_sum, hc _ (hh j) x]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, coeffL_mul_C]
    rfl
  rw [key]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨w i, hw i⟩, rfl⟩)

end Coords

section Rank

variable {R : Type*} {M N : Type u} [Field R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N]

/-- **Transfer of relations**: if every linear relation among the `xᵢ` holds among the `yᵢ`,
the span of the `yᵢ` has rank at most that of the `xᵢ`. -/
theorem rank_span_le_of_rel {I : Type*} (x : I → M) (y : I → N)
    (h : ∀ c, Finsupp.linearCombination R x c = 0 → Finsupp.linearCombination R y c = 0) :
    Module.rank R (Submodule.span R (Set.range y)) ≤
      Module.rank R (Submodule.span R (Set.range x)) := by
  set lx := Finsupp.linearCombination R x
  set ly := Finsupp.linearCombination R y
  have hker : LinearMap.ker lx ≤ LinearMap.ker ly := fun c hc => h c hc
  let φ : LinearMap.range lx →ₗ[R] N :=
    ((LinearMap.ker lx).liftQ ly hker).comp (lx.quotKerEquivRange.symm : _ →ₗ[R] _)
  have hφ : ∀ c, φ (lx.rangeRestrict c) = ly c := fun c => by
    have : lx.quotKerEquivRange.symm (lx.rangeRestrict c) = Submodule.Quotient.mk c :=
      lx.quotKerEquivRange.symm_apply_eq.2 (Subtype.ext (by simp))
    simp only [φ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, this, Submodule.liftQ_apply]
  have hle : Submodule.span R (Set.range y) ≤ LinearMap.range φ := by
    rw [← Finsupp.range_linearCombination]
    rintro _ ⟨c, rfl⟩
    exact ⟨_, hφ c⟩
  have hx : Submodule.span R (Set.range x) = LinearMap.range lx :=
    by rw [Finsupp.range_linearCombination]
  rw [hx]
  exact (Submodule.rank_mono hle).trans (rank_range_le φ)

/-- The rank of a finite join is at most the sum of the ranks. -/
theorem rank_finset_sup_le {J : Type*} (s : Finset J) (p : J → Submodule R M) :
    Module.rank R ↥(s.sup p) ≤ ∑ j ∈ s, Module.rank R (p j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sup_insert, Finset.sum_insert hj]
    exact (Submodule.rank_add_le_rank_add_rank _ _).trans (add_le_add le_rfl ih)

end Rank

end Counting
