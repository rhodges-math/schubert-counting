module

public import SchubertCounting.Paper.CountingRationalCyclicMap
public import SchubertCounting.Paper.CountingUniversalTupleFullness
public import SchubertCounting.Paper.CountingFixedJoinSplitOrder

/-! # Fullness of the folded evaluation with split cyclic coefficients -/

@[expose] public section

namespace Counting

open SkewFields Matrix Module

noncomputable section

variable {k K : Type*} [Field k] [Field K]

/-- Include the ground field in the ordinary split field. -/
def rationalSplitConst (k : Type*) [Field k] (m : ℕ) :
    k →+* Laur (RationalVarField k (Fin (m + 1))) :=
  MNSeries.C.comp (algebraMap k (RationalVarField k (Fin (m + 1))))

/-- The original scalars are central in the cyclic division ring. -/
@[instance_reducible] def rationalCyclicAlgebra (k : Type*) [Field k] (m : ℕ) :
    Algebra k (RationalCyclicDivision k m) :=
  (rationalCyclicConst k m).toAlgebra' fun x y => by
    apply rationalCyclicSplit_injective k m
    rw [map_mul, map_mul, rationalCyclicConst_split]
    exact (Matrix.scalar_commute _ (fun _ => Commute.all _ _) _).eq

/-- Extend a central ground-field algebra along its scalar tower. -/
@[instance_reducible] def rationalCyclicAlgebraOver (m : ℕ) (f : k →+* K) :
    Algebra k (RationalCyclicDivision K m) :=
  ((rationalCyclicConst K m).comp f).toAlgebra' fun x y =>
    (rationalCyclicAlgebra K m).commutes' (f x) y

/-- The split field embeddings send original scalars by the specified change of constants. -/
theorem rationalSplitMap_const (f : k →+* K) (m : ℕ) (x : k) :
    mapL (rationalVarMap f _) (rationalSplitConst k m x) = rationalSplitConst K m (f x) := by
  simp only [rationalSplitConst, RingHom.comp_apply, mapL_C, rationalVarMap_const]

/-- Ground automorphism iterates lift to the coefficient model. -/
theorem rationalCyclicMap_iterate {k K : Type*} [Field k] [Field K] [Algebra k K]
    (m : ℕ) (σ : K ≃ₐ[k] K) (n : ℕ) (x : RationalCyclicDivision K m) :
    (rationalCyclicMap σ.toRingHom m)^[n] x = rationalCyclicMap (σ ^ n).toRingHom m x := by
  induction n with
  | zero =>
    change x = rationalCyclicMap (RingHom.id K) m x
    rw [rationalCyclicMap_id, RingHom.id_apply]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ']
    change ((rationalCyclicMap σ.toRingHom m).comp (rationalCyclicMap (σ ^ n).toRingHom m)) x =
      rationalCyclicMap (σ.toRingHom.comp (σ ^ n).toRingHom) m x
    rw [rationalCyclicMap_comp]

/-- A cyclic coefficient map fixes the image of the scalar field of its automorphism. -/
theorem rationalCyclicMap_fixes [Algebra k K] (m : ℕ) (σ : K ≃ₐ[k] K)
    (x : RationalCyclicDivision k m) :
    rationalCyclicMap σ.toRingHom m (rationalCyclicMap (algebraMap k K) m x) =
      rationalCyclicMap (algebraMap k K) m x := by
  have hf : σ.toRingHom.comp (algebraMap k K) = algebraMap k K :=
    RingHom.ext fun y => σ.commutes y
  rw [← RingHom.comp_apply, ← rationalCyclicMap_comp, hf]

/-- Cyclic coefficients extended through a scalar tower agree with direct extension. -/
theorem rationalCyclicMap_tower {L : Type*} [Field L] [Algebra k K] [Algebra k L]
    [Algebra K L] [IsScalarTower k K L] (m : ℕ) (x : RationalCyclicDivision k m) :
    rationalCyclicMap (algebraMap K L) m (rationalCyclicMap (algebraMap k K) m x) =
      rationalCyclicMap (algebraMap k L) m x := by
  rw [← RingHom.comp_apply, ← rationalCyclicMap_comp, ← IsScalarTower.algebraMap_eq k K L]

/-- Applying a splitting representation to a full tensor gives a full ordinary tensor. -/
theorem foldedSplit_tensMat_full {D F J ι : Type*} [DivisionRing D] [Field F] [Fintype J]
    [DecidableEq J] [Fintype ι] [Algebra k D] {a h : ℕ}
    (ρ : D →+* Matrix J J F) (κ : k →+* F)
    (hρ : ∀ x, ρ (algebraMap k D x) = Matrix.scalar J (κ x))
    (A : ι → Matrix (Fin a) (Fin a) D) (Y : ι → Matrix (Fin h) (Fin h) k)
    (hA : IsUnit (tensMat A Y)) :
    IsUnit (divisionPencilTensor (RingHom.id F) (fun i => FixedJoin.splitCoeffs ρ (A i))
      (fun i => (Y i).map κ)) := by
  let e : ((Fin a × Fin h) × J) ≃ ((Fin a × J) × Fin h) :=
    ⟨fun p => ((p.1.1, p.2), p.1.2), fun p => ((p.1.1, p.2), p.1.2),
      fun ⟨⟨_, _⟩, _⟩ => rfl, fun ⟨⟨_, _⟩, _⟩ => rfl⟩
  have hflat := isUnit_flatMat_map ρ hA
  have hu := hflat.map (Matrix.reindexRingEquiv F e).toRingHom
  have he : (Matrix.reindexRingEquiv F e)
      (flatMat ((tensMat A Y).map ρ)) =
      divisionPencilTensor (RingHom.id F) (fun i => FixedJoin.splitCoeffs ρ (A i))
        (fun i => (Y i).map κ) := by
    refine Matrix.ext fun ⟨⟨p, u⟩, i⟩ ⟨⟨q, v⟩, j⟩ => ?_
    change ρ (∑ f, A f p q * algebraMap k D (Y f i j)) u v =
      ∑ f, ρ (A f p q) u v * κ (Y f i j)
    simp only [map_sum, Matrix.sum_apply, map_mul, hρ, Matrix.scalar_apply, Matrix.mul_diagonal]
  exact he ▸ hu

/-- Homogenizing commutes with changing coefficients. -/
theorem foldedHomCoeffs_map {D E : Type*} [DivisionRing D] [DivisionRing E] {a l : ℕ}
    (f : D →+* E) (C : Option (Fin l) → Matrix (Fin a) (Fin a) D) :
    foldedHomCoeffs (fun i => (C i).map f) = fun i => (foldedHomCoeffs C i).map f := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

end
end Counting
