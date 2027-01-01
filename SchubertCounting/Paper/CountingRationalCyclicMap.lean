module

public import SchubertCounting.Paper.CountingRationalVarMap
public import SchubertCounting.Paper.CountingCyclicRationalModel
public import SchubertCounting.Paper.CountingRankLatBasic

/-! # Constant extensions of the split cyclic division algebra -/

@[expose] public section

namespace Counting

open Matrix SkewFields

variable {k K L : Type*} [Field k] [Field K] [Field L]

local notation "V[" k "," m "]" => RationalVarField k (Fin (m + 1))
local notation "D[" k "," m "]" => RationalCyclicDivision k m
local notation "φ[" f "," m "]" => mapL (rationalVarMap f (Fin (m + 1)))

private theorem cyclicWrap_map (f : k →+* K) (m : ℕ) :
    (cycZ (V[k,m]) m).map (φ[f,m]) = cycZ (V[K,m]) m := by
  refine Matrix.ext fun i j => ?_
  simp only [cycZ, Matrix.map_apply, apply_ite (φ[f,m]), mapL_piPow, map_zero, map_one]

private theorem cyclicRotation_map (f : k →+* K) (m : ℕ) (x : Laur (V[k,m])) :
    φ[f,m] (cycMap (scalarCyclicRho (rationalFixedRotation k m)) x) =
      cycMap (scalarCyclicRho (rationalFixedRotation K m)) (φ[f,m] x) := by
  apply laur_ext
  intro d
  exact rationalVarMap_fixedRotation_symm f m (coeffL x d)

/-- The constant extension respects the cyclic wrap relation. -/
noncomputable def rationalCyclicMap (f : k →+* K) (m : ℕ) : D[k,m] →+* D[K,m] :=
  ((φ[f,m]).mapMatrix.comp (rationalCyclicSplit k m)).codRestrict _ fun x => by
    let A := rationalCyclicSplit k m x
    have h : cycZ (V[k,m]) m * A =
        A.map (cycMap (scalarCyclicRho (rationalFixedRotation k m))) * cycZ (V[k,m]) m := x.property
    have hmap :
        (A.map (cycMap (scalarCyclicRho (rationalFixedRotation k m)))).map (φ[f,m]) =
          (A.map (φ[f,m])).map (cycMap (scalarCyclicRho (rationalFixedRotation K m))) :=
      Matrix.ext fun i j => cyclicRotation_map f m (A i j)
    have he := congrArg (fun B : Matrix (Fin (m + 1)) (Fin (m + 1)) (Laur (V[k,m])) =>
      B.map (φ[f,m])) h
    change (cycZ (V[k,m]) m * A).map (φ[f,m]) =
      (A.map (cycMap (scalarCyclicRho (rationalFixedRotation k m))) * cycZ (V[k,m]) m).map
        (φ[f,m]) at he
    rw [Matrix.map_mul, Matrix.map_mul, cyclicWrap_map, hmap] at he
    exact he

/-- Splitting commutes with coefficient extension on all entries. -/
@[simp] theorem rationalCyclicMap_split (f : k →+* K) (m : ℕ) (x : D[k,m]) :
    rationalCyclicSplit K m (rationalCyclicMap f m x) =
      (rationalCyclicSplit k m x).map (φ[f,m]) := rfl

/-- The identity of `k` induces the identity of the cyclic division algebra. -/
@[simp] theorem rationalCyclicMap_id (m : ℕ) :
    rationalCyclicMap (RingHom.id k) m = RingHom.id (D[k,m]) := by
  apply RingHom.ext
  intro x
  apply rationalCyclicSplit_injective k m
  rw [rationalCyclicMap_split, RingHom.id_apply, rationalVarMap_id]
  refine Matrix.ext fun i j => laur_ext fun q => ?_
  rfl

/-- The map induced by a composite is the composite of the induced maps. -/
theorem rationalCyclicMap_comp (f : k →+* K) (g : K →+* L) (m : ℕ) :
    rationalCyclicMap (g.comp f) m = (rationalCyclicMap g m).comp (rationalCyclicMap f m) := by
  apply RingHom.ext
  intro x
  apply rationalCyclicSplit_injective L m
  simp only [RingHom.comp_apply, rationalCyclicMap_split]
  refine Matrix.ext fun i j => laur_ext fun q => ?_
  change rationalVarMap (g.comp f) _ (coeffL (rationalCyclicSplit k m x i j) q) =
    rationalVarMap g _ (rationalVarMap f _ (coeffL (rationalCyclicSplit k m x i j) q))
  rw [rationalVarMap_comp, RingHom.comp_apply]

/-- The original field is a subfield of the central Laurent constants. -/
noncomputable def rationalCyclicConst (k : Type*) [Field k] (m : ℕ) : k →+* D[k,m] :=
  let f := (algebraMap k (V[k,m])).codRestrict (RationalRotationFixed k m).toSubring
    (rationalRotationFixed_mem_const k m)
  (scalarLaurCyclicHom (rationalFixedRotation k m)).comp (MNSeries.C.comp f)

/-- A constant splits as the scalar matrix of its image in the splitting field. -/
@[simp] theorem rationalCyclicConst_split (m : ℕ) (x : k) :
    rationalCyclicSplit k m (rationalCyclicConst k m x) =
      Matrix.scalar (Fin (m + 1)) (MNSeries.C (algebraMap k (V[k,m]) x)) := by
  let y : RationalRotationFixed k m :=
    ⟨algebraMap k (V[k,m]) x, rationalRotationFixed_mem_const k m x⟩
  change Matrix.scalar (Fin (m + 1)) (laurBaseMap (MNSeries.C y)) = _
  change Matrix.scalar (Fin (m + 1))
    (mapL (algebraMap (RationalRotationFixed k m) (V[k,m])) (MNSeries.C y)) = _
  rw [mapL_C]
  rfl

/-- Coefficient extension acts on original scalars through the original field map. -/
@[simp] theorem rationalCyclicMap_const (f : k →+* K) (m : ℕ) (x : k) :
    rationalCyclicMap f m (rationalCyclicConst k m x) = rationalCyclicConst K m (f x) := by
  apply rationalCyclicSplit_injective K m
  rw [rationalCyclicMap_split, rationalCyclicConst_split, rationalCyclicConst_split,
    Matrix.scalar_apply,
    Matrix.diagonal_map (map_zero _), mapL_C, rationalVarMap_const, Matrix.scalar_apply]

end Counting
