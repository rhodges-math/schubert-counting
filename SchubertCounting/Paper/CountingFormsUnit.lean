module

public import Mathlib.Algebra.Module.BigOperators
public import SchubertCounting.Paper.CountingFormsUnitri

/-!
# Integrality of `𝒦` and its inverse

The unit assertions about `𝒦`, over any commutative ring. If every parameter of the
rows of the diagonal action is a central scalar times a unit `u`, the scalars cancel from the
conjugations, so
`𝒦` is that of the rows with parameters `u` (`kForm_eq_of_scalar`). The form `𝒦` commutes with every
ring homomorphism applied to rows and lists (`kForm_map`); for the inclusion of the integral
elements and for the reduction this shows that `𝒦` and its inverse are integral and reduce to
the form of the reduced rows. Finally `𝒦` and its inverse preserve the lists of scalar matrices
(`kForm_isScalarList`, `exists_isScalarList_kForm`).
-/

@[expose] public section

namespace Counting

open Matrix

variable {R S : Type*} [CommRing R] [CommRing S] {h : ℕ}
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [LinearOrder ι]

/-- The central scalar `c I_h` as a unit. -/
def scalarUnit (c : Rˣ) : (Matrix (Fin h) (Fin h) R)ˣ where
  val := (c : R) • 1
  inv := ((c⁻¹ : Rˣ) : R) • 1
  val_inv := by rw [smul_mul_smul_comm, Units.mul_inv, Matrix.one_mul, one_smul]
  inv_val := by rw [smul_mul_smul_comm, Units.inv_mul, Matrix.one_mul, one_smul]

/-- The value of `scalarUnit`. -/
@[simp] theorem val_scalarUnit (c : Rˣ) :
    ((scalarUnit c : (Matrix (Fin h) (Fin h) R)ˣ) : Matrix (Fin h) (Fin h) R) = (c : R) • 1 :=
  rfl

/-- The value of the inverse of `scalarUnit`. -/
@[simp] theorem val_inv_scalarUnit (c : Rˣ) :
    (((scalarUnit c)⁻¹ : (Matrix (Fin h) (Fin h) R)ˣ) : Matrix (Fin h) (Fin h) R) =
      ((c⁻¹ : Rˣ) : R) • 1 :=
  rfl

/-- Central scalars cancel from the conjugation: `Ad_{c u} = Ad_u`. -/
theorem adConj_scalarUnit_mul (c : Rˣ) (u : (Matrix (Fin h) (Fin h) R)ˣ) :
    adConj (scalarUnit c * u) = adConj u := by
  ext l : 1
  simp only [adConj_apply, mul_inv_rev, Units.val_mul, val_scalarUnit, val_inv_scalarUnit,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul, Units.inv_mul,
    one_smul]

/-- `Ad_{(c u)⁻¹} = Ad_{u⁻¹}`. -/
theorem adConj_inv_scalarUnit_mul (c : Rˣ) (u : (Matrix (Fin h) (Fin h) R)ˣ) :
    adConj (scalarUnit c * u)⁻¹ = adConj u⁻¹ := by
  ext l : 1
  simp only [adConj_apply, inv_inv, mul_inv_rev, Units.val_mul, val_scalarUnit,
    val_inv_scalarUnit, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    smul_smul, Units.mul_inv, one_smul]

omit [Fintype κ] in
/-- **The scalars cancel**: rows with the same indices whose parameters differ
by central scalars have the same `𝒦`. -/
theorem kForm_eq_of_scalar (rows rows' : ι → DiagRow κ R h) (hc : ∀ i, (rows i).c = (rows' i).c)
    (hp : ∀ i, (rows i).p = (rows' i).p) (cs : ι → Rˣ)
    (hq : ∀ i, (rows i).q = scalarUnit (cs i) * (rows' i).q) : kForm rows = kForm rows' := by
  have hA : ∀ w, diagAct rows w = diagAct rows' w := fun w => funext fun i => by
    simp only [diagAct, hc, hp, hq, adConj_scalarUnit_mul]
  have hB : ∀ f, diagActAdj rows f = diagActAdj rows' f := fun f => funext fun k => by
    simp only [diagActAdj, hc, hp, hq, adConj_inv_scalarUnit_mul]
  funext f i
  simp only [kForm, diagBlock, hA, hB]

/-- The rows of the diagonal action with the parameters mapped by a ring homomorphism. -/
def DiagRow.map (f : R →+* S) (r : DiagRow κ R h) : DiagRow κ S h where
  c := r.c
  p := r.p
  q := Units.map (f.mapMatrix : Matrix (Fin h) (Fin h) R →+* Matrix (Fin h) (Fin h) S) r.q
  ne := r.ne

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [LinearOrder ι] in
/-- Conjugation commutes with ring homomorphisms. -/
theorem mapMatrix_adConj (f : R →+* S) (q : (Matrix (Fin h) (Fin h) R)ˣ)
    (l : Matrix (Fin h) (Fin h) R) :
    f.mapMatrix (adConj q l) = adConj (Units.map (f.mapMatrix :
      Matrix (Fin h) (Fin h) R →+* Matrix (Fin h) (Fin h) S) q) (f.mapMatrix l) := by
  simp only [adConj_apply, map_mul, Units.coe_map, Units.coe_map_inv]
  rfl

omit [Fintype κ] in
/-- **`𝒦` commutes with ring homomorphisms** applied to the rows and to the lists. -/
theorem mapMatrix_kForm (f : R →+* S) (rows : ι → DiagRow κ R h)
    (g : ι → Matrix (Fin h) (Fin h) R) (i : ι) :
    f.mapMatrix (kForm rows g i) =
      kForm (fun i => (rows i).map f) (fun i => f.mapMatrix (g i)) i := by
  have hA : ∀ (g : ι → Matrix (Fin h) (Fin h) R) k, f.mapMatrix (diagActAdj rows g k) =
      diagActAdj (fun i => (rows i).map f) (fun i => f.mapMatrix (g i)) k := fun g k => by
    simp only [diagActAdj, map_sum, map_sub, apply_ite f.mapMatrix, map_zero, mapMatrix_adConj,
      map_inv]
    rfl
  have hS : ∀ j m, (fun k => f.mapMatrix ((Pi.single j m : ι → Matrix (Fin h) (Fin h) R) k)) =
      Pi.single j (f.mapMatrix m) := fun j m => funext fun k => by
    rcases eq_or_ne k j with rfl | hk
    · simp
    · simp [hk]
  simp only [kForm, diagBlock, diagAct, map_add, map_sum, apply_ite f.mapMatrix, map_zero,
    map_sub, mapMatrix_adConj]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · have e1 := hA (Pi.single j (g j)) (rows i).c
    have e2 := hA (Pi.single j (g j)) (rows i).p
    rw [hS] at e1 e2
    rw [e1, e2]; rfl
  · rfl

omit [Fintype κ] in
/-- **`𝒦` is integral**: if each parameter of the rows over `K` is a central
scalar times the image of a unit over `O`, then `𝒦` maps images of lists over `O` to images of lists
over `O`, namely by `𝒦` of the rows over `O`. -/
theorem kForm_integral {O K : Type*} [CommRing O] [CommRing K] (φ : O →+* K)
    (rowsO : ι → DiagRow κ O h) (rows : ι → DiagRow κ K h) (hc : ∀ i, (rows i).c = (rowsO i).c)
    (hp : ∀ i, (rows i).p = (rowsO i).p) (cs : ι → Kˣ)
    (hq : ∀ i, (rows i).q = scalarUnit (cs i) * ((rowsO i).map φ).q)
    (g : ι → Matrix (Fin h) (Fin h) O) :
    kForm rows (fun i => φ.mapMatrix (g i)) = fun i => φ.mapMatrix (kForm rowsO g i) := by
  rw [kForm_eq_of_scalar rows (fun i => (rowsO i).map φ) hc hp cs hq]
  funext i; rw [mapMatrix_kForm]

/-- A list of central scalar matrices. -/
def IsScalarList (f : ι → Matrix (Fin h) (Fin h) R) : Prop := ∀ i, ∃ r : R, f i = r • 1

omit [Fintype ι] [DecidableEq ι] [LinearOrder ι] in
/-- Conjugation fixes scalar matrices. -/
theorem adConj_smul_one (q : (Matrix (Fin h) (Fin h) R)ˣ) (r : R) :
    adConj q (r • 1) = r • 1 := by
  rw [adConj_apply, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Units.mul_inv]

omit [Fintype κ] [LinearOrder ι] in
/-- `Γ_i Γ_j*` maps scalar matrices to scalar matrices. -/
theorem diagBlock_smul_one (rows : ι → DiagRow κ R h) (i j : ι) (r : R) :
    ∃ t : R, diagBlock rows i j (r • 1) = t • 1 := by
  have hA : ∀ k, ∃ t : R, diagActAdj rows (Pi.single j (r • 1)) k = t • 1 := fun k => by
    simp only [diagActAdj, Pi.single_apply]
    refine ⟨∑ x, ((if (rows x).c = k then if x = j then r else 0 else 0) -
      if (rows x).p = k then if x = j then r else 0 else 0), ?_⟩
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> simp [adConj_smul_one]
  obtain ⟨t1, h1⟩ := hA (rows i).c
  obtain ⟨t2, h2⟩ := hA (rows i).p
  exact ⟨t1 - t2, by rw [diagBlock, diagAct, h1, h2, adConj_smul_one, sub_smul]⟩

omit [Fintype κ] in
/-- `𝒦 - 1` preserves the lists of scalar matrices. -/
theorem isScalarList_kEnd_sub_one (rows : ι → DiagRow κ R h) {f : ι → Matrix (Fin h) (Fin h) R}
    (hf : IsScalarList f) : IsScalarList ((kEnd rows - 1) f) := fun i => by
  rw [kEnd_sub_one_apply]
  choose r hr using hf
  choose t ht using fun j => diagBlock_smul_one rows i j (r j)
  refine ⟨∑ j, if i < j then t j else 0, ?_⟩
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp [hr, ht]

omit [Fintype κ] in
/-- `𝒦` preserves the lists of scalar matrices. -/
theorem isScalarList_kForm (rows : ι → DiagRow κ R h) {f : ι → Matrix (Fin h) (Fin h) R}
    (hf : IsScalarList f) : IsScalarList (kForm rows f) := fun i => by
  obtain ⟨r, hr⟩ := hf i
  obtain ⟨t, ht⟩ := isScalarList_kEnd_sub_one rows hf i
  refine ⟨r + t, ?_⟩
  have e : kForm rows f i = f i + (kEnd rows - 1) f i := by
    rw [kEnd_sub_one_apply]; rfl
  rw [e, hr, ht, add_smul]

end Counting
