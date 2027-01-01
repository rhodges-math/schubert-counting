module

public import SchubertCounting.FPFields.FieldEmbedding
public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.FieldTheory.Minpoly.Field

/-!
# Reading the minimal polynomial from the powers of its root

A dependence of the powers through the degree of the minimal polynomial determines all its
coefficients. In extension coordinates, the dependence is a system over the prime field,
using the old basis times the powers as its columns.
-/

@[expose] public section

namespace FPFields

open Finset FPLinearAlgebra Polynomial

section Powers

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {x : L} {l : ℕ}

/-- The highest power is the combination specified by the lower coefficients. -/
theorem pow_eq_minpoly_sum (hx : IsIntegral K x) (hl : (minpoly K x).natDegree = l) :
    x ^ l = ∑ j ∈ range l, algebraMap K L (-(minpoly K x).coeff j) * x ^ j := by
  have hm : (minpoly K x).coeff l = 1 := hl ▸ (minpoly.monic hx).coeff_natDegree
  have hv := minpoly.aeval K x
  rw [aeval_eq_sum_range, hl, sum_range_succ, hm, one_smul] at hv
  simp_rw [Algebra.smul_def] at hv
  simp only [map_neg, neg_mul, sum_neg_distrib]
  linear_combination hv

/-- A dependence at the first possible degree has the minimal polynomial coefficients. -/
theorem coeff_eq_of_power_sum (hx : IsIntegral K x) (hl : (minpoly K x).natDegree = l)
    {d : ℕ → K} (h : ∑ j ∈ range l, algebraMap K L (d j) * x ^ j = x ^ l)
    {j : ℕ} (hj : j < l) : -d j = (minpoly K x).coeff j := by
  classical
  let q := ofFn l (fun i => d i + (minpoly K x).coeff i)
  have hq := ofFn_natDegree_lt (by omega : 1 ≤ l) (fun i => d i + (minpoly K x).coeff i)
  change q.natDegree < l at hq
  have he : aeval x q = 0 := by
    rw [aeval_eq_sum_range' hq]
    simp_rw [Algebra.smul_def]
    have hs : (∑ i ∈ range l, algebraMap K L (q.coeff i) * x ^ i) =
        ∑ i ∈ range l, (algebraMap K L (d i) * x ^ i + algebraMap K L
          ((minpoly K x).coeff i) * x ^ i) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      dsimp only [q]
      rw [ofFn_coeff_eq_val_of_lt _ (Finset.mem_range.mp hi), map_add, add_mul]
    rw [hs, sum_add_distrib, h]
    have hv := pow_eq_minpoly_sum hx hl
    simp only [map_neg, neg_mul, sum_neg_distrib] at hv
    linear_combination hv
  have hz : q = 0 := by
    by_contra hn
    have hle := natDegree_le_of_dvd (minpoly.dvd K x he) hn
    omega
  have hc := ofFn_coeff_eq_val_of_lt (fun i : Fin l => d i + (minpoly K x).coeff i) hj
  change q.coeff j = _ at hc
  rw [hz, coeff_zero] at hc
  linear_combination hc

end Powers

section Coordinates

variable {p D M : ℕ} {K L : Type*} [Field K] [Field L]
  [Algebra (ZMod p) K] [Algebra (ZMod p) L]
  {b : Module.Basis (Fin D) (ZMod p) K} {c : Module.Basis (Fin M) (ZMod p) L}
  (e : CoordEmbedding b c)

/-- An old basis vector is identified with the vector of the same index. -/
theorem CoordEmbedding.hom_bv (hD : D ≤ M) {i : ℕ} (hi : i < D) :
    e.hom (bv b i) = bv c i := by
  refine eq_of_crd c fun j _ => ?_
  rw [e.crd_hom, crd_bv b hi, crd_bv c (hi.trans_le hD)]
  split_ifs <;> first | rfl | omega

/-- The matrix of the old basis times powers of the selected element. -/
noncomputable def powersMat (x : L) (i j : ℕ) : ZMod p :=
  crd c (e.hom (bv b (j % D)) * x ^ (j / D)) i

/-- The base coefficient of a power is the old basis combination in its block of the vector. -/
noncomputable def powerCoeff (b : Module.Basis (Fin D) (ZMod p) K) (v : ℕ → ZMod p) (j : ℕ) : K :=
  ∑ t ∈ range D, v (j * D + t) • bv b t

private theorem sum_range_blocks {R : Type*} [AddCommMonoid R] (l D : ℕ) (f : ℕ → R) :
    (∑ t ∈ range (l * D), f t) = ∑ j ∈ range l, ∑ i ∈ range D, f (j * D + i) := by
  rw [← Fin.sum_univ_eq_sum_range, ← (finProdFinEquiv (m := l) (n := D)).sum_comp]
  rw [Fintype.sum_prod_type]
  change (∑ j : Fin l, ∑ i : Fin D, f (i.val + D * j.val)) = _
  calc
    _ = ∑ j : Fin l, ∑ i ∈ range D, f (i + D * j.val) :=
      Finset.sum_congr rfl fun j _ => Fin.sum_univ_eq_sum_range (fun i => f (i + D * j.val)) D
    _ = ∑ j ∈ range l, ∑ i ∈ range D, f (i + D * j) :=
      Fin.sum_univ_eq_sum_range (fun j => ∑ i ∈ range D, f (i + D * j)) l
    _ = _ := Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
      rw [Nat.add_comm, Nat.mul_comm D j]

/-- A row of the matrix product is a coordinate of the linear combination of powers. -/
theorem powersMat_sum (x : L) (v : ℕ → ZMod p) (l i : ℕ) :
    (∑ j ∈ range (l * D), powersMat e x i j * v j) =
      crd c (∑ j ∈ range l, e.hom (powerCoeff b v j) * x ^ j) i := by
  rw [sum_range_blocks, crd_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [powerCoeff, map_sum, sum_mul, crd_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hd := FieldCode.div_mod_pos (a := j) (List.mem_range.mp ht)
  rw [powersMat, hd.1, hd.2, map_smul, smul_mul_assoc, crd_smul, mul_comm]

/-- The prime-field system expresses equality to the highest power. -/
theorem powersMat_solves_iff {x : L} {v : ℕ → ZMod p} {l : ℕ} [Fact p.Prime] :
    Solves (powersMat e x) M (l * D) v (crd c (x ^ l)) ↔
      (∑ j ∈ range l, e.hom (powerCoeff b v j) * x ^ j) = x ^ l := by
  constructor
  · intro h
    exact eq_of_crd c fun i hi => (powersMat_sum e x v l i).symm.trans (h i hi)
  · intro h i _
    rw [powersMat_sum, h]

/-- The block of coordinates representing a base coefficient reads that coefficient. -/
theorem powerCoeff_crd (u : ℕ → K) (j : ℕ) :
    powerCoeff b (fun i => crd b (u (i / D)) (i % D)) j = u j := by
  unfold powerCoeff
  conv_rhs => rw [eq_sum_crd b (u j)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hd := FieldCode.div_mod_pos (a := j) (List.mem_range.mp hi)
  dsimp only
  rw [hd.1, hd.2]

end Coordinates

end FPFields
