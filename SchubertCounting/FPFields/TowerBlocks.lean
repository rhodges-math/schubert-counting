module

public import SchubertCounting.FPFields.KummerPowers
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Bases in blocks of tower coordinates

A multiplication-table basis is in blocks over a subfield when multiplication of the
first vector of a block by the old basis vectors gives that block. The first vectors
then form a basis over the subfield. Quotient tables have the block property, and the
property composes through a tower.
-/

@[expose] public section

namespace FPFields.CoordEmbedding

open Finset Polynomial

variable {p D M U : ℕ} {K L E : Type*} [Field K] [Field L] [Field E]
  [Algebra (ZMod p) K] [Algebra (ZMod p) L] [Algebra (ZMod p) E]
  {b : Module.Basis (Fin D) (ZMod p) K} {c : Module.Basis (Fin M) (ZMod p) L}
  {d : Module.Basis (Fin U) (ZMod p) E}

/-- The absolute basis of the larger field contains a copy of the old basis in each block. -/
def HasBasisBlocks (e : CoordEmbedding b c) : Prop :=
  ∀ j i, i < D → j * D + i < M → e.hom (bv b i) * bv c (j * D) = bv c (j * D + i)

/-- Changing copies of the same table gives one block over the old field. -/
theorem ofTable_hasBasisBlocks [Fact p.Prime] {c : Module.Basis (Fin D) (ZMod p) L}
    (hb : bv b 0 = 1) (hc : bv c 0 = 1) (ht : tabEnc p D (tabOf b) = tabEnc p D (tabOf c)) :
    (ofTable hb hc ht).HasBasisBlocks := by
  intro j i hi hj
  have hj0 : j = 0 := by
    by_contra hn
    have h : D ≤ j * D := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hn)
    omega
  subst j
  rw [zero_mul, zero_add, hc, mul_one, (ofTable hb hc ht).hom_bv le_rfl hi]

/-- The absolute basis of a quotient by a monic polynomial is in blocks of powers. -/
theorem ofAdjoin_hasBasisBlocks [Fact p.Prime] {f : K[X]} (hf : f.Monic) [Fact (Irreducible f)]
    {n : ℕ} (hn : f.natDegree = n) (hpos : 0 < n)
    (c : Module.Basis (Fin (n * D)) (ZMod p) L) (hc : bv c 0 = 1) (hb : bv b 0 = 1)
    (ht : tabEnc p (n * D) (tabOf (towB b hf hn)) = tabEnc p (n * D) (tabOf c)) :
    (ofAdjoin hf hn hpos c hc hb ht).HasBasisBlocks := by
  have hD := pos_of_bv hb
  let e := tableEquiv (towB b hf hn) c (bv_towB_zero b hf hn hpos hb hD) hc ht
  have hev (t : ℕ) : e (bv (towB b hf hn) t) = bv c t :=
    crdEquiv_bv (towB b hf hn) c t
  intro j i hi hji
  have hj : j * D < n * D := by omega
  have hmod : (j * D + i) % D = i := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
  have hdiv : (j * D + i) / D = j := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt hi, zero_add]
  change e (algebraMap K (AdjoinRoot f) (bv b i)) * bv c (j * D) = bv c (j * D + i)
  rw [← hev, ← hev, ← map_mul]
  congr 1
  rw [bv_towB b hf hn hj, bv_towB b hf hn hji, hmod, hdiv,
    Nat.mul_mod_left, Nat.mul_div_cancel _ hD, hb, one_smul, Algebra.smul_def]

/-- Combining blocks of blocks keeps the base basis contiguous throughout the tower. -/
theorem comp_hasBasisBlocks (e : CoordEmbedding b c) (f : CoordEmbedding c d)
    (he : e.HasBasisBlocks) (hf : f.HasBasisBlocks) {n : ℕ} (hn : 0 < n)
    (hM : M = n * D) (hDM : D ≤ M) : (e.comp f hDM).HasBasisBlocks := by
  subst M
  intro j i hi hji
  let q := j / n
  let r := j % n
  have hr : r < n := Nat.mod_lt _ hn
  have hri : r * D + i < n * D := calc
    _ < (r + 1) * D := by rw [Nat.add_mul, one_mul]; omega
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hr)
  have hq : q * (n * D) + r * D = j * D := calc
    _ = (r + n * q) * D := by ring
    _ = _ := by rw [Nat.mod_add_div]
  have hu : q * (n * D) + (r * D + i) = j * D + i := by rw [← Nat.add_assoc, hq]
  have ht₀ := hf q (r * D) (by omega) (hq.symm ▸ show j * D < U by omega)
  have ht₁ := hf q (r * D + i) hri (hu.symm ▸ hji)
  change f.hom (e.hom (bv b i)) * bv d (j * D) = bv d (j * D + i)
  rw [← hu, ← hq, ← ht₁, ← ht₀, ← mul_assoc, ← map_mul, he r i hi hri]

/-- The first vectors of the coordinate blocks are a relative basis. -/
theorem exists_basis_of_blocks [Fact p.Prime] (e : CoordEmbedding b c) (he : e.HasBasisBlocks)
    {n : ℕ} (hD : 0 < D) (hM : M = n * D) :
    letI : Algebra K L := e.hom.toRingHom.toAlgebra
    ∃ B : Module.Basis (Fin n) K L, ∀ j, B j = bv c (j.val * D) := by
  let : Algebra K L := e.hom.toRingHom.toAlgebra
  let : IsScalarTower (ZMod p) K L :=
    IsScalarTower.of_algebraMap_eq fun x => (e.hom.commutes x).symm
  let v := fun j : Fin n => bv c (j.val * D)
  let S := Submodule.span K (Set.range v)
  have hS : ⊤ ≤ S := by
    intro x _
    rw [eq_sum_crd c x]
    apply Submodule.sum_mem
    intro i hi
    have hiM : i < M := mem_range.mp hi
    have hj : i / D < n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm, ← hM])
    have hrem := Nat.mod_lt i hD
    have hdiv : i / D * D + i % D = i := by
      rw [Nat.mul_comm, Nat.add_comm, Nat.mod_add_div]
    have hprod := he (i / D) (i % D) hrem (hdiv.symm ▸ hiM)
    rw [hdiv] at hprod
    have hv : v ⟨i / D, hj⟩ ∈ S := Submodule.subset_span ⟨_, rfl⟩
    rw [← hprod, ← IsScalarTower.algebraMap_smul K]
    exact S.smul_mem _ (S.smul_mem (bv b (i % D)) hv)
  have hcard : Fintype.card (Fin n) = Module.finrank K L := by
    rw [Fintype.card_fin, e.finrank hD hM]
  refine ⟨basisOfTopLeSpanOfCardEqFinrank v hS hcard, fun j => ?_⟩
  exact congrFun (coe_basisOfTopLeSpanOfCardEqFinrank v hS hcard) j

end FPFields.CoordEmbedding
