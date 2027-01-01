module

public import SchubertCounting.FPFields.TabBasis
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.AlgebraTower
public import Batteries.Data.List.Count
public import Init.Data.Repr
public import Lean.Compiler.IR.CompilerM
public import Lean.Meta.CompletionName
public import Lean.Meta.Tactic.Simp.Rewrite
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam

/-!
# The tower basis of `K[X]/(f)`

Let `K` be a field with a basis `b` over `F₀`, and `f` a monic polynomial of degree `n` over
`K`. The algebra `K[X]/(f)` (`AdjoinRoot f`) has the basis `bᵢ θ^j` over `F₀` (`θ` the class of
`X`), at index `i + D j` (`FPFields.towB`). This file gives its coordinates
(`FPFields.crd_towB`: the `F₀`-coordinates of the coefficients of the remainder), its vector `0`
(`FPFields.bv_towB_zero`), its structure constants through those of `b` and the remainders
`X^m mod f` (`FPFields.tabOf_towB`), and the coordinates of the elements of `K`
(`FPFields.crd_towB_algebraMap`).
-/

@[expose] public section

namespace FPFields

open Polynomial FPLinearAlgebra Finset

/-- The index of `(i, j)` is `i + D j`. -/
def towIdx (D n : ℕ) : Fin D × Fin n ≃ Fin (n * D) := (Equiv.prodComm _ _).trans finProdFinEquiv

/-- The index of `(i, j)` as a natural number is `i + D j`. -/
theorem towIdx_val (ij : Fin D × Fin n) : (towIdx D n ij : ℕ) = ij.1 + D * ij.2 := by
  simp [towIdx, finProdFinEquiv]

/-- The inverse of the index map. -/
theorem towIdx_symm {t : ℕ} (ht : t < n * D) :
    (towIdx D n).symm ⟨t, ht⟩ = (⟨t % D, Nat.mod_lt _ (Nat.pos_of_mul_pos_left
      (by omega : 0 < n * D))⟩, ⟨t / D, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩) := by
  rw [Equiv.symm_apply_eq]
  ext
  rw [towIdx_val]
  simp only
  exact (Nat.mod_add_div t D).symm

variable {F₀ K : Type*} [CommRing F₀] [Field K] [Algebra F₀ K] {D : ℕ}
  (bK : Module.Basis (Fin D) F₀ K) {f : K[X]} (hf : f.Monic) {n : ℕ} (hn : f.natDegree = n)

/-- The power basis `1, θ, …, θ^(n-1)` of `K[X]/(f)` over `K`. -/
noncomputable def powB : Module.Basis (Fin n) K (AdjoinRoot f) :=
  (AdjoinRoot.powerBasisAux' hf).reindex (finCongr hn)

/-- The coordinates in the power basis are the coefficients of the remainder. -/
theorem crd_powB (x : AdjoinRoot f) (j : ℕ) :
    crd (powB hf hn) x j = if j < n then (AdjoinRoot.modByMonicHom hf x).coeff j else 0 := by
  unfold crd powB
  split_ifs with h
  · rw [Module.Basis.repr_reindex_apply]; rfl
  · rfl

/-- The vectors of the power basis are the powers of `θ`. -/
theorem bv_powB {j : ℕ} (hj : j < n) : bv (powB hf hn) j = AdjoinRoot.root f ^ j := by
  unfold bv powB
  rw [dite_eq_left hj, Module.Basis.reindex_apply]
  exact (AdjoinRoot.powerBasis' hf).basis_eq_pow ((finCongr hn).symm ⟨j, hj⟩)

/-- The class of a polynomial of degree below `n` has its coefficients as coordinates. -/
theorem crd_powB_mk {g : K[X]} (hg : g.natDegree < n ∨ g = 0) (j : ℕ) :
    crd (powB hf hn) (AdjoinRoot.mk f g) j = if j < n then g.coeff j else 0 := by
  rw [crd_powB, AdjoinRoot.modByMonicHom_mk]
  have hgd : g %ₘ f = g := by
    rw [(modByMonic_eq_self_iff hf).mpr]
    rcases hg with hg | hg
    · rw [degree_eq_natDegree hf.ne_zero, hn]
      by_cases g0 : g = 0
      · rw [g0, degree_zero]; exact WithBot.bot_lt_coe _
      · rw [degree_eq_natDegree g0]; exact_mod_cast hg
    · rw [hg, degree_zero, degree_eq_natDegree hf.ne_zero]; exact WithBot.bot_lt_coe _
  rw [hgd]

/-- **The tower basis** `bᵢ θ^j` of `K[X]/(f)` over `F₀`, at index `i + D j`. -/
noncomputable def towB : Module.Basis (Fin (n * D)) F₀ (AdjoinRoot f) :=
  (bK.smulTower (powB hf hn)).reindex (towIdx D n)

/-- **Coordinates in the tower basis**: coordinate `t` is coordinate `t mod D` of the
coefficient `t / D`. -/
theorem crd_towB (x : AdjoinRoot f) {t : ℕ} (ht : t < n * D) :
    crd (towB bK hf hn) x t = crd bK (crd (powB hf hn) x (t / D)) (t % D) := by
  have hD : 0 < D := Nat.pos_of_mul_pos_left (by omega : 0 < n * D)
  have hj : t / D < n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hi : t % D < D := Nat.mod_lt _ hD
  unfold crd
  rw [dite_eq_left ht, dite_eq_left hi, dite_eq_left hj, towB, Module.Basis.repr_reindex_apply,
    towIdx_symm ht, Module.Basis.smulTower_repr]

/-- Coordinates beyond `n D` vanish. -/
theorem crd_towB_ge (x : AdjoinRoot f) {t : ℕ} (ht : n * D ≤ t) : crd (towB bK hf hn) x t = 0 := by
  unfold crd; rw [dite_eq_right (by omega)]

/-- **Vectors of the tower basis.** -/
theorem bv_towB {t : ℕ} (ht : t < n * D) :
    bv (towB bK hf hn) t = bv bK (t % D) • AdjoinRoot.root f ^ (t / D) := by
  have hD : 0 < D := Nat.pos_of_mul_pos_left (by omega : 0 < n * D)
  have hj : t / D < n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hi : t % D < D := Nat.mod_lt _ hD
  unfold bv
  rw [dite_eq_left ht, dite_eq_left hi, towB, Module.Basis.reindex_apply, towIdx_symm ht,
    Module.Basis.smulTower_apply]
  congr 1
  have := bv_powB hf hn hj
  unfold bv at this
  rw [dite_eq_left hj] at this
  exact this

/-- `1` is vector `0` of the tower basis. -/
theorem bv_towB_zero (hpos : 0 < n) (h1 : bv bK 0 = 1) (hD : 0 < D) :
    bv (towB bK hf hn) 0 = 1 := by
  rw [bv_towB bK hf hn (Nat.mul_pos hpos hD), Nat.zero_mod, Nat.zero_div, h1, pow_zero, one_smul]

/-- The coordinates of a power of `θ` are the coefficients of the remainder. -/
theorem crd_powB_root_pow (m j : ℕ) :
    crd (powB hf hn) (AdjoinRoot.root f ^ m) j = if j < n then (X ^ m %ₘ f).coeff j else 0 := by
  rw [crd_powB, ← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.modByMonicHom_mk]

/-- **The structure constants of the tower basis**, through products in `K` and the
remainders `X^m mod f`. -/
theorem tabOf_towB {u v w : ℕ} (hu : u < n * D) (hv : v < n * D) (hw : w < n * D) :
    tabOf (towB bK hf hn) u v w = crd bK (bv bK (u % D) * bv bK (v % D) *
      (X ^ (u / D + v / D) %ₘ f).coeff (w / D)) (w % D) := by
  have hj : w / D < n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  rw [tabOf, bv_towB bK hf hn hu, bv_towB bK hf hn hv, smul_mul_smul_comm, ← pow_add,
    crd_towB bK hf hn _ hw, crd_smul, crd_powB_root_pow, ite_eq_left hj]

/-- **The elements of `K`** have their coordinates in the first `D` places. -/
theorem crd_towB_algebraMap (hpos : 0 < n) (a : K) (t : ℕ) :
    crd (towB bK hf hn) (algebraMap K (AdjoinRoot f) a) t = if t < D then crd bK a t else 0 := by
  rcases Nat.lt_or_ge t (n * D) with ht | ht
  · rw [crd_towB bK hf hn _ ht, AdjoinRoot.algebraMap_eq,
      show AdjoinRoot.of f a = AdjoinRoot.mk f (C a) from rfl, crd_powB_mk hf hn (g := C a) (by
        by_cases ha : a = 0
        · right; rw [ha, C_0]
        · left; rw [natDegree_C]; exact hpos)]
    have hD : 0 < D := Nat.pos_of_mul_pos_left (by omega : 0 < n * D)
    by_cases htD : t < D
    · rw [Nat.div_eq_of_lt htD, Nat.mod_eq_of_lt htD, ite_eq_left hpos, coeff_C_zero,
        ite_eq_left htD]
    · have h1 : t / D ≠ 0 := by
        intro h; rw [Nat.div_eq_zero_iff] at h; omega
      rw [ite_eq_right htD]
      split_ifs
      · rw [coeff_C, ite_eq_right h1]; unfold crd; split_ifs <;> simp
      · unfold crd; split_ifs <;> simp
  · rw [crd_towB_ge bK hf hn _ ht, ite_eq_right (by
      intro h
      have : D ≤ n * D := Nat.le_mul_of_pos_left D hpos
      omega)]

end FPFields
