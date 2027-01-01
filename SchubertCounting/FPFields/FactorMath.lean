module

public import SchubertCounting.FPFields.FixSpace
public import SchubertCounting.FPFields.Berlekamp

/-!
# One step of the irreducible factor algorithm: the mathematics

Let `K` be a field with a basis `b` over `𝔽_p` (`b₀ = 1`) and `f` monic of degree `n ≥ 1` over
`K`. In `A = K[X]/(f)` with the tower basis `bᵢ θ^j` (`FPFields.towB`, `M = n D` vectors), the
fixed space of the `p`-th power map is the kernel of `FPFields.fixA` over `𝔽_p`. The factoring step
takes the first free row of its kernel basis with a nonzero coordinate outside the prime
field (`FPFields.pickRow` with `B₀ = 1`):
* if there is none, `f` is irreducible when squarefree (`FPFields.irreducible_of_pick`);
* if `f` is irreducible there is none (`FPFields.pick_of_irreducible`);
* otherwise the picked fixed element `a` lies outside `K`, and for one of the `p` scalars `s` the
  monic gcd of `rep(a) - s` and `f` is a proper factor (`FPFields.split_of_pick`).
-/

@[expose] public section

namespace FPFields

open Polynomial FPLinearAlgebra Finset

variable {p : ℕ} [hp : Fact p.Prime]

/-- **The elements fixed by the `p`-th power map in a field are the elements of `𝔽_p`.** -/
theorem exists_algebraMap_of_pow_eq {L : Type*} [Field L] [Algebra (ZMod p) L] {x : L}
    (hx : x ^ p = x) : ∃ s : ZMod p, algebraMap (ZMod p) L s = x := by
  classical
  by_contra hne
  push Not at hne
  have hp1 : 1 < p := hp.out.one_lt
  set q : L[X] := X ^ p - X
  have hq0 : q ≠ 0 := Polynomial.X_pow_sub_X_ne_zero hp1
  set S : Finset L := Finset.univ.image (algebraMap (ZMod p) L)
  have hS : S.card = p := by
    rw [Finset.card_image_of_injective _ (algebraMap (ZMod p) L).injective, Finset.card_univ,
      ZMod.card]
  have hsub : insert x S ⊆ q.roots.toFinset := by
    intro y hy
    rw [Multiset.mem_toFinset, mem_roots hq0, IsRoot, eval_sub, eval_pow, eval_X, sub_eq_zero]
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact hx
    · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hy
      rw [← map_pow, ZMod.pow_card]
  have hxS : x ∉ S := fun h => by
    obtain ⟨s, _, hs⟩ := Finset.mem_image.mp h
    exact hne s hs
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hxS, hS] at h1
  have h2 := (Multiset.toFinset_card_le q.roots).trans (card_roots' q)
  rw [Polynomial.natDegree_X_pow_sub_X hp1] at h2
  omega

/-- `K[X]/(f)` is nontrivial for `f` of positive degree. -/
theorem nontrivial_adjoin {K : Type*} [Field K] {f : K[X]} (h : 0 < f.natDegree) :
    Nontrivial (AdjoinRoot f) :=
  AdjoinRoot.nontrivial f (by
    rw [degree_eq_natDegree (ne_zero_of_natDegree_gt h)]; exact_mod_cast h.ne')

/-- `K[X]/(f)` has characteristic `p` for `f` of positive degree. -/
theorem charP_adjoin {K : Type*} [Field K] [Algebra (ZMod p) K] {f : K[X]}
    (h : 0 < f.natDegree) : CharP (AdjoinRoot f) p := by
  have := nontrivial_adjoin h
  exact charP_of_injective_algebraMap (algebraMap (ZMod p) (AdjoinRoot f)).injective p

variable {K : Type*} [Field K] [Algebra (ZMod p) K] [DecidableEq K] {D : ℕ}
  (bK : Module.Basis (Fin D) (ZMod p) K) {f : K[X]} (hf : f.Monic) {n : ℕ} (hn : f.natDegree = n)

omit [Algebra (ZMod p) K] [DecidableEq K] in
/-- The class of a constant. -/
theorem mk_C_eq (c : K) : AdjoinRoot.mk f (C c) = algebraMap K (AdjoinRoot f) c := by
  rw [AdjoinRoot.algebraMap_eq]; rfl

/-- The matrix of `x ↦ x^p - x` on `K[X]/(f)` in the tower basis. -/
noncomputable def fixA : ℕ → ℕ → ZMod p := fun r c =>
  crd (towB bK hf hn) (bv (towB bK hf hn) c ^ p ^ 1 - bv (towB bK hf hn) c) r

/-- The element with coordinates `x`. -/
noncomputable def eltOf (x : ℕ → ZMod p) : AdjoinRoot f :=
  ∑ c ∈ range (n * D), x c • bv (towB bK hf hn) c

variable (hpos : 0 < n)
include hpos

omit [DecidableEq K] in
/-- The kernel of `fixA` is the fixed space of the `p`-th power map. -/
theorem rowsKill_fixA_iff (x : ℕ → ZMod p) :
    RowsKill (fixA bK hf hn) (n * D) (n * D) x ↔ eltOf bK hf hn x ^ p = eltOf bK hf hn x := by
  have := charP_adjoin (p := p) (f := f) (by omega)
  have := rowsKill_iff_fixed (towB bK hf hn) 1 x
  unfold fixA eltOf
  rw [pow_one] at this ⊢
  exact this

omit [DecidableEq K] in
/-- The coordinates of an element of `𝔽_p` vanish outside index `0`. -/
theorem crd_algebraMap_zmod (h1 : bv bK 0 = 1) (hD : 0 < D) (s : ZMod p) {b : ℕ} (hb : 1 ≤ b) :
    crd (towB bK hf hn) (algebraMap (ZMod p) (AdjoinRoot f) s) b = 0 := by
  rw [IsScalarTower.algebraMap_apply (ZMod p) K (AdjoinRoot f), crd_towB_algebraMap bK hf hn hpos]
  split_ifs
  · rw [Algebra.algebraMap_eq_smul_one, ← h1, crd_smul, crd_bv bK hD, ite_eq_right (by omega),
      mul_zero]
  · rfl

omit [DecidableEq K] in
/-- An element with coordinates vanishing outside index `0` is in `𝔽_p`. -/
theorem eq_algebraMap_of_crd (h1 : bv bK 0 = 1) (hD : 0 < D) (a : AdjoinRoot f)
    (ha : ∀ b < n * D, 1 ≤ b → crd (towB bK hf hn) a b = 0) :
    a = algebraMap (ZMod p) (AdjoinRoot f) (crd (towB bK hf hn) a 0) := by
  refine eq_of_crd (towB bK hf hn) fun b hb => ?_
  rcases Nat.eq_zero_or_pos b with rfl | hb1
  · rw [IsScalarTower.algebraMap_apply (ZMod p) K (AdjoinRoot f),
      crd_towB_algebraMap bK hf hn hpos, ite_eq_left hD, Algebra.algebraMap_eq_smul_one, ← h1,
      crd_smul, crd_bv bK hD, ite_eq_left rfl, mul_one]
  · rw [ha b hb hb1, crd_algebraMap_zmod bK hf hn hpos h1 hD _ hb1]

omit [DecidableEq K] in
/-- **If no row is picked, a squarefree `f` is irreducible.** -/
theorem irreducible_of_pick (h1 : bv bK 0 = 1) (hD : 0 < D) (hsq : Squarefree f)
    (h : pickRow (kerB (fixA bK hf hn) (n * D)) (n * D) 1 = n * D) : Irreducible f := by
  by_contra hirr
  obtain ⟨g, hfix, hnot⟩ := exists_fixed_of_not_irreducible (p := p) hsq (by omega) hirr
  set a := AdjoinRoot.mk f g
  have ha : a ^ p = a := by
    rw [← sub_eq_zero, ← map_pow, ← map_sub, AdjoinRoot.mk_eq_zero]; exact hfix
  have hx : RowsKill (fixA bK hf hn) (n * D) (n * D) (crd (towB bK hf hn) a) := by
    rw [rowsKill_fixA_iff bK hf hn hpos]
    have : eltOf bK hf hn (crd (towB bK hf hn) a) = a := (eq_sum_crd _ a).symm
    rw [this]; exact ha
  have hc := eq_algebraMap_of_crd bK hf hn hpos h1 hD a fun b hb hb1 =>
    pickRow_eq _ _ _ h hx hb hb1
  apply hnot (algebraMap (ZMod p) K (crd (towB bK hf hn) a 0))
  rw [← AdjoinRoot.mk_eq_zero, map_sub, mk_C_eq, sub_eq_zero]
  exact hc.trans (IsScalarTower.algebraMap_apply (ZMod p) K (AdjoinRoot f) _)

omit [DecidableEq K] in
/-- **If `f` is irreducible, no row is picked.** -/
theorem pick_of_irreducible (h1 : bv bK 0 = 1) (hD : 0 < D) (hirr : Irreducible f) :
    pickRow (kerB (fixA bK hf hn) (n * D)) (n * D) 1 = n * D := by
  have : Fact (Irreducible f) := ⟨hirr⟩
  refine firstIdx_eq_of le_rfl (fun r hr => ?_) (fun h => absurd h (lt_irrefl _))
  rintro ⟨hdiag, b, hb, hb1, hne⟩
  have hk := rowsKill_kerMat (fixA bK hf hn) (n * D) (n * D) hr (free_of_diag _ _ hdiag)
  rw [← kerB, rowsKill_fixA_iff bK hf hn hpos] at hk
  obtain ⟨s, hs⟩ := exists_algebraMap_of_pow_eq hk
  apply hne
  have := crd_algebraMap_zmod bK hf hn hpos h1 hD s hb1
  rw [hs, eltOf, crd_sum_smul _ _ hb] at this
  exact this

/-- **A picked row splits `f`**: the picked fixed element `a` has a representative `g` with
`f ∣ g^p - g` and `g - c` not divisible by `f` for any `c ∈ K`; so for some `s ∈ 𝔽_p` the monic
gcd of `g - s` and `f` is a proper factor. -/
theorem split_of_pick (h1 : bv bK 0 = 1) (hD : 0 < D)
    (h : pickRow (kerB (fixA bK hf hn) (n * D)) (n * D) 1 < n * D) :
    ∃ s : ZMod p, 0 < (normalize (EuclideanDomain.gcd (AdjoinRoot.modByMonicHom hf
      (eltOf bK hf hn (kerB (fixA bK hf hn) (n * D) (pickRow (kerB (fixA bK hf hn) (n * D))
        (n * D) 1))) - C (algebraMap (ZMod p) K s)) f)).natDegree ∧
      (normalize (EuclideanDomain.gcd (AdjoinRoot.modByMonicHom hf
      (eltOf bK hf hn (kerB (fixA bK hf hn) (n * D) (pickRow (kerB (fixA bK hf hn) (n * D))
        (n * D) 1))) - C (algebraMap (ZMod p) K s)) f)).natDegree < f.natDegree := by
  obtain ⟨hk, b, hb, hb1, hne⟩ := pickRow_lt _ _ _ h
  set x := kerB (fixA bK hf hn) (n * D) (pickRow (kerB (fixA bK hf hn) (n * D)) (n * D) 1)
  set a := eltOf bK hf hn x
  set g := AdjoinRoot.modByMonicHom hf a
  have hga : AdjoinRoot.mk f g = a := AdjoinRoot.mk_leftInverse hf a
  rw [rowsKill_fixA_iff bK hf hn hpos] at hk
  refine exists_proper_gcd hf (by omega) g ?_ fun c hc => ?_
  · rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, hga, hk, sub_self]
  · have hac : a = algebraMap K (AdjoinRoot f) c := by
      rw [← hga, ← sub_eq_zero, ← mk_C_eq, ← map_sub, AdjoinRoot.mk_eq_zero]; exact hc
    have hinj : Function.Injective (algebraMap K (AdjoinRoot f)) :=
      AdjoinRoot.of.injective_of_degree_ne_zero (by
        rw [degree_eq_natDegree hf.ne_zero, hn]; exact_mod_cast hpos.ne')
    have hcp : c ^ p = c := hinj (by rw [map_pow, ← hac, hk])
    obtain ⟨s, rfl⟩ := exists_algebraMap_of_pow_eq hcp
    apply hne
    have := crd_algebraMap_zmod bK hf hn hpos h1 hD s hb1
    rw [IsScalarTower.algebraMap_apply (ZMod p) K (AdjoinRoot f), ← hac,
      show a = eltOf bK hf hn x from rfl, eltOf, crd_sum_smul _ _ hb] at this
    exact this

end FPFields
