module

public import SchubertCounting.Paper.CountingCompletionInverseAux
public import SchubertCounting.Paper.CountingCompletionNormalRegrade

/-!
# Entries of the generator systems

Splitting off each multiplication by a letter or a cost monomial gives entries that are sums of
constants, `π^{a_i}U_i` and powers `π^{b_f}, π^{g_j}` with scalar multipliers.

An entry of this form is recorded by its data `AffData K r`: the scalar multipliers `c₀(e)` of
the powers `π^e` and `c_i` of the letters `π^{a_i}U_i`. The same data are evaluated in any ring
receiving the constants, a family of powers and the letters (`AffData.ev`): in `𝔻_K((π))`
(`AffData.evL`), at the generic matrices of a common size, and, through the regrading, in
`K((F × ℤ))` (`regradeDK_constL`, `regradeDK_piPow`, `regradeDK_letterL`), where sums of the
elements `c z^e` and `c U_i` are affine in the letters over `K₀ = K((z))` (`isAffLetter_pw`,
`isAffLetter_lt`, `isAffLetter_sum`). `AffData.Bdd M d` says that every power `π^e` occurring
in `d` has `|e| ≤ M`.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

/-- The data of an entry `∑_e c₀(e) π^e + ∑_i c_i π^{a_i}U_i` of a generator system. -/
abbrev AffData (K : Type*) [Field K] (r : ℕ) : Type _ := (ℤ →₀ K) × (Fin r → K)

namespace AffData

variable {K : Type*} [Field K] {r : ℕ} {R : Type*} [Ring R] (cst : K →+* R) (P : ℤ → R)
  (X : Fin r → R)

/-- The value of an entry in a ring `R` receiving the constants through `cst`, with powers `P e`
and letters `X i`. -/
noncomputable def ev (d : AffData K r) : R :=
  (d.1.sum fun e c => cst c * P e) + ∑ i, cst (d.2 i) * X i

/-- Evaluation is additive. -/
theorem ev_add (d d' : AffData K r) : ev cst P X (d + d') = ev cst P X d + ev cst P X d' := by
  simp only [ev, Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, add_mul,
    Finset.sum_add_distrib]
  rw [Finsupp.sum_add_index' (fun _ => by rw [map_zero, zero_mul])
    (fun _ _ _ => by rw [map_add, add_mul])]
  abel

/-- Evaluation of zero. -/
theorem ev_zero : ev cst P X (0 : AffData K r) = 0 := by
  simp [ev]

/-- Evaluation as an additive map. -/
noncomputable def evHom : AffData K r →+ R :=
  AddMonoidHom.mk' (ev cst P X) (ev_add cst P X)

/-- The additive map of evaluation. -/
theorem evHom_apply (d : AffData K r) : evHom cst P X d = ev cst P X d := rfl

/-- Evaluation of a negative. -/
theorem ev_neg (d : AffData K r) : ev cst P X (-d) = -ev cst P X d := by
  rw [← evHom_apply, map_neg, evHom_apply]

/-- Evaluation of a finite sum. -/
theorem ev_sum {α : Type*} (s : Finset α) (f : α → AffData K r) :
    ev cst P X (∑ t ∈ s, f t) = ∑ t ∈ s, ev cst P X (f t) := by
  rw [← evHom_apply, map_sum]
  rfl

/-- Evaluation of a scalar multiple. -/
theorem ev_smul (y : K) (d : AffData K r) : ev cst P X (y • d) = cst y * ev cst P X d := by
  simp only [ev, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, map_mul, mul_add,
    Finset.mul_sum, mul_assoc]
  rw [Finsupp.sum_smul_index' (fun _ => by rw [map_zero, zero_mul]), Finsupp.mul_sum]
  simp only [smul_eq_mul, map_mul, mul_assoc]

/-- The entry `c π^e`. -/
noncomputable def pw (c : K) (e : ℤ) : AffData K r := (Finsupp.single e c, 0)

/-- The entry `c π^{a_i} U_i`. -/
noncomputable def lt (c : K) (i : Fin r) : AffData K r := (0, Pi.single i c)

/-- Evaluation of `c π^e`. -/
theorem ev_pw (c : K) (e : ℤ) : ev cst P X (pw c e : AffData K r) = cst c * P e := by
  simp [ev, pw, Finsupp.sum_single_index]

/-- Evaluation of `c π^{a_i}U_i`. -/
theorem ev_lt (c : K) (i : Fin r) : ev cst P X (lt c i) = cst c * X i := by
  simp only [ev, lt, Finsupp.sum_zero_index, zero_add]
  rw [Fintype.sum_eq_single i fun j hj => by rw [Pi.single_eq_of_ne hj, map_zero, zero_mul],
    Pi.single_eq_same]

/-- Every power `π^e` occurring in the entry has `|e| ≤ M`. -/
def Bdd (M : ℕ) (d : AffData K r) : Prop := ∀ e ∈ d.1.support, |e| ≤ M

variable {M : ℕ}

/-- Zero is bounded. -/
theorem bdd_zero : Bdd M (0 : AffData K r) := fun e he => by simp at he

/-- Bounds are preserved by sums. -/
theorem Bdd.add {d d' : AffData K r} (h : Bdd M d) (h' : Bdd M d') : Bdd M (d + d') :=
  fun e he => (Finset.mem_union.mp (Finsupp.support_add he)).elim (h e) (h' e)

/-- Bounds are preserved by negation. -/
theorem Bdd.neg {d : AffData K r} (h : Bdd M d) : Bdd M (-d) := fun e he => by
  rw [Prod.fst_neg, Finsupp.support_neg] at he
  exact h e he

/-- Bounds are preserved by scalars. -/
theorem Bdd.smul {d : AffData K r} (h : Bdd M d) (y : K) : Bdd M (y • d) := fun e he =>
  h e (Finsupp.support_smul he)

/-- Bounds are preserved by finite sums. -/
theorem bdd_sum {α : Type*} (s : Finset α) {f : α → AffData K r} (h : ∀ t ∈ s, Bdd M (f t)) :
    Bdd M (∑ t ∈ s, f t) :=
  Finset.sum_induction _ (Bdd M) (fun _ _ => Bdd.add) bdd_zero h

/-- `c π^e` is bounded by `M` when `|e| ≤ M`. -/
theorem bdd_pw (c : K) {e : ℤ} (he : |e| ≤ M) : Bdd M (pw c e : AffData K r) := fun e' h' => by
  have := Finsupp.support_single_subset h'
  rw [Finset.mem_singleton] at this
  rwa [this]

/-- `c π^{a_i}U_i` carries no power of `π`. -/
theorem bdd_lt (c : K) (i : Fin r) : Bdd M (lt c i) := fun e he => by simp [lt] at he

/-- The value in `𝔻_K((π))` at costs `a`. -/
noncomputable def evL (a : Fin r → ℤ) (d : AffData K r) : Laur (SkewD K r) :=
  ev (constL K r) piPow (letterL K r a) d

end AffData

section Regrade

variable {K : Type*} [Field K] {r : ℕ} (a : Fin r → ℤ)

/-- `z^g` with a constant: `K((z)) → K((F × ℤ))` sends `c z^g` to `c [1] z^g`. -/
theorem zEmb_single (g : Multiplicative ℤ) (c : K) :
    ExtGroup.zEmb K a (MNSeries.single g c) = MNSeries.single (ExtGroup.zHom a g) c := by
  refine MNSeries.ext (funext fun x => ?_)
  by_cases hx : x ∈ Set.range (ExtGroup.zHom a)
  · obtain ⟨y, rfl⟩ := hx
    have h1 : (ExtGroup.zEmb K a (MNSeries.single g c)).coeff (ExtGroup.zHom a y) =
        (MNSeries.single g c).coeff y :=
      MNSeries.coeff_embDomain _ ExtGroup.zHom_injective ExtGroup.zHom_strictMono.monotone _ y
    rw [h1, MNSeries.coeff_single, MNSeries.coeff_single]
    by_cases hy : y = g
    · subst hy
      simp
    · simp [hy, (ExtGroup.zHom_injective (a := a)).ne hy]
  · have h1 : (ExtGroup.zEmb K a (MNSeries.single g c)).coeff x = 0 :=
      MNSeries.coeff_embDomain_of_notMem _ ExtGroup.zHom_injective
        ExtGroup.zHom_strictMono.monotone _ hx
    have hne : x ≠ ExtGroup.zHom a g := fun h => hx ⟨g, h.symm⟩
    rw [h1, MNSeries.coeff_single]
    simp [hne]

/-- `K((z)) → K((F × ℤ))` on constants. -/
theorem zEmb_C (c : K) : ExtGroup.zEmb K a (MNSeries.C c) = MNSeries.C c := by
  rw [MNSeries.C_apply, zEmb_single, map_one, MNSeries.C_apply]

/-- The regrading on constants. -/
theorem regradeDK_constL (c : K) : regradeDK a (constL K r c) = MNSeries.C c := by
  rw [regradeDK_apply, constL, RingHom.comp_apply, mapL_C]
  exact regradeEmb_C a c

/-- The regrading on powers of `π`. -/
theorem regradeDK_piPow (e : ℤ) :
    regradeDK a (piPow e : Laur (SkewD K r)) = MNSeries.of (ExtGroup.mk a 1 e) := by
  rw [regradeDK_apply, mapL_piPow]
  exact regradeEmb_piPow a e

/-- The regrading on the letters `π^{a_i} U_i`. -/
theorem regradeDK_letterL (i : Fin r) :
    regradeDK a (letterL K r a i) = MNSeries.of (ExtGroup.mk a (FreeGroup.of i) 0) := by
  rw [regradeDK_apply, letterL, map_mul, mapL_piPow, mapL_C]
  exact regradeEmb_letter a i

variable {a}

/-- Sums of affine elements are affine. -/
theorem IsAffLetter.add {x y : MNSeries (ExtGroup (Fin r) a) K} (hx : IsAffLetter a x)
    (hy : IsAffLetter a y) : IsAffLetter a (x + y) := by
  obtain ⟨c₀, c, rfl⟩ := hx
  obtain ⟨c₀', c', rfl⟩ := hy
  refine ⟨c₀ + c₀', c + c', ?_⟩
  simp only [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  abel

/-- Finite sums of affine elements are affine. -/
theorem isAffLetter_sum {α : Type*} (s : Finset α) {f : α → MNSeries (ExtGroup (Fin r) a) K}
    (h : ∀ t ∈ s, IsAffLetter a (f t)) : IsAffLetter a (∑ t ∈ s, f t) :=
  Finset.sum_induction _ (IsAffLetter a) (fun _ _ => IsAffLetter.add) isAffLetter_zero h

/-- `c z^e` is affine in the letters. -/
theorem isAffLetter_pw (c : K) (e : ℤ) :
    IsAffLetter a (MNSeries.C c * MNSeries.of (ExtGroup.mk a 1 e) :
      MNSeries (ExtGroup (Fin r) a) K) := by
  have : (MNSeries.C c * MNSeries.of (ExtGroup.mk a 1 e) : MNSeries (ExtGroup (Fin r) a) K) =
      ExtGroup.zEmb K a (MNSeries.single (Multiplicative.ofAdd e) c) := by
    rw [zEmb_single, MNSeries.C_apply, MNSeries.of_apply, MNSeries.single_mul_single, one_mul,
      mul_one, ExtGroup.zHom_apply, toAdd_ofAdd]
  rw [this]
  exact isAffLetter_const _

/-- `c U_i` is affine in the letters. -/
theorem isAffLetter_lt (c : K) (i : Fin r) :
    IsAffLetter a (MNSeries.C c * MNSeries.of (ExtGroup.mk a (FreeGroup.of i) 0) :
      MNSeries (ExtGroup (Fin r) a) K) := by
  refine ⟨0, Pi.single (i, true) (MNSeries.C c), ?_⟩
  rw [map_zero, zero_add, Fintype.sum_eq_single (i, true) fun ℓ hℓ => by
    rw [Pi.single_eq_of_ne hℓ, map_zero, zero_mul], Pi.single_eq_same, zEmb_C]
  rfl

end Regrade

end Counting
