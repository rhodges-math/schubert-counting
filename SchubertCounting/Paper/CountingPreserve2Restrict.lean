module

public import SchubertCounting.Paper.CountingPreserveSetup

/-! # Restriction of scalars from `𝔅_F` to `𝔅` ((7.44))

Let `e₀ : 𝔅 → 𝔅_F` be the inclusion. For a finite extension `K ⊆ F` and `𝔅_F = 𝔅 ⊗_K F`, a
`K`-basis `f_1, …, f_d` of `F` is a basis of `𝔅_F` as a left `𝔅`-module whose elements commute
with `𝔅`; this is `HasCentralBasis e₀`. Writing every `x ∈ 𝔅_F^a` as `∑_j x_j f_j` with
`x_j ∈ 𝔅^a` identifies `𝔅_F^a` with `(𝔅^a)^d` (`cbVec`). The identification is right
`𝔅`-linear (`cbVec_smul`), and matrices over `𝔅` act componentwise (`cbVec_mulVec`).

* `restrictSub V`: a right `𝔅_F`-subspace `V ⊆ 𝔅_F^a`, viewed as a right `𝔅`-subspace of
  `(𝔅^a)^d`;
* `finrank_restrictSub`: restriction of scalars multiplies dimensions by `d = [F : K]`;
* (7.44) `shrunk_restriction_dims`: if `dim_{𝔅_F} V > dim_{𝔅_F} W`, then
  `dim_𝔅 V > dim_𝔅 W`.
-/

@[expose] public section

namespace Counting.Preserve

open Matrix Module SkewFields

noncomputable section

variable {R R₀ : Type*} [DivisionRing R] [DivisionRing R₀]

/-- **`𝔅_F` is free over `𝔅` on elements commuting with `𝔅`**: there are `f_1, …, f_d ∈ 𝔅_F`
commuting with `e₀(𝔅)` such that every element of `𝔅_F` is uniquely `∑_j e₀(c_j) f_j`. For
`𝔅_F = 𝔅 ⊗_K F` the `f_j` form a `K`-basis of `F`. -/
def HasCentralBasis (e₀ : R →+* R₀) : Prop :=
  ∃ (d : ℕ) (f : Fin d → R₀), (∀ j x, f j * e₀ x = e₀ x * f j) ∧
    Function.Bijective fun c : Fin d → R => ∑ j, e₀ (c j) * f j

section Coord

variable (e₀ : R →+* R₀) {d : ℕ} (f : Fin d → R₀)

/-- The combination `∑_j e₀(c_j) f_j ∈ 𝔅_F` of coordinates `c ∈ 𝔅^d`. -/
def cbComb (c : Fin d → R) : R₀ := ∑ j, e₀ (c j) * f j

/-- Combinations are additive. -/
theorem cbComb_add (c c' : Fin d → R) :
    cbComb e₀ f (c + c') = cbComb e₀ f c + cbComb e₀ f c' := by
  simp only [cbComb, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

/-- The zero combination. -/
theorem cbComb_zero : cbComb e₀ f 0 = 0 := by
  simp [cbComb]

variable {e₀ f} (hb : Function.Bijective (cbComb e₀ f))

/-- The coordinates of an element of `𝔅_F` in the basis `f`. -/
def cbCoord (y : R₀) : Fin d → R := (Equiv.ofBijective _ hb).symm y

/-- An element of `𝔅_F` is the combination of its coordinates. -/
theorem cbComb_coord (y : R₀) : cbComb e₀ f (cbCoord hb y) = y :=
  (Equiv.ofBijective _ hb).apply_symm_apply y

/-- Coordinates are additive. -/
theorem cbCoord_add (y z : R₀) : cbCoord hb (y + z) = cbCoord hb y + cbCoord hb z := by
  apply hb.1
  rw [cbComb_add, cbComb_coord, cbComb_coord, cbComb_coord]

/-- The coordinates of `0`. -/
theorem cbCoord_zero : cbCoord hb (0 : R₀) = 0 := by
  apply hb.1
  rw [cbComb_coord, cbComb_zero]

/-- Coordinates of finite sums. -/
theorem cbCoord_sum {ι : Type*} (s : Finset ι) (g : ι → R₀) :
    cbCoord hb (∑ i ∈ s, g i) = ∑ i ∈ s, cbCoord hb (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cbCoord_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, cbCoord_add, ih]

/-- Coordinates are left `𝔅`-linear. -/
theorem cbCoord_mul_left (r : R) (y : R₀) :
    cbCoord hb (e₀ r * y) = fun j => r * cbCoord hb y j := by
  apply hb.1
  rw [cbComb_coord]
  conv_lhs => rw [← cbComb_coord hb y]
  simp only [cbComb, map_mul, mul_assoc, Finset.mul_sum]

include hb in
/-- `𝔅_F ≠ 0` forces `d > 0`. -/
theorem cb_pos : 0 < d := by
  by_contra h
  have hd : d = 0 := by omega
  subst hd
  have h1 := cbComb_coord hb 1
  simp [cbComb] at h1

/-- Coordinates are right `𝔅`-linear, since the `f_j` commute with `𝔅`. -/
theorem cbCoord_mul_right (hc : ∀ j x, f j * e₀ x = e₀ x * f j) (r : R) (y : R₀) :
    cbCoord hb (y * e₀ r) = fun j => cbCoord hb y j * r := by
  apply hb.1
  rw [cbComb_coord]
  conv_lhs => rw [← cbComb_coord hb y]
  simp only [cbComb, Finset.sum_mul, map_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, hc, mul_assoc]

variable {a : ℕ}

/-- The coordinates `(x_1, …, x_d) ∈ (𝔅^a)^d` of `x = ∑_j x_j f_j ∈ 𝔅_F^a`. -/
def cbVec (x : Fin a → R₀) : Fin d → Fin a → R := fun j k => cbCoord hb (x k) j

/-- The coordinate map is injective. -/
theorem cbVec_injective : Function.Injective (cbVec (a := a) hb) := by
  intro x y h
  funext k
  have : cbCoord hb (x k) = cbCoord hb (y k) := funext fun j => congrFun (congrFun h j) k
  rw [← cbComb_coord hb (x k), this, cbComb_coord]

/-- The coordinate map is additive. -/
theorem cbVec_add (x y : Fin a → R₀) : cbVec hb (x + y) = cbVec hb x + cbVec hb y := by
  funext j k
  simp [cbVec, cbCoord_add]

/-- The coordinates of `0`. -/
theorem cbVec_zero : cbVec hb (0 : Fin a → R₀) = 0 := by
  funext j k
  simp [cbVec, cbCoord_zero]

/-- The coordinate map is right `𝔅`-linear. -/
theorem cbVec_smul (hc : ∀ j x, f j * e₀ x = e₀ x * f j) (r : R)
    (x : Fin a → R₀) :
    cbVec hb (MulOpposite.op (e₀ r) • x) = MulOpposite.op r • cbVec hb x := by
  funext j k
  simp only [cbVec, Pi.smul_apply, op_smul_eq_mul, cbCoord_mul_right hb hc]

/-- A matrix over `𝔅` acts componentwise: the `j`-th coordinate of `A x` is `A x_j`. -/
theorem cbVec_mulVec (A : Matrix (Fin a) (Fin a) R) (x : Fin a → R₀) (j : Fin d) :
    cbVec hb (A.map e₀ *ᵥ x) j = A *ᵥ cbVec hb x j := by
  funext k
  simp only [cbVec, Matrix.mulVec, dotProduct, Matrix.map_apply, cbCoord_sum,
    cbCoord_mul_left, Finset.sum_apply]

/-- A right `𝔅_F`-subspace `V ⊆ 𝔅_F^a` by restriction of scalars: the right `𝔅`-subspace of
`(𝔅^a)^d` of the coordinates of the vectors of `V`. -/
def restrictSub (hc : ∀ j x, f j * e₀ x = e₀ x * f j) (V : Submodule R₀ᵐᵒᵖ (Fin a → R₀)) :
    Submodule Rᵐᵒᵖ (Fin d → Fin a → R) where
  carrier := cbVec hb '' (V : Set (Fin a → R₀))
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, V.add_mem hx hy, cbVec_add hb x y⟩
  zero_mem' := ⟨0, V.zero_mem, cbVec_zero hb⟩
  smul_mem' := by
    rintro c _ ⟨x, hx, rfl⟩
    refine ⟨MulOpposite.op (e₀ c.unop) • x, V.smul_mem _ hx, ?_⟩
    rw [cbVec_smul hb hc, MulOpposite.op_unop]

/-- Membership in the restricted subspace. -/
theorem mem_restrictSub {hc : ∀ j x, f j * e₀ x = e₀ x * f j}
    {V : Submodule R₀ᵐᵒᵖ (Fin a → R₀)} {y : Fin d → Fin a → R} :
    y ∈ restrictSub hb hc V ↔ ∃ x ∈ V, cbVec hb x = y :=
  Iff.rfl

/-- **Restriction of scalars multiplies dimensions by `d`:** `dim_𝔅 V = d · dim_{𝔅_F} V`. -/
theorem finrank_restrictSub (hc : ∀ j x, f j * e₀ x = e₀ x * f j)
    (V : Submodule R₀ᵐᵒᵖ (Fin a → R₀)) :
    finrank Rᵐᵒᵖ (restrictSub hb hc V) = finrank R₀ᵐᵒᵖ V * d := by
  classical
  set k := finrank R₀ᵐᵒᵖ V
  let b := Module.finBasis R₀ᵐᵒᵖ V
  let g : (Fin k → Fin d → R) → (Fin a → R₀) := fun c =>
    ∑ l, MulOpposite.op (cbComb e₀ f (c l)) • (b l : Fin a → R₀)
  have hg_add : ∀ c c', g (c + c') = g c + g c' := by
    intro c c'
    simp only [g, Pi.add_apply, cbComb_add, MulOpposite.op_add, add_smul,
      Finset.sum_add_distrib]
  have hg_smul : ∀ (r : Rᵐᵒᵖ) c, g (r • c) = MulOpposite.op (e₀ r.unop) • g c := by
    intro r c
    simp only [g, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 1
    rw [← MulOpposite.op_mul]
    congr 1
    simp only [cbComb, Pi.smul_apply, MulOpposite.smul_eq_mul_unop, map_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, mul_assoc, hc]
  let ψ : (Fin k → Fin d → R) →ₗ[Rᵐᵒᵖ] (Fin d → Fin a → R) :=
    { toFun := fun c => cbVec hb (g c)
      map_add' := fun c c' => by
        rw [hg_add, cbVec_add]
      map_smul' := fun r c => by
        simp only [RingHom.id_apply]
        rw [hg_smul, cbVec_smul hb hc, MulOpposite.op_unop] }
  have hψ_inj : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc0
    have h0 : g c = 0 := cbVec_injective hb (hc0.trans (cbVec_zero hb).symm)
    have hsum : (∑ l, MulOpposite.op (cbComb e₀ f (c l)) • b l : V) = 0 := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero]
      exact h0
    have hl := Fintype.linearIndependent_iff.mp b.linearIndependent _ hsum
    funext l
    have : cbComb e₀ f (c l) = cbComb e₀ f 0 := by
      rw [cbComb_zero]
      exact MulOpposite.op_injective (by rw [hl l, MulOpposite.op_zero])
    exact hb.1 this
  have hψ_range : LinearMap.range ψ = restrictSub hb hc V := by
    ext y
    rw [LinearMap.mem_range, mem_restrictSub]
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨g c, V.sum_mem fun l _ => V.smul_mem _ (b l).2, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨fun l => cbCoord hb (b.repr ⟨x, hx⟩ l).unop, ?_⟩
      change cbVec hb (g _) = cbVec hb x
      congr 1
      have hrep := congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at hrep
      simp only [g, cbComb_coord, MulOpposite.op_unop]
      exact hrep
  rw [← hψ_range, LinearMap.finrank_range_of_inj hψ_inj,
    ← (LinearEquiv.curry (R := Rᵐᵒᵖ) (M := R) (V := Fin k) (V₂ := Fin d)).finrank_eq,
    finrank_columns, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- **(7.44)** If `dim_{𝔅_F} V > dim_{𝔅_F} W`, then `dim_𝔅 V > dim_𝔅 W` after restriction of
scalars. -/
theorem shrunk_restriction_dims (hc : ∀ j x, f j * e₀ x = e₀ x * f j)
    (V W : Submodule R₀ᵐᵒᵖ (Fin a → R₀))
    (h : finrank R₀ᵐᵒᵖ W < finrank R₀ᵐᵒᵖ V) :
    finrank Rᵐᵒᵖ (restrictSub hb hc W) < finrank Rᵐᵒᵖ (restrictSub hb hc V) := by
  rw [finrank_restrictSub hb hc, finrank_restrictSub hb hc]
  exact Nat.mul_lt_mul_of_pos_right h (cb_pos hb)

end Coord

end

end Counting.Preserve
