module

public import SchubertCounting.Paper.CountingRankDigitRegrade
public import SchubertCounting.Paper.CountingRankStatementsB

/-!
# Signed affine systems at different costs (for the weight-change bounds)

A system affine in the signed letters `U_i^{±1}` (`sgnPencil`, of which `signedPencilL` is the
form at costs `a` in `𝔻((π))`) is invertible at one list of costs exactly when it is invertible
at every list of costs, and the same holds for the nonvanishing of its scalar output. This is the
definedness part of `φ_{a'}(f)` in the weight-change bounds.

* `isUnit_lin_iff`: the linearization (unknowns `v` and `w_i = U_i⁻¹ v`, with the equations
  `U_i w_i = v`) of a signed square is invertible exactly when the square is;
* `isUnit_border_iff`: **Schur complement**: for `Q` invertible, the bordered square
  `[[Q, B], [C, 0]]` is invertible exactly when the output `C Q⁻¹ B` is nonzero;
* `isUnit_sgnPencilL_iff`: invertibility in `𝔻((π))` does not depend on the costs (through the
  regrading of `CountingRankDigitRegrade` and the rank formula for affine pencils);
* `isSysOutL_transfer`: a system defined at costs `a` is defined at costs `a'`, and its outputs
  vanish together.
-/

@[expose] public section

namespace Counting

namespace CostChange

open SkewFields Matrix

section Defs

variable {k E : Type*} [Field k] [Ring E] [Inv E] {r : ℕ}

/-- The signed letters `(i, true) ↦ X_i`, `(i, false) ↦ X_i⁻¹`. -/
def sgnLetter (X : Fin r → E) : Fin r × Bool → E
  | (i, true) => X i
  | (i, false) => (X i)⁻¹

/-- A matrix affine in the signed letters, with constants through `c`. -/
def sgnPencil {m n : Type*} (c : k →+* E) (X : Fin r → E)
    (B : Option (Fin r × Bool) → Matrix m n k) : Matrix m n E :=
  fun x y => c (B none x y) + ∑ j, c (B (some j) x y) * sgnLetter X j

/-- The signed pencil of the bordered data is the bordered signed pencil. -/
theorem sgnPencil_fromBlocks {m n m' n' : Type*} (c : k →+* E) (X : Fin r → E)
    (Q : Option (Fin r × Bool) → Matrix m n k) (B : Option (Fin r × Bool) → Matrix m n' k)
    (C : Option (Fin r × Bool) → Matrix m' n k) :
    sgnPencil c X (fun j => fromBlocks (Q j) (B j) (C j) 0) =
      fromBlocks (sgnPencil c X Q) (sgnPencil c X B) (sgnPencil c X C) 0 := by
  ext (x | x) (y | y) <;> simp [sgnPencil]

end Defs

section General

variable {k E : Type*} [Field k] [DivisionRing E] {r : ℕ}

/-- The signed pencil commutes with ring maps. -/
theorem sgnPencil_map {E' : Type*} [DivisionRing E'] {m n : Type*} (ψ : E →+* E') (c : k →+* E)
    (X : Fin r → E) (B : Option (Fin r × Bool) → Matrix m n k) :
    (sgnPencil c X B).map ψ = sgnPencil (ψ.comp c) (fun i => ψ (X i)) B := by
  ext x y
  simp only [Matrix.map_apply, sgnPencil, map_add, map_sum, map_mul, RingHom.comp_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨i, _ | _⟩ := j <;> simp [sgnLetter, map_inv₀]

/-- **Schur complement.** For `Q` invertible, `[[Q, B], [C, 0]]` is invertible exactly when the
scalar output `C Q⁻¹ B` is nonzero. -/
theorem isUnit_border_iff {n : Type*} [Fintype n] [DecidableEq n] {Q Qi : Matrix n n E}
    (h1 : Q * Qi = 1) (h2 : Qi * Q = 1) (B : Matrix n (Fin 1) E) (C : Matrix (Fin 1) n E) :
    IsUnit (fromBlocks Q B C (0 : Matrix (Fin 1) (Fin 1) E)) ↔ (C * Qi * B) 0 0 ≠ 0 := by
  rw [isUnit_iff_mulVec_eq_zero]
  constructor
  · intro h hx
    let e : Fin 1 → E := fun _ => 1
    have hu := h (Sum.elim (-(Qi *ᵥ (B *ᵥ e))) e) (by
      rw [fromBlocks_mulVec]
      ext (i | i)
      · simp only [Sum.elim_inl, Sum.elim_comp_inl, Sum.elim_comp_inr, Pi.add_apply,
          mulVec_neg, mulVec_mulVec, Pi.neg_apply, Pi.zero_apply]
        rw [← Matrix.mul_assoc, h1, Matrix.one_mul, neg_add_cancel]
      · simp only [Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr,
          mulVec_neg, mulVec_mulVec, zero_mulVec, add_zero, Pi.neg_apply, Pi.zero_apply,
          neg_eq_zero]
        rw [Fin.fin_one_eq_zero i, ← Matrix.mul_assoc]
        simp [mulVec, dotProduct, e, hx])
    have := congrFun hu (Sum.inr 0)
    simp [e] at this
  · intro hx u hu
    rw [fromBlocks_mulVec] at hu
    have hA := congrFun hu
    have h1' : Q *ᵥ (u ∘ Sum.inl) + B *ᵥ (u ∘ Sum.inr) = 0 := funext fun i => hA (Sum.inl i)
    have h2' : C *ᵥ (u ∘ Sum.inl) + 0 *ᵥ (u ∘ Sum.inr) = 0 := funext fun i => hA (Sum.inr i)
    rw [zero_mulVec, add_zero] at h2'
    have hv : u ∘ Sum.inl = -((Qi * B) *ᵥ (u ∘ Sum.inr)) := by
      have := congrArg (fun v => Qi *ᵥ v) h1'
      simp only [mulVec_add, mulVec_mulVec, h2, one_mulVec, mulVec_zero] at this
      exact eq_neg_of_add_eq_zero_left this
    rw [hv, mulVec_neg, mulVec_mulVec, neg_eq_zero, ← Matrix.mul_assoc] at h2'
    have hw : u (Sum.inr 0) = 0 := by
      have := congrFun h2' 0
      simp only [mulVec, dotProduct, Fin.sum_univ_one, Function.comp_apply,
        Pi.zero_apply] at this
      exact (mul_eq_zero.mp this).resolve_left hx
    have hw' : u ∘ Sum.inr = 0 := funext fun i => by
      rw [Fin.fin_one_eq_zero i]; exact hw
    rw [hw', mulVec_zero, neg_zero] at hv
    funext p
    rcases p with p | p
    · exact congrFun hv p
    · exact congrFun hw' p

end General

section Linear

variable {k E : Type*} [Field k] [DivisionRing E] [Algebra k E] {r : ℕ} {n : Type*} [Fintype n]
  [DecidableEq n]

/-- The **linearization** of a signed square: unknowns `v` (block `none`) and `w_i` (block
`some i`); the equations are the square with `U_i⁻¹ v` replaced by `w_i`, and `v - U_i w_i = 0`. -/
def linPencil (B : Option (Fin r × Bool) → Matrix n n k) :
    Option (Fin r) → Matrix (Option (Fin r) × n) (Option (Fin r) × n) k
  | none => fun p p' => match p.1, p'.1 with
      | none, none => B none p.2 p'.2
      | none, some i => B (some (i, false)) p.2 p'.2
      | some _, none => if p.2 = p'.2 then 1 else 0
      | some _, some _ => 0
  | some j => fun p p' => match p.1, p'.1 with
      | none, none => B (some (j, true)) p.2 p'.2
      | some i, some i' => if i = j ∧ i' = j ∧ p.2 = p'.2 then -1 else 0
      | _, _ => 0

/-- The linearized pencil on a column, at a row of block `some i`: `v - X_i w_i`. -/
theorem lin_mulVec_some (B : Option (Fin r × Bool) → Matrix n n k) (X : Fin r → E)
    (u : Option (Fin r) × n → E) (i : Fin r) (x : n) :
    (evalPencil (linPencil B) X *ᵥ u) (some i, x) = u (none, x) - X i * u (some i, x) := by
  simp only [mulVec, dotProduct, evalPencil, Matrix.of_apply, Fintype.sum_prod_type,
    Fintype.sum_option, linPencil]
  simp [apply_ite (algebraMap k E), ite_mul, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.sum_ite_irrel, sub_eq_add_neg]

/-- The linearized pencil on a column, at a row of block `none`: the signed square at `v`,
plus the defects `w_i - X_i⁻¹ v`. -/
theorem lin_mulVec_none (B : Option (Fin r × Bool) → Matrix n n k) (X : Fin r → E)
    (u : Option (Fin r) × n → E) (x : n) :
    (evalPencil (linPencil B) X *ᵥ u) (none, x) =
      (sgnPencil (algebraMap k E) X B *ᵥ fun y => u (none, y)) x +
        ∑ i, ∑ y, algebraMap k E (B (some (i, false)) x y) *
          (u (some i, y) - (X i)⁻¹ * u (none, y)) := by
  simp only [mulVec, dotProduct, evalPencil, Matrix.of_apply, Fintype.sum_prod_type,
    Fintype.sum_option, linPencil, sgnPencil, Fintype.sum_bool, sgnLetter, map_zero, zero_mul,
    Finset.sum_const_zero, add_zero, mul_sub, Finset.sum_sub_distrib, add_mul,
    Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm (f := fun y i => algebraMap k E (B (some (i, false)) x y) *
    ((X i)⁻¹ * u (none, y)))]
  abel

/-- The linearization of a signed square is invertible exactly when the square is. -/
theorem isUnit_lin_iff (B : Option (Fin r × Bool) → Matrix n n k) {X : Fin r → E}
    (hX : ∀ i, X i ≠ 0) :
    IsUnit (evalPencil (linPencil B) X) ↔ IsUnit (sgnPencil (algebraMap k E) X B) := by
  rw [isUnit_iff_mulVec_eq_zero, isUnit_iff_mulVec_eq_zero]
  constructor
  · intro h v hv
    let u : Option (Fin r) × n → E := fun p => match p.1 with
      | none => v p.2
      | some i => (X i)⁻¹ * v p.2
    have hu : u = 0 := h u (funext fun p => by
      rcases p with ⟨_ | i, x⟩
      · rw [lin_mulVec_none]
        simp [u, hv]
      · rw [lin_mulVec_some]
        simp [u, ← mul_assoc, mul_inv_cancel₀ (hX i)])
    funext y
    exact congrFun hu (none, y)
  · intro h u hu
    have hs : ∀ i x, u (some i, x) = (X i)⁻¹ * u (none, x) := fun i x => by
      have := congrFun hu (some i, x)
      rw [lin_mulVec_some, Pi.zero_apply, sub_eq_zero] at this
      rw [this, ← mul_assoc, inv_mul_cancel₀ (hX i), one_mul]
    have hv : (fun y => u (none, y)) = 0 := h _ (funext fun x => by
      have := congrFun hu (none, x)
      rw [lin_mulVec_none] at this
      simpa [hs] using this)
    funext p
    rcases p with ⟨_ | i, x⟩
    · exact congrFun hv x
    · rw [hs, show u (none, x) = 0 from congrFun hv x, mul_zero]; rfl

end Linear

section Laurent

variable {k : Type} [Field k] {r : ℕ}

/-- The inclusion `𝔻((π)) → 𝕜((F))((π))` (Magnus order), coefficientwise. -/
noncomputable def inclL : Laur (SkewD k r) →+* Laur (SeriesField k (Fin r) 0) :=
  mapL (rationalClosure k (Fin r) 0).subtype

/-- The signed pencil over `𝔻((π))` is the signed pencil at the letters `letterL a`. -/
theorem signedPencilL_eq (a : Fin r → ℤ) {m n : ℕ}
    (B : Option (Fin r × Bool) → Matrix (Fin m) (Fin n) k) :
    signedPencilL a B = sgnPencil (constL k r) (letterL k r a) B :=
  Matrix.ext fun _ _ => rfl

/-- The inclusion composed with constants is the regrading of constants. -/
theorem inclL_comp_constL (a : Fin r → ℤ) :
    inclL.comp (constL k r) = (regrade a).comp (algebraMap k (SeriesField k (Fin r) a)) := by
  ext c
  rw [RingHom.comp_apply, RingHom.comp_apply, regrade_algebraMap, inclL, constL,
    RingHom.comp_apply, mapL_C]
  rfl

/-- The inclusion sends the letter `X_i π^{a_i}` to the regrading of `U_i`. -/
theorem inclL_letterL (a : Fin r → ℤ) (i : Fin r) :
    inclL (letterL k r a i) = regrade a (SeriesField.U a i) := by
  rw [regrade_U, letterL, map_mul, inclL, mapL_piPow, mapL_C]
  rfl

/-- A signed square over `𝔻((π))` at costs `a`, included in `𝕜((F))((π))`, is the regrading of
the same square over `𝕜((F))` at costs `a`. -/
theorem inclL_sgnPencil (a : Fin r → ℤ) {m n : Type*}
    (B : Option (Fin r × Bool) → Matrix m n k) :
    (sgnPencil (constL k r) (letterL k r a) B).map inclL =
      (sgnPencil (algebraMap k _) (SeriesField.U a) B).map (regrade a) := by
  rw [sgnPencil_map, sgnPencil_map, inclL_comp_constL a]
  simp only [inclL_letterL]

/-- The letters of the series field are nonzero. -/
theorem seriesU_ne_zero (a : Fin r → ℤ) (i : Fin r) : SeriesField.U (k := k) a i ≠ 0 := by
  intro h
  have := congrArg (fun f : SeriesField k (Fin r) a => f.coeff
    (CostGroup.ofFreeGroup a (FreeGroup.of i))) h
  simp [SeriesField.U, MNSeries.of_apply] at this

/-- **Invertibility of a signed square in `𝔻((π))` does not depend on the costs.** -/
theorem isUnit_sgnPencilL_iff (a a' : Fin r → ℤ) {n : Type*} [Fintype n] [DecidableEq n]
    (B : Option (Fin r × Bool) → Matrix n n k) :
    IsUnit (sgnPencil (constL k r) (letterL k r a) B) ↔
      IsUnit (sgnPencil (constL k r) (letterL k r a') B) := by
  rw [← SkewFields.isUnit_map_iff inclL, inclL_sgnPencil, SkewFields.isUnit_map_iff,
    ← isUnit_lin_iff B (seriesU_ne_zero a), isUnit_evalPencil_iff (linPencil B) a a',
    isUnit_lin_iff B (seriesU_ne_zero a'), ← SkewFields.isUnit_map_iff (regrade a'),
    ← inclL_sgnPencil, SkewFields.isUnit_map_iff]

/-- **Definedness and nonvanishing at new costs.** A system defined at costs `a` is defined at
costs `a'`, and its outputs at the two costs vanish together. -/
theorem isSysOutL_transfer {a : Fin r → ℤ} (a' : Fin r → ℤ) {q : ℕ}
    {Q : Option (Fin r × Bool) → Matrix (Fin q) (Fin q) k}
    {B : Option (Fin r × Bool) → Matrix (Fin q) (Fin 1) k}
    {C : Option (Fin r × Bool) → Matrix (Fin 1) (Fin q) k} {x : Laur (SkewD k r)}
    (hx : IsSysOutL a Q B C x) :
    (∃ x', IsSysOutL a' Q B C x') ∧ ∀ x', IsSysOutL a' Q B C x' → (x ≠ 0 ↔ x' ≠ 0) := by
  obtain ⟨Qi, h1, h2, rfl⟩ := hx
  have hQ : IsUnit (signedPencilL a' Q) := by
    rw [signedPencilL_eq, ← isUnit_sgnPencilL_iff a a', ← signedPencilL_eq]
    exact ⟨⟨_, Qi, h1, h2⟩, rfl⟩
  obtain ⟨u, hu⟩ := hQ
  refine ⟨⟨_, ↑u⁻¹, by rw [← hu, Units.mul_inv], by rw [← hu, Units.inv_mul], rfl⟩, ?_⟩
  rintro _ ⟨Qi', h1', h2', rfl⟩
  rw [← isUnit_border_iff h1 h2, ← isUnit_border_iff h1' h2']
  simp only [signedPencilL_eq]
  rw [← sgnPencil_fromBlocks, ← sgnPencil_fromBlocks]
  exact isUnit_sgnPencilL_iff a a' _

end Laurent

end CostChange

end Counting
