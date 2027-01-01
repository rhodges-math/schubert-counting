module

public import SchubertCounting.Paper.CountingLetterRankFullBase
public import SchubertCounting.Paper.CountingRankSecondTens

/-! # Restriction of scalars (Lemma 7.35)

Let `K₁/K` be a finite extension with `K`-basis `u_1, …, u_d`, and let `E₁` be a division ring
over `K₁` receiving `E` by `e`, such that `E₁ = ⊕_j u_j E` as a right `E`-space: every element
is uniquely `∑_j u_j e(v_j)`. For `E₁ = E ⊗_K K₁` this is the decomposition used in the proof.
`regularSubMatrix u X` replaces each entry of `X` by its multiplication matrix `ρ(c)`, where
`c u_j = ∑_r u_r ρ(c)_{rj}`.

`restriction_tensor` shows that `∑_i A_i ⊗ X_i` is invertible over `E₁` exactly when
`∑_i A_i ⊗ ρ(X_i)` is invertible over `E`; `restriction_scalars` is Lemma 7.35 for affine
pencils `L(X) = A_0 ⊗ Id + ∑_i A_i ⊗ X_i`.
-/

@[expose] public section

namespace Counting

open Matrix Module SkewFields

noncomputable section

variable {K K₁ : Type} [Field K] [Field K₁] [Algebra K K₁] [FiniteDimensional K K₁] {d h a : ℕ}
variable {E E₁ : Type*} [DivisionRing E] [DivisionRing E₁] [Algebra K E] [Algebra K₁ E₁]

omit [FiniteDimensional K K₁] in
private theorem sqRegular_apply (u : Basis (Fin d) K K₁) (Y : Matrix (Fin h) (Fin h) K₁)
    (r t : Fin h) (c c' : Fin d) :
    regularSubMatrix u Y (finProdFinEquiv (r, c)) (finProdFinEquiv (t, c')) =
      u.repr (Y r t * u c') c := by
  let f : Fin h × Fin d ≃ Fin (h * d) := finProdFinEquiv
  change u.repr (Y (f.symm (f (r, c))).1 (f.symm (f (t, c'))).1 * u (f.symm (f (t, c'))).2)
    (f.symm (f (r, c))).2 = _
  rw [f.symm_apply_apply, f.symm_apply_apply]

omit [FiniteDimensional K K₁] in
/-- The multiplication representation is unital: `ρ(Id_h) = Id_{hd}`. -/
theorem sqRegular_one (u : Basis (Fin d) K K₁) :
    regularSubMatrix u (1 : Matrix (Fin h) (Fin h) K₁) = 1 := by
  let e : Fin h × Fin d ≃ Fin (h * d) := finProdFinEquiv
  apply (Matrix.reindex e.symm e.symm).injective
  refine Matrix.ext fun ⟨p, i⟩ ⟨q, j⟩ => ?_
  change regularSubMatrix u _ (e (p, i)) (e (q, j)) = (1 : Matrix _ _ K) (e (p, i)) (e (q, j))
  rw [sqRegular_apply, Matrix.one_apply, Matrix.one_apply]
  simp only [Equiv.apply_eq_iff_eq, Prod.ext_iff]
  by_cases hpq : p = q
  · subst q
    simp [Finsupp.single_apply]
  · simp [hpq]

/-- The `E₁`-vector with `E`-coordinates `w` in the right basis `u_j`. -/
def sqCoords (u : Basis (Fin d) K K₁) (e : E →+* E₁) (w : Fin a × Fin (h * d) → E) :
    Fin a × Fin h → E₁ :=
  fun x => ∑ c, algebraMap K₁ E₁ (u c) * e (w (x.1, finProdFinEquiv (x.2, c)))

omit [FiniteDimensional K K₁] in
private theorem sqAlg_expand (u : Basis (Fin d) K K₁) (e : E →+* E₁)
    (he : ∀ x : K, e (algebraMap K E x) = algebraMap K₁ E₁ (algebraMap K K₁ x)) (x : K₁) :
    algebraMap K₁ E₁ x = ∑ c, e (algebraMap K E (u.repr x c)) * algebraMap K₁ E₁ (u c) := by
  conv_lhs => rw [← u.sum_repr x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Algebra.smul_def, map_mul, he]

omit [FiniteDimensional K K₁] in
/-- The coordinates intertwine the two tensor matrices: `Φ(ρ-tensor · w) = tensor · Φ(w)`. -/
theorem sqCoords_mulVec {ι : Type*} [Fintype ι] (u : Basis (Fin d) K K₁) (e : E →+* E₁)
    (he : ∀ x : K, e (algebraMap K E x) = algebraMap K₁ E₁ (algebraMap K K₁ x))
    (A : ι → Matrix (Fin a) (Fin a) E) (Y : ι → Matrix (Fin h) (Fin h) K₁)
    (w : Fin a × Fin (h * d) → E) :
    sqCoords u e (tensMat A (fun i => regularSubMatrix u (Y i)) *ᵥ w) =
      tensMat (fun i => (A i).map e) Y *ᵥ sqCoords u e w := by
  funext ⟨p, r⟩
  have hc (x : K₁) (y : E₁) : Commute (algebraMap K₁ E₁ x) y := Algebra.commutes x y
  simp only [sqCoords, Matrix.mulVec, dotProduct, tensMat, Matrix.map_apply, map_sum, map_mul,
    Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  have key (i : ι) (t : Fin h) (c' : Fin d) :
      e (A i p q) * algebraMap K₁ E₁ (Y i r t) *
          (algebraMap K₁ E₁ (u c') * e (w (q, finProdFinEquiv (t, c')))) =
        ∑ c, algebraMap K₁ E₁ (u c) * (e (A i p q) * e (algebraMap K E
          (regularSubMatrix u (Y i) (finProdFinEquiv (r, c)) (finProdFinEquiv (t, c')))) *
            e (w (q, finProdFinEquiv (t, c')))) := by
    rw [← mul_assoc, mul_assoc (e _), ← map_mul, sqAlg_expand u e he, Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [sqRegular_apply]
    simp only [mul_assoc]
    rw [(hc (u c) (e (w (q, finProdFinEquiv (t, c'))))).eq, (hc (u c) _).eq]
    simp only [mul_assoc]
  simp_rw [key]
  rw [Finset.sum_comm, ← (finProdFinEquiv : Fin h × Fin d ≃ _).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun c' _ => ?_
  rw [Finset.sum_comm]

omit [FiniteDimensional K K₁] [Algebra K E] in
private theorem sqCoords_bijective (u : Basis (Fin d) K K₁) (e : E →+* E₁)
    (hu : Function.Bijective (fun v : Fin d → E => ∑ j, algebraMap K₁ E₁ (u j) * e (v j))) :
    Function.Bijective (sqCoords (a := a) (h := h) u e) := by
  let Ψ := fun v : Fin d → E => ∑ j, algebraMap K₁ E₁ (u j) * e (v j)
  let s : (Fin a × Fin (h * d) → E) ≃ (Fin a × Fin h → Fin d → E) :=
    { toFun := fun w x c => w (x.1, finProdFinEquiv (x.2, c))
      invFun := fun v y => v (y.1, (finProdFinEquiv.symm y.2).1) (finProdFinEquiv.symm y.2).2
      left_inv := fun w => funext fun y => by
        change w (y.1, finProdFinEquiv (finProdFinEquiv.symm y.2)) = w y
        rw [Equiv.apply_symm_apply]
      right_inv := fun v => funext fun x => funext fun c => by simp }
  have he : sqCoords (a := a) (h := h) u e = (fun v x => Ψ (v x)) ∘ s := rfl
  rw [he]
  refine Function.Bijective.comp ?_ s.bijective
  refine ⟨fun v v' hv => funext fun x => hu.1 (congrFun hv x), fun y => ?_⟩
  exact ⟨fun x => (hu.2 (y x)).choose, funext fun x => (hu.2 (y x)).choose_spec⟩

omit [FiniteDimensional K K₁] in
/-- Restriction of scalars for tensor matrices: `∑_i A_i ⊗ X_i` is invertible over `E₁` exactly
when `∑_i A_i ⊗ ρ(X_i)` is invertible over `E`. -/
theorem restriction_tensor {ι : Type*} [Fintype ι] (u : Basis (Fin d) K K₁) (e : E →+* E₁)
    (he : ∀ x : K, e (algebraMap K E x) = algebraMap K₁ E₁ (algebraMap K K₁ x))
    (hu : Function.Bijective (fun v : Fin d → E => ∑ j, algebraMap K₁ E₁ (u j) * e (v j)))
    (A : ι → Matrix (Fin a) (Fin a) E) (Y : ι → Matrix (Fin h) (Fin h) K₁) :
    IsUnit (tensMat (fun i => (A i).map e) Y) ↔
      IsUnit (tensMat A (fun i => regularSubMatrix u (Y i))) := by
  have hΦ := sqCoords_bijective (a := a) (h := h) u e hu
  have h0 : sqCoords (a := a) (h := h) u e 0 = 0 := by
    funext x
    simp [sqCoords]
  have hInt := sqCoords_mulVec u e he A Y
  rw [isUnit_iff_mulVec_eq_zero, isUnit_iff_mulVec_eq_zero]
  constructor
  · intro hN w hw
    have : sqCoords u e w = 0 := hN _ (by rw [← hInt, hw, h0])
    exact hΦ.1 (this.trans h0.symm)
  · intro hN x hx
    obtain ⟨w, rfl⟩ := hΦ.2 x
    have hw : tensMat A (fun i => regularSubMatrix u (Y i)) *ᵥ w = 0 :=
      hΦ.1 ((hInt w).trans (hx.trans h0.symm))
    rw [hN w hw, h0]

omit [FiniteDimensional K K₁] in
/-- **Lemma 7.35.** Let `K₁/K` have `K`-basis `u_1, …, u_d` with multiplication representation
`ρ`, and let `E₁` be a division ring over `K₁` receiving `E`, with `E₁ = ⊕_j u_j E` as a right
`E`-space. For every affine pencil `L` over `E` and every tuple `X` in `Mat_h(K₁)`, `L(X)` is
invertible over `E₁` if and only if `L(ρ(X))` is invertible over `E`. -/
theorem restriction_scalars {l : ℕ} (u : Basis (Fin d) K K₁) (e : E →+* E₁)
    (he : ∀ x : K, e (algebraMap K E x) = algebraMap K₁ E₁ (algebraMap K K₁ x))
    (hu : Function.Bijective (fun v : Fin d → E => ∑ j, algebraMap K₁ E₁ (u j) * e (v j)))
    (A : Option (Fin l) → Matrix (Fin a) (Fin a) E) (X : Fin l → Matrix (Fin h) (Fin h) K₁) :
    IsUnit (tensMat (fun i => (A i).map e) (optLetter X)) ↔
      IsUnit (tensMat A (optLetter fun i => regularSubMatrix u (X i))) := by
  have hY : (fun i => regularSubMatrix u (optLetter X i)) =
      optLetter (fun i => regularSubMatrix u (X i)) := by
    funext i
    cases i with
    | none => exact sqRegular_one u
    | some i => rfl
  rw [restriction_tensor u e he hu A (optLetter X), hY]

end

end Counting
