module

public import SchubertCounting.Paper.CountingGenRealCyclic

/-! # Proposition 5.31(i): generic matrices in one division algebra

Let `q = (q_j)_{j ∈ σq}` and `Z = (Z_i)_{i ∈ ρ}` be scalars and `h × h` matrices (`h = m + 1`)
with jointly algebraically independent coordinates over `k`; `K(q, Z)` is the rational function
field `genField` in these coordinates. Choose `𝐜 = (c_1, …, c_h)` and `s` independent over
`K(q, Z)` and let `𝒟` be the cyclic algebra of Lemma 5.27 with basis `B_b = diag_σ(c₁^{b₁})
J_s^{b₂}`.

The coordinates `z_{i,b}` of `Z_i = ∑_b z_{i,b} B_b` (5.32) and the `q_j` are the central
indeterminates `T = σq ⊕ (ρ × basis index)` of Lemma 5.28, so `Ω = K(𝐜, s, q, z)` is
`CycField k m T` and `D = 𝒟(q, z)` is `cycText k m T ⊆ Mat_h(Ω)`.

* `realSubst`: the substitution `(Z_i)_{pc} ↦ ∑_b B_b(p, c) z_{i,b}`, `q_j ↦ q_j`, invertible
  since the `B_b` form a `K(𝐜, s)`-basis of `Mat_h(K(𝐜, s))` (`realSubstInv_comp`).
* `realEmb`: the field embedding `K(q, Z) → Ω`, sending `Z_i` to `realZ i = ∑_b z_{i,b} B_b ∈ D`
  (`genZ_map`).
* `scalar_mem_realAlg`: `D` contains `K(q) Id_h`.
* `generic_realization_matrices`: **Proposition 5.31(i)**.
-/

@[expose] public section

namespace Counting.GenReal

open MvPolynomial Matrix TensorProduct CyclicText

noncomputable section

variable (k : Type) [Field k] (m : ℕ) (σq ρ : Type)

/-- The coordinates of `K(q, Z)`: `inl j` is `q_j`, `inr (i, (p, c))` is the entry `(p, c)` of
`Z_i`. In `Ω` the same type indexes the central indeterminates `q_j` and `z_{i,b}`. -/
abbrev GVar := σq ⊕ (ρ × (Fin (m + 1) × Fin (m + 1)))

/-- The field `K(q, Z)`. -/
abbrev genField := RationalVarField k (GVar m σq ρ)

local notation "Idx" => Fin (m + 1) × Fin (m + 1)
local notation "E" => genField k m σq ρ
local notation "K₀" => CycField k m Empty
local notation "Ω" => CycField k m (GVar m σq ρ)
local notation "MatΩ" => Matrix (Fin (m + 1)) (Fin (m + 1)) (CycField k m (GVar m σq ρ))
local notation "M₀" => textBasisCoeff k m Empty

/-- The generic matrix `Z_i` over `K(q, Z)`. -/
def genZ (i : ρ) : Matrix (Fin (m + 1)) (Fin (m + 1)) E :=
  fun p c => algebraMap (MvPolynomial (GVar m σq ρ) k) E (X (Sum.inr (i, (p, c))))

/-- The generic scalar `q_j` in `K(q, Z)`. -/
def genQv (j : σq) : E := algebraMap (MvPolynomial (GVar m σq ρ) k) E (X (Sum.inl j))

/-- The central indeterminate `z_{i,b}` as an element of the center `F(q, z)` of `D`. -/
def zFixed (x : ρ × Idx) : CycFixed k m (GVar m σq ρ) :=
  ⟨tVar k m (GVar m σq ρ) (Sum.inr x), tVar_mem_fixed k m (GVar m σq ρ) (Sum.inr x)⟩

/-- `Z_i = ∑_b z_{i,b} B_b ∈ D`, (5.32). -/
def realZ (i : ρ) : cycText k m (GVar m σq ρ) :=
  ∑ b : Idx, zFixed k m σq ρ (i, b) • cycTextBasis k m (GVar m σq ρ) b

/-- The entries of the basis matrix `B_b` are the constants `M₀((p, c), b)`. -/
theorem coe_cycTextBasis_apply' (T : Type) (b : Idx) (p c : Fin (m + 1)) :
    (cycTextBasis k m T b : Matrix (Fin (m + 1)) (Fin (m + 1)) (CycField k m T)) p c =
      inclK k m T (M₀ (p, c) b) := by
  rw [← inclD_textBasis, coe_inclD, Matrix.map_apply, cycTextBasis_apply]
  rfl

/-- The `(p, c)` entry of `realZ i` is `∑_b B_b(p, c) z_{i,b}`. -/
theorem realZ_apply (i : ρ) (p c : Fin (m + 1)) :
    (realZ k m σq ρ i : MatΩ) p c =
      ∑ b : Idx, inclK k m (GVar m σq ρ) (M₀ (p, c) b) *
        tVar k m (GVar m σq ρ) (Sum.inr (i, b)) := by
  rw [realZ, AddSubmonoidClass.coe_finsetSum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Subalgebra.coe_smul, Matrix.smul_apply, coe_cycTextBasis_apply', mul_comm]
  rfl

/-- The coordinates of a variable after the change to the basis `B_b`. -/
def realSubstVar : GVar m σq ρ → MvPolynomial (GVar m σq ρ) K₀ :=
  Sum.elim (fun j => X (Sum.inl j)) fun x => ∑ b : Idx, C (M₀ x.2 b) * X (Sum.inr (x.1, b))

/-- The inverse change of coordinates. -/
def realSubstInvVar : GVar m σq ρ → MvPolynomial (GVar m σq ρ) K₀ :=
  Sum.elim (fun j => X (Sum.inl j)) fun x => ∑ b : Idx, C ((M₀)⁻¹ x.2 b) * X (Sum.inr (x.1, b))

/-- The substitution `(Z_i)_{pc} ↦ ∑_b B_b(p, c) z_{i,b}`, `q_j ↦ q_j`. -/
def realSubst : MvPolynomial (GVar m σq ρ) K₀ →ₐ[K₀] MvPolynomial (GVar m σq ρ) K₀ :=
  aeval (realSubstVar k m σq ρ)

/-- The inverse substitution. -/
def realSubstInv : MvPolynomial (GVar m σq ρ) K₀ →ₐ[K₀] MvPolynomial (GVar m σq ρ) K₀ :=
  aeval (realSubstInvVar k m σq ρ)

/-- The inverse substitution undoes `realSubst`. -/
theorem realSubstInv_comp : (realSubstInv k m σq ρ).comp (realSubst k m σq ρ) = AlgHom.id _ _ := by
  have hdet : IsUnit (M₀).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_textBasisCoeff k m Empty)
  apply MvPolynomial.algHom_ext
  intro x
  rcases x with j | ⟨i, pc⟩
  · simp [realSubst, realSubstInv, realSubstVar, realSubstInvVar]
  · have h1 : ∀ pc' : Idx, ∑ b : Idx, M₀ pc b * (M₀)⁻¹ b pc' = if pc = pc' then 1 else 0 := by
      intro pc'
      rw [← Matrix.mul_apply, Matrix.mul_nonsing_inv _ hdet, Matrix.one_apply]
    calc realSubstInv k m σq ρ (realSubst k m σq ρ (X (Sum.inr (i, pc))))
        = ∑ b : Idx, C (M₀ pc b) * ∑ pc' : Idx, C ((M₀)⁻¹ b pc') * X (Sum.inr (i, pc')) := by
          simp [realSubst, realSubstInv, realSubstVar, realSubstInvVar]
      _ = ∑ pc' : Idx, C (∑ b : Idx, M₀ pc b * (M₀)⁻¹ b pc') * X (Sum.inr (i, pc')) := by
          simp only [Finset.mul_sum, map_sum, Finset.sum_mul, ← mul_assoc, ← C_mul]
          exact Finset.sum_comm
      _ = X (Sum.inr (i, pc)) := by
          simp only [h1, apply_ite C, C_1, C_0, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
            Finset.mem_univ, ite_true]

/-- The substitution `realSubst` is injective. -/
theorem realSubst_injective : Function.Injective (realSubst k m σq ρ) := by
  intro P Q hPQ
  have h := congrArg (realSubstInv k m σq ρ) hPQ
  rwa [← AlgHom.comp_apply, realSubstInv_comp, ← AlgHom.comp_apply, realSubstInv_comp] at h

/-- The polynomial map `k[q, Z] → Ω`, `q_j ↦ q_j`, `(Z_i)_{pc} ↦ ∑_b B_b(p, c) z_{i,b}`. -/
def realPoly : MvPolynomial (GVar m σq ρ) k →+* Ω :=
  (evalK k m _).comp ((realSubst k m σq ρ).toRingHom.comp (MvPolynomial.map (algebraMap k K₀)))

/-- Polynomials in `q, Z` are sent injectively into `Ω`. -/
theorem realPoly_injective : Function.Injective (realPoly k m σq ρ) :=
  (evalK_injective k m _).comp ((realSubst_injective k m σq ρ).comp
    (MvPolynomial.map_injective _ (algebraMap k K₀).injective))

/-- **The embedding `K(q, Z) → Ω`.** -/
def realEmb : E →+* Ω := IsFractionRing.lift (realPoly_injective k m σq ρ)

/-- On polynomials, `realEmb` is `realPoly`. -/
theorem realEmb_algebraMap (f : MvPolynomial (GVar m σq ρ) k) :
    realEmb k m σq ρ (algebraMap _ E f) = realPoly k m σq ρ f :=
  IsFractionRing.lift_algebraMap _ _

/-- The embedding `K(q, Z) → Ω` is injective. -/
theorem realEmb_injective : Function.Injective (realEmb k m σq ρ) := (realEmb k m σq ρ).injective

/-- The inclusion `K(𝐜, s) → Ω` fixes the constants of `k`. -/
theorem inclK_const (T : Type) (c : k) :
    inclK k m T (algebraMap k K₀ c) = algebraMap k (CycField k m T) c := by
  rw [IsScalarTower.algebraMap_apply k (MvPolynomial (CycVar m Empty) k) K₀,
    MvPolynomial.algebraMap_eq, inclK_algebraMap, rename_C, ← MvPolynomial.algebraMap_eq,
    ← IsScalarTower.algebraMap_apply]

/-- `realPoly` fixes the constants of `k`. -/
theorem realPoly_C (c : k) : realPoly k m σq ρ (C c) = algebraMap k Ω c := by
  rw [realPoly, RingHom.comp_apply, RingHom.comp_apply, map_C, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq,
    evalK, eval₂Hom_C, inclK_const]

/-- `realPoly(q_j) = q_j`. -/
theorem realPoly_q (j : σq) :
    realPoly k m σq ρ (X (Sum.inl j)) = tVar k m (GVar m σq ρ) (Sum.inl j) := by
  simp [realPoly, realSubst, realSubstVar, evalK]

/-- `realPoly((Z_i)_{pc}) = ∑_b B_b(p, c) z_{i,b}`. -/
theorem realPoly_Z (i : ρ) (pc : Idx) : realPoly k m σq ρ (X (Sum.inr (i, pc))) =
    ∑ b : Idx, inclK k m (GVar m σq ρ) (M₀ pc b) *
      tVar k m (GVar m σq ρ) (Sum.inr (i, b)) := by
  simp [realPoly, realSubst, realSubstVar, evalK]

/-- `Z_i` is sent to `realZ i ∈ D`. -/
theorem genZ_map (i : ρ) :
    (genZ k m σq ρ i).map (realEmb k m σq ρ) = (realZ k m σq ρ i : MatΩ) := by
  ext p c
  rw [Matrix.map_apply, genZ, realEmb_algebraMap, realPoly_Z, realZ_apply]

/-- The inclusion `K(q) → K(q, Z)`. -/
def qIncl : RationalVarField k σq →+* E :=
  IsFractionRing.lift (g := (algebraMap (MvPolynomial (GVar m σq ρ) k) E).comp
    (rename (R := k) (Sum.inl : σq → GVar m σq ρ)).toRingHom)
    ((IsFractionRing.injective (MvPolynomial (GVar m σq ρ) k) E).comp
      (rename_injective (R := k) _ (Sum.inl_injective (α := σq) (β := ρ × Idx))))

/-- The image of `K(q)` in `Ω` is fixed by `σ`. -/
theorem realEmb_qIncl_fixed (f : RationalVarField k σq) :
    cycAut k m (GVar m σq ρ) (realEmb k m σq ρ (qIncl k m σq ρ f)) =
      realEmb k m σq ρ (qIncl k m σq ρ f) := by
  have h : (cycAut k m (GVar m σq ρ)).toAlgHom.toRingHom.comp
      ((realEmb k m σq ρ).comp (qIncl k m σq ρ)) = (realEmb k m σq ρ).comp (qIncl k m σq ρ) := by
    refine IsFractionRing.ringHom_ext (A := MvPolynomial σq k) ?_
    have hp : ((cycAut k m (GVar m σq ρ)).toAlgHom.toRingHom.comp
        ((realEmb k m σq ρ).comp (qIncl k m σq ρ))).comp
          (algebraMap (MvPolynomial σq k) (RationalVarField k σq)) =
        ((realEmb k m σq ρ).comp (qIncl k m σq ρ)).comp
          (algebraMap (MvPolynomial σq k) (RationalVarField k σq)) := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp [qIncl, realEmb_algebraMap, realPoly_C]
      · intro j
        simp [qIncl, realEmb_algebraMap, realPoly_q, cycAut_tVar]
    exact fun p => RingHom.congr_fun hp p
  exact RingHom.congr_fun h f

/-- `D` contains `K(q) Id_h`. -/
theorem scalar_mem_realAlg (f : RationalVarField k σq) :
    Matrix.scalar (Fin (m + 1)) (realEmb k m σq ρ (qIncl k m σq ρ f)) ∈
      cycText k m (GVar m σq ρ) := by
  have hF : realEmb k m σq ρ (qIncl k m σq ρ f) ∈ CycFixed k m (GVar m σq ρ) :=
    (mem_cycFixed_iff k m (GVar m σq ρ) _).mpr (realEmb_qIncl_fixed k m σq ρ f)
  have h := (cycText k m (GVar m σq ρ)).algebraMap_mem ⟨_, hF⟩
  rwa [algebraMap_eq_diagonal, Pi.algebraMap_def] at h

/-- **Proposition 5.31(i).** The embedding `K(q, Z) → Ω` is injective; the image of each `Z_i`
lies in `D = cycText k m T` (`realZ`), and `D` contains `K(q) Id_h`; `D` is a central division
algebra of dimension `h²` over its center `F(q, z)`; and `Ω` is a splitting field of `D`:
`D ⊗_{F(q,z)} Ω ≅ Mat_h(Ω)`, `A ⊗ d ↦ dA`, as `Ω`-algebras. -/
theorem generic_realization_matrices :
    Function.Injective (realEmb k m σq ρ) ∧
      (∀ i, (genZ k m σq ρ i).map (realEmb k m σq ρ) = (realZ k m σq ρ i : MatΩ)) ∧
      (∀ f : RationalVarField k σq, Matrix.scalar (Fin (m + 1))
        (realEmb k m σq ρ (qIncl k m σq ρ f)) ∈ cycText k m (GVar m σq ρ)) ∧
      Algebra.IsCentral (CycFixed k m (GVar m σq ρ)) (cycText k m (GVar m σq ρ)) ∧
      Module.finrank (CycFixed k m (GVar m σq ρ)) (cycText k m (GVar m σq ρ)) = (m + 1) ^ 2 ∧
      (letI := Algebra.TensorProduct.rightAlgebra (R := CycFixed k m (GVar m σq ρ))
        (A := cycText k m (GVar m σq ρ)) (B := Ω)
        ∀ (A : cycText k m (GVar m σq ρ)) (d : Ω),
          cyclicSplitRight k m (GVar m σq ρ) (A ⊗ₜ d) = d • (A : MatΩ)) :=
  ⟨realEmb_injective k m σq ρ, genZ_map k m σq ρ, scalar_mem_realAlg k m σq ρ,
    cycText_isCentral k m _, finrank_cycText k m _, cyclicSplitRight_tmul k m _⟩

end

end Counting.GenReal
