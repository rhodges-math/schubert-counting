module

public import SchubertCounting.Paper.CountingConormalCriterion
public import SchubertCounting.Paper.CountingConormalOpen

/-! # Generic surjectivity of the complete and partial Schubert normal maps -/

@[expose] public section

namespace Counting

open Schubert.Geometry
open scoped Matrix

universe v

variable {K : Type*} [Field K] {n : ℕ}
variable {ι : Type*} [Fintype ι]
local notation "V" => CoordinateSpace K n
local notation "End" => Module.End K V
local notation "Mat" => Matrix (Fin n) (Fin n) K
local notation "Idx" => ι × Fin n × Fin n

/-- On a principal open defined over the base field, the normal maps remain
surjective after any extension of the coefficient field. -/
theorem exists_schubert_normal_open_over [PerfectField K] :
    ∃ q : MvPolynomial Idx K, q ≠ 0 ∧
      ∀ (L : Type v) [Field L] [Algebra K L] (G : ι → Matrix (Fin n) (Fin n) L)
        (hG : ∀ a, IsUnit (G a)), MvPolynomial.aeval (fun p : Idx => G p.1 p.2.1 p.2.2) q ≠ 0 →
        ∀ F : CompleteFlag L n,
          Function.Surjective (schubertNormalMap F (fun a => conormalFrameFlag (G a) (hG a))) := by
  obtain ⟨q, hq, hopen⟩ := exists_frame_conormal_open_over (K := K) (ι := ι) (n := n)
  refine ⟨q, hq, ?_⟩
  intro L _ _ G hG hqeval F
  by_contra hfail
  obtain ⟨C, ⟨a, ha⟩, hsum, hE, hw⟩ :=
    (exists_schubert_failure_iff (fun a => conormalFrameFlag (G a) (hG a))).mp ⟨F, hfail⟩
  let ξ (a : ι) := ((G a)⁻¹ * LinearMap.toMatrix' (C a))ᵀ
  have hC (b : ι) : Matrix.toLin' (G b * (ξ b)ᵀ) = C b := by
    dsimp only [ξ]
    rw [Matrix.transpose_transpose, Matrix.mul_nonsing_inv_cancel_left (G b) _
      ((Matrix.isUnit_iff_isUnit_det _).mp (hG b)), Matrix.toLin'_apply',
          LinearMap.mulVecLin_toMatrix']
  have hξ : FrameConormal G ξ := (frameConormal_iff G ξ hG).mpr (by
    simpa only [hC] using And.intro hE (And.intro hsum hw))
  have hzero := hopen L G hG hqeval ξ hξ
  exact ha (by rw [← hC, hzero]; simp)

/-- The common normal map for every intersection flag is surjective on a principal
open subset of the invertible reference-frame tuples. -/
theorem exists_schubert_normal_open [PerfectField K] :
    ∃ q : MvPolynomial Idx K, q ≠ 0 ∧
      ∀ (G : ι → Mat) (hG : ∀ a, IsUnit (G a)),
        MvPolynomial.aeval (fun p : Idx => G p.1 p.2.1 p.2.2) q ≠ 0 →
        ∀ F : CompleteFlag K n,
          Function.Surjective (schubertNormalMap F (fun a => conormalFrameFlag (G a) (hG a))) := by
  obtain ⟨q, hq, h⟩ := exists_schubert_normal_open_over (K := K) (ι := ι) (n := n)
  exact ⟨q, hq, h K⟩


/-- A nonzero polynomial cuts out a nonempty principal open subset of the invertible
frame tuples over an infinite field. -/
theorem exists_invertible_frame_aeval [Infinite K] (q : MvPolynomial Idx K) (hq : q ≠ 0) :
    ∃ G : ι → Mat, (∀ a, IsUnit (G a)) ∧
      MvPolynomial.aeval (fun p : Idx => G p.1 p.2.1 p.2.2) q ≠ 0 := by
  classical
  let M (a : ι) : Matrix (Fin n) (Fin n) (MvPolynomial Idx K) :=
    fun i j => MvPolynomial.X (a, i, j)
  let d (a : ι) := (M a).det
  have hd (a : ι) : d a ≠ 0 := by
    intro hz
    let e : MvPolynomial Idx K →ₐ[K] K :=
      MvPolynomial.aeval (fun p : Idx => if p.2.1 = p.2.2 then (1 : K) else 0)
    have hid : (M a).map e = 1 := by
      ext i j
      rw [Matrix.one_apply]
      exact MvPolynomial.aeval_X _ _
    apply one_ne_zero (α := K)
    have he := congrArg e hz
    change e (M a).det = e 0 at he
    rw [AlgHom.map_det] at he
    change ((M a).map e).det = e 0 at he
    rwa [hid, Matrix.det_one, map_zero] at he
  have hqd : q * ∏ a, d a ≠ 0 := mul_ne_zero hq
    (Finset.prod_ne_zero_iff.mpr fun a _ => hd a)
  obtain ⟨x, hx⟩ : ∃ x : Idx → K, MvPolynomial.aeval x (q * ∏ a, d a) ≠ 0 := by
    by_contra! h
    apply hqd
    apply MvPolynomial.funext
    intro x
    simpa only [map_zero, ← MvPolynomial.aeval_eq_eval] using h x
  let G (a : ι) : Mat := fun i j => x (a, i, j)
  rw [map_mul, map_prod] at hx
  refine ⟨G, fun a => ?_, (mul_ne_zero_iff.mp hx).1⟩
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply isUnit_iff_ne_zero.mpr
  have hda := Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hx).2 a (Finset.mem_univ a)
  change MvPolynomial.aeval x (M a).det ≠ 0 at hda
  rw [AlgHom.map_det] at hda
  change ((M a).map (MvPolynomial.aeval x)).det ≠ 0 at hda
  have hm : (M a).map (MvPolynomial.aeval x) = G a := by
    ext i j
    exact MvPolynomial.aeval_X x (a, i, j)
  rwa [hm] at hda

/-- The Lie algebra stabilizing every subspace of a chain. -/
def chainStabilizer (P : Set (Submodule K V)) : Submodule K End where
  carrier := {A | ∀ U ∈ P, U.map A ≤ U}
  zero_mem' := by
    intro U _
    simp
  add_mem' := by
    intro A B hA hB U hU
    rintro _ ⟨x, hx, rfl⟩
    exact U.add_mem (hA U hU ⟨x, hx, rfl⟩) (hB U hU ⟨x, hx, rfl⟩)
  smul_mem' := by
    intro c A hA U hU
    rintro _ ⟨x, hx, rfl⟩
    exact U.smul_mem c (hA U hU ⟨x, hx, rfl⟩)

/-- The Schubert normal map associated with fewer steps of the intersection flag. -/
def partialSchubertNormalMap (P : Set (Submodule K V)) (E : ι → CompleteFlag K n) :
    End →ₗ[K] ((a : ι) → End ⧸ (chainStabilizer P ⊔ flagStabilizer (E a))) :=
  LinearMap.pi fun a => (chainStabilizer P ⊔ flagStabilizer (E a)).mkQ

omit [Fintype ι] in
/-- Surjectivity descends from a complete refinement to the partial flag normal map. -/
theorem partial_schubert_normal_surj (P : Set (Submodule K V))
    (hP : IsChain (· ≤ ·) P) (E : ι → CompleteFlag K n)
    (h : ∀ F : CompleteFlag K n, Function.Surjective (schubertNormalMap F E)) :
    Function.Surjective (partialSchubertNormalMap P E) := by
  classical
  obtain ⟨F, hF⟩ := exists_completeFlag_of_chain hP
  have hle : flagStabilizer F ≤ chainStabilizer P := by
    intro A hA U hU
    obtain ⟨j, rfl⟩ := hF hU
    exact hA j
  let S (a : ι) := flagStabilizer F ⊔ flagStabilizer (E a)
  let T (a : ι) := chainStabilizer P ⊔ flagStabilizer (E a)
  intro q
  choose A hA using fun a => (T a).mkQ_surjective (q a)
  obtain ⟨B, hB⟩ := h F (fun a => (S a).mkQ (A a))
  refine ⟨B, funext fun a => ?_⟩
  have hmem : B - A a ∈ S a := (Submodule.Quotient.eq (S a)).mp (congrFun hB a)
  exact ((Submodule.Quotient.eq (T a)).mpr (sup_le_sup_right hle _ hmem)).trans (hA a)

end Counting
