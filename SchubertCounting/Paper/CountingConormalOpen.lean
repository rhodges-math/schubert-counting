module

public import SchubertCounting.Paper.CountingConormalGeneric
public import SchubertCounting.Paper.CountingConormalProjection
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.MvPolynomial.Polynomial

/-! # An open set of frames avoiding nonzero conormal tuples -/

@[expose] public section

namespace Counting

open scoped Matrix

universe v

variable {K : Type*} [Field K] [PerfectField K]
variable {n : ℕ} {ι : Type*} [Fintype ι]
local notation "Mat" => Matrix (Fin n) (Fin n)
local notation "Idx" => ι × Fin n × Fin n

private inductive Equation (ι : Type*) (n : ℕ)
  | lowering (a : ι) (i j : Fin n) (h : j ≤ i)
  | balance (i j : Fin n)
  | product (w : List ι) (h : w.length = n) (i j : Fin n)
  | invertible (a : ι)
  | normalized

private noncomputable def equationValue {R : Type*} [CommRing R] (G ξ : ι → Mat R)
    (d : ι → R) (p : Idx) : Equation ι n → R
  | .lowering a i j _ => ((ξ a)ᵀ * G a) i j
  | .balance i j => (∑ a, G a * (ξ a)ᵀ) i j
  | .product w _ i j => (w.map fun a => G a * (ξ a)ᵀ).prod i j
  | .invertible a => (G a).det * d a - 1
  | .normalized => ξ p.1 p.2.1 p.2.2 - 1

private theorem equationValue_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (G ξ : ι → Mat R) (d : ι → R) (p : Idx) (e : Equation ι n) :
    f (equationValue G ξ d p e) =
      equationValue (fun a => f.mapMatrix (G a)) (fun a => f.mapMatrix (ξ a)) (f ∘ d) p e := by
  let m : Mat R →+* Mat S := f.mapMatrix
  have hpair (A B : Mat R) : m A * (m B)ᵀ = m (A * Bᵀ) := (map_mul m A Bᵀ).symm
  cases e with
  | lowering a i j hij =>
    change m ((ξ a)ᵀ * G a) i j = (m ((ξ a)ᵀ) * m (G a)) i j
    rw [map_mul]
  | balance i j =>
    change m (∑ a, G a * (ξ a)ᵀ) i j = (∑ a, m (G a) * (m (ξ a))ᵀ) i j
    simp only [hpair, map_sum]
  | product w hw i j =>
    change m (w.map fun a => G a * (ξ a)ᵀ).prod i j =
      (w.map fun a => m (G a) * (m (ξ a))ᵀ).prod i j
    simp only [hpair, map_list_prod, List.map_map]
    rfl
  | invertible a => simp only [equationValue, map_sub, map_mul, map_one, RingHom.map_det,
      Function.comp_apply]
  | normalized => simp only [equationValue, map_sub, map_one, RingHom.mapMatrix_apply,
      Matrix.map_apply]

private theorem equationValue_zero_iff {R : Type*} [CommRing R] (G ξ : ι → Mat R)
    (d : ι → R) (p : Idx) :
    (∀ e, equationValue G ξ d p e = 0) ↔
      FrameConormal G ξ ∧ (∀ a, (G a).det * d a = 1) ∧ ξ p.1 p.2.1 p.2.2 = 1 := by
  constructor
  · intro h
    refine ⟨⟨fun a i j hij => h (.lowering a i j hij), ?_, ?_⟩,
      fun a => sub_eq_zero.mp (h (.invertible a)), sub_eq_zero.mp (h .normalized)⟩
    · exact Matrix.ext fun i j => h (.balance i j)
    · exact fun w hw => Matrix.ext fun i j => h (.product w hw i j)
  · rintro ⟨h, hd, hp⟩ e
    cases e with
    | lowering a i j hij => exact h.lowering a i j hij
    | balance i j => exact congrArg (fun M : Mat R => M i j) h.balanced
    | product w hw i j => exact congrArg (fun M : Mat R => M i j) (h.products w hw)
    | invertible a => exact sub_eq_zero.mpr (hd a)
    | normalized => exact sub_eq_zero.mpr hp

private def frameValues {R : Type*} (x : Idx → R) (a : ι) : Mat R :=
  fun i j => x (a, i, j)

private noncomputable def equations (K : Type*) [CommRing K] (p : Idx) :
    Equation ι n → MvPolynomial (Idx ⊕ (Idx ⊕ ι)) K :=
  equationValue (frameValues (MvPolynomial.X ∘ Sum.inl))
    (frameValues (MvPolynomial.X ∘ Sum.inr ∘ Sum.inl))
    (MvPolynomial.X ∘ Sum.inr ∘ Sum.inr) p

omit [PerfectField K] in
private theorem equations_aeval {L : Type*} [Field L] [Algebra K L] (p : Idx)
    (x : Idx → L) (z : Idx ⊕ ι → L) (e : Equation ι n) :
    MvPolynomial.aeval (Sum.elim x z) (equations K p e) =
      equationValue (frameValues x) (frameValues (z ∘ Sum.inl)) (z ∘ Sum.inr) p e := by
  let f : MvPolynomial (Idx ⊕ (Idx ⊕ ι)) K →+* L :=
    (MvPolynomial.aeval (Sum.elim x z)).toRingHom
  have hG : (fun a => f.mapMatrix (frameValues (MvPolynomial.X ∘ Sum.inl) a)) =
      frameValues x := by
    funext a
    ext i j
    exact MvPolynomial.aeval_X _ _
  have hξ : (fun a => f.mapMatrix (frameValues (MvPolynomial.X ∘ Sum.inr ∘ Sum.inl) a)) =
      frameValues (z ∘ Sum.inl) := by
    funext a
    ext i j
    exact MvPolynomial.aeval_X _ _
  have hd : f ∘ (MvPolynomial.X ∘ Sum.inr ∘ Sum.inr) = z ∘ Sum.inr :=
    funext fun a => MvPolynomial.aeval_X (Sum.elim x z) (Sum.inr (Sum.inr a))
  exact (equationValue_map f _ _ _ p e).trans (by rw [hG, hξ, hd])

private theorem normalized_generic_empty {L : Type*} [Field L] [Algebra K L] (p : Idx)
    (x : Idx → L) (z : Idx ⊕ ι → L) (hx : AlgebraicIndependent K x)
    (h : ∀ e, MvPolynomial.aeval (Sum.elim x z) (equations K p e) = 0) : False := by
  simp only [equations_aeval] at h
  obtain ⟨hc, hd, hp⟩ := (equationValue_zero_iff _ _ _ p).mp h
  have hG (a : ι) : IsUnit (frameValues x a) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (IsUnit.of_mul_eq_one _ (hd a))
  have hy := generic_frame_conormal_eq_zero (frameValues x) (frameValues (z ∘ Sum.inl)) hG hx hc
  have hp0 : z (.inl p) = 0 := congrFun (congrFun (congrFun hy p.1) p.2.1) p.2.2
  exact zero_ne_one (hp0.symm.trans hp)

private theorem normalized_projection (p : Idx) :
    ∃ q : MvPolynomial Idx K, q ≠ 0 ∧
      ∀ (L : Type v) [Field L] [Algebra K L] (G ξ : ι → Mat L), (∀ a, IsUnit (G a)) →
        FrameConormal G ξ → ξ p.1 p.2.1 p.2.2 = 1 →
        MvPolynomial.aeval (fun s : Idx => G s.1 s.2.1 s.2.2) q = 0 := by
  classical
  let I := Ideal.span (Set.range (equations K p))
  obtain ⟨q, hq, hqI⟩ := exists_polynomial_of_no_generic I (by
    intro L _ _ x z hx he
    exact normalized_generic_empty p x z hx fun e => he _ (Ideal.subset_span ⟨e, rfl⟩))
  refine ⟨q, hq, ?_⟩
  intro L _ _ G ξ hG hC hp
  let x (s : Idx) := G s.1 s.2.1 s.2.2
  let z : Idx ⊕ ι → L := Sum.elim (fun s => ξ s.1 s.2.1 s.2.2) (fun a => (G a).det⁻¹)
  let a : MvPolynomial (Idx ⊕ (Idx ⊕ ι)) K →ₐ[K] L := MvPolynomial.aeval (Sum.elim x z)
  have hz : ∀ e, equationValue G ξ (fun a => (G a).det⁻¹) p e = 0 :=
    (equationValue_zero_iff G ξ _ p).mpr
      ⟨hC, fun a => mul_inv_cancel₀ ((Matrix.isUnit_iff_isUnit_det _).mp (hG a)).ne_zero, hp⟩
  have hker : I ≤ RingHom.ker a.toRingHom := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨e, rfl⟩
    change MvPolynomial.aeval (Sum.elim x z) (equations K p e) = 0
    rw [equations_aeval]
    exact hz e
  have hzero := hker hqI
  change MvPolynomial.aeval (Sum.elim x z) (MvPolynomial.rename Sum.inl q) = 0 at hzero
  rwa [MvPolynomial.aeval_rename] at hzero

/-- On a principal open over the base field, the conormal tuple vanishes over every
extension field at each tuple of invertible reference frames. -/
theorem exists_frame_conormal_open_over :
    ∃ q : MvPolynomial Idx K, q ≠ 0 ∧
      ∀ (L : Type v) [Field L] [Algebra K L] (G : ι → Mat L), (∀ a, IsUnit (G a)) →
        MvPolynomial.aeval (fun p : Idx => G p.1 p.2.1 p.2.2) q ≠ 0 →
        ∀ ξ : ι → Mat L, FrameConormal G ξ → ξ = 0 := by
  classical
  choose q hq hproj using fun p : Idx => normalized_projection (K := K) p
  refine ⟨∏ p, q p, Finset.prod_ne_zero_iff.mpr fun p _ => hq p, ?_⟩
  intro L _ _ G hG hqeval ξ hC
  by_contra hne
  obtain ⟨p, hp⟩ : ∃ p : Idx, ξ p.1 p.2.1 p.2.2 ≠ 0 := by
    by_contra! h
    apply hne
    funext a
    ext i j
    exact h (a, i, j)
  let c := (ξ p.1 p.2.1 p.2.2)⁻¹
  have hnorm : (c • ξ p.1) p.2.1 p.2.2 = 1 := by
    change (ξ p.1 p.2.1 p.2.2)⁻¹ * ξ p.1 p.2.1 p.2.2 = 1
    exact inv_mul_cancel₀ hp
  have hqprod : (∏ s, MvPolynomial.aeval (fun t : Idx => G t.1 t.2.1 t.2.2) (q s)) ≠ 0 := by
    rwa [← map_prod]
  exact (Finset.prod_ne_zero_iff.mp hqprod p (Finset.mem_univ p))
    (hproj p L G _ hG (hC.smul c) hnorm)

end Counting
