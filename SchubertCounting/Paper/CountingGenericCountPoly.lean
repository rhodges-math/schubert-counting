module

public import SchubertCounting.Paper.CountingGenericTransfer
public import SchubertCounting.Paper.CountingThirdFlagFactor
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.MvPolynomial.Polynomial

/-!
# Normalizing a general pair of reference flags

The proof of Proposition 2.6 moves three general reference flags to `E•`, `g E•`, `P_{w₀} E•` with
`g ∈ B⁻`. On representatives: a pair `(g, h)` of matrices (the second and third reference flags) has
the form `(k T b₁, k P_{w₀} b₂)` with `k, b₁, b₂ ∈ B⁺` and `T` lower triangular as soon as `h` and
`adj(h) g` have nonzero bottom left square minors (4.3). These minors and the determinants form a
nonzero polynomial `factorPoly`, nonzero at `(1, P_{w₀})`. Hence for a nonzero polynomial `p` in
the entries of `(g, h)` there are `k, b₁, b₂` and a lower `T₀` with `p(k T₀ b₁, k P_{w₀} b₂) ≠ 0`
(`exists_pair_normal`).
-/

@[expose] public section

namespace Counting

open Matrix MvPolynomial

variable {n : ℕ}

/-- The entries of a pair of matrices, first matrix first. -/
def pairEntries {R : Type*} (M : Matrix (Fin n) (Fin n) R × Matrix (Fin n) (Fin n) R) :
    (Fin n × Fin n) ⊕ (Fin n × Fin n) → R :=
  Sum.elim (fun p => M.1 p.1 p.2) fun p => M.2 p.1 p.2

/-- The bottom left `j × j` minor over a commutative ring. -/
def blMinor {R : Type*} [CommRing R] (M : Matrix (Fin n) (Fin n) R) (j : Fin (n + 1)) : R :=
  (M.submatrix (botRows j.val (Nat.lt_succ_iff.1 j.2))
    (leftCols j.val (Nat.lt_succ_iff.1 j.2))).det

/-- Bottom left minors commute with ring homomorphisms. -/
theorem blMinor_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (M : Matrix (Fin n) (Fin n) R) (j : Fin (n + 1)) : blMinor (M.map f) j = f (blMinor M j) := by
  rw [blMinor, blMinor, RingHom.map_det]
  rfl

/-- The generic first matrix of a pair. -/
noncomputable def genFirst : Matrix (Fin n) (Fin n) (MvPolynomial ((Fin n × Fin n) ⊕
    (Fin n × Fin n)) ℂ) :=
  Matrix.of fun i j => X (Sum.inl (i, j))

/-- The generic second matrix of a pair. -/
noncomputable def genSecond : Matrix (Fin n) (Fin n) (MvPolynomial ((Fin n × Fin n) ⊕
    (Fin n × Fin n)) ℂ) :=
  Matrix.of fun i j => X (Sum.inr (i, j))

/-- **The polynomial of the factorizations (4.3)** of `h` and of `adj(h) g`: the determinants
of `g, h` times the bottom left square minors of `h` and of `adj(h) g`. -/
noncomputable def factorPoly : MvPolynomial ((Fin n × Fin n) ⊕ (Fin n × Fin n)) ℂ :=
  genFirst.det * genSecond.det * (∏ j, blMinor genSecond j) *
    ∏ j, blMinor (adjugate genSecond * genFirst) j

/-- The value of `factorPoly` at a pair. -/
theorem aeval_factorPoly (g h : Matrix (Fin n) (Fin n) ℂ) :
    aeval (pairEntries (g, h)) (factorPoly (n := n)) =
      g.det * h.det * (∏ j, blMinor h j) * ∏ j, blMinor (adjugate h * g) j := by
  set f := (aeval (R := ℂ) (pairEntries (g, h))).toRingHom
  have hG : genFirst.map f = g := by ext i j; simp [f, genFirst, pairEntries]
  have hH : genSecond.map f = h := by ext i j; simp [f, genSecond, pairEntries]
  change f _ = _
  simp only [factorPoly, map_mul, map_prod, RingHom.map_det, RingHom.mapMatrix_apply, hG, hH,
    ← blMinor_map, Matrix.map_mul]
  rw [show ∀ M : Matrix (Fin n) (Fin n) _, M.adjugate.map f = (M.map f).adjugate from
    fun M => RingHom.map_adjugate f M, hH]

/-- The bottom left minors of `P_{w₀}` are those of a reversal, hence nonzero. -/
theorem blMinor_rev_ne_zero {K : Type*} [Field K] (j : Fin (n + 1)) :
    blMinor (permBlock Fin.revPerm : Matrix (Fin n) (Fin n) K) j ≠ 0 := by
  have hs : (permBlock Fin.revPerm : Matrix (Fin n) (Fin n) K).submatrix
      (botRows j.val (Nat.lt_succ_iff.1 j.2)) (leftCols j.val (Nat.lt_succ_iff.1 j.2)) =
      permBlock Fin.revPerm := by
    ext r c
    rw [Matrix.submatrix_apply, permBlock_apply, permBlock_apply]
    have hj : j.val ≤ n := Nat.lt_succ_iff.1 j.2
    have hr : r.val < j.val := r.2
    have hc : c.val < j.val := c.2
    have hiff : botRows j.val (Nat.lt_succ_iff.1 j.2) r =
        Fin.revPerm (leftCols j.val (Nat.lt_succ_iff.1 j.2) c) ↔ r = Fin.revPerm c := by
      simp only [Fin.ext_iff, botRows, leftCols, Fin.revPerm_apply, Fin.val_rev]
      omega
    simp only [hiff]
  have h1 := congrArg Matrix.det
    (permBlock_rev_mul_self (n := j.val) (Q := K))
  rw [Matrix.det_mul, Matrix.det_one] at h1
  rw [blMinor, hs]
  exact left_ne_zero_of_mul_eq_one h1

/-- `factorPoly` is not the zero polynomial: it does not vanish at `(1, P_{w₀})`. -/
theorem factorPoly_ne_zero : (factorPoly (n := n)) ≠ 0 := by
  intro h0
  have h := congrArg (aeval (R := ℂ) (pairEntries
    ((1 : Matrix (Fin n) (Fin n) ℂ), (permBlock Fin.revPerm : Matrix (Fin n) (Fin n) ℂ)))) h0
  rw [aeval_factorPoly, map_zero] at h
  set P : Matrix (Fin n) (Fin n) ℂ := permBlock Fin.revPerm
  have hPP : P * P = 1 := permBlock_rev_mul_self
  have hdet : P.det * P.det = 1 := by rw [← Matrix.det_mul, hPP, Matrix.det_one]
  have hadj : adjugate P * 1 = P.det • P := by
    calc adjugate P * 1 = adjugate P * P * P := by rw [Matrix.mul_assoc, hPP]
      _ = P.det • P := by rw [adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
  have hP0 : P.det ≠ 0 := left_ne_zero_of_mul_eq_one hdet
  have hm : ∀ j, blMinor (adjugate P * 1) j ≠ 0 := by
    intro j
    rw [hadj, blMinor, show ∀ f g : Fin j.val → Fin n, (P.det • P).submatrix f g =
      P.det • P.submatrix f g from fun _ _ => rfl, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hP0) (blMinor_rev_ne_zero j)
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by simp) hP0) ?_) ?_ h
  · exact Finset.prod_ne_zero_iff.2 fun j _ => blMinor_rev_ne_zero j
  · exact Finset.prod_ne_zero_iff.2 fun j _ => hm j

/-- `bottomLeftMinor` is `blMinor`. -/
theorem bottomLeftMinor_eq {K : Type*} [Field K] (M : Matrix (Fin n) (Fin n) K) (j : ℕ)
    (hj : j ≤ n) :
    bottomLeftMinor M j hj = blMinor M ⟨j, Nat.lt_succ_of_le hj⟩ := rfl

/-- The product `τ V` of a diagonal with unit entries and an upper unitriangular matrix lies in
`B⁺`. -/
theorem inUpperBorel_diag_mul {Q : Type*} [CommRing Q] {τ V : Matrix (Fin n) (Fin n) Q}
    (hτ : IsDiagUnit τ) (hV : IsUpperUni V) : InUpperBorel (τ * V) :=
  hτ.inUpperBorel.mul hV.inUpperBorel

/-- **Normal form of a general pair**: for a nonzero polynomial `p` in the entries of
a pair `(g, h)`, there are `k` upper unitriangular, `b₁, b₂ ∈ B⁺` and a lower triangular `T₀` with
`p(k T₀ b₁, k P_{w₀} b₂) ≠ 0`. -/
theorem exists_pair_normal {p : MvPolynomial ((Fin n × Fin n) ⊕ (Fin n × Fin n)) ℂ}
    (hp : p ≠ 0) :
    ∃ k b₁ b₂ T₀ : Matrix (Fin n) (Fin n) ℂ, IsUpperUni k ∧ InUpperBorel b₁ ∧
      InUpperBorel b₂ ∧ (∀ r c : Fin n, r < c → T₀ r c = 0) ∧
      aeval (pairEntries (k * T₀ * b₁, k * permBlock Fin.revPerm * b₂)) p ≠ 0 := by
  have hpq : p * factorPoly ≠ 0 := mul_ne_zero hp factorPoly_ne_zero
  obtain ⟨x, hx⟩ : ∃ x, eval x (p * factorPoly) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hpq (MvPolynomial.funext fun x => by rw [hall x, map_zero])
  set g : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => x (Sum.inl (i, j))
  set h : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => x (Sum.inr (i, j))
  have hxe : pairEntries (g, h) = x := by
    funext i
    rcases i with ⟨i, j⟩ | ⟨i, j⟩ <;> rfl
  change aeval x (p * factorPoly) ≠ 0 at hx
  rw [map_mul, ← hxe, aeval_factorPoly] at hx
  obtain ⟨hx1, hx2⟩ := mul_ne_zero_iff.1 hx
  obtain ⟨hx3, hx4⟩ := mul_ne_zero_iff.1 hx2
  obtain ⟨hx5, hx6⟩ := mul_ne_zero_iff.1 hx3
  obtain ⟨-, hdh⟩ := mul_ne_zero_iff.1 hx5
  obtain ⟨U₁, τ₁, V₁, hU₁, hτ₁, hV₁, hh⟩ := exists_thirdFlag_factor h fun j hj => by
    rw [bottomLeftMinor_eq]; exact Finset.prod_ne_zero_iff.1 hx6 _ (Finset.mem_univ _)
  obtain ⟨U₂, τ₂, V₂, hU₂, hτ₂, hV₂, hah⟩ := exists_thirdFlag_factor (adjugate h * g)
    fun j hj => by
      rw [bottomLeftMinor_eq]; exact Finset.prod_ne_zero_iff.1 hx4 _ (Finset.mem_univ _)
  set P : Matrix (Fin n) (Fin n) ℂ := permBlock Fin.revPerm
  have hPP : P * P = 1 := permBlock_rev_mul_self
  refine ⟨U₁, τ₂ * V₂, τ₁ * V₁, P * (h.det⁻¹ • (τ₁ * V₁ * U₂)) * P, hU₁,
    inUpperBorel_diag_mul hτ₂ hV₂, inUpperBorel_diag_mul hτ₁ hV₁, fun r c hrc => ?_, ?_⟩
  · rw [permBlock_mul_mul_permBlock_apply, Matrix.smul_apply, smul_eq_mul]
    have hup := (inUpperBorel_diag_mul hτ₁ hV₁).mul hU₂.inUpperBorel
    rw [hup.1 _ _ (by simpa [Fin.rev_lt_rev] using hrc), mul_zero]
  · have hg : U₁ * (P * (h.det⁻¹ • (τ₁ * V₁ * U₂)) * P) * (τ₂ * V₂) = g := by
      have e1 : h * (adjugate h * g) = h.det • g := by
        rw [← Matrix.mul_assoc, mul_adjugate, Matrix.smul_mul, Matrix.one_mul]
      calc U₁ * (P * (h.det⁻¹ • (τ₁ * V₁ * U₂)) * P) * (τ₂ * V₂)
          = h.det⁻¹ • ((U₁ * P * τ₁ * V₁) * (U₂ * P * τ₂ * V₂)) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
        _ = g := by rw [← hh, ← hah, e1, smul_smul, inv_mul_cancel₀ hdh, one_smul]
    have hh' : U₁ * P * (τ₁ * V₁) = h := by rw [hh]; simp only [Matrix.mul_assoc]
    rwa [hg, hh']
