module

public import SchubertCounting.Paper.CountingPerturbEquivariantPolyEq

/-! # Equivariant rational matrices

Let `K` be a field containing `ℂ` with an additive valuation `v` vanishing on `ℂ^×` and with
residue field `ℂ` (`Counting.ComplexResidue`), for instance the field generated over `ℂ` by the
rational powers of the central monomials `p`. Give the entries of `b` value zero with
algebraically independent residues; the resulting Gauss valuation `ν = gaussValFrac` takes the
least coefficient value on a polynomial and the difference of the two values on a quotient.

**Equivariant rational matrices** (`Counting.gaussValFrac_det_of_equivariant`). Let `M(b)` be a
nonzero `h × h` matrix of rational functions in the entries of `b` with coefficients in `K`, such
that simultaneous conjugation of all arguments by any `g ∈ GL_h(ℂ)` conjugates the output by `g`.
Then `ν det M = h · min_{i,j} ν M_{ij}`.

Equivariance is assumed for all constant `g ∈ GL_h(ℂ)`; the proof uses only the clock and the
shift matrices, so no density argument is needed.

Proof: divide by a constant of the minimum entry value; the reduction is a
nonzero equivariant rational matrix over `ℂ(b)` (`Counting.gaussFun_det_of_polyEquivariant`
writes it as `P / D` with `P` and `D` normalized to Gauss value zero), and it is invertible by
the cyclic division algebra (`Counting.det_ne_zero_of_poly`).
-/

@[expose] public section

namespace Counting

open MvPolynomial LinearOrderedAddCommGroupWithTop

noncomputable section

variable {K Γ₀ : Type*} [Field K] [LinearOrderedAddCommGroupWithTop Γ₀] [Algebra ℂ K]
  {v : AddValuation K Γ₀}
variable {J ι : Type*} [Fintype J] [Fintype ι] [DecidableEq ι] [Nonempty ι]

omit [Algebra ℂ K] [DecidableEq ι] [Nonempty ι] in
/-- Multiplying by the inverse of a constant of finite value `μ` lowers the Gauss value by `μ`. -/
theorem gaussVal_C_inv_mul {c : K} {μ : Γ₀} (hc : v c = μ) (f : MvPolynomial (J × ι × ι) K) :
    gaussVal v (C c⁻¹ * f) = -μ + gaussVal v f := by
  rw [AddValuation.map_mul, gaussVal_C, AddValuation.map_inv, hc]

omit [Nonempty ι] in
/-- A lowered value is nonnegative when the value was at least `μ`. -/
theorem neg_add_nonneg_of_le {μ x : Γ₀} (hμ : μ ≠ ⊤) (h : μ ≤ x) : 0 ≤ -μ + x := by
  calc (0 : Γ₀) = -μ + μ := by rw [add_comm, add_neg_cancel_of_ne_top hμ]
    _ ≤ -μ + x := add_le_add le_rfl h

omit [Nonempty ι] in
/-- Removing a lowered value. -/
theorem eq_nsmul_of_nsmul_neg_add {μ x : Γ₀} (hμ : μ ≠ ⊤) (n : ℕ) (h : n • (-μ) + x = 0) :
    x = n • μ := by
  calc x = (n • μ + n • (-μ)) + x := by
        rw [← nsmul_add, add_neg_cancel_of_ne_top hμ, nsmul_zero, zero_add]
    _ = n • μ := by rw [add_assoc, h, add_zero]

omit [Nonempty ι] in
/-- The constant `ℂ`-matrix units act trivially through the identity of `ℂ`. -/
theorem unitMap_id (u : (Matrix ι ι ℂ)ˣ) : unitMap (RingHom.id ℂ) u = u := by
  ext i l
  simp

/-- **Equivariant rational matrices, polynomial form.** If `P / D` is `GL_h(ℂ)`-equivariant, with
`P ≠ 0` and `D ≠ 0`, then the Gauss value of `det P` is `h` times the least Gauss value of an
entry. -/
theorem gaussVal_det_of_polyEquivariant (hv : ComplexResidue v)
    (P : Matrix ι ι (MvPolynomial (J × ι × ι) K)) (hP : P ≠ 0) {D : MvPolynomial (J × ι × ι) K}
    (hD : D ≠ 0) (hG : IsPolyEquivariant P D (algebraMap ℂ K)) :
    gaussVal v P.det = Fintype.card ι •
      Finset.univ.inf' Finset.univ_nonempty (fun p : ι × ι => gaussVal v (P p.1 p.2)) := by
  classical
  obtain ⟨p₀, -, hp₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun p : ι × ι => gaussVal v (P p.1 p.2))
  have hle : ∀ i l, gaussVal v (P p₀.1 p₀.2) ≤ gaussVal v (P i l) := fun i l => by
    have := Finset.inf'_le (fun p : ι × ι => gaussVal v (P p.1 p.2)) (Finset.mem_univ (i, l))
    rwa [hp₀] at this
  rw [hp₀]
  set μ := gaussVal v (P p₀.1 p₀.2) with hμdef
  have hPp₀ : P p₀.1 p₀.2 ≠ 0 := by
    intro h0
    apply hP
    refine Matrix.ext fun i l => ?_
    have h1 := hle i l
    rw [hμdef, h0, AddValuation.map_zero, top_le_iff, gaussVal_apply,
      gaussFun_eq_top_iff] at h1
    simpa using h1
  obtain ⟨m₀, hm₀, hc₀⟩ := exists_coeff_eq_gaussFun (v := v) hPp₀
  obtain ⟨n₀, hn₀, hd₀⟩ := exists_coeff_eq_gaussFun (v := v) hD
  have hμ : v ((P p₀.1 p₀.2).coeff m₀) = μ := by rw [hc₀, ← gaussVal_apply]
  have hμtop : μ ≠ ⊤ := by
    rw [← hμ]
    exact fun h => (mem_support_iff.mp hm₀) ((AddValuation.top_iff v).mp h)
  have hδtop : v (D.coeff n₀) ≠ ⊤ :=
    fun h => (mem_support_iff.mp hn₀) ((AddValuation.top_iff v).mp h)
  -- normalization to Gauss value zero
  set P' := (C ((P p₀.1 p₀.2).coeff m₀)⁻¹ : MvPolynomial (J × ι × ι) K) • P with hP'def
  set D' := C (D.coeff n₀)⁻¹ * D with hD'def
  have hG' : IsPolyEquivariant P' D' (algebraMap ℂ K) := hG.smul _ _
  have hP'v : ∀ i l, gaussVal v (P' i l) = -μ + gaussVal v (P i l) := fun i l => by
    rw [hP'def, Matrix.smul_apply, smul_eq_mul, gaussVal_C_inv_mul hμ]
  have hD'v : gaussVal v D' = 0 := by
    rw [hD'def, gaussVal_C_inv_mul rfl, gaussVal_apply, ← hd₀, add_comm,
      add_neg_cancel_of_ne_top hδtop]
  have hP'nn : ∀ i l, ∀ m, 0 ≤ v ((P' i l).coeff m) := fun i l =>
    le_gaussFun_iff.mp (by rw [← gaussVal_apply, hP'v]; exact neg_add_nonneg_of_le hμtop (hle i l))
  have hD'nn : ∀ m, 0 ≤ v (D'.coeff m) := le_gaussFun_iff.mp (by rw [← gaussVal_apply, hD'v])
  -- lifts to the integral elements
  choose Q hQ using fun i l => valInt_exists_map_eq (hP'nn i l)
  obtain ⟨QD, hQD⟩ := valInt_exists_map_eq hD'nn
  have hP'Q : P' = (Matrix.of Q).map (map (valInt v).subtype) :=
    Matrix.ext fun i l => (hQ i l).symm
  have halg : algebraMap ℂ K = (valInt v).subtype.comp hv.constInt := RingHom.ext fun _ => rfl
  have hGQ : IsPolyEquivariant (Matrix.of Q) QD hv.constInt := by
    rw [← isPolyEquivariant_map_iff (valInt v).subtype Subtype.val_injective, hQD, ← hP'Q,
      ← halg]
    exact hG'
  have hres : hv.residue.comp hv.constInt = RingHom.id ℂ :=
    RingHom.ext fun c => hv.residue_constInt c
  have hGbar := hGQ.map hv.residue
  rw [hres] at hGbar
  -- the reductions are nonzero
  have hpos : ∀ f : MvPolynomial (J × ι × ι) (valInt v),
      gaussVal v (map (valInt v).subtype f) = 0 → map hv.residue f ≠ 0 := by
    intro f hf h0
    have := (hv.gaussFun_pos_iff f).mpr h0
    rw [← gaussVal_apply, hf] at this
    exact lt_irrefl _ this
  have hPbar : (Matrix.of Q).map (map hv.residue) ≠ 0 := by
    intro h0
    apply hpos (Q p₀.1 p₀.2) _ (congrFun (congrFun h0 p₀.1) p₀.2)
    rw [hQ, hP'v, add_comm, add_neg_cancel_of_ne_top hμtop]
  have hDbar : map hv.residue QD ≠ 0 := hpos QD (by rw [hQD, hD'v])
  have hdet := det_ne_zero_of_poly _ hPbar hDbar (fun u i l => by
    have := hGbar u i l
    rwa [unitMap_id] at this)
  -- the determinant has Gauss value zero after normalization
  have hdetQ : gaussVal v P'.det = 0 := by
    have h1 : P'.det = map (valInt v).subtype (Matrix.of Q).det := by
      rw [hP'Q, RingHom.map_det]
      rfl
    have h2 : ((Matrix.of Q).map (map hv.residue)).det = map hv.residue (Matrix.of Q).det := by
      rw [RingHom.map_det]
      rfl
    rw [h2] at hdet
    rw [h1]
    refine le_antisymm ?_ (gaussFun_map_nonneg _)
    rw [gaussVal_apply, ← not_lt]
    exact fun h => hdet ((hv.gaussFun_pos_iff _).mp h)
  rw [hP'def, Matrix.det_smul, AddValuation.map_mul, AddValuation.map_pow, gaussVal_C,
    AddValuation.map_inv, hμ] at hdetQ
  exact eq_nsmul_of_nsmul_neg_add hμtop _ hdetQ

/-- **Equivariant rational matrices.** Let `M(b)` be a nonzero `h × h` matrix of rational
functions in the entries of `b` with coefficients in `K`, such that simultaneous conjugation of all
arguments by any `g ∈ GL_h(ℂ)` conjugates the output by `g`. Then `ν det M = h · min_{i,j} ν M_{ij}`
for the Gauss valuation `ν`. -/
theorem gaussValFrac_det_of_equivariant (hv : ComplexResidue v)
    (M : Matrix ι ι (FractionRing (MvPolynomial (J × ι × ι) K))) (hM : M ≠ 0)
    (hG : ∀ u : (Matrix ι ι ℂ)ˣ, IsConjEquivariant (unitMap (algebraMap ℂ K) u) M) :
    gaussValFrac (J × ι × ι) v M.det = Fintype.card ι • Finset.univ.inf' Finset.univ_nonempty
      (fun p : ι × ι => gaussValFrac (J × ι × ι) v (M p.1 p.2)) := by
  classical
  obtain ⟨⟨D, hDmem⟩, hint⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (MvPolynomial (J × ι × ι) K)) (fun p : ι × ι => M p.1 p.2)
  choose P' hP' using fun p => RingHom.mem_rangeS.mp (hint p)
  obtain ⟨P, hPdef⟩ : ∃ P : Matrix ι ι (MvPolynomial (J × ι × ι) K),
    P = Matrix.of fun i l => P' (i, l) := ⟨_, rfl⟩
  have hinj := IsFractionRing.injective (MvPolynomial (J × ι × ι) K)
    (FractionRing (MvPolynomial (J × ι × ι) K))
  have hD : D ≠ 0 := nonZeroDivisors.ne_zero hDmem
  have hD' : algebraMap _ (FractionRing (MvPolynomial (J × ι × ι) K)) D ≠ 0 :=
    (map_ne_zero_iff _ hinj).mpr hD
  have hMP : M = polyDiv P D := by
    refine Matrix.ext fun i l => ?_
    rw [polyDiv, Matrix.of_apply, eq_div_iff hD', mul_comm, ← Algebra.smul_def, hPdef,
      Matrix.of_apply]
    exact (hP' (i, l)).symm
  subst hMP
  have hPeq : IsPolyEquivariant P D (algebraMap ℂ K) := fun u =>
    (isConjEquivariant_div_iff (unitMap (algebraMap ℂ K) u) P hD).mp (hG u)
  have hP0 : P ≠ 0 := by
    rintro rfl
    apply hM
    refine Matrix.ext fun i l => ?_
    simp [polyDiv]
  have hmain := gaussVal_det_of_polyEquivariant hv P hP0 hD hPeq
  have hent : ∀ i l, gaussValFrac (J × ι × ι) v (polyDiv P D i l) =
      gaussVal v (P i l) - gaussVal v D := by
    intro i l
    rw [polyDiv, Matrix.of_apply, AddValuation.map_div, gaussValFrac_algebraMap,
      gaussValFrac_algebraMap]
  have hdetM : (polyDiv P D).det =
      (algebraMap _ (FractionRing (MvPolynomial (J × ι × ι) K)) D)⁻¹ ^ Fintype.card ι *
        algebraMap _ _ P.det := by
    have h2 : polyDiv P D = (algebraMap _ (FractionRing (MvPolynomial (J × ι × ι) K)) D)⁻¹ •
        (algebraMap _ _).mapMatrix P := by
      refine Matrix.ext fun i l => ?_
      simp [polyDiv, div_eq_inv_mul]
    rw [h2, Matrix.det_smul, ← RingHom.map_det]
  obtain ⟨p₀, -, hp₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun p : ι × ι => gaussVal v (P p.1 p.2))
  have hinf : Finset.univ.inf' Finset.univ_nonempty
      (fun p : ι × ι => gaussValFrac (J × ι × ι) v (polyDiv P D p.1 p.2)) =
      gaussVal v (P p₀.1 p₀.2) - gaussVal v D := by
    refine le_antisymm ?_ ?_
    · rw [← hent]
      exact Finset.inf'_le (fun p : ι × ι => gaussValFrac (J × ι × ι) v (polyDiv P D p.1 p.2))
        (Finset.mem_univ p₀)
    · refine Finset.le_inf' _ _ fun p _ => ?_
      rw [hent, sub_eq_add_neg, sub_eq_add_neg]
      refine add_le_add ?_ le_rfl
      rw [← hp₀]
      exact Finset.inf'_le (fun p : ι × ι => gaussVal v (P p.1 p.2)) (Finset.mem_univ p)
  rw [hinf, hdetM, AddValuation.map_mul, AddValuation.map_pow, AddValuation.map_inv,
    gaussValFrac_algebraMap, gaussValFrac_algebraMap, hmain, hp₀, sub_eq_add_neg, nsmul_add,
    add_comm]

end

end Counting
