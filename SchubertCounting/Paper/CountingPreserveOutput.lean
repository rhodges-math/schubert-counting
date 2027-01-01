module

public import SchubertCounting.Paper.CountingPreserveRename
public import SchubertCounting.Paper.CountingVectorValuationOrder

/-! # Outputs, minimum entry orders and initial matrices

Facts about the output `f(S) = (Id ⊗ η_r) A(S)⁻¹ (Id ⊗ η_c)` of an evaluation used in the proof of
Proposition 7.48:

* `outMat_change`: changes of basis `P`, `Q` of the coefficients, together with
  `η_c ↦ P η_c` and `η_r ↦ η_r Q`, leave the output unchanged;
* `inverse_integral`: if a square `M` is integral with invertible reduction, then `M⁻¹` is
  integral and `\overline{M⁻¹} = (\overline M)⁻¹`;
* `outMat_scale`: multiplying the row by `π^j` and the column by `π^k` multiplies the output by
  `π^(j+k)`, since `π` is central;
* `minOrd_eq_of_scaled`, `scaled_of_minOrd`, `initMat_eq`: the minimum entry order `d` and the
  initial matrix `in_π(M) = \overline{π^(-d) M}`.
-/

@[expose] public section

namespace Counting.Preserve

open Matrix Module SkewFields FixedJoin

noncomputable section

variable {S : Type*} [DivisionRing S] {a p : ℕ}

section Repeat

variable {E : Type*} [DivisionRing E]

/-- A right basis change of the row: `(Id ⊗ u) (Id ⊗ Q) = Id ⊗ (u Q)`. -/
theorem repeatRow_vecMul (u : Fin a → E) (Q : Matrix (Fin a) (Fin a) E) :
    (repeatRow (Matrix.vecMul u Q) : Matrix (Fin p) (Fin a × Fin p) E) =
      repeatRow u * kronId Q := by
  refine Matrix.ext fun i ⟨l, j⟩ => ?_
  simp only [repeatRow, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, kronId_apply]
  by_cases hij : i = j
  · subst hij
    simp [Matrix.vecMul, dotProduct]
  · simp [hij]

/-- A left basis change of the column: `(Id ⊗ P) (Id ⊗ v) = Id ⊗ (P v)`. -/
theorem kronId_mul_repeatCol (P : Matrix (Fin a) (Fin a) E) (v : Fin a → E) :
    (kronId P * repeatCol v : Matrix (Fin a × Fin p) (Fin p) E) = repeatCol (P *ᵥ v) := by
  refine Matrix.ext fun ⟨k, i⟩ j => ?_
  simp only [repeatCol, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, kronId_apply]
  by_cases hij : i = j
  · subst hij
    simp [Matrix.mulVec, dotProduct]
  · simp [hij]

end Repeat

/-- Changes of basis leave the output unchanged: with `Ñ(S) = (Id ⊗ P) A(S) (Id ⊗ Q)`,
`η̃_c = P η_c` and `η̃_r = η_r Q`, the outputs of `Ñ` and `A` agree. -/
theorem outMat_change {X : Matrix (Fin a × Fin p) (Fin a × Fin p) (Laur S)} (hX : IsUnit X)
    {P Q : Matrix (Fin a) (Fin a) (Laur S)} (hP : IsUnit P) (hQ : IsUnit Q)
    (ηr ηc : Fin a → Laur S) :
    outMat (kronId P * X * kronId Q) (Matrix.vecMul ηr Q) (P *ᵥ ηc) = outMat X ηr ηc := by
  have hkP : IsUnit (kronId P : Matrix (Fin a × Fin p) (Fin a × Fin p) (Laur S)) := by
    obtain ⟨u, rfl⟩ := hP
    exact ⟨⟨kronId u.val, kronId (u⁻¹).val, by rw [← kronId_mul, u.mul_inv, kronId_one],
      by rw [← kronId_mul, u.inv_mul, kronId_one]⟩, rfl⟩
  have hkQ : IsUnit (kronId Q : Matrix (Fin a × Fin p) (Fin a × Fin p) (Laur S)) := by
    obtain ⟨u, rfl⟩ := hQ
    exact ⟨⟨kronId u.val, kronId (u⁻¹).val, by rw [← kronId_mul, u.mul_inv, kronId_one],
      by rw [← kronId_mul, u.inv_mul, kronId_one]⟩, rfl⟩
  obtain ⟨up, hup⟩ := hkP
  obtain ⟨uq, huq⟩ := hkQ
  obtain ⟨ux, rfl⟩ := hX
  rw [outMat, outMat, repeatRow_vecMul, ← kronId_mul_repeatCol, ← hup, ← huq]
  have hinv : Ring.inverse ((up : Matrix (Fin a × Fin p) (Fin a × Fin p) (Laur S)) * ux * uq) =
      ((uq⁻¹ * ux⁻¹ * up⁻¹ : (Matrix (Fin a × Fin p) (Fin a × Fin p) (Laur S))ˣ) :
        Matrix (Fin a × Fin p) (Fin a × Fin p) (Laur S)) := by
    rw [← Units.val_mul, ← Units.val_mul, Ring.inverse_unit, _root_.mul_inv_rev, _root_.mul_inv_rev,
      mul_assoc]
  rw [hinv, Ring.inverse_unit]
  simp only [Units.val_mul, Matrix.mul_assoc, Units.mul_inv_cancel_left]
  rw [← Matrix.mul_assoc (up⁻¹ : (Matrix (Fin a × Fin p) (Fin a × Fin p) (Laur S))ˣ).val,
    Units.inv_mul, Matrix.one_mul]

/-- If a square matrix `M` is integral with invertible reduction, then `M⁻¹` is integral and
`\overline{M⁻¹} = (\overline M)⁻¹`. -/
theorem inverse_integral {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι (Laur S)}
    (hM : IsIntMat M) (hr : IsUnit (redMat M)) :
    IsIntMat (Ring.inverse M) ∧ redMat (Ring.inverse M) = Ring.inverse (redMat M) := by
  obtain ⟨-, B, hB, hMB, hBM⟩ := isIntUnit_of_isUnit_redMat hM hr
  have hinv : Ring.inverse M = B := by
    rw [show M = ((⟨M, B, hMB, hBM⟩ : (Matrix ι ι (Laur S))ˣ) : Matrix ι ι (Laur S)) from rfl,
      Ring.inverse_unit]
    rfl
  refine ⟨hinv ▸ hB, ?_⟩
  have h1 : redMat M * redMat B = 1 := by
    rw [← redMat_mul hM hB, hMB]
    exact Matrix.ext fun i j => by
      by_cases hij : i = j <;> simp [redMat, Matrix.one_apply, hij, redL, coeffL_one, coeffL_zero]
  have h2 : redMat B * redMat M = 1 := mul_eq_one_comm_of_divisionRing h1
  rw [hinv, show redMat M = ((⟨redMat M, redMat B, h1, h2⟩ : (Matrix ι ι S)ˣ) : Matrix ι ι S)
    from rfl, Ring.inverse_unit]
  rfl

private theorem isIntMat_repeatRow {u : Fin a → Laur S} (hu : ∀ k, IsIntL (u k)) :
    IsIntMat (repeatRow u : Matrix (Fin p) (Fin a × Fin p) (Laur S)) := fun i j => by
  by_cases h : i = j.2
  · simpa [repeatRow, h] using hu j.1
  · simpa [repeatRow, h] using (isIntL_zero : IsIntL (0 : Laur S))

private theorem isIntMat_repeatCol {u : Fin a → Laur S} (hu : ∀ k, IsIntL (u k)) :
    IsIntMat (repeatCol u : Matrix (Fin a × Fin p) (Fin p) (Laur S)) := fun i j => by
  by_cases h : i.2 = j
  · simpa [repeatCol, h] using hu i.1
  · simpa [repeatCol, h] using (isIntL_zero : IsIntL (0 : Laur S))

private theorem redMat_repeatRow (u : Fin a → Laur S) :
    redMat (repeatRow u : Matrix (Fin p) (Fin a × Fin p) (Laur S)) = repeatRow (redL ∘ u) := by
  refine Matrix.ext fun i j => ?_
  by_cases h : i = j.2 <;> simp [redMat, repeatRow, h, redL, coeffL_zero]

private theorem redMat_repeatCol (u : Fin a → Laur S) :
    redMat (repeatCol u : Matrix (Fin a × Fin p) (Fin p) (Laur S)) = repeatCol (redL ∘ u) := by
  refine Matrix.ext fun i j => ?_
  by_cases h : i.2 = j <;> simp [redMat, repeatCol, h, redL, coeffL_zero]

private theorem repeatRow_scale (u : Fin a → Laur S) (j : ℤ) :
    (repeatRow (fun l => piPow j * u l) : Matrix (Fin p) (Fin a × Fin p) (Laur S)) =
      diagonal (fun _ => piPow j) * repeatRow u := by
  refine Matrix.ext fun i x => ?_
  rw [Matrix.diagonal_mul]
  by_cases h : i = x.2 <;> simp [repeatRow, h]

private theorem repeatCol_scale (u : Fin a → Laur S) (k : ℤ) :
    (repeatCol (fun l => piPow k * u l) : Matrix (Fin a × Fin p) (Fin p) (Laur S)) =
      repeatCol u * diagonal (fun _ => piPow k) := by
  refine Matrix.ext fun x i => ?_
  rw [Matrix.mul_diagonal]
  by_cases h : x.2 = i <;> simp [repeatCol, h, piPow_comm]

/-- Multiplying the row by `π^j` and the column by `π^k` multiplies the output by `π^(j+k)`. -/
theorem outMat_scale (X : Matrix (Fin a × Fin p) (Fin a × Fin p) (Laur S)) (ηr ηc : Fin a → Laur S)
    (j k : ℤ) :
    outMat X (fun l => piPow j * ηr l) (fun l => piPow k * ηc l) =
      (piPow (j + k) : Laur S) • outMat X ηr ηc := by
  rw [outMat, outMat, repeatRow_scale, repeatCol_scale]
  set Xi : Matrix (Fin a × Fin p) (Fin a × Fin p) (Laur S) := Ring.inverse X
  set rR : Matrix (Fin p) (Fin a × Fin p) (Laur S) := repeatRow ηr
  set rC : Matrix (Fin a × Fin p) (Fin p) (Laur S) := repeatCol ηc
  set Dj : Matrix (Fin p) (Fin p) (Laur S) := diagonal fun _ => piPow j
  set Dk : Matrix (Fin p) (Fin p) (Laur S) := diagonal fun _ => piPow k
  have e1 : Dj * rR * Xi * (rC * Dk) = Dj * ((rR * Xi * rC) * Dk) := by
    simp only [Matrix.mul_assoc]
  rw [e1]
  generalize rR * Xi * rC = N
  simp only [Dj, Dk]
  refine Matrix.ext fun x y => ?_
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, ← piPow_comm k,
    ← mul_assoc, piPow_mul]

/-- Ring homomorphisms of coefficients commute with outputs of invertible evaluations. -/
theorem outMat_map {S' : Type*} [DivisionRing S'] (ψ : S →+* S')
    {X : Matrix (Fin a × Fin p) (Fin a × Fin p) (Laur S)} (hX : IsUnit X) (ηr ηc : Fin a → Laur S) :
    (outMat X ηr ηc).map (mapL ψ) = outMat (X.map (mapL ψ)) (mapL ψ ∘ ηr) (mapL ψ ∘ ηc) := by
  obtain ⟨u, rfl⟩ := hX
  have hu : (u : Matrix (Fin a × Fin p) (Fin a × Fin p) (Laur S)).map (mapL ψ) =
      ((Units.map (mapL ψ).mapMatrix.toMonoidHom u :
        (Matrix (Fin a × Fin p) (Fin a × Fin p) (Laur S'))ˣ) :
          Matrix (Fin a × Fin p) (Fin a × Fin p) (Laur S')) := rfl
  rw [outMat, outMat, Matrix.map_mul, Matrix.map_mul, hu, Ring.inverse_unit, Ring.inverse_unit,
    ← map_inv]
  congr 2
  · refine Matrix.ext fun i j => ?_
    by_cases h : i = j.2 <;> simp [repeatRow, h]
  · refine Matrix.ext fun i j => ?_
    by_cases h : i.2 = j <;> simp [repeatCol, h]

section Orders

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private theorem le_ordL {x : Laur S} {c : ℤ} (h : ∀ j < c, coeffL x j = 0) :
    (c : WithTop ℤ) ≤ ordL x := by
  by_cases hx : x = 0
  · simp [hx, ordL]
  rw [ordL_of_ne hx, WithTop.coe_le_coe]
  by_contra hlt
  exact coeffL_ordZ hx (h _ (by omega))

private theorem ordL_le {x : Laur S} {c : ℤ} (h : coeffL x c ≠ 0) : ordL x ≤ (c : WithTop ℤ) := by
  have hx : x ≠ 0 := fun h0 => h (by rw [h0, coeffL_zero])
  rw [ordL_of_ne hx, WithTop.coe_le_coe]
  by_contra hlt
  exact h (coeffL_lt_ordZ (by omega))

/-- If `π^(-d) M` is integral with nonzero reduction, then `M` has minimum entry order `d`. -/
theorem minOrd_eq_of_scaled {M : Matrix ι κ (Laur S)} {d : ℤ}
    (h1 : IsIntMat ((piPow (-d) : Laur S) • M))
    (h2 : redMat ((piPow (-d) : Laur S) • M) ≠ 0) : minOrd M = d := by
  have hc (x : ι) (y : κ) (j : ℤ) :
      coeffL (M x y) j = coeffL (((piPow (-d) : Laur S) • M) x y) (j - d) := by
    rw [Matrix.smul_apply, smul_eq_mul, coeffL_piPow_mul, sub_neg_eq_add, sub_add_cancel]
  obtain ⟨x, y, hxy⟩ : ∃ x y, redMat ((piPow (-d) : Laur S) • M) x y ≠ 0 := by
    by_contra hn
    push Not at hn
    exact h2 (Matrix.ext hn)
  apply le_antisymm
  · refine (Finset.inf_le (Finset.mem_univ (x, y))).trans (ordL_le ?_)
    rwa [hc, sub_self]
  · refine Finset.le_inf fun z _ => le_ordL fun j hj => ?_
    rw [hc]
    exact h1 z.1 z.2 _ (by omega)

/-- Conversely, a finite minimum entry order `d` makes `π^(-d) M` integral with nonzero
reduction. -/
theorem scaled_of_minOrd {M : Matrix ι κ (Laur S)} {d : ℤ} (h : minOrd M = d) :
    IsIntMat ((piPow (-d) : Laur S) • M) ∧ redMat ((piPow (-d) : Laur S) • M) ≠ 0 := by
  have hc (x : ι) (y : κ) (j : ℤ) :
      coeffL (((piPow (-d) : Laur S) • M) x y) j = coeffL (M x y) (j + d) := by
    rw [Matrix.smul_apply, smul_eq_mul, coeffL_piPow_mul, sub_neg_eq_add]
  have hne : (Finset.univ : Finset (ι × κ)).Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty] at he
    rw [minOrd, he, Finset.inf_empty] at h
    exact WithTop.top_ne_coe h
  obtain ⟨z, -, hz⟩ := Finset.exists_mem_eq_inf _ hne fun z : ι × κ => ordL (M z.1 z.2)
  rw [← minOrd, h] at hz
  have hz0 : M z.1 z.2 ≠ 0 := fun h0 => by simp [h0, ordL] at hz
  rw [ordL_of_ne hz0, WithTop.coe_eq_coe] at hz
  refine ⟨fun x y j hj => ?_, fun h0 => ?_⟩
  · rw [hc]
    have hle : minOrd M ≤ ordL (M x y) := Finset.inf_le (f := fun z : ι × κ => ordL (M z.1 z.2))
      (Finset.mem_univ (x, y))
    rw [h] at hle
    by_cases h0 : M x y = 0
    · rw [h0, coeffL_zero]
    rw [ordL_of_ne h0, WithTop.coe_le_coe] at hle
    exact coeffL_lt_ordZ (by omega)
  · have := congrFun (congrFun h0 z.1) z.2
    change coeffL (((piPow (-d) : Laur S) • M) z.1 z.2) 0 = 0 at this
    rw [hc, zero_add, hz] at this
    exact coeffL_ordZ hz0 this

/-- The initial matrix at minimum entry order `d` is the reduction of `π^(-d) M`. -/
theorem initMat_eq {M : Matrix ι κ (Laur S)} {d : ℤ} (h : minOrd M = d) :
    initMat M = redMat ((piPow (-d) : Laur S) • M) := by
  refine Matrix.ext fun x y => ?_
  change coeffL (M x y) (WithTop.untopD 0 (minOrd M)) = coeffL (piPow (-d) * M x y) 0
  rw [h, WithTop.untopD_coe, coeffL_piPow_mul, zero_sub, neg_neg]

/-- The zero matrix has minimum entry order `+∞`. -/
theorem minOrd_zero : minOrd (0 : Matrix ι κ (Laur S)) = ⊤ := by
  simp [minOrd, ordL]

/-- A nonzero matrix has finite minimum entry order. -/
theorem minOrd_ne_top {M : Matrix ι κ (Laur S)} (hM : M ≠ 0) : minOrd M ≠ ⊤ := by
  intro h
  apply hM
  refine Matrix.ext fun x y => ?_
  have hle : minOrd M ≤ ordL (M x y) := Finset.inf_le (f := fun z : ι × κ => ordL (M z.1 z.2))
    (Finset.mem_univ (x, y))
  rw [h, top_le_iff] at hle
  by_contra h0
  rw [ordL_of_ne h0] at hle
  exact WithTop.coe_ne_top hle

omit [Fintype ι] [Fintype κ] in
/-- A matrix all of whose `π`-power multiples are integral is zero. -/
theorem eq_zero_of_scaled {M : Matrix ι κ (Laur S)}
    (h : ∀ k : ℤ, IsIntMat ((piPow k : Laur S) • M)) :
    M = 0 := by
  refine Matrix.ext fun x y => laur_ext fun j => ?_
  have h1 := h (-j - 1) x y (-1) (by omega)
  rw [Matrix.smul_apply, smul_eq_mul, coeffL_piPow_mul] at h1
  rw [Matrix.zero_apply, coeffL_zero, ← h1]
  congr 1
  omega

/-- The minimum entry order is unchanged by an injective map of coefficients. -/
theorem minOrd_map {S' : Type*} [DivisionRing S'] (ψ : S →+* S') (M : Matrix ι κ (Laur S)) :
    minOrd (M.map (mapL ψ)) = minOrd M := by
  simp only [minOrd, Matrix.map_apply, VectorValuation.ordL_mapL]

end Orders

end

end Counting.Preserve
