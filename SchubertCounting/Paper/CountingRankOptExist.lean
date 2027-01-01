module

public import SchubertCounting.Paper.CountingRankOptBound

/-!
# Existence of the maximum in the optimum formula

Feasible pairs exist: take the standard variable lattice and a sufficiently large row lattice
of the form `π^{-j} 𝒪^s`. An invertible substitution gives a finite upper bound in the volume bound
`h (vol R - vol V) ≤ orddet H(Y)`. The differences are integers, so a maximum is attained.
Multiplying both members of a maximizing pair by the same sufficiently negative power of `π` makes
the row lattice contain the initial columns without changing the difference.

* `exists_int_scale_mat`: some `π^j M` is integral;
* `exists_isMaxValue`: **the maximum `d` of `vol R - vol V` exists** when a full substitution
  exists;
* `IsMaximizing.scale`, `exists_maximizing_sigma`: a maximizing pair with `Σ𝒪^s ⊆ R`.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

section Scale

variable {D : Type*} [DivisionRing D]

/-- If `π^j x` is integral, so is `π^{j'} x` for `j' ≥ j`. -/
theorem isIntL_piPow_mul_mono {x : Laur D} {j j' : ℤ} (h : IsIntL (piPow j * x)) (hj : j ≤ j') :
    IsIntL (piPow j' * x) := by
  have : (piPow j' : Laur D) * x = piPow (j' - j) * (piPow j * x) := by
    rw [← mul_assoc, piPow_mul, sub_add_cancel]
  rw [this]
  exact isIntL_mul (isIntL_piPow (by omega)) h

/-- `π^{-ord x} x` is integral. -/
theorem isIntL_piPow_neg_ordZ (x : Laur D) : IsIntL (piPow (-ordZ x) * x) := fun a ha => by
  rw [coeffL_piPow_mul]
  exact coeffL_lt_ordZ (by omega)

/-- **Some `π^j M` is integral.** -/
theorem exists_int_scale_mat {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n (Laur D)) :
    ∃ j : ℤ, ∀ i l, IsIntL (piPow j * M i l) := by
  refine ⟨∑ i, ∑ l, |ordZ (M i l)|, fun i l => isIntL_piPow_mul_mono
    (isIntL_piPow_neg_ordZ (M i l)) ?_⟩
  have h1 := Finset.single_le_sum (f := fun l => |ordZ (M i l)|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ l)
  have h2 := Finset.single_le_sum (f := fun i => ∑ l, |ordZ (M i l)|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have h3 := neg_abs_le (ordZ (M i l))
  linarith

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- Scalar powers of `π` pass through matrices. -/
theorem mulVec_piPow_mul {m : Type*} (M : Matrix m n (Laur D)) (j : ℤ) (u : n → Laur D) :
    M *ᵥ (fun i => piPow j * u i) = fun i => piPow j * (M *ᵥ u) i := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← mul_assoc, ← piPow_comm, mul_assoc]

omit [DecidableEq n] in
/-- If `π^j M` is integral, `π^j M v` is integral for integral `v`. -/
theorem isIntL_piPow_mulVec {m : Type*} {M : Matrix m n (Laur D)} {j : ℤ}
    (hM : ∀ i l, IsIntL (piPow j * M i l)) {v : n → Laur D} (hv : ∀ i, IsIntL (v i)) (i : m) :
    IsIntL (piPow j * (M *ᵥ v) i) := by
  have : piPow j * (M *ᵥ v) i = ((fun i l => piPow j * M i l : Matrix m n (Laur D)) *ᵥ v) i := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  rw [this]
  exact isIntL_mulVec (fun i l => hM i l) hv i

/-- `(π^c I) x` lies in `latOf (π^c G)` when `x ∈ latOf G`. -/
theorem scalar_mem_latOf {c : ℤ} {G : Matrix n n (Laur D)} {y : n → Laur D}
    (hy : y ∈ latOf G) :
    diagonal (fun _ => piPow c) *ᵥ y ∈ latOf (diagonal (fun _ => piPow c) * G) := by
  obtain ⟨w, hw, rfl⟩ := hy
  exact ⟨w, hw, by rw [Matrix.mulVec_mulVec]⟩

end Scale

namespace OptData

variable {k : Type} [Field k] {r s : ℕ} {F : Type} [Fintype F] (P : OptData k r s F)

/-- **Feasible pairs exist**: the standard lattice and `π^{-j} 𝒪^s` for large `j`. -/
theorem exists_maximizing : ∃ d V R, P.IsMaximizing d V R := by
  have hj : ∀ f, ∃ j : ℤ, ∀ i l, IsIntL (piPow j * P.rawMat k f i l) :=
    fun f => exists_int_scale_mat _
  choose j hj using hj
  let J : ℤ := ∑ f, |j f|
  have hJ : ∀ f i l, IsIntL (piPow J * P.rawMat k f i l) := fun f i l =>
    isIntL_piPow_mul_mono (hj f i l) (by
      have := Finset.single_le_sum (f := fun f => |j f|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ f)
      have := le_abs_self (j f)
      linarith)
  let GR : Matrix (Fin s) (Fin s) (Laur (SkewD k r)) := diagonal (fun _ => piPow (-J)) * 1
  have hGR : IsOrdDet GR (0 + Fintype.card (Fin s) * -J) := isIntUnit_one.isOrdDet.scale (-J)
  refine ⟨_, latOf 1, latOf GR, ⟨⟨⟨1, isUnit_one, rfl⟩, ⟨GR, hGR.isUnit, rfl⟩, ?_⟩,
    0, _, ⟨1, isUnit_one, rfl, isIntUnit_one.isOrdDet⟩, ⟨GR, hGR.isUnit, rfl, hGR⟩, rfl⟩⟩
  rintro f _ ⟨v, hv, rfl⟩
  refine ⟨fun i => piPow J * (P.rawMat k f *ᵥ v) i, fun i => ?_, ?_⟩
  · exact isIntL_piPow_mulVec (hJ f) hv i
  · funext i
    simp only [GR, Matrix.mul_one, mulVec_diagonal, Matrix.one_mulVec]
    rw [← mul_assoc, piPow_mul, neg_add_cancel, piPow_zero, one_mul]

/-- An invertible second pencil over a field extension bounds all feasible volumes and yields a
maximum of `vol R - vol V`. -/
theorem exists_isMaxValue_of_subst {K : Type} [Field K] [Algebra k K] {h : ℕ}
    (Y : F → Matrix (Fin h) (Fin h) K) (hh : 0 < h) (hY : IsUnit (P.secondPencil K Y)) :
    ∃ d, P.IsMaxValue d := by
  classical
  obtain ⟨e, he⟩ := exists_isOrdDet hY
  have hbdd : ∃ b : ℤ, ∀ z, (∃ V R, P.IsMaximizing z V R) → z ≤ b := by
    refine ⟨|e|, fun z ⟨V, R, hVR, vV, vR, hV, hR, hz⟩ => ?_⟩
    have hb := volume_bound P hVR hV hR Y he
    rw [hz] at hb
    have h1 : (1 : ℤ) ≤ h := by exact_mod_cast hh
    have h2 := le_abs_self e
    by_cases hz0 : z ≤ 0
    · linarith [abs_nonneg e]
    · nlinarith
  obtain ⟨d, hd, hmax⟩ := Int.exists_greatest_of_bdd hbdd P.exists_maximizing
  refine ⟨d, fun V R vV vR hVR hV hR => hmax _ ⟨V, R, hVR, vV, vR, hV, hR, rfl⟩, hd⟩

/-- The maximum of `vol R - vol V` exists when a full substitution exists. -/
theorem exists_isMaxValue (hP : P.HasFull) : ∃ d, P.IsMaxValue d := by
  obtain ⟨h, K, _, _, _, Y, hh, hY⟩ := hP
  exact P.exists_isMaxValue_of_subst Y hh hY

omit [Fintype F] in
/-- **Scaling a maximizing pair** by `π^c` keeps it maximizing. -/
theorem IsMaximizing.scale {d : ℤ} {V R : Set (Fin s → Laur (SkewD k r))}
    {GV GR : Matrix (Fin s) (Fin s) (Laur (SkewD k r))} (hd : P.IsMaximizing d V R)
    (hV : latOf GV = V) (hR : latOf GR = R) (c : ℤ) :
    P.IsMaximizing d (latOf (diagonal (fun _ => piPow c) * GV))
      (latOf (diagonal (fun _ => piPow c) * GR)) := by
  obtain ⟨hf, vV, vR, hVv, hRv, rfl⟩ := hd
  have h1 := (hVv.isOrdDet_of_latOf hV).scale c
  have h2 := (hRv.isOrdDet_of_latOf hR).scale c
  refine ⟨⟨⟨_, h1.isUnit, rfl⟩, ⟨_, h2.isUnit, rfl⟩, ?_⟩, _, _, ⟨_, h1.isUnit, rfl, h1⟩,
    ⟨_, h2.isUnit, rfl, h2⟩, by ring⟩
  rintro f _ ⟨v, hv, rfl⟩
  have hy : GV *ᵥ v ∈ V := hV ▸ ⟨v, hv, rfl⟩
  have hA := hf.2.2 f _ hy
  rw [← hR] at hA
  rw [← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec (M := P.rawMat k f), ← piPow_scalar_comm,
    ← Matrix.mulVec_mulVec]
  exact scalar_mem_latOf hA

omit [Fintype F] in
/-- **A maximizing pair with `Σ𝒪^s ⊆ R`.** -/
theorem exists_maximizing_sigma {d : ℤ} {V R : Set (Fin s → Laur (SkewD k r))}
    (hd : P.IsMaximizing d V R) : ∃ V R, P.IsMaximizing d V R ∧ latOf P.sigmaMat ⊆ R := by
  obtain ⟨GV, -, hV, -⟩ := id hd.2.choose_spec.choose_spec.1
  obtain ⟨GR, hGR, hR, -⟩ := id hd.2.choose_spec.choose_spec.2.1
  obtain ⟨GRi, hRi⟩ := hGR.exists_left_inv
  have hRi' : GR * GRi = 1 := mul_eq_one_comm_of_divisionRing hRi
  obtain ⟨j, hj⟩ := exists_int_scale_mat (GRi * P.sigmaMat)
  refine ⟨_, _, IsMaximizing.scale P hd hV hR (-j), ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  refine ⟨fun i => piPow j * ((GRi * P.sigmaMat) *ᵥ v) i, isIntL_piPow_mulVec hj hv, ?_⟩
  rw [← Matrix.mulVec_mulVec, mulVec_piPow_mul, Matrix.mulVec_mulVec (M := GR),
    ← Matrix.mul_assoc, hRi', Matrix.one_mul]
  funext i
  rw [mulVec_diagonal, ← mul_assoc, piPow_mul, neg_add_cancel, piPow_zero, one_mul]

end OptData

end Counting
