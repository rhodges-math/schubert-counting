module

public import SchubertCounting.Paper.CountingDifferentialKForm

/-!
# Invertibility of `D`, `R_g` and `𝒦`

All maps are square of order `N h²`: the lower block matrices are coordinatized by the lower
positions `LowerIdx n` (`lowerEmb`), and the covectors modulo strictly lower ones by the upper
positions (`upperEmb`). When `Q` has as many entries as there are lower positions, the
first identity `D R_g D* = 𝒦` with `𝒦` invertible makes `D` bijective on lower matrices
(`IsDiff.existsUnique_lower`), `R_g` onto (`IsDiff.exists_targetForm_eq`) with kernel the strictly
lower covectors (`IsDiff.strictLower_of_targetForm`).
-/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals BruhatIntervals.TypeA

variable {R : Type*} [CommRing R] {n h : ℕ} {a a' z : Equiv.Perm (Fin n)}

/-- The lower positions `j ≤ i` of an `n × n` block matrix. -/
abbrev LowerIdx (n : ℕ) := {p : Fin n × Fin n // p.2 ≤ p.1}

/-- There are `n (n + 1) / 2` lower positions. -/
theorem card_lowerIdx (n : ℕ) : Fintype.card (LowerIdx n) = n * (n + 1) / 2 := by
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  have e : ∀ i : Fin n, (∑ j : Fin n, if j ≤ i then 1 else 0) = i.val + 1 := fun i => by
    rw [← Finset.card_filter, show (Finset.univ.filter fun j : Fin n => j ≤ i) = Finset.Iic i by
      ext; simp, Fin.card_Iic]
  rw [Finset.sum_congr rfl fun i _ => e i, Fin.sum_univ_eq_sum_range (fun k => k + 1) n]
  have g := Finset.sum_range_id_mul_two (n + 1)
  rw [Finset.sum_range_succ', add_zero, Nat.add_sub_cancel] at g
  exact (Nat.div_eq_of_eq_mul_left (by norm_num) (by rw [g, mul_comm])).symm

/-- The lower block matrix with entries `f` at the lower positions. -/
def lowerEmb (n h : ℕ) (R : Type*) [CommRing R] :
    (LowerIdx n → Matrix (Fin h) (Fin h) R) →ₗ[R] Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)
    where
  toFun f := Matrix.of fun i j => if hj : j ≤ i then f ⟨(i, j), hj⟩ else 0
  map_add' f g := by
    ext i j : 1; simp only [Matrix.of_apply, Matrix.add_apply, Pi.add_apply]; split_ifs <;> simp
  map_smul' t f := by
    ext i j : 1; simp only [Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

/-- The block matrix with entries `f (j, i)` at the upper positions `i ≤ j`. -/
def upperEmb (n h : ℕ) (R : Type*) [CommRing R] :
    (LowerIdx n → Matrix (Fin h) (Fin h) R) →ₗ[R] Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)
    where
  toFun f := Matrix.of fun i j => if hi : i ≤ j then f ⟨(j, i), hi⟩ else 0
  map_add' f g := by
    ext i j : 1; simp only [Matrix.of_apply, Matrix.add_apply, Pi.add_apply]; split_ifs <;> simp
  map_smul' t f := by
    ext i j : 1; simp only [Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

/-- The entries of a block matrix at the lower positions. -/
def lowerRes (M : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)) :
    LowerIdx n → Matrix (Fin h) (Fin h) R :=
  fun p => M p.1.1 p.1.2

/-- `lowerEmb` takes values in lower matrices. -/
theorem isLowerTri_lowerEmb (f : LowerIdx n → Matrix (Fin h) (Fin h) R) :
    IsLowerTri (lowerEmb n h R f) := fun i j hij => by
  simp [lowerEmb, not_le.mpr hij]

/-- A lower matrix is the `lowerEmb` of its lower entries. -/
theorem lowerEmb_lowerRes {M : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)}
    (hM : IsLowerTri M) : lowerEmb n h R (lowerRes M) = M := by
  ext i j : 1
  simp only [lowerEmb, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, lowerRes]
  split_ifs with hj
  · rfl
  · exact (hM i j (not_le.mp hj)).symm

/-- `lowerRes` inverts `lowerEmb`. -/
theorem lowerRes_lowerEmb (f : LowerIdx n → Matrix (Fin h) (Fin h) R) :
    lowerRes (lowerEmb n h R f) = f := funext fun p => by
  simp [lowerRes, lowerEmb, p.2]

/-- Every covector is an `upperEmb` up to a strictly lower covector. -/
theorem strictLower_sub_upperEmb (η : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)) :
    IsStrictLowerTri (η - upperEmb n h R fun p => η p.1.2 p.1.1) := fun i j hij => by
  simp [upperEmb, hij]

/-- `R_g` is linear. -/
theorem targetForm_smul (T η : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)) (t : R) :
    targetForm T (t • η) = t • targetForm T η := by
  have hGe : ∀ M : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R),
      projGe (t • M) = t • projGe M := fun M => by
    ext i j : 1; simp only [projGe_apply, Matrix.smul_apply]; split_ifs <;> simp
  have hGt : ∀ M : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R),
      projGt (t • M) = t • projGt M := fun M => by
    ext i j : 1; simp only [projGt_apply, Matrix.smul_apply]; split_ifs <;> simp
  simp only [targetForm, Matrix.mul_smul, Matrix.smul_mul, hGe, hGt, smul_sub]

/-- The block trace of a strictly lower covector against a lower matrix vanishes. -/
theorem btr_strictLower_mul {η M : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)}
    (hη : IsStrictLowerTri η) (hM : IsLowerTri M) : btr (η * M) = 0 := by
  rw [btr_mul]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ => ?_
  rcases le_or_gt i k with hik | hik
  · rw [hη i k hik, Matrix.zero_mul, Matrix.trace_zero]
  · rw [hM k i hik, Matrix.mul_zero, Matrix.trace_zero]

/-- `R_g` on the upper coordinates, read at the lower positions. -/
def targetLin (K : Type*) [Field K] (T : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K)) :
    (LowerIdx n → Matrix (Fin h) (Fin h) K) →ₗ[K] (LowerIdx n → Matrix (Fin h) (Fin h) K) where
  toFun f := lowerRes (targetForm T (upperEmb n h K f))
  map_add' f g := by
    rw [map_add, targetForm_add]; funext q; simp [lowerRes]
  map_smul' t f := by
    rw [map_smul, targetForm_smul]; funext q; simp [lowerRes]

namespace IsDiff

variable {K : Type*} [Field K] {p : ChartPoint K n h a a' z}
  {D : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K) →
    Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) K}

/-- `D 0 = 0`. -/
theorem apply_zero (hD : IsDiff p D) : D 0 = 0 :=
  hD.unique _ (hD.tangent 0 fun _ _ _ => rfl)

/-- `D` on the coordinates of lower matrices, as a linear map. -/
def dLin (hD : IsDiff p D) :
    (LowerIdx n → Matrix (Fin h) (Fin h) K) →ₗ[K] (Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) K)
    where
  toFun f := D (lowerEmb n h K f)
  map_add' f g := by
    have e := hD.lincomb 1 (isLowerTri_lowerEmb f) (isLowerTri_lowerEmb g)
    rw [one_smul] at e
    rw [map_add, e]; funext i; simp
  map_smul' t f := by
    have e := hD.lincomb t (isLowerTri_lowerEmb f)
      (fun _ _ _ => rfl : IsLowerTri (0 : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K)))
    rw [add_zero, hD.apply_zero] at e
    rw [map_smul, e]; funext i; simp

/-- With `D R_g D* = 𝒦`: `D (R_g η) = 𝒦 ψ` for a representative `η` of `D* ψ`. -/
theorem apply_targetForm (hD : IsDiff p D)
    (hK : ∀ φ ψ, hD.form φ ψ = lpair φ (kForm p.rows ψ))
    {ψ : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) K}
    {η : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K)} (hη : RepresentsAdj D η ψ) :
    D (targetForm p.T η) = kForm p.rows ψ := by
  refine lpair_ext fun w => ?_
  obtain ⟨ηw, hw⟩ := hD.exists_rep w
  rw [← hw _ (isLowerTri_targetForm p.lower η), hD.form_eq hw hη, hK]

/-- With `D R_g D* = 𝒦`, `D` is onto. -/
theorem dLin_surjective (hD : IsDiff p D)
    (hK : ∀ φ ψ, hD.form φ ψ = lpair φ (kForm p.rows ψ)) : Function.Surjective hD.dLin := by
  intro g
  obtain ⟨ψ, hψ⟩ := (kForm_bijective p.rows).2 g
  obtain ⟨η, hη⟩ := hD.exists_rep ψ
  refine ⟨lowerRes (targetForm p.T η), ?_⟩
  change D (lowerEmb n h K (lowerRes _)) = g
  rw [lowerEmb_lowerRes (isLowerTri_targetForm p.lower η), ← hψ]
  exact hD.apply_targetForm hK hη

/-- With `D R_g D* = 𝒦` and as many entries in `Q` as lower positions, `D` is injective. -/
theorem dLin_injective (hD : IsDiff p D)
    (hK : ∀ φ ψ, hD.form φ ψ = lpair φ (kForm p.rows ψ))
    (hlen : n * (n + 1) / 2 = outLen n a a' z) : Function.Injective hD.dLin := by
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).2 (hD.dLin_surjective hK)
  simp only [Module.finrank_pi_fintype, Module.finrank_matrix, Module.finrank_self,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_fin, card_lowerIdx, hlen]

/-- **`D` is bijective** on lower matrices. -/
theorem existsUnique_lower (hD : IsDiff p D)
    (hK : ∀ φ ψ, hD.form φ ψ = lpair φ (kForm p.rows ψ))
    (hlen : n * (n + 1) / 2 = outLen n a a' z)
    (g : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) K) :
    ∃! δT, IsLowerTri δT ∧ D δT = g := by
  obtain ⟨f, hf⟩ := hD.dLin_surjective hK g
  refine ⟨lowerEmb n h K f, ⟨isLowerTri_lowerEmb f, hf⟩, fun δT ⟨hl, he⟩ => ?_⟩
  have e : lowerRes δT = f := hD.dLin_injective hK hlen (by
    change D (lowerEmb n h K (lowerRes δT)) = D (lowerEmb n h K f)
    rw [lowerEmb_lowerRes hl, he]; exact hf.symm)
  rw [← e, lowerEmb_lowerRes hl]

/-- **`R_g` is onto** the lower matrices. -/
theorem exists_targetForm_eq (hD : IsDiff p D)
    (hK : ∀ φ ψ, hD.form φ ψ = lpair φ (kForm p.rows ψ))
    (hlen : n * (n + 1) / 2 = outLen n a a' z)
    {w : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K)} (hw : IsLowerTri w) :
    ∃ η, targetForm p.T η = w := by
  obtain ⟨ψ, hψ⟩ := (kForm_bijective p.rows).2 (D w)
  obtain ⟨η, hη⟩ := hD.exists_rep ψ
  refine ⟨η, ?_⟩
  have e : lowerRes (targetForm p.T η) = lowerRes w := hD.dLin_injective hK hlen (by
    change D (lowerEmb n h K (lowerRes _)) = D (lowerEmb n h K (lowerRes w))
    rw [lowerEmb_lowerRes (isLowerTri_targetForm p.lower η), lowerEmb_lowerRes hw,
      hD.apply_targetForm hK hη, hψ])
  rw [← lowerEmb_lowerRes (isLowerTri_targetForm p.lower η), e, lowerEmb_lowerRes hw]

/-- **The kernel of `R_g`** consists of the strictly lower covectors. -/
theorem strictLower_of_targetForm (hD : IsDiff p D)
    (hK : ∀ φ ψ, hD.form φ ψ = lpair φ (kForm p.rows ψ))
    (hlen : n * (n + 1) / 2 = outLen n a a' z)
    {η : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K)} (hη : targetForm p.T η = 0) :
    IsStrictLowerTri η := by
  have hup : ∀ η' : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K),
      targetForm p.T (upperEmb n h K fun q => η' q.1.2 q.1.1) = targetForm p.T η' := fun η' => by
    have e := targetForm_add p.T (upperEmb n h K fun q => η' q.1.2 q.1.1)
      (η' - upperEmb n h K fun q => η' q.1.2 q.1.1)
    rw [add_sub_cancel, targetForm_of_isStrictLowerTri p.lower (strictLower_sub_upperEmb η'),
      add_zero] at e
    exact e.symm
  have surj : Function.Surjective (targetLin K p.T) := fun g => by
    obtain ⟨η', hη'⟩ := hD.exists_targetForm_eq hK hlen (isLowerTri_lowerEmb g)
    refine ⟨fun q => η' q.1.2 q.1.1, ?_⟩
    change lowerRes (targetForm p.T (upperEmb n h K _)) = g
    rw [hup, hη', lowerRes_lowerEmb]
  have hf : (fun q : LowerIdx n => η q.1.2 q.1.1) = 0 :=
    LinearMap.injective_iff_surjective.2 surj (by
      change lowerRes (targetForm p.T (upperEmb n h K _)) =
        lowerRes (targetForm p.T (upperEmb n h K 0))
      rw [hup, hη, map_zero, targetForm_of_isStrictLowerTri p.lower
        (fun _ _ _ => rfl :
          IsStrictLowerTri (0 : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K)))])
  have hs := strictLower_sub_upperEmb η
  rwa [hf, map_zero, sub_zero] at hs

end IsDiff

end Counting
