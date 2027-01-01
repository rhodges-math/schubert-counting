module

public import SchubertCounting.Paper.CountingRankDigitDeg
public import SchubertCounting.Paper.CountingRankDigitSigned
public import SchubertCounting.Paper.CountingLatticeFinite

/-!
# Signed squares as computations, and their generic values (for the weight-change bounds)

A signed square (`signedPencilL`) is a matrix of computations in the letters (`pencilExpr`): the
letter `U_i^{-1}` is the inverse gate applied to `U_i`. Its value at costs `a` in `𝔻((π))` is the
signed square itself (`eval_pencilExpr_L`). Its value at the generic matrices of size `ℓ` and
costs `a` (the letters `π^{a_i} U_i`) is the image under `wtLift`
(`X_{i,p,q} ↦ π^{a_i} X_{i,p,q}`) of its value `wVal` at the generic matrices over `F_ℓ` without `π`
(`eval_pencilExpr_gen`).
-/

@[expose] public section

namespace Counting

namespace CostChange

open SkewFields Matrix MvPolynomial

section Expr

variable {k : Type*} [Field k] {r : ℕ}

/-- The sum of a list of computations. -/
def exprSum {ι : Type*} : List (RatExpr k ι) → RatExpr k ι
  | [] => .const 0
  | e :: l => .add e (exprSum l)

/-- The signed letters as computations: `(i, true) ↦ U_i` and `(i, false) ↦ U_i⁻¹`. -/
def sgnExpr : Fin r × Bool → RatExpr k (Option (Fin r))
  | (i, true) => .letter (some i)
  | (i, false) => .inv (.letter (some i))

/-- The entries of a signed square as computations. -/
noncomputable def pencilExpr {m n : Type*} (B : Option (Fin r × Bool) → Matrix m n k) :
    Matrix m n (RatExpr k (Option (Fin r))) :=
  fun x y => .add (.const (B none x y)) (exprSum ((Finset.univ : Finset (Fin r × Bool)).toList.map
    fun j => .mul (.const (B (some j) x y)) (sgnExpr j)))

variable {R : Type*} [Ring R]

/-- The value of a signed letter, given two-sided inverses `Xi i` of the letters. -/
def sgnVal (X : Option (Fin r) → R) (Xi : Fin r → R) : Fin r × Bool → R
  | (i, true) => X (some i)
  | (i, false) => Xi i

/-- Values of a sum of computations. -/
theorem eval_exprSum {ι α : Type*} (c : k →+* R) (X : ι → R) (f : α → RatExpr k ι) (g : α → R)
    (l : List α) (h : ∀ j ∈ l, RatExpr.Eval c X (f j) (g j)) :
    RatExpr.Eval c X (exprSum (l.map f)) (l.map g).sum := by
  induction l with
  | nil =>
    have := RatExpr.Eval.const (c := ⇑c) (X := X) (0 : k)
    rwa [map_zero] at this
  | cons j l ih =>
    simp only [List.map_cons, List.sum_cons, exprSum]
    exact .add (h j (by simp)) (ih fun j' hj' => h j' (by simp [hj']))

/-- Values of the signed letter computations. -/
theorem eval_sgnExpr (c : k →+* R) {X : Option (Fin r) → R} {Xi : Fin r → R}
    (h1 : ∀ i, X (some i) * Xi i = 1) (h2 : ∀ i, Xi i * X (some i) = 1) (j : Fin r × Bool) :
    RatExpr.Eval c X (sgnExpr j) (sgnVal X Xi j) := by
  obtain ⟨i, _ | _⟩ := j
  · exact .inv (.letter _) (h1 i) (h2 i)
  · exact .letter _

/-- **The value of a signed square** in any ring in which the letters are invertible. -/
theorem eval_pencilExpr {m n : Type*} (c : k →+* R) {X : Option (Fin r) → R} {Xi : Fin r → R}
    (h1 : ∀ i, X (some i) * Xi i = 1) (h2 : ∀ i, Xi i * X (some i) = 1)
    (B : Option (Fin r × Bool) → Matrix m n k) (x : m) (y : n) :
    RatExpr.Eval c X (pencilExpr B x y)
      (c (B none x y) + ∑ j, c (B (some j) x y) * sgnVal X Xi j) := by
  refine .add (.const _) ?_
  rw [← Finset.sum_map_toList]
  exact eval_exprSum c X _ _ _ fun j _ => .mul (.const _) (eval_sgnExpr c h1 h2 j)

end Expr

section Laurent

variable {k : Type} [Field k] {r : ℕ}

/-- The letters `X_i π^{a_i}` are nonzero. -/
theorem letterL_ne_zero (a : Fin r → ℤ) (i : Fin r) : letterL k r a i ≠ 0 := fun h =>
  seriesU_ne_zero (k := k) a i ((regrade (k := k) a).injective
    (by rw [← inclL_letterL, h, map_zero, map_zero]))

/-- At costs `a` in `𝔻((π))`, the computations `pencilExpr B` evaluate to the signed square. -/
theorem eval_pencilExpr_L (a : Fin r → ℤ) {m n : ℕ}
    (B : Option (Fin r × Bool) → Matrix (Fin m) (Fin n) k) (x : Fin m) (y : Fin n) :
    RatExpr.Eval (constL k r) (compLetter a) (pencilExpr B x y) (signedPencilL a B x y) := by
  have hv : signedPencilL a B x y = constL k r (B none x y) + ∑ j, constL k r (B (some j) x y) *
      sgnVal (compLetter a) (fun i => (letterL k r a i)⁻¹) j := by
    simp only [signedPencilL]
    congr 1
  rw [hv]
  exact eval_pencilExpr (constL k r) (X := compLetter a) (Xi := fun i => (letterL k r a i)⁻¹)
    (fun i => mul_inv_cancel₀ (letterL_ne_zero a i))
    (fun i => inv_mul_cancel₀ (letterL_ne_zero a i)) B x y

end Laurent

section Generic

variable {k : Type*} [Field k] {r ℓ : ℕ}

/-- The generic matrix `X_i` over `F_ℓ`. -/
noncomputable def genMatW (i : Fin r) : Matrix (Fin ℓ) (Fin ℓ) (GenField k r ℓ) :=
  (genPoly (k := k) i).map (algebraMap _ _)

/-- The determinant of the weighted generic matrix. -/
theorem det_genMatW (i : Fin r) :
    (genMatW (k := k) (ℓ := ℓ) i).det = algebraMap _ _ (genPoly (k := k) (ℓ := ℓ) i).det :=
  ((algebraMap _ (GenField k r ℓ)).map_det _).symm

/-- The weighted generic matrices are invertible. -/
theorem det_genMatW_ne_zero (i : Fin r) : (genMatW (k := k) (ℓ := ℓ) i).det ≠ 0 := by
  rw [det_genMatW]
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (det_genPoly_ne_zero i)

/-- The letters at the generic matrices over `F_ℓ` (the letter `π` is not used). -/
noncomputable def genLetterW : Option (Fin r) → Matrix (Fin ℓ) (Fin ℓ) (GenField k r ℓ)
  | some i => genMatW i
  | none => 1

/-- The value of a signed square at the generic matrices over `F_ℓ`. -/
noncomputable def wVal {m n : Type*} (B : Option (Fin r × Bool) → Matrix m n k) (x : m) (y : n) :
    Matrix (Fin ℓ) (Fin ℓ) (GenField k r ℓ) :=
  algebraMap k _ (B none x y) +
    ∑ j, algebraMap k _ (B (some j) x y) * sgnVal genLetterW (fun i => (genMatW i)⁻¹) j

/-- `wtLift` at costs `a` on matrices. -/
noncomputable def wtMat (a : Fin r → ℤ) :
    Matrix (Fin ℓ) (Fin ℓ) (GenField k r ℓ) →+*
      Matrix (Fin ℓ) (Fin ℓ) (LaurentSeries (GenField k r ℓ)) :=
  (wtLift (GVar r ℓ) k (costWt a)).mapMatrix

/-- The weighted lift fixes the constants `𝕜`. -/
theorem wtLift_algebraMap_k (a : Fin r → ℤ) (c : k) :
    wtLift (GVar r ℓ) k (costWt a) (algebraMap k (GenField k r ℓ) c) =
      algebraMap k (LaurentSeries (GenField k r ℓ)) c := by
  have h1 : algebraMap (MvPolynomial (GVar r ℓ) k) (GenField k r ℓ) (C c) =
      algebraMap k (GenField k r ℓ) c := by
    rw [IsScalarTower.algebraMap_apply k (MvPolynomial (GVar r ℓ) k) (GenField k r ℓ),
      MvPolynomial.algebraMap_eq]
  rw [IsScalarTower.algebraMap_apply k (MvPolynomial (GVar r ℓ) k) (GenField k r ℓ),
    wtLift_algebraMap, MvPolynomial.algebraMap_eq, wtMap, eval₂Hom_C, RingHom.comp_apply,
    RingHom.comp_apply, h1]
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]

/-- The weighted lift of matrices fixes constants. -/
theorem wtMat_algebraMap (a : Fin r → ℤ) (c : k) :
    wtMat (k := k) (ℓ := ℓ) a (algebraMap k (Matrix (Fin ℓ) (Fin ℓ) (GenField k r ℓ)) c) =
      algebraMap k (Matrix (Fin ℓ) (Fin ℓ) (LaurentSeries (GenField k r ℓ))) c :=
  Matrix.map_algebraMap c _ (map_zero _) (wtLift_algebraMap_k a c)

/-- The weighted lift of the polynomial generic matrix is the weighted generic matrix. -/
theorem wtMat_genMatW (a : Fin r → ℤ) (i : Fin r) :
    wtMat (k := k) (ℓ := ℓ) a (genMatW i) = genLetter ℓ a (some i) := by
  ext p q
  simp [wtMat, genMatW, genPoly, genLetter, wtLift_algebraMap, wtMap, costWt]

/-- **Generic values.** At the generic matrices of size `ℓ` and costs `a`, the computations
`pencilExpr B` evaluate to the image under `wtMat a` of `wVal B`. -/
theorem eval_pencilExpr_gen (a : Fin r → ℤ) {m n : Type*}
    (B : Option (Fin r × Bool) → Matrix m n k) (x : m) (y : n) :
    RatExpr.Eval (algebraMap k (Matrix (Fin ℓ) (Fin ℓ) (LaurentSeries (GenField k r ℓ))))
      (genLetter ℓ a) (pencilExpr B x y) (wtMat a (wVal B x y)) := by
  have hu : ∀ i : Fin r, (genMatW (k := k) (ℓ := ℓ) i) * (genMatW i)⁻¹ = 1 ∧
      (genMatW (k := k) (ℓ := ℓ) i)⁻¹ * genMatW i = 1 := fun i =>
    ⟨mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (det_genMatW_ne_zero i)),
      nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (det_genMatW_ne_zero i))⟩
  have := eval_pencilExpr (algebraMap k _) (X := genLetter ℓ a)
    (Xi := fun i => wtMat a (genMatW i)⁻¹)
    (fun i => by rw [← wtMat_genMatW (k := k) a i, ← map_mul, (hu i).1, map_one])
    (fun i => by rw [← wtMat_genMatW (k := k) a i, ← map_mul, (hu i).2, map_one]) B x y
  convert this using 1
  rw [wVal, map_add, map_sum, wtMat_algebraMap]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, wtMat_algebraMap]
  obtain ⟨i, _ | _⟩ := j
  · rfl
  · exact congrArg _ (wtMat_genMatW a i)

end Generic

end CostChange

end Counting
