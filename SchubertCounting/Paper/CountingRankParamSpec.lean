module

public import SchubertCounting.Paper.CountingRankParamPoint
public import SchubertCounting.Paper.CountingRankEvalDomain

/-!
# Specializing an invertible pencil with parameters (the common domain with parameters)

The common domain with parameters treats an invertible affine square over the letters whose
coefficients lie in `𝕜(Y)`. Elimination in the group series ring keeps finitely many leading
coefficients; avoiding the zeros and poles of these and of the input coefficients, the square
specializes to an invertible square over `𝔻_{K'}`, `K'` a finite extension of `𝕜`.

Here the inverse of the square has entries in `𝔻`, given by rational expressions; their values
in the series ring have coefficients in any subring `O` of the constants that contains finitely
many inverses of leading coefficients (`Counting.exists_serSub_eval`), the constants of the
expressions and the coefficients of the square. For `O` the functions defined at a point `y₀`
(`Counting.specSub`) the coefficientwise specialization (`Counting.serHom`) is a ring
homomorphism. It carries the square and its inverse to a square over `K'` and its inverse
(`Counting.isUnit_specPencil`, `Counting.exists_spec_point`).
-/

@[expose] public section

namespace Counting

open SkewFields Matrix MvPolynomial

section Hom

variable {G : Type*} [Group G] [LinearOrder G] [MulLeftMono G] [MulRightMono G]
  {R : Type*} [Ring R] (S : Subring R) {T : Type*} [Ring T] (φ : S →+* T)

/-- The coefficients under `serHom` of a series given with its membership. -/
theorem coeff_serHom_of {x : serSub (G := G) S} {g : G} {y : S}
    (h : (x : MNSeries G R).coeff g = y) : (serHom S φ x).coeff g = φ y := by
  rw [coeff_serHom]
  exact congrArg φ (Subtype.ext h)

/-- `serHom` on monomials. -/
theorem serHom_single (g : G) {c : R} (hc : c ∈ S) :
    serHom S φ ⟨MNSeries.single g c, single_mem_serSub g hc⟩ = MNSeries.single g (φ ⟨c, hc⟩) := by
  ext a
  by_cases h : a = g
  · subst h
    rw [coeff_serHom_of S φ (y := ⟨c, hc⟩) (MNSeries.coeff_single_same _ _),
      MNSeries.coeff_single_same]
  · rw [coeff_serHom_of S φ (y := 0) (MNSeries.coeff_single_of_ne _ h), map_zero,
      MNSeries.coeff_single_of_ne _ h]

end Hom

section Pencil

variable {k : Type*} [Field k] {r : ℕ} (O : Subring k) {K' : Type*} [Field K'] (φ : O →+* K')
  {m n : Type*}

/-- The entries of an affine pencil at the letters lie in `serSub O`. -/
theorem evalPencil_mem_serSub (B : Option (Fin r) → Matrix m n k)
    (hB : ∀ j x y, B j x y ∈ O) (x : m) (y : n) :
    evalPencil B (SeriesField.U (k := k) 0) x y ∈ serSub O := by
  simp only [evalPencil, Matrix.of_apply]
  refine add_mem (single_mem_serSub 1 (hB _ _ _)) (sum_mem fun i _ => mul_mem
    (single_mem_serSub 1 (hB _ _ _)) (single_mem_serSub _ O.one_mem))

/-- The pencil with coefficients in `O`, specialized by `φ`. -/
def specPencil (B : Option (Fin r) → Matrix m n k) (hB : ∀ j x y, B j x y ∈ O) :
    Option (Fin r) → Matrix m n K' := fun j => Matrix.of fun x y => φ ⟨B j x y, hB j x y⟩

/-- `serHom` commutes with evaluating an affine pencil. -/
theorem serHom_evalPencil (B : Option (Fin r) → Matrix m n k)
    (hB : ∀ j x y, B j x y ∈ O) (x : m) (y : n) :
    serHom O φ ⟨_, evalPencil_mem_serSub O B hB x y⟩ =
      evalPencil (specPencil O φ B hB) (SeriesField.U (k := K') 0) x y := by
  have e : (⟨_, evalPencil_mem_serSub O B hB x y⟩ : serSub (G := CostGroup (Fin r) 0) O) =
      ⟨MNSeries.single 1 (B none x y), single_mem_serSub 1 (hB none x y)⟩ +
        ∑ i, ⟨MNSeries.single 1 (B (some i) x y), single_mem_serSub 1 (hB (some i) x y)⟩ *
          ⟨MNSeries.single (CostGroup.ofFreeGroup 0 (FreeGroup.of i)) 1,
            single_mem_serSub _ O.one_mem⟩ := by
    apply Subtype.ext
    simp only [evalPencil, Matrix.of_apply, Subring.coe_add, AddSubmonoidClass.coe_finsetSum,
      MulMemClass.coe_mul]
    rfl
  rw [e, map_add, map_sum, serHom_single O φ 1 (hB none x y)]
  simp only [evalPencil, specPencil, Matrix.of_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : φ ⟨1, O.one_mem⟩ = 1 := map_one φ
  rw [map_mul, serHom_single O φ 1 (hB (some i) x y), serHom_single O φ _ O.one_mem, h1]
  rfl

/-- **Specialization of an invertible pencil.** If the inverse of an invertible pencil over `𝔻`
has entries whose series have coefficients in `O`, the specialized pencil is invertible over
`𝔻_{K'}`. -/
theorem isUnit_specPencil [Fintype m] [DecidableEq m] {B : Option (Fin r) → Matrix m m k}
    (hB : ∀ j x y, B j x y ∈ O) {Q' : Matrix m m (SkewD k r)}
    (hQ1 : evalPencil B (letterD k r) * Q' = 1) (hQ2 : Q' * evalPencil B (letterD k r) = 1)
    (hinv : ∀ x y, ((Q' x y : SkewD k r) : SeriesField k (Fin r) 0) ∈ serSub O) :
    IsUnit (evalPencil (specPencil O φ B hB) (letterD K' r)) := by
  set cs := (rationalClosure k (Fin r) 0).subtype
  have hmap : (evalPencil B (letterD k r)).map cs = evalPencil B (SeriesField.U 0) :=
    evalPencil_closureU_map B
  let QS : Matrix m m (serSub (G := CostGroup (Fin r) 0) O) :=
    Matrix.of fun x y => ⟨_, evalPencil_mem_serSub O B hB x y⟩
  let QS' : Matrix m m (serSub (G := CostGroup (Fin r) 0) O) :=
    Matrix.of fun x y => ⟨_, hinv x y⟩
  have hS : QS.map (serSub O).subtype = evalPencil B (SeriesField.U 0) := rfl
  have hS' : QS'.map (serSub O).subtype = Q'.map cs := rfl
  have inj := Matrix.map_injective (m := m) (n := m) (Subtype.val_injective
    (p := fun z => z ∈ serSub (G := CostGroup (Fin r) 0) O))
  have h1 : QS * QS' = 1 := inj (by
    change (QS * QS').map (serSub O).subtype = (1 : Matrix m m _).map (serSub O).subtype
    rw [Matrix.map_mul, hS, hS', ← hmap, ← Matrix.map_mul, hQ1, Matrix.map_one _ (map_zero _)
      (map_one _), Matrix.map_one _ (map_zero _) (map_one _)])
  have h2 : QS' * QS = 1 := inj (by
    change (QS' * QS).map (serSub O).subtype = (1 : Matrix m m _).map (serSub O).subtype
    rw [Matrix.map_mul, hS, hS', ← hmap, ← Matrix.map_mul, hQ2, Matrix.map_one _ (map_zero _)
      (map_one _), Matrix.map_one _ (map_zero _) (map_one _)])
  have hspec : QS.map (serHom O φ) =
      (evalPencil (specPencil O φ B hB) (letterD K' r)).map
        (rationalClosure K' (Fin r) 0).subtype := by
    rw [show (evalPencil (specPencil O φ B hB) (letterD K' r)).map
        (rationalClosure K' (Fin r) 0).subtype = evalPencil (specPencil O φ B hB) (SeriesField.U 0)
      from evalPencil_closureU_map _]
    exact Matrix.ext fun x y => serHom_evalPencil O φ B hB x y
  rw [← SkewFields.isUnit_map_iff (rationalClosure K' (Fin r) 0).subtype, ← hspec]
  refine ⟨⟨QS.map (serHom O φ), QS'.map (serHom O φ), ?_, ?_⟩, rfl⟩
  · rw [← Matrix.map_mul, h1, Matrix.map_one _ (map_zero _) (map_one _)]
  · rw [← Matrix.map_mul, h2, Matrix.map_one _ (map_zero _) (map_one _)]

end Pencil

end Counting
