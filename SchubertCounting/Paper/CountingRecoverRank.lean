import SchubertCounting.Paper.CountingRecoverRankHom

/-!
# The rank of a polynomial matrix at a matrix substitution

The rank bound used for the order bound of the label test: for a matrix `A` of noncommutative
polynomials in the letters `U_i` over a field `k` and matrices `Z_i ∈ Mat_ℓ(K)` over a field
`K ⊇ k`, `rank A(Z) ≤ ℓ · rank_𝔻 A` at **every** `Z`.

The proof is an affine border argument. A polynomial matrix is bordered into an
affine one by unitriangular steps: if `A = A' + u v` with `u` a column and `v` a row, then
`[[1, -v], [u, A']]` has the complement `A' + u v` of its corner `1`, so its rank is
`rank A + 1` over `𝔻` and `rank A(Z) + ℓ` after evaluation (`rightRank_le_bordSchur`,
`rank_bordSchur_add_le`). Splitting a monomial `c U_x w'` of a word of length at least two as
`u = c U_x`, `v = w'` lowers the excess `∑ (|w| - 1)` (`Counting.excMat`). At excess zero the
matrix is an affine pencil, where the bound is `rank_flatMat_evalPencilR_le`
(the rank of an affine pencil, tensored with `K^ℓ`).
-/

universe u

namespace Counting

open SkewFields Matrix Module

variable {k : Type*} [Field k] {r : ℕ}

/-- The excess of a noncommutative polynomial: the sum of `|w| - 1` over the words `w` of its
support. -/
noncomputable def excPoly (p : NCPoly k r) : ℕ := ∑ w ∈ p.coeff.support, (w.toList.length - 1)

/-- The excess of a polynomial matrix: the sum of the excesses of its entries. -/
noncomputable def excMat {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n (NCPoly k r)) :
    ℕ :=
  ∑ q : m × n, excPoly (A q.1 q.2)

/-- A monomial has excess at most `|w| - 1`. -/
private theorem excPoly_single_le (w : FreeMonoid (Fin r)) (a : k) :
    excPoly (MonoidAlgebra.single w a) ≤ w.toList.length - 1 := by
  unfold excPoly
  rw [MonoidAlgebra.coeff_single]
  calc _ ≤ ∑ v ∈ {w}, (v.toList.length - 1) :=
        Finset.sum_le_sum_of_subset Finsupp.support_single_subset
    _ = _ := Finset.sum_singleton _ _

/-- The zero polynomial has excess zero. -/
private theorem excPoly_zero : excPoly (0 : NCPoly k r) = 0 := by
  simp [excPoly]

/-- Negation does not change the excess. -/
private theorem excPoly_neg (p : NCPoly k r) : excPoly (-p) = excPoly p := by
  simp [excPoly, MonoidAlgebra.coeff_neg, Finsupp.support_neg]

/-- Removing a word of the support lowers the excess by `|w| - 1`. -/
private theorem excPoly_erase_add {p : NCPoly k r} {w : FreeMonoid (Fin r)}
    (hw : w ∈ p.coeff.support) : excPoly (p.erase w) + (w.toList.length - 1) = excPoly p := by
  classical
  rw [excPoly, excPoly, MonoidAlgebra.coeff_erase, Finsupp.support_erase]
  exact Finset.sum_erase_add _ _ hw

/-- A word of length at most one differs from a word of length at least two. -/
private theorem toList_ne_of_length {w : FreeMonoid (Fin r)} {y y' : Fin r} {t : List (Fin r)}
    (hw : w.toList = y :: y' :: t) (v : FreeMonoid (Fin r)) (hv : v.toList.length ≤ 1) :
    v ≠ w := by
  rintro rfl
  rw [hw] at hv
  simp at hv

/-- A polynomial whose words have length at most one is affine. -/
private theorem eq_affine (p : NCPoly k r) (hp : ∀ w ∈ p.coeff.support, w.toList.length ≤ 1) :
    p = MonoidAlgebra.single 1 (p.coeff 1) +
      ∑ x, MonoidAlgebra.single (FreeMonoid.of x) (p.coeff (FreeMonoid.of x)) := by
  classical
  apply MonoidAlgebra.coeff_injective
  ext w
  simp only [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single,
    Finsupp.add_apply, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
  rcases hw : w.toList with _ | ⟨y, _ | ⟨y', t⟩⟩
  · have h1 : w = 1 := FreeMonoid.toList.injective (by rw [hw]; rfl)
    subst h1
    have : ∀ x : Fin r, ¬ FreeMonoid.of x = (1 : FreeMonoid (Fin r)) := fun x h => by
      have := congrArg FreeMonoid.toList h
      simp at this
    simp [this]
  · have h1 : w = FreeMonoid.of y := FreeMonoid.toList.injective (by rw [hw]; rfl)
    subst h1
    have : ¬ (1 : FreeMonoid (Fin r)) = FreeMonoid.of y := fun h => by
      have := congrArg FreeMonoid.toList h
      simp at this
    simp [this, FreeMonoid.of_injective.eq_iff]
  · have hn : w ∉ p.coeff.support := fun h => by
      have := hp w h
      rw [hw] at this
      simp at this
    have h1 := toList_ne_of_length hw 1 (by simp)
    have h2 := fun x => toList_ne_of_length hw (FreeMonoid.of x) (by simp)
    rw [Finsupp.notMem_support_iff.1 hn]
    simp [h1, h2]

/-- The affine pencil `B₀ + ∑ B_x U_x` of the coefficients of the words of length at most one. -/
noncomputable def pencilOf {m n : Type*} (A : Matrix m n (NCPoly k r)) :
    Option (Fin r) → Matrix m n k :=
  fun o => Matrix.of fun i j => (A i j).coeff (o.elim 1 FreeMonoid.of)

/-- At excess zero, evaluation is evaluation of the pencil `pencilOf A`. -/
private theorem map_eq_evalPencilR {R : Type*} [Ring R] [Algebra k R] {m n : Type*}
    (A : Matrix m n (NCPoly k r)) (X : Fin r → R)
    (hA : ∀ i j, ∀ w ∈ (A i j).coeff.support, w.toList.length ≤ 1) :
    A.map (ncEvalHom (algebraMap k R) X (algebraMap_commute k R)) =
      evalPencilR (pencilOf A) X := by
  ext i j
  conv_lhs => rw [Matrix.map_apply, eq_affine (A i j) (hA i j)]
  simp [map_add, map_sum, ncEvalHom_single, evalPencilR, pencilOf]

section Border

variable {m n : Type*} [DecidableEq m] [DecidableEq n]

/-- The bordered matrix `[[1, -v], [u, A - c U_x w']]` with `u = c U_x` in row `i` and
`v = w'` in column `j`; its complement is `A` when `c` is the coefficient of `U_x w'` in
`A i j`. -/
private noncomputable def bordMat (A : Matrix m n (NCPoly k r)) (i : m) (j : n) (x : Fin r)
    (w' : FreeMonoid (Fin r)) (c : k) : Matrix (Option m) (Option n) (NCPoly k r) :=
  fun o o' => match o, o' with
  | none, none => 1
  | none, some j' => if j' = j then -MonoidAlgebra.single w' 1 else 0
  | some i', none => if i' = i then MonoidAlgebra.single (FreeMonoid.of x) c else 0
  | some i', some j' =>
      if i' = i ∧ j' = j then (A i j).erase (FreeMonoid.of x * w') else A i' j'

/-- The complement of the corner of the bordered matrix is `A`. -/
private theorem bordSchur_bordMat (A : Matrix m n (NCPoly k r)) (i : m) (j : n) (x : Fin r)
    (w' : FreeMonoid (Fin r)) :
    bordSchur (bordMat A i j x w' ((A i j).coeff (FreeMonoid.of x * w'))) = A := by
  ext i' j'
  simp only [bordSchur, bordMat, Matrix.of_apply]
  by_cases hi : i' = i
  · by_cases hj : j' = j
    · subst hi hj
      simp only [and_self, ite_true, mul_neg, sub_neg_eq_add, MonoidAlgebra.single_mul_single,
        mul_one]
      rw [add_comm, MonoidAlgebra.single_add_erase]
    · simp [hj]
  · simp [hi]

variable [Fintype m] [Fintype n]

/-- Bordering along a word of length at least two lowers the excess. -/
private theorem excMat_bordMat_lt (A : Matrix m n (NCPoly k r)) (i : m) (j : n) (x : Fin r)
    (w' : FreeMonoid (Fin r)) (hw : FreeMonoid.of x * w' ∈ (A i j).coeff.support)
    (hw' : 1 ≤ w'.toList.length) :
    excMat (bordMat A i j x w' ((A i j).coeff (FreeMonoid.of x * w'))) < excMat A := by
  set w := FreeMonoid.of x * w'
  have hlen : w.toList.length = w'.toList.length + 1 := by
    simp [w, FreeMonoid.toList_mul, FreeMonoid.toList_of, add_comm]
  have key : ∀ q : m × n, excPoly (if q.1 = i ∧ q.2 = j then (A i j).erase w else A q.1 q.2) +
      (if q = (i, j) then w.toList.length - 1 else 0) = excPoly (A q.1 q.2) := by
    rintro ⟨i', j'⟩
    by_cases h : i' = i ∧ j' = j
    · obtain ⟨rfl, rfl⟩ := h
      simp only [and_self, ite_true]
      exact excPoly_erase_add hw
    · have h' : ¬ (i', j') = (i, j) := fun e => h (Prod.mk.inj e)
      simp [h, h']
  have hsum := Finset.sum_congr rfl fun q (_ : q ∈ Finset.univ) => key q
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq'] at hsum
  simp only [Finset.mem_univ, ite_true] at hsum
  have h1 : excPoly (1 : NCPoly k r) = 0 :=
    Nat.le_zero.1 ((excPoly_single_le 1 1).trans (by simp))
  have h2 : ∑ j' : n, excPoly (if j' = j then -MonoidAlgebra.single w' (1 : k) else 0) ≤
      w'.toList.length - 1 := by
    simp only [apply_ite excPoly, excPoly_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      excPoly_neg]
    exact excPoly_single_le _ _
  have h3 : ∑ i' : m, excPoly (if i' = i then
      MonoidAlgebra.single (FreeMonoid.of x) ((A i j).coeff w) else 0) = 0 := by
    simp only [apply_ite excPoly, excPoly_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact Nat.le_zero.1 ((excPoly_single_le _ _).trans (by simp [FreeMonoid.toList_of]))
  have hsplit : excMat (bordMat A i j x w' ((A i j).coeff w)) =
      excPoly (1 : NCPoly k r) +
        ∑ j' : n, excPoly (if j' = j then -MonoidAlgebra.single w' (1 : k) else 0) +
        (∑ i' : m, excPoly (if i' = i then
          MonoidAlgebra.single (FreeMonoid.of x) ((A i j).coeff w) else 0) +
        ∑ q : m × n,
          excPoly (if q.1 = i ∧ q.2 = j then (A i j).erase w else A q.1 q.2)) := by
    rw [excMat, Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_option,
      Fintype.sum_prod_type, ← Finset.sum_add_distrib]
    simp only [Fintype.sum_option]
    rfl
  rw [hsplit, h1, h3, excMat]
  omega

end Border

/-- The evaluation of a polynomial matrix at matrices `Z_i ∈ Mat_ℓ(K)` has rank at most `ℓ` times
its rank over `𝔻`, for matrices of excess `e`, by induction on `e`. -/
private theorem rank_le_of_exc (K : Type*) [Field K] [Algebra k K] (ℓ : ℕ)
    (Z : Fin r → Matrix (Fin ℓ) (Fin ℓ) K) (e : ℕ) :
    ∀ (m n : Type u) [Fintype m] [Fintype n] (A : Matrix m n (NCPoly k r)), excMat A = e →
      (flatMat (A.map (ncEvalHom (algebraMap k (Matrix (Fin ℓ) (Fin ℓ) K)) Z
          (algebraMap_commute _ _)))).rank ≤
        ℓ * rightRank (A.map (ncEvalHom (algebraMap k (SkewD k r)) (letterD k r)
          (algebraMap_commute _ _))) := by
  classical
  induction e using Nat.strong_induction_on with
  | _ e ih =>
  intro m n _ _ A hA
  by_cases h0 : ∀ i j, ∀ w ∈ (A i j).coeff.support, w.toList.length ≤ 1
  · rw [map_eq_evalPencilR A Z h0, map_eq_evalPencilR A (letterD k r) h0]
    exact rank_flatMat_evalPencilR_le (pencilOf A) Z
  · simp only [not_forall, not_le] at h0
    obtain ⟨i, j, w, hw, hlen⟩ := h0
    obtain ⟨x, t, ht⟩ : ∃ x t, w.toList = x :: t := by
      rcases h : w.toList with _ | ⟨x, t⟩
      · rw [h] at hlen; simp at hlen
      · exact ⟨x, t, rfl⟩
    set w' : FreeMonoid (Fin r) := FreeMonoid.ofList t
    have hwx : w = FreeMonoid.of x * w' :=
      FreeMonoid.toList.injective (by
        rw [ht, FreeMonoid.toList_mul, FreeMonoid.toList_of]; rfl)
    have hw'1 : 1 ≤ w'.toList.length := by
      rw [ht] at hlen
      simp only [List.length_cons] at hlen
      simp only [w', FreeMonoid.toList_ofList]
      omega
    rw [hwx] at hw
    set M := bordMat A i j x w' ((A i j).coeff (FreeMonoid.of x * w'))
    have hM1 : M none none = 1 := rfl
    have hMS : bordSchur M = A := bordSchur_bordMat A i j x w'
    have hlt := excMat_bordMat_lt A i j x w' hw hw'1
    have ihM := ih _ (hA ▸ hlt) (Option m) (Option n) M rfl
    have hK := rank_bordSchur_add_le (M.map (ncEvalHom (algebraMap k
      (Matrix (Fin ℓ) (Fin ℓ) K)) Z (algebraMap_commute _ _))) (by simp [hM1])
    rw [bordSchur_map, hMS] at hK
    have hD := rightRank_le_bordSchur (M.map (ncEvalHom (algebraMap k (SkewD k r))
      (letterD k r) (algebraMap_commute _ _))) (by simp [hM1])
    rw [bordSchur_map, hMS] at hD
    nlinarith

end Counting
