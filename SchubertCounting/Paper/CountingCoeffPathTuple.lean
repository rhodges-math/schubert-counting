module

public import SchubertCounting.Paper.CountingCoeffPathProduct
public import SchubertCounting.Paper.CountingLatticeFlat

/-!
# Realizing paths by matrix substitution

Repeat the point on the diagonal and place the selected negative matrix unit on each
upper edge. The evaluation is upper bidiagonal. Its corner inverse block gives the path
of the original full pencil.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

variable {E K F ι : Type*} [DivisionRing E] [Field K] [Algebra K E]
  [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι] {n : ℕ}

/-- Repeat a matrix point and insert one negative matrix unit per path edge. -/
def pathTuple (H : F → Matrix ι ι K) (es : List (F × ι × ι)) :
    F → Matrix (ι × Fin (es.length + 1)) (ι × Fin (es.length + 1)) K :=
  fun f => Matrix.of fun a b =>
    if a.2 = b.2 then H f a.1 b.1
    else if b.2.val = a.2.val + 1 ∧ es[a.2.val]? = some (f, a.1, b.1) then -1
    else 0

/-- Move the path vertex to the outermost index. -/
def pathIndexEquiv (n d : ℕ) (ι : Type*) :
    Fin n × (ι × Fin d) ≃ Fin d × (Fin n × ι) where
  toFun p := (p.2.2, p.1, p.2.1)
  invFun p := (p.2.1, p.2.2, p.1)
  left_inv _ := rfl
  right_inv _ := rfl

/-- After grouping copies by vertex, evaluation is the upper bidiagonal matrix of the path. -/
theorem tensMat_pathTuple (C : F → Matrix (Fin n) (Fin n) E) (H : F → Matrix ι ι K)
    (es : List (F × ι × ι)) :
    (tensMat C (pathTuple H es)).submatrix (pathIndexEquiv n (es.length + 1) ι).symm
      (pathIndexEquiv n (es.length + 1) ι).symm =
        flatMat (bidiagMatrix (es.length + 1) (tensMat C H) (pathDirection C es)) := by
  refine Matrix.ext fun ⟨i, r, a⟩ ⟨j, c, b⟩ => ?_
  change (∑ f, C f r c * algebraMap K E (pathTuple H es f (a, i) (b, j))) =
    (bidiagMatrix (es.length + 1) (tensMat C H) (pathDirection C es) i j) (r, a) (c, b)
  by_cases hij : i = j
  · subst j
    simp [bidiagMatrix, bidiagEdges, pathTuple, tensMat]
  · by_cases hs : j.val = i.val + 1
    · rcases he : es[i.val]? with _ | ⟨f, a', b'⟩
      · simp [bidiagMatrix, bidiagEdges, pathTuple, pathDirection, hij, hs, he]
      · by_cases hab : a = a' ∧ b = b'
        · obtain ⟨rfl, rfl⟩ := hab
          simp [bidiagMatrix, bidiagEdges, pathTuple, pathDirection, hij, hs, he, dirMat]
          rw [Finset.sum_eq_single f]
          · simp
          · intro g _ hg
            rw [ite_eq_right (Ne.symm hg), map_zero, mul_zero]
          · simp
        · have hn (g : F) : ¬((f, a', b') = (g, a, b)) := by
            intro h
            exact hab ⟨(congrArg (fun x : F × ι × ι => x.2.1) h).symm,
              (congrArg (fun x : F × ι × ι => x.2.2) h).symm⟩
          simp only [pathTuple, Matrix.of_apply, hij, hs, he, ite_false, true_and,
            Option.some.injEq, hn, map_zero, mul_zero, Finset.sum_const_zero]
          simp [bidiagMatrix, bidiagEdges, pathDirection, hij, hs, he, dirMat, hab]
    · simp [bidiagMatrix, bidiagEdges, pathTuple, hij, hs]

/-- The inverse of the substituted path pencil, made from the inverse at the original point. -/
def pathTupleInverse (C : F → Matrix (Fin n) (Fin n) E)
    (A : (Matrix (Fin n × ι) (Fin n × ι) E)ˣ) (es : List (F × ι × ι)) :
    Matrix (Fin n × (ι × Fin (es.length + 1))) (Fin n × (ι × Fin (es.length + 1))) E :=
  (flatMat (bidiagInverse (es.length + 1) A (pathDirection C es))).submatrix
    (pathIndexEquiv n (es.length + 1) ι) (pathIndexEquiv n (es.length + 1) ι)

/-- The path substitution is full and has the explicit bidiagonal inverse. -/
theorem pathTupleInverse_mul (C : F → Matrix (Fin n) (Fin n) E) (H : F → Matrix ι ι K)
    (A : (Matrix (Fin n × ι) (Fin n × ι) E)ˣ) (hA : (A : Matrix _ _ E) = tensMat C H)
    (es : List (F × ι × ι)) :
    pathTupleInverse C A es * tensMat C (pathTuple H es) = 1 ∧
      tensMat C (pathTuple H es) * pathTupleInverse C A es = 1 := by
  let e := pathIndexEquiv n (es.length + 1) ι
  have ht := congrArg (fun M : Matrix _ _ E => M.submatrix e e) (tensMat_pathTuple C H es)
  change ((tensMat C (pathTuple H es)).submatrix e.symm e.symm).submatrix e e = _ at ht
  rw [Matrix.submatrix_submatrix, Equiv.symm_comp_self, Matrix.submatrix_id_id, ← hA] at ht
  obtain ⟨h₁, h₂⟩ := bidiagInverse_mul (es.length + 1) A (pathDirection C es)
  unfold pathTupleInverse
  rw [ht]
  constructor
  · rw [Matrix.submatrix_mul_equiv, ← flatMatBlk_mul, h₁, flatMatBlk_one,
      Matrix.submatrix_one_equiv]
  · rw [Matrix.submatrix_mul_equiv, ← flatMatBlk_mul, h₂, flatMatBlk_one,
      Matrix.submatrix_one_equiv]

omit [Fintype F] [DecidableEq F] in
/-- The path is the copy block from the first vertex to the last in the inverse. -/
theorem pathTupleInverse_corner (C : F → Matrix (Fin n) (Fin n) E)
    (A : (Matrix (Fin n × ι) (Fin n × ι) E)ˣ) (es : List (F × ι × ι))
    (a b : ι) (i j : Fin n) :
    pathTupleInverse C A es (i, a, 0) (j, b, Fin.last es.length) =
      affinePath C (↑A⁻¹ : Matrix _ _ E) a es b i j := by
  change bidiagInverse (es.length + 1) A (pathDirection C es)
    0 (Fin.last es.length) (i, a) (j, b) = _
  simp only [bidiagInverse_apply, Fin.val_zero, Fin.val_last, Nat.zero_le, Nat.sub_zero]
  rw [pathProduct_directions, affinePath_eq_copyBlock]
  rfl

end Counting
