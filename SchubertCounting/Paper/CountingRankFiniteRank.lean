module

public import SchubertCounting.Paper.CountingRankFiniteCert
public import SchubertCounting.Paper.CountingRankFiniteMat
public import SchubertCounting.Paper.CountingRankEvalDomainFactor
public import SchubertCounting.Paper.CountingRankRoundSpan

/-!
# Leading coefficients and ranks at generic matrices (for evaluation at generic matrices)

`Counting.genCert_lead`: a computation of value `x` of order `o` is defined at the generic
matrices, and its value is `π^o` times an integral matrix whose reduction is the evaluation of
the leading coefficient of `x`, invertible once the inverse of that coefficient is defined.

`Counting.genCert_rank`: ranks are multiplied by `ℓ`. A rank factorization `M = A B`, `P A = I`,
`B Q = I` is computed inside the division subring `compField a` (`rightRank_map_ringHom`), so its
entries are computations; their evaluations factor the evaluation of `M` with the same inverses
(`rank_mul_eq_of_inverses`).
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

variable {k : Type} [Field k] {r : ℕ}

/-- Entrywise evaluation depends only on the matrix. -/
theorem evSerMat_congr {K : Type} [Field K] [Algebra k K] {ℓ : ℕ}
    {W : Fin r → Matrix (Fin ℓ) (Fin ℓ) K} {m n : Type*} {M N : Matrix m n (Laur (SkewD k r))}
    (h : M = N) (hM : ∀ i j, M i j ∈ serSub (domSub k W))
    (hN : ∀ i j, N i j ∈ serSub (domSub k W)) : evSerMat W M hM = evSerMat W N hN := by
  subst h
  rfl

/-- **Leading coefficients at generic matrices** (evaluation at generic matrices, second
assertion). -/
theorem genCert_lead {a : Fin r → ℤ} {e : RatExpr k (Option (Fin r))} {x : Laur (SkewD k r)}
    (he : e.Eval (constL k r) (compLetter a) x) :
    GenCert k r fun ℓ => (∃ y, e.Eval (algebraMap k _) (genLetter (k := k) ℓ a) y) ∧
      ∀ (y : Matrix (Fin ℓ) (Fin ℓ) (LaurentSeries (GenField k r ℓ))) (o : ℤ),
        e.Eval (algebraMap k _) (genLetter (k := k) ℓ a) y → ordL x = o →
          (∀ p p', ∀ u < o, (y p p').coeff u = 0) ∧ (y.map fun z => z.coeff o).det ≠ 0 := by
  refine ((genCert_eval he).and (genCert_dom (x.coeff x.order)⁻¹)).mono ?_
  rintro ℓ ⟨⟨hx, hev⟩, hinv⟩
  refine ⟨⟨_, hev⟩, fun y o hy hord => ?_⟩
  obtain rfl := hy.unique hev
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp [ordL] at hord
  have ho : ordZ x = o := by
    rw [ordL_of_ne hx0] at hord
    exact WithTop.coe_inj.mp hord
  have hxo : x.order = Multiplicative.ofAdd o := by
    rw [← ho]
    rfl
  refine ⟨fun p p' u hu => ?_, ?_⟩
  · rw [evalSer_coeff]
    have e := domHom_congr (W := genMatrix k r ℓ) (coeffL_lt_ordZ (x := x) (j := u) (by omega))
      (mem_serSub_iff.mp hx _) (domSub _ _).zero_mem
    exact (congrFun (congrFun e p) p').trans
      (congrFun (congrFun (map_zero (domHom k (genMatrix k r ℓ))) p) p')
  · have hcm := mem_serSub_iff.mp hx (Multiplicative.ofAdd o)
    have hc : x.coeff (Multiplicative.ofAdd o) ≠ 0 := by
      rw [← hxo]
      exact MNSeries.order_mem_support hx0
    have hci : (x.coeff (Multiplicative.ofAdd o))⁻¹ ∈ domSub k (genMatrix k r ℓ) := by
      rw [← hxo]
      exact hinv
    have hmap : (evalSer k (genMatrix k r ℓ) ⟨x, hx⟩).map (fun z => z.coeff o) =
        domHom k (genMatrix k r ℓ) ⟨_, hcm⟩ :=
      Matrix.ext fun p p' => evalSer_coeff _ p p' o
    rw [hmap]
    refine Matrix.det_ne_zero_of_right_inverse (B := domHom k (genMatrix k r ℓ) ⟨_, hci⟩) ?_
    rw [← map_mul]
    have h1 : (⟨_, hcm⟩ * ⟨_, hci⟩ : domSub k (genMatrix k r ℓ)) = 1 :=
      Subtype.ext (mul_inv_cancel₀ hc)
    rw [h1, map_one]

/-- The identity matrix has coefficients in the domain. -/
theorem one_mem_serSub {K : Type} [Field K] [Algebra k K] {ℓ : ℕ}
    {W : Fin r → Matrix (Fin ℓ) (Fin ℓ) K} {n : Type*} [DecidableEq n] (i j : n) :
    (1 : Matrix n n (Laur (SkewD k r))) i j ∈ serSub (domSub k W) := by
  rw [Matrix.one_apply]
  split_ifs
  exacts [one_mem _, zero_mem _]

/-- **Ranks at generic matrices** (evaluation at generic matrices, third assertion). -/
theorem genCert_rank {a : Fin r → ℤ} {m n : ℕ}
    (E : Matrix (Fin m) (Fin n) (RatExpr k (Option (Fin r))))
    (M : Matrix (Fin m) (Fin n) (Laur (SkewD k r)))
    (hM : ∀ i j, (E i j).Eval (constL k r) (compLetter a) (M i j)) :
    GenCert k r fun ℓ => ∀ Mℓ : Matrix (Fin m) (Fin n) (Matrix (Fin ℓ) (Fin ℓ)
      (LaurentSeries (GenField k r ℓ))), (∀ i j, (E i j).Eval (algebraMap k _)
        (genLetter (k := k) ℓ a) (Mℓ i j)) → rightRank M * ℓ = (flatMat Mℓ).rank := by
  have hMS : ∀ i j, M i j ∈ compField a := fun i j => mem_compField_iff.mpr ⟨_, hM i j⟩
  set M' : Matrix (Fin m) (Fin n) (compField (k := k) a) := fun i j => ⟨M i j, hMS i j⟩
  have hMM : M = M'.map (compField a).subtype := rfl
  have hrk : rightRank M = rightRank M' := by rw [hMM, rightRank_map_ringHom]
  obtain ⟨A, B, P, Q, hAB, hPA, hBQ⟩ := exists_rank_factor M'
  set f := (compField (k := k) a).subtype
  have hAB' : M = A.map f * B.map f :=
    hMM.trans ((congrArg (fun X => X.map f) hAB).trans Matrix.map_mul)
  have hPA' : P.map f * A.map f = 1 := by
    rw [← Matrix.map_mul, hPA, Matrix.map_one _ (map_zero f) (map_one f)]
  have hBQ' : B.map f * Q.map f = 1 := by
    rw [← Matrix.map_mul, hBQ, Matrix.map_one _ (map_zero f) (map_one f)]
  refine ((genCert_forall fun i => genCert_forall fun j => genCert_eval (hM i j)).and
    (((genCert_mem_mat (M := A.map f) fun i j => (A i j).2).and
      (genCert_mem_mat (M := B.map f) fun i j => (B i j).2)).and
      ((genCert_mem_mat (M := P.map f) fun i j => (P i j).2).and
      (genCert_mem_mat (M := Q.map f) fun i j => (Q i j).2)))).mono ?_
  rintro ℓ ⟨hev, ⟨hA, hB⟩, hP, hQ⟩ Mℓ hMℓ
  choose hx hx' using hev
  have e1 : Mℓ = evSerMat (genMatrix k r ℓ) M hx :=
    Matrix.ext fun i j => (hMℓ i j).unique (hx' i j)
  have hABm : ∀ i j, (A.map f * B.map f) i j ∈ serSub (domSub k (genMatrix k r ℓ)) :=
    fun i j => hAB' ▸ hx i j
  have e2 := evSerMat_mul (genMatrix k r ℓ) hA hB hABm
  have h1 := one_mem_serSub (k := k) (W := genMatrix k r ℓ) (n := Fin (rightRank M'))
  have e3 := evSerMat_mul (genMatrix k r ℓ) hP hA (hPA' ▸ h1)
  have e4 := evSerMat_mul (genMatrix k r ℓ) hB hQ (hBQ' ▸ h1)
  rw [evSerMat_congr hPA' _ h1, evSerMat_one] at e3
  rw [evSerMat_congr hBQ' _ h1, evSerMat_one] at e4
  rw [e1, evSerMat_congr hAB' hx hABm, e2, flatMat_mul,
    rank_mul_eq_of_inverses _ _ (flatMat (evSerMat _ (P.map f) hP))
      (flatMat (evSerMat _ (Q.map f) hQ)) (by rw [← flatMat_mul, ← e3, flatMat_one])
      (by rw [← flatMat_mul, ← e4, flatMat_one]), hrk]
  simp

end Counting
