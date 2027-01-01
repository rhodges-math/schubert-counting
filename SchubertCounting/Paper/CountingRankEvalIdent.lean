module

public import SchubertCounting.Paper.CountingRankEvalSys
public import SchubertCounting.Paper.CountingRankStatements
public import Mathlib.Data.Matrix.Composition

/-!
# The common domain: rational identities at matrix substitutions

**The common domain**, identity assertion (`Counting.rationalIdentity : RationalIdentity`): two
rational expressions with the same value in `𝔻` have the same value at every substitution of
matrices `Zᵢ ∈ Mat_ℓ(K)` (`K ⊇ k` a field) at which all indicated inverses of both exist.

The proof is the paper's. The difference `e - e'` is defined with value `0` in `𝔻`, so the
bordered square of its defining system (the square of `inv (e - e')`) is singular over `𝔻`, of
rank at most the order `q` of the defining square. At `Z`, its rank is at most `ℓ q`
(`rank_flatMat_evalPencilR_le`). The evaluated defining square is invertible and its output is
`y - y'` (`evalR_realizesR`, since `Mat_ℓ(K)` satisfies the kernel criterion `kerCrit_matrix`), so
by the Schur complement every vector of the kernel of the bordered square is determined by its
last slice, which `y - y'` kills: the kernel of `y - y'` has dimension `ℓ`, and `y = y'`.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix Module

variable {K : Type*} [Field K] {ℓ : ℕ}

/-- The columns `w` over `Mat_ℓ(K)` whose columns all equal the slices of `u`. -/
def colRep {n : Type*} (u : n × Fin ℓ → K) : n → Matrix (Fin ℓ) (Fin ℓ) K :=
  fun p => Matrix.of fun a _ => u (p, a)

/-- Multiplying a replicated column computes the flattened product. -/
theorem mulVec_colRep {n : Type*} [Fintype n] (A : Matrix n n (Matrix (Fin ℓ) (Fin ℓ) K))
    (u : n × Fin ℓ → K) (p : n) (a b : Fin ℓ) :
    (A *ᵥ colRep u) p a b = (flatMat A *ᵥ u) (p, a) := by
  simp only [Matrix.mulVec, dotProduct, colRep, flatMat, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.of_apply, Fintype.sum_prod_type]

/-- `Mat_ℓ(K)` satisfies the kernel criterion. -/
theorem kerCrit_matrix : KerCrit (Matrix (Fin ℓ) (Fin ℓ) K) := by
  intro n _ _ A hA
  have hinj : Function.Injective (flatMat A).mulVec := by
    intro u v huv
    have h0 : flatMat A *ᵥ (u - v) = 0 := by rw [mulVec_sub, huv, sub_self]
    have hw := hA (colRep (u - v)) (by
      ext p a b; rw [mulVec_colRep, h0]; rfl)
    funext ⟨p, a⟩
    have := congrFun (congrFun (congrFun hw p) a) a
    simpa [colRep, sub_eq_zero] using this
  have hu : IsUnit (compRingEquiv n (Fin ℓ) K A) := Matrix.mulVec_injective_iff_isUnit.mp hinj
  simpa using hu.map (compRingEquiv n (Fin ℓ) K).symm

variable {k ι : Type*} [Field k] [DecidableEq ι] [Fintype ι] [Algebra k K]

/-- **Schur complement.** If `f` is realized at `Z` with output `y` and the flattened bordered
square of `f` has rank at most `ℓ` times the order of the defining square, then `y = 0`. -/
theorem output_eq_zero_of_rank_le {Z : ι → Matrix (Fin ℓ) (Fin ℓ) K} {f : RatExpr k ι}
    {y : Matrix (Fin ℓ) (Fin ℓ) K} (hf : RealizesR Z f y)
    (hr : (flatMat (sysMatR Z (.inv f))).rank ≤ ℓ * Fintype.card f.Idx) : y = 0 := by
  obtain ⟨uf, zf, hzf, hof⟩ := hf
  set M := flatMat (sysMatR Z (.inv f))
  -- a kernel vector of the bordered square is determined by its last slice, killed by `y`
  have hker : ∀ u : (f.Idx ⊕ Unit) × Fin ℓ → K, M *ᵥ u = 0 →
      y * colRep u (Sum.inr ()) = 0 ∧ (colRep u (Sum.inr ()) = 0 → u = 0) := by
    intro u hu
    have hw : sysMatR Z (.inv f) *ᵥ colRep u = 0 := by
      ext p a b; rw [mulVec_colRep, hu]; rfl
    rw [sysMatR_inv] at hw
    obtain ⟨h1, h2⟩ := mulVec_sumElim_eq_zeroR hw
    simp only [zero_mulVec, add_zero] at h2
    set t := colRep u (Sum.inr ())
    have hcol : (of fun x _ => RatExpr.colV f x).map (algebraMap k _) *ᵥ (colRep u ∘ Sum.inr) =
        fun r => constColR (RatExpr.colV f) r * t := by
      ext r; simp [Matrix.mulVec, dotProduct, constColR, t]
    have hrow : (of fun (_ : Unit) y => RatExpr.rowV f y).map (algebraMap k _) *ᵥ
        (colRep u ∘ Sum.inl) = fun _ => outputR f (colRep u ∘ Sum.inl) := by
      ext; simp [Matrix.mulVec, dotProduct, outputR]
    rw [hcol] at h1
    rw [hrow] at h2
    have hk : sysMatR Z f *ᵥ ((colRep u ∘ Sum.inl) + fun r => zf r * t) = 0 := by
      rw [mulVec_add, mulVec_mul_rightR, hzf]; exact h1
    have hw1 : colRep u ∘ Sum.inl = -fun r => zf r * t :=
      eq_neg_of_add_eq_zero_left (eq_zero_of_isUnit_mulVec uf hk)
    have hout : outputR f (colRep u ∘ Sum.inl) = 0 := congrFun h2 ()
    have hneg : outputR f (-fun r => zf r * t) = -(outputR f zf * t) := by
      simp [outputR, Finset.sum_mul, mul_assoc, Finset.sum_neg_distrib]
    rw [hw1, hneg, hof, neg_eq_zero] at hout
    refine ⟨hout, fun ht => ?_⟩
    rw [ht] at hw1
    funext ⟨p, a⟩
    rcases p with p | p
    · have := congrFun (congrFun (congrFun hw1 p) a) a
      simpa [colRep] using this
    · cases p
      have := congrFun (congrFun ht a) a
      simpa [t, colRep] using this
  -- the slice map from the kernel of the bordered square into the kernel of `y`
  let φ : LinearMap.ker M.mulVecLin →ₗ[K] (Fin ℓ → K) :=
    { toFun := fun u a => (u : (f.Idx ⊕ Unit) × Fin ℓ → K) (Sum.inr (), a)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hmem : ∀ u : LinearMap.ker M.mulVecLin, M *ᵥ (u : (f.Idx ⊕ Unit) × Fin ℓ → K) = 0 :=
    fun u => by
      have := LinearMap.mem_ker.mp u.2
      rwa [Matrix.mulVecLin_apply] at this
  have hφinj : Function.Injective φ := by
    intro u v huv
    have hm : M *ᵥ ((u : (f.Idx ⊕ Unit) × Fin ℓ → K) - v) = 0 := by
      rw [mulVec_sub, hmem u, hmem v, sub_self]
    have h0 := (hker _ hm).2 (by
      ext a b
      have := congrFun huv a
      simp only [colRep, Matrix.of_apply, Pi.sub_apply, Matrix.zero_apply]
      exact sub_eq_zero.mpr this)
    exact Subtype.ext (sub_eq_zero.mp h0)
  have hφker : LinearMap.range φ ≤ LinearMap.ker y.mulVecLin := by
    rintro _ ⟨u, rfl⟩
    have h := (hker u (hmem u)).1
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    funext a
    have := congrFun (congrFun h a) a
    simpa [Matrix.mul_apply, colRep, Matrix.mulVec, dotProduct, φ] using this
  have h1 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at h1
  have h2 := LinearMap.finrank_range_of_inj hφinj
  have h3 := Submodule.finrank_mono hφker
  have h4 := Submodule.finrank_le (LinearMap.ker y.mulVecLin)
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h4
  have hrk : M.rank = finrank K (LinearMap.range M.mulVecLin) :=
    (Matrix.finrank_range_mulVecLin M).symm
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin] at h1
  have htop : LinearMap.ker y.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    have : ℓ * Fintype.card f.Idx + ℓ = (Fintype.card f.Idx + 1) * ℓ := by ring
    omega
  ext a b
  have hb : (Pi.single b (1 : K) : Fin ℓ → K) ∈ LinearMap.ker y.mulVecLin := by
    rw [htop]; exact Submodule.mem_top
  have := congrFun (LinearMap.mem_ker.mp hb) a
  simpa [Matrix.mulVec_single] using this

/-- **The common domain**, identity assertion: rational identities over `𝔻` hold at every matrix
substitution, over any field `K ⊇ k`, at which all indicated inverses exist. -/
theorem rationalIdentity : RationalIdentity := by
  intro k _ r e e' x hx hx' K _ _ ℓ Z y y' hy hy'
  set d : RatExpr k (Fin r) := .add e (.mul (.const (-1)) e')
  have hd0 :
      RatExpr.Eval (algebraMap k (SkewD k r)) (letterD k r) d (x + algebraMap k _ (-1) * x) :=
    .add hx (.mul (.const _) hx')
  have hd : x + algebraMap k (SkewD k r) (-1) * x = 0 := by simp
  rw [hd] at hd0
  have hsing := (RatExpr.eval_eq_zero_iff (letterD k r) hd0).mp rfl
  have hnull := (isUnit_iff_rightNullity_eq_zero (RatExpr.sysMat (letterD k r) (.inv d))).not.mp
    hsing
  have hsum := rightRank_add_rightNullity (RatExpr.sysMat (letterD k r) (.inv d))
  simp only [Fintype.card_sum, Fintype.card_unit] at hsum
  have hrank : rightRank (RatExpr.sysMat (letterD k r) (.inv d)) ≤ Fintype.card d.Idx := by
    omega
  have hZ : RatExpr.Eval (algebraMap k (Matrix (Fin ℓ) (Fin ℓ) K)) Z d
      (y + algebraMap k _ (-1) * y') := .add hy (.mul (.const _) hy')
  have hR := evalR_realizesR kerCrit_matrix hZ
  have hb := rank_flatMat_evalPencilR_le (RatExpr.pen (.inv d)) Z
  have h0 := output_eq_zero_of_rank_le hR (hb.trans (Nat.mul_le_mul_left ℓ hrank))
  rw [map_neg, map_one, neg_one_mul, ← sub_eq_add_neg, sub_eq_zero] at h0
  exact h0

end Counting
