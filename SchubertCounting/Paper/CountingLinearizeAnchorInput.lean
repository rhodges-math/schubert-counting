module

public import SchubertCounting.Paper.CountingLinearizeAnchorLemma

/-! # (6.11) and Lemma 6.10

Only the anchor equations of `Lin(Σ)` have possibly nonzero right-hand sides. Taking `T_a` to
be the matrix unit `E_{kl}` and all other anchor values zero, the solution of `Lin(Σ)` is the
column of `A(qZ)⁻¹` at the anchor equation `g_a = T_a`, block entry `(k, l)`. By the final
assertion of Lemma 6.6, its original unknowns are `lex(g) = Inc^𝔄((Inc^𝔄_𝒜)⁻¹(T))`, and in the
basis of matrix units this is the column of `P P_𝒜⁻¹` at `(a, (k, l))`.

* `lin_anchor_coeff`: **(6.11)**, entry by entry.
* `lin_anchor_pencil`: **Lemma 6.10** for the pencil `A` of `Lin(Σ)`.
-/

@[expose] public section

namespace Counting.AnchorBlock

open Matrix Incidence IncMap OpTransfer CentralMultivar GaussSeries SkewFields VectorValuation
  OrderPrice BruhatIntervals.TypeA AnchorColumn Linearize

noncomputable section

variable {n : ℕ} {u v w : Equiv.Perm (Fin n)} {K : Type} [Field K] {h : ℕ}

local notation "α" => Fin.revPerm * u
local notation "α′" => Fin.revPerm * v
local notation "ζ" => Fin.revPerm * w
local notation "d" => numParams α α′ ζ
local notation "M" => Fintype.card (AllowedPos ζ)
local notation "F" => CoeffField u v w K h
local notation "𝔄" => Matrix (Fin h) (Fin h) F
local notation "Ixl" => ((Fin (linSize u v w) × Fin h) × Fin h)
local notation "Lbl" => Label n d

/-- The right-hand sides of `Lin(Σ)` for anchor values with coordinates a standard basis
vector are a standard basis vector. -/
private theorem flatE_rhs_single (a : AllowedPos ζ) (y : Fin h × Fin h) :
    flatE u v w K h (rhs (linUpds u v w) (fun f : AllowedPos ζ => Matrix.of fun k l =>
        (Pi.single (a, y) (1 : F) : AllowedPos ζ × (Fin h × Fin h) → F) (f, (k, l)))) =
      Pi.single (((linEqn u v w).symm (.inl (.inl a)), y.2), y.1) 1 := by
  funext ⟨⟨i, b⟩, c⟩
  obtain ⟨e, rfl⟩ := (linEqn u v w).symm.surjective i
  simp only [flatE, vecC, Equiv.apply_symm_apply]
  rcases e with (f | k) | p
  · change (Pi.single (a, y) (1 : F) : AllowedPos ζ × (Fin h × Fin h) → F) (f, (c, b)) = _
    simp only [Pi.single_apply, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq, Sum.inl.injEq]
    rcases y with ⟨y1, y2⟩
    exact if_congr (by simp only [Prod.mk.injEq]; tauto) rfl rfl
  · rw [Pi.single_eq_of_ne (fun hc => by simp at hc)]
    rfl
  · rw [Pi.single_eq_of_ne (fun hc => by simp at hc)]
    rfl

/-- **(6.11).** If `A(qZ)` is invertible, then for every lower triangular position `p` and
anchor `a`, the block `(P P_𝒜⁻¹)_{p,a}` is the block of `A(qZ)⁻¹` in the row of the unknown
`g_p` and the column of the equation `g_a = T_a`: its entry at `((i, j), (k, l))` is the entry
of `A(qZ)⁻¹` at the coordinates `(g_p)_{ij}` and `(T_a)_{kl}`. -/
theorem lin_anchor_coeff (hz : (permutationCoxeterSystem n).BruhatLE ζ α)
    (hz' : (permutationCoxeterSystem n).BruhatLE ζ α′) (L : Lbl) (Q : (Matrix Ixl Ixl F)ˣ)
    (hQ : Q.val = qSquare K h (blkVar u v w) (linCoeffs u v w K L))
    (p : LowerPos n) (a : AllowedPos ζ) (x y : Fin h × Fin h) :
    opCoeff u v w K h L (p, x) (a, y) =
      (Q⁻¹).val (((linUnk u v w).symm (.inl p), x.2), x.1)
        (((linEqn u v w).symm (.inl (.inl a)), y.2), y.1) := by
  have hA : IsUnit (opAnchor α α′ ζ L (coeffQ u v w K h) (coeffX u v w K h) (coeffY u v w K h)) :=
    (isUnit_linSquare_iff hz hz' L).1 (hQ ▸ Q.isUnit)
  have hdet : IsUnit
      (opAnchor α α′ ζ L (coeffQ u v w K h) (coeffX u v w K h) (coeffY u v w K h)).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 hA
  set T : AllowedPos ζ → 𝔄 := fun f => Matrix.of fun k l =>
    (Pi.single (a, y) (1 : F) : AllowedPos ζ × (Fin h × Fin h) → F) (f, (k, l)) with hT
  have hTv : vecBlocks T = Pi.single (a, y) 1 := by
    funext ⟨f, k, l⟩
    rfl
  set tgt : Ixl := (((linEqn u v w).symm (.inl (.inl a)), y.2), y.1) with htgt
  set x₀ : Ixl → F := (Q⁻¹).val *ᵥ Pi.single tgt 1 with hx₀
  have hsol : IsSol (linX u v w K h) (linY u v w K h) (anchorRows ζ L) (linUpds u v w) T
      (unflatU u v w K h x₀) := by
    apply flatE_injective
    rw [← qSquare_linCoeffs_mulVec, flatU_unflatU, ← hQ, hT, flatE_rhs_single, hx₀,
      Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  obtain ⟨-, hAnc, hinc, -⟩ := free_of_isSol (K := F) (chartFac_lt hz) (chartFac_lt hz')
    (anchorRows ζ L) T _ hsol
  have h1 : opAnchor α α′ ζ L (coeffQ u v w K h) (coeffX u v w K h) (coeffY u v w K h) *ᵥ
      vecBlocks (freeOf (facProd (chartFac α ζ) (linX u v w K h))
        (facProd (chartFac α′ ζ) (linY u v w K h)) (upds (chartFac α ζ) (chartFac α′ ζ))
        (unflatU u v w K h x₀)) =
      Pi.single (a, y) 1 := by
    rw [opAnchor_mulVec_vecBlocks, hAnc, hTv]
  have h2 := opIncidence_mulVec_vecBlocks (u := u) (v := v) (w := w) (K := K) (h := h)
    (freeOf (facProd (chartFac α ζ) (linX u v w K h))
      (facProd (chartFac α′ ζ) (linY u v w K h)) (upds (chartFac α ζ) (chartFac α′ ζ))
        (unflatU u v w K h x₀))
  rw [hinc] at h2
  have h3 : vecBlocks (freeOf (facProd (chartFac α ζ) (linX u v w K h))
        (facProd (chartFac α′ ζ) (linY u v w K h)) (upds (chartFac α ζ) (chartFac α′ ζ))
        (unflatU u v w K h x₀)) =
      (opAnchor α α′ ζ L (coeffQ u v w K h) (coeffX u v w K h) (coeffY u v w K h))⁻¹ *ᵥ
        Pi.single (a, y) 1 := by
    rw [← h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  rw [h3, Matrix.mulVec_mulVec, Matrix.mulVec_single_one] at h2
  have h4 := congrFun h2 (p, x)
  have h5 : x₀ (((linUnk u v w).symm (.inl p), x.2), x.1) =
      (Q⁻¹).val (((linUnk u v w).symm (.inl p), x.2), x.1) tgt := by
    rw [hx₀, Matrix.mulVec_single_one]
    rfl
  rw [← h5]
  exact h4

/-- **Lemma 6.10.** The affine linear pencil `A` of `Lin(Σ)` has size `t ≤ M + n ℓ(w)`. For
every `h ≥ 1`, `A(qZ)` is invertible exactly when `P_𝒜` is invertible, and then (6.11) holds:
`(P P_𝒜⁻¹)_{p,a} = A(qZ)⁻¹_{g_p, g_a = T_a}`. -/
theorem lin_anchor_pencil (hbal : (permutationCoxeterSystem n).length w =
      (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
    (hz : (permutationCoxeterSystem n).BruhatLE ζ α)
    (hz' : (permutationCoxeterSystem n).BruhatLE ζ α′) (L : Lbl) :
    linSize u v w ≤ M + n * d ∧
      (IsUnit (qSquare K h (blkVar u v w) (linCoeffs u v w K L)) ↔
        IsUnit (opAnchor α α′ ζ L (coeffQ u v w K h) (coeffX u v w K h) (coeffY u v w K h))) ∧
      ∀ Q : (Matrix Ixl Ixl F)ˣ, Q.val = qSquare K h (blkVar u v w) (linCoeffs u v w K L) →
        ∀ (p : LowerPos n) (a : AllowedPos ζ) (x y : Fin h × Fin h),
          opCoeff u v w K h L (p, x) (a, y) =
            (Q⁻¹).val (((linUnk u v w).symm (.inl p), x.2), x.1)
              (((linEqn u v w).symm (.inl (.inl a)), y.2), y.1) :=
  ⟨linSize_le u v w hbal hz hz', isUnit_linSquare_iff hz hz' L,
    fun Q hQ p a x y => lin_anchor_coeff hz hz' L Q hQ p a x y⟩

end

end Counting.AnchorBlock
