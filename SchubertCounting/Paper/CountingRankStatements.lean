module

public import SchubertCounting.Paper.CountingRankSetup

/-!
# The maximum normalized rank and the common domain of matrix evaluations (statements)

* `SecondRank` is the **maximum normalized rank**: for `n × n` matrices `C_i` over `𝔻` and a finite
  field `k`, the maximum over `h ≥ 1`, finite extensions `K` of `k` and `Y_i ∈ Mat_h(K)` of
  `h⁻¹ rank_{𝔻_K} M(Y)` is an integer `t`, attained at some `h ≤ t + 1`, and
  `t = n - max_L (dim L - dim C(L))`; among the subspaces `L ⊆ 𝔻ⁿ` attaining the
  maximum there is a smallest one.
* `CommonDomain` is the first assertion of the **common domain**: finitely many rational expressions
  defined over `𝔻` (the entries of matrices `E t`) are defined at the generic `ℓ × ℓ` matrices
  `X_i` (`genMatrix`) for some `ℓ ≥ 1`, and the evaluated ranks are `ℓ` times the ranks over `𝔻`.
* `RationalIdentity` is its identity assertion: two expressions with the same value in `𝔻` have
  the same value at every matrix substitution, over any field, where both are defined.
* `CommonPencil` is its second paragraph (mathematical content): invertible affine pencils over
  `𝔻` of total order `N` have a common invertible evaluation `U_i ↦ Z_i` (`pencilAt`) at some
  size `ℓ ≤ N + 2` over a finite extension of a finite field `k`.

The algorithmic assertions (the deterministic polynomial-time computations of the smallest
subspace, of a maximizing substitution and of the common evaluation, with the field convention
of the lattice optimizer) are treated separately, in polynomial time.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix Module

variable {k : Type*} [Field k] {r : ℕ}

/-- The conclusions of the **maximum normalized rank** statement for `C` with maximum normalized
rank `t` and smallest maximizing subspace `L`. -/
def SecondRankAt {F : Type*} [Fintype F] {n : ℕ} (C : F → Matrix (Fin n) (Fin n) (SkewD k r))
    (t : ℕ) (L : Submodule (SkewD k r)ᵐᵒᵖ (Fin n → SkewD k r)) : Prop :=
  (∀ (h : ℕ) (K : Type) [Field K] [Algebra k K] [FiniteDimensional k K]
    (Y : F → Matrix (Fin h) (Fin h) K), rightRank (secondMat K C Y) ≤ t * h) ∧
  (∃ (h : ℕ) (K : Type) (_ : Field K) (_ : Algebra k K) (_ : FiniteDimensional k K)
    (Y : F → Matrix (Fin h) (Fin h) K),
      0 < h ∧ h ≤ t + 1 ∧ rightRank (secondMat K C Y) = t * h) ∧
  (t : ℤ) = n - defect C L ∧ (∀ L', defect C L' ≤ defect C L) ∧
  ∀ L', defect C L' = defect C L → L ≤ L'

/-- **The maximum normalized rank.** -/
def SecondRank : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (r n : ℕ) (F : Type) [Fintype F]
    (C : F → Matrix (Fin n) (Fin n) (SkewD k r)), ∃ t L, SecondRankAt C t L

variable (k r) in
/-- The generic `ℓ × ℓ` matrix `X_i` over the field `F_ℓ` of rational functions in the entries of
`r` generic matrices. -/
noncomputable def genMatrix (ℓ : ℕ) (i : Fin r) : Matrix (Fin ℓ) (Fin ℓ) (GenField k r ℓ) :=
  fun p q => algebraMap (MvPolynomial (Fin r × Fin ℓ × Fin ℓ) k) (GenField k r ℓ)
    (MvPolynomial.X (i, p, q))

/-- The conclusions of the first assertion of the common domain at size `ℓ`, for matrices `E t` of
rational expressions. -/
def CommonDomainAt (ℓ : ℕ) {κ : Type*} {m n : κ → ℕ}
    (E : (t : κ) → Matrix (Fin (m t)) (Fin (n t)) (RatExpr k (Fin r))) : Prop :=
  (∀ t i j, ∃ y, (E t i j).Eval (algebraMap k (Matrix (Fin ℓ) (Fin ℓ) (GenField k r ℓ)))
    (genMatrix k r ℓ) y) ∧
  ∀ t (M : Matrix (Fin (m t)) (Fin (n t)) (SkewD k r))
    (Mℓ : Matrix (Fin (m t)) (Fin (n t)) (Matrix (Fin ℓ) (Fin ℓ) (GenField k r ℓ))),
    (∀ i j, (E t i j).Eval (constD k r) (letterD k r) (M i j)) →
    (∀ i j, (E t i j).Eval (algebraMap k _) (genMatrix k r ℓ) (Mℓ i j)) →
      (flatMat Mℓ).rank = ℓ * rightRank M

/-- **The common domain**, first assertion, over a finite field `k`: finitely many rational
expressions defined over `𝔻` admit a simultaneous evaluation at generic matrices of some size
`ℓ ≥ 1`, at which the ranks of the given matrices of expressions are multiplied by `ℓ`. -/
def CommonDomain : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (r : ℕ) (κ : Type) [Fintype κ] (m n : κ → ℕ)
    (E : (t : κ) → Matrix (Fin (m t)) (Fin (n t)) (RatExpr k (Fin r))),
    (∀ t i j, ∃ x, (E t i j).Eval (constD k r) (letterD k r) x) →
    ∃ ℓ : ℕ, 0 < ℓ ∧ CommonDomainAt ℓ E

/-- **The common domain**, identity assertion: rational identities over `𝔻` hold at every matrix
substitution, over any field `K ⊇ k`, at which all indicated inverses exist. -/
def RationalIdentity : Prop :=
  ∀ (k : Type) [Field k] (r : ℕ) (e e' : RatExpr k (Fin r)) (x : SkewD k r),
    e.Eval (constD k r) (letterD k r) x → e'.Eval (constD k r) (letterD k r) x →
    ∀ (K : Type) [Field K] [Algebra k K] (ℓ : ℕ) (Z : Fin r → Matrix (Fin ℓ) (Fin ℓ) K)
      (y y' : Matrix (Fin ℓ) (Fin ℓ) K),
      e.Eval (algebraMap k (Matrix (Fin ℓ) (Fin ℓ) K)) Z y →
        e'.Eval (algebraMap k (Matrix (Fin ℓ) (Fin ℓ) K)) Z y' → y = y'

/-- An affine pencil `B₀ + ∑_i B_i U_i` evaluated at matrices `U_i ↦ Z_i ∈ Mat_ℓ(K)`:
`B₀ ⊗ I + ∑_i B_i ⊗ Z_i`. -/
def pencilAt {K : Type*} [Field K] [Algebra k K] {m n ℓ : ℕ}
    (B : Option (Fin r) → Matrix (Fin m) (Fin n) k) (Z : Fin r → Matrix (Fin ℓ) (Fin ℓ) K) :
    Matrix (Fin m × Fin ℓ) (Fin n × Fin ℓ) K := fun p q =>
  algebraMap k K (B none p.1 q.1) * (1 : Matrix (Fin ℓ) (Fin ℓ) K) p.2 q.2 +
    ∑ i, algebraMap k K (B (some i) p.1 q.1) * Z i p.2 q.2

/-- **The common domain**, second paragraph (mathematical content): invertible affine pencils over
`𝔻` of total order `N` have a common invertible evaluation at some size `ℓ ≤ N + 2` over a finite
extension of the finite field `k`. -/
def CommonPencil : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (r : ℕ) (κ : Type) [Fintype κ] (m : κ → ℕ)
    (B : (t : κ) → Option (Fin r) → Matrix (Fin (m t)) (Fin (m t)) k),
    (∀ t, IsUnit (evalPencil (B t) (letterD k r))) →
    ∃ (ℓ : ℕ) (K : Type) (_ : Field K) (_ : Algebra k K) (_ : FiniteDimensional k K)
      (Z : Fin r → Matrix (Fin ℓ) (Fin ℓ) K),
      0 < ℓ ∧ ℓ ≤ ∑ t, m t + 2 ∧ ∀ t, IsUnit (pencilAt (B t) Z)

/-- **The common domain** (all assertions). -/
def CommonDomainAll : Prop := CommonDomain ∧ RationalIdentity ∧ CommonPencil

end Counting
