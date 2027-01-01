module

public import SchubertCounting.Paper.CountingRankEvalDomainDefined
public import SchubertCounting.Paper.CountingRankEvalDomainFactor

/-!
# The common domain and the ranks at generic matrices

**The common domain**, first assertion, from the common invertible evaluation
(`Counting.commonDomain_of_commonPencil : CommonPencil → CommonDomain`).

For each matrix `M` of rank `ρ` over `𝔻` choose a rank certificate
`M = A B`, `P A = I_ρ`, `B Q = I_ρ` (`exists_rank_factor`; a full square of order `ρ`
chosen by elimination, with its inversion) and expressions for the entries of `A, B, P, Q`.
All these expressions and the given ones are defined at the generic matrices of some size
`ℓ ≥ 1` (`exists_generic_defined`), the three identities persist there (`rationalIdentity`), and
so the flattened evaluation of `M` has rank exactly `ℓ ρ` (`rank_mul_eq_of_inverses`).
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

/-- A matrix identity `Z = X Y` over `𝔻` among values of expressions persists at every matrix
substitution at which all the expressions are defined. -/
theorem mul_eq_of_identity {k : Type} [Field k] {r ℓ : ℕ} {K : Type} [Field K] [Algebra k K]
    {W : Fin r → Matrix (Fin ℓ) (Fin ℓ) K} {p q : Type*} {d : ℕ}
    {eX : p → Fin d → RatExpr k (Fin r)} {eY : Fin d → q → RatExpr k (Fin r)}
    {eZ : p → q → RatExpr k (Fin r)} {X : Matrix p (Fin d) (SkewD k r)}
    {Y : Matrix (Fin d) q (SkewD k r)} {Z : Matrix p q (SkewD k r)}
    (hX : ∀ i c, (eX i c).Eval (constD k r) (letterD k r) (X i c))
    (hY : ∀ c j, (eY c j).Eval (constD k r) (letterD k r) (Y c j))
    (hZ : ∀ i j, (eZ i j).Eval (constD k r) (letterD k r) (Z i j)) (hXY : Z = X * Y)
    {Xg : Matrix p (Fin d) (Matrix (Fin ℓ) (Fin ℓ) K)}
    {Yg : Matrix (Fin d) q (Matrix (Fin ℓ) (Fin ℓ) K)}
    {Zg : Matrix p q (Matrix (Fin ℓ) (Fin ℓ) K)}
    (hXg : ∀ i c, (eX i c).Eval (algebraMap k (Matrix (Fin ℓ) (Fin ℓ) K)) W (Xg i c))
    (hYg : ∀ c j, (eY c j).Eval (algebraMap k (Matrix (Fin ℓ) (Fin ℓ) K)) W (Yg c j))
    (hZg : ∀ i j, (eZ i j).Eval (algebraMap k (Matrix (Fin ℓ) (Fin ℓ) K)) W (Zg i j)) :
    Zg = Xg * Yg := by
  ext1 i j
  have h1 := eval_sumExpr (constD k r) (letterD k r) (fun c => .mul (eX i c) (eY c j))
    (fun c => X i c * Y c j) fun c => .mul (hX i c) (hY c j)
  have h2 := eval_sumExpr (algebraMap k (Matrix (Fin ℓ) (Fin ℓ) K)) W
    (fun c => .mul (eX i c) (eY c j)) (fun c => Xg i c * Yg c j) fun c => .mul (hXg i c) (hYg c j)
  rw [← Matrix.mul_apply, ← hXY] at h1
  rw [Matrix.mul_apply]
  exact rationalIdentity k r _ _ _ (hZ i j) h1 K ℓ W _ _ (hZg i j) h2

/-- The constant expression with value the `(c, c')` entry of the identity matrix. -/
def oneExpr {k : Type*} [Field k] {ι : Type*} {d : Type*} [DecidableEq d] (c c' : d) :
    RatExpr k ι :=
  .const (if c = c' then 1 else 0)

/-- The constant expression `oneExpr c c'` evaluates to the `(c, c')` entry of `I`. -/
theorem eval_oneExpr {k : Type*} [Field k] {ι : Type*} {R : Type*} [Ring R] (φ : k →+* R)
    (X : ι → R) {d : Type*} [DecidableEq d] (c c' : d) :
    (oneExpr (k := k) c c').Eval φ X ((1 : Matrix d d R) c c') := by
  have := RatExpr.Eval.const (c := ⇑φ) (X := X) (if c = c' then (1 : k) else 0)
  have e : (1 : Matrix d d R) c c' = φ (if c = c' then 1 else 0) := by
    by_cases h : c = c' <;> simp [h, Matrix.one_apply]
  rw [e]
  exact this

/-- **The common domain**, first assertion, from the common invertible evaluation. -/
theorem commonDomain_of_commonPencil (hP : CommonPencil) : CommonDomain := by
  intro k _ _ r κ _ m n E hE
  classical
  choose M hM using hE
  let Mt : (t : κ) → Matrix (Fin (m t)) (Fin (n t)) (SkewD k r) := fun t => of (M t)
  let ρ : κ → ℕ := fun t => rightRank (Mt t)
  choose A B P Q hAB hPA hBQ using fun t => exists_rank_factor (Mt t)
  choose eA heA using fun t i c => exists_eval_skewD (A t i c)
  choose eB heB using fun t c j => exists_eval_skewD (B t c j)
  choose eP heP using fun t c i => exists_eval_skewD (P t c i)
  choose eQ heQ using fun t j c => exists_eval_skewD (Q t j c)
  let g : ((Σ t, Fin (m t) × Fin (n t)) ⊕ (Σ t, Fin (m t) × Fin (ρ t)) ⊕
      (Σ t, Fin (ρ t) × Fin (n t)) ⊕ (Σ t, Fin (ρ t) × Fin (m t)) ⊕
      (Σ t, Fin (n t) × Fin (ρ t))) → RatExpr k (Fin r) :=
    Sum.elim (fun p => E p.1 p.2.1 p.2.2) <| Sum.elim (fun p => eA p.1 p.2.1 p.2.2) <|
      Sum.elim (fun p => eB p.1 p.2.1 p.2.2) <| Sum.elim (fun p => eP p.1 p.2.1 p.2.2)
        (fun p => eQ p.1 p.2.1 p.2.2)
  have hg : ∀ j, ∃ x, (g j).Eval (constD k r) (letterD k r) x := by
    rintro (p | p | p | p | p)
    exacts [⟨_, hM p.1 p.2.1 p.2.2⟩, ⟨_, heA p.1 p.2.1 p.2.2⟩, ⟨_, heB p.1 p.2.1 p.2.2⟩,
      ⟨_, heP p.1 p.2.1 p.2.2⟩, ⟨_, heQ p.1 p.2.1 p.2.2⟩]
  obtain ⟨ℓ, hℓ, hdef⟩ := exists_generic_defined hP g hg
  refine ⟨ℓ, hℓ, fun t i j => hdef (.inl ⟨t, i, j⟩), ?_⟩
  intro t M' Mℓ hM' hMℓ
  have hMM : M' = Mt t := by
    funext i j
    exact (hM' i j).unique (hM t i j)
  subst hMM
  choose y hy using hdef
  let Ag : Matrix (Fin (m t)) (Fin (ρ t)) _ := fun i c => y (.inr (.inl ⟨t, i, c⟩))
  let Bg : Matrix (Fin (ρ t)) (Fin (n t)) _ := fun c j => y (.inr (.inr (.inl ⟨t, c, j⟩)))
  let Pg : Matrix (Fin (ρ t)) (Fin (m t)) _ := fun c i => y (.inr (.inr (.inr (.inl ⟨t, c, i⟩))))
  let Qg : Matrix (Fin (n t)) (Fin (ρ t)) _ := fun j c => y (.inr (.inr (.inr (.inr ⟨t, j, c⟩))))
  have hAg : ∀ i c, (eA t i c).Eval _ _ (Ag i c) := fun i c => hy (.inr (.inl ⟨t, i, c⟩))
  have hBg : ∀ c j, (eB t c j).Eval _ _ (Bg c j) := fun c j => hy (.inr (.inr (.inl ⟨t, c, j⟩)))
  have hPg : ∀ c i, (eP t c i).Eval _ _ (Pg c i) := fun c i =>
    hy (.inr (.inr (.inr (.inl ⟨t, c, i⟩))))
  have hQg : ∀ j c, (eQ t j c).Eval _ _ (Qg j c) := fun j c =>
    hy (.inr (.inr (.inr (.inr ⟨t, j, c⟩))))
  have h1 : Mℓ = Ag * Bg :=
    mul_eq_of_identity (heA t) (heB t) (fun i j => hM t i j) (hAB t) hAg hBg hMℓ
  have h2 : (1 : Matrix (Fin (ρ t)) (Fin (ρ t)) _) = Pg * Ag :=
    mul_eq_of_identity (heP t) (heA t) (fun c c' => eval_oneExpr _ _ c c') (hPA t).symm hPg hAg
      fun c c' => eval_oneExpr _ _ c c'
  have h3 : (1 : Matrix (Fin (ρ t)) (Fin (ρ t)) _) = Bg * Qg :=
    mul_eq_of_identity (heB t) (heQ t) (fun c c' => eval_oneExpr _ _ c c') (hBQ t).symm hBg hQg
      fun c c' => eval_oneExpr _ _ c c'
  rw [h1, flatMat_mul, rank_mul_eq_of_inverses _ _ (flatMat Pg) (flatMat Qg)
    (by rw [← flatMat_mul, ← h2, flatMat_one]) (by rw [← flatMat_mul, ← h3, flatMat_one])]
  simp [ρ, mul_comm]

end Counting
