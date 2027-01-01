module

public import SchubertCounting.Paper.CountingFPImpTest
public import SchubertCounting.Paper.CountingFPNormRankSys

/-!
# Chain rank queries as substitutions

The chain blocks are the current substitution, signed matrix units, or zero. Reindexing
their rows and columns presents the entire chain matrix as a single tensor substitution.
-/

@[expose] public section

namespace Counting

namespace FPNormRank

open SkewFields Matrix Module

section Blocks

variable {R S : Type*} [Ring R] [Ring S] {σ τ σ' τ' J : Type*} {r N : ℕ}
  (f : Matrix τ σ R →+ Matrix τ' σ' S) (M : Matrix τ σ R) (Δ : J → Matrix τ σ R)

private theorem map_chainBlk (js : List J) (p q : Fin N) :
    f (chainBlk M Δ js p q) = chainBlk (f M) (fun j => f (Δ j)) js p q := by
  simp only [chainBlk]
  split_ifs
  · rfl
  · cases js.reverse[(q : ℕ)]? <;> simp
  · exact map_zero f

/-- Applying an additive map to a chain block acts on the two kinds of matrices it uses. -/
theorem map_progBlk (L : Fin r → List J × Option J) (rd : Bool)
    (p q : Option (Fin r × Fin N)) :
    f (progBlk M Δ L rd p q) = progBlk (f M) (fun j => f (Δ j)) L rd p q := by
  rcases p with _ | ⟨i, p⟩ <;> rcases q with _ | ⟨j, q⟩
  · exact map_zero f
  · simp only [progBlk]
    split_ifs
    · cases (L j).2 <;> rfl
    · exact map_zero f
  · exact map_zero f
  · simp only [progBlk]
    split_ifs
    · exact map_chainBlk f M Δ _ _ _
    · exact map_zero f

end Blocks

/-- The coefficient matrices of a direction are zero except for its designated matrix unit. -/
def dirCoeffs (K : Type*) [Zero K] [One K] {F : Type*} [DecidableEq F] {h : ℕ}
    (d : F × Fin h × Fin h) : Matrix (Fin h) (Fin h) (F → K) :=
  fun a b f => if f = d.1 ∧ a = d.2.1 ∧ b = d.2.2 then 1 else 0

section Tensor

variable {K E F : Type*} [Field K] [DivisionRing E] [Algebra K E]
  [Fintype F] [DecidableEq F] {n h : ℕ}

/-- The additive map taking coefficient matrices to their tensor substitution. -/
def tensCoeffs (C : F → Matrix (Fin n) (Fin n) E) :
    Matrix (Fin h) (Fin h) (F → K) →+ Matrix (Fin n × Fin h) (Fin n × Fin h) E where
  toFun Z := tensMat C fun f => Z.map (· f)
  map_zero' := by ext p q; simp [tensMat]
  map_add' Z W := by
    ext p q
    simp [tensMat, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

omit [DecidableEq F] in
/-- Tensoring the coefficients of the current substitution gives the current matrix. -/
theorem tensCoeffs_current (C : F → Matrix (Fin n) (Fin n) E)
    (Y : F → Matrix (Fin h) (Fin h) K) :
    tensCoeffs C (fun a b f => Y f a b) = tensMat C Y := rfl

/-- Tensoring the coefficients of a direction gives its tensor matrix. -/
theorem tensCoeffs_dir (C : F → Matrix (Fin n) (Fin n) E) (d : F × Fin h × Fin h) :
    tensCoeffs C (dirCoeffs K d) = dirMat C d := by
  ext p q
  by_cases hab : p.2 = d.2.1 ∧ q.2 = d.2.2 <;>
    simp [tensCoeffs, tensMat, dirCoeffs, dirMat, hab, apply_ite]

end Tensor

/-- Slots read in row-major order, with the reading slot first. -/
def impSlotEquiv (r N h : ℕ) : Option (Fin r × Fin N) × Fin h ≃ Fin ((r * N + 1) * h) :=
  (Equiv.prodCongr ((Equiv.optionCongr finProdFinEquiv).trans (finSuccEquiv _).symm)
    (Equiv.refl _)).trans finProdFinEquiv

/-- Move the first tensor coordinate ahead of the slot and second tensor coordinate. -/
def progIndex (n r N h : ℕ) :
    Option (Fin r × Fin N) × (Fin n × Fin h) ≃ Fin n × Fin ((r * N + 1) * h) where
  toFun p := (p.2.1, impSlotEquiv r N h (p.1, p.2.2))
  invFun q :=
    let s := (impSlotEquiv r N h).symm q.2
    (s.1, q.1, s.2)
  left_inv := by rintro ⟨i, p, a⟩; simp
  right_inv := by rintro ⟨p, i⟩; simp

variable {K E F : Type*} [Field K] [DivisionRing E] [Algebra K E]
  [Fintype F] [DecidableEq F] {n h : ℕ}

/-- The coefficient matrices of the chain equations and reading row as a substitution. -/
def chainSubstitution (Y : F → Matrix (Fin h) (Fin h) K)
    (N : ℕ) (Ls : List (List (F × Fin h × Fin h) × Option (F × Fin h × Fin h))) (rd : Bool) :
    F → Matrix (Fin ((Ls.length * N + 1) * h)) (Fin ((Ls.length * N + 1) * h)) K :=
  fun f p q =>
    let u := (impSlotEquiv Ls.length N h).symm p
    let v := (impSlotEquiv Ls.length N h).symm q
    progBlk (fun a b f' => Y f' a b) (dirCoeffs K) Ls.get rd u.1 v.1 u.2 v.2 f

/-- **The chain matrix is a tensor substitution after reindexing.** -/
theorem progMat_eq_tensMat (C : F → Matrix (Fin n) (Fin n) E)
    (Y : F → Matrix (Fin h) (Fin h) K)
    (N : ℕ) (Ls : List (List (F × Fin h × Fin h) × Option (F × Fin h × Fin h))) (rd : Bool) :
    progMat (tensMat C Y) (dirMat C) N Ls.get rd =
      (tensMat C (chainSubstitution Y N Ls rd)).submatrix
        (progIndex n Ls.length N h) (progIndex n Ls.length N h) := by
  ext p q
  have hb := map_progBlk (tensCoeffs C) (fun a b f => Y f a b) (dirCoeffs K) Ls.get rd p.1 q.1
  simp only [tensCoeffs_current, tensCoeffs_dir] at hb
  rw [progMat, ← hb]
  simp [tensCoeffs, tensMat, chainSubstitution, progIndex]

/-- The chain rank query as one call to the tensor rank subroutine. -/
def chainRk (B : NormRankOps K F) (Y : F → Matrix (Fin h) (Fin h) K)
    (N : ℕ) (Ls : List (List (F × Fin h × Fin h) × Option (F × Fin h × Fin h))) (rd : Bool) : ℕ :=
  B.rk ((Ls.length * N + 1) * h) (chainSubstitution Y N Ls rd)

/-- A correct tensor rank query computes the rank of the chain matrix. -/
theorem chainRk_eq {C : F → Matrix (Fin n) (Fin n) E} {B : NormRankOps K F} (hB : B.Spec C)
    (Y : F → Matrix (Fin h) (Fin h) K)
    (N : ℕ) (Ls : List (List (F × Fin h × Fin h) × Option (F × Fin h × Fin h))) (rd : Bool) :
    chainRk B Y N Ls rd = chainsRank (tensMat C Y) (dirMat C) N Ls rd := by
  rw [chainRk, hB.rk_eq, chainsRank, progMat_eq_tensMat, rightRank_submatrix_equiv]

end FPNormRank

end Counting
