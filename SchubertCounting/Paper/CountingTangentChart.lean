module

public import SchubertCounting.Paper.CountingTangentFlags
public import SchubertCounting.Paper.CountingFormsDiagonal

/-!
# The tensor of a chart: definitions and the diagonal blocks

A chart in forward product order is a product of factors `P_{s_i}` (selected letters)
and `I + E_{i+1,i}(q_j)` (omitted letters), `factorProd w ch q`. Its parameters are invertible
blocks `u j`. Reading the word forwards with the exchanges accumulated in `σ`, the `j`th shear
has the root `(p, c) = (σ(i), σ(i + 1))` and the row `ρ_j(l) = l_c - Ad_{q_j}(l_p)`
(`chartRows`).

* `chartPull κ` is the covector `dΦ* κ` in right logarithmic coordinates: the pairing of `κ`
  with the variation `E_{i+1,i}(ξ_j q_j)` of the `j`th shear, transported to its position.
* `piForm rows φ' φ` is the bilinear form of the tensor of a chart: zero diagonal blocks,
  upper blocks `ρ_i ρ_j*` for `i < j` and their negative adjoints below the diagonal.
* `SelStable`: at each selected letter, `I + E_{i,i+1}(M)` fixes the flag of the factors to its
  right.
* `factorProd_mul_apply_diag`: the diagonal blocks of `g κ` are `Γ* (dΦ* κ)`; this is the
  statement that the diagonal acts on the chart through the rows `ρ_j`.
-/

@[expose] public section

namespace Counting

open Matrix

variable {R : Type*} [CommRing R] {n h : ℕ}

/-- The sequence with first term `a` followed by `φ`. -/
def consSeq {M : Type*} (a : M) (φ : ℕ → M) : ℕ → M
  | 0 => a
  | j + 1 => φ j

/-- The first term of `consSeq`. -/
@[simp] theorem consSeq_zero {M : Type*} (a : M) (φ : ℕ → M) : consSeq a φ 0 = a := rfl

/-- The tail of `consSeq`. -/
theorem consSeq_succ_fun {M : Type*} (a : M) (φ : ℕ → M) :
    (fun j => consSeq a φ (j + 1)) = φ := rfl

/-- The row `ρ_r(l) = l_c - Ad_q(l_p)` of a diagonal root. -/
def rowAct (r : DiagRow (Fin n) R h) (l : Fin n → Matrix (Fin h) (Fin h) R) :
    Matrix (Fin h) (Fin h) R :=
  l r.c - adConj r.q (l r.p)

/-- The adjoint `ρ_r* m`: `m` at `c` minus `Ad_{q⁻¹} m` at `p`. -/
def rowAdj (r : DiagRow (Fin n) R h) (m : Matrix (Fin h) (Fin h) R) :
    Fin n → Matrix (Fin h) (Fin h) R :=
  fun k => (if r.c = k then m else 0) - if r.p = k then adConj r.q⁻¹ m else 0

/-- `Γ* φ = ∑_j ρ_j* φ_j` for a list of rows. -/
def listAdj : List (DiagRow (Fin n) R h) → (ℕ → Matrix (Fin h) (Fin h) R) →
    Fin n → Matrix (Fin h) (Fin h) R
  | [], _ => 0
  | r :: rows, φ => rowAdj r (φ 0) + listAdj rows fun j => φ (j + 1)

/-- **The tensor of a chart** as a bilinear form on lists of covectors: upper blocks
`ρ_i ρ_j*` for `i < j`, their negative adjoints below the diagonal, and zero diagonal blocks. -/
def piForm : List (DiagRow (Fin n) R h) → (ℕ → Matrix (Fin h) (Fin h) R) →
    (ℕ → Matrix (Fin h) (Fin h) R) → R
  | [], _, _ => 0
  | r :: rows, φ', φ =>
      piForm rows (fun j => φ' (j + 1)) (fun j => φ (j + 1)) +
        (φ' 0 * rowAct r (listAdj rows fun j => φ (j + 1))).trace -
        (φ 0 * rowAct r (listAdj rows fun j => φ' (j + 1))).trace

/-- The parameters of a chart as blocks. -/
def unitVals (u : ℕ → (Matrix (Fin h) (Fin h) R)ˣ) : ℕ → Matrix (Fin h) (Fin h) R :=
  fun j => (u j : Matrix (Fin h) (Fin h) R)

/-- The rows `ρ_j` of a chart in forward product order, at the roots `(σ(i), σ(i + 1))` of its
shears, where `σ` accumulates the selected exchanges. -/
def chartRows : Equiv.Perm (Fin n) → List (Fin (n - 1)) → List Bool →
    (ℕ → (Matrix (Fin h) (Fin h) R)ˣ) → List (DiagRow (Fin n) R h)
  | _, [], _, _ => []
  | _, _ :: _, [], _ => []
  | σ, i :: w, true :: ch, u => chartRows (σ * adjSwap i) w ch u
  | σ, i :: w, false :: ch, u =>
      ⟨σ (letterRight i), σ (letterLeft i), u 0,
        fun e => letterLeft_ne_letterRight i (σ.injective e).symm⟩ ::
        chartRows σ w ch fun j => u (j + 1)

/-- **The pullback `dΦ* κ`** of a covector `κ` to the chart parameters, in right logarithmic
coordinates: at the `j`th shear `I + E_{i+1,i}(q_j)` it is `q_j (g' κ')_{i,i+1}`, where `κ'` is
`κ` transported past the factors to the left and `g'` is the product of those to the right. -/
def chartPull : List (Fin (n - 1)) → List Bool → (ℕ → Matrix (Fin h) (Fin h) R) →
    Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R) → ℕ → Matrix (Fin h) (Fin h) R
  | [], _, _, _ => 0
  | _ :: _, [], _, _ => 0
  | i :: w, true :: ch, q, κ => chartPull w ch q (κ * permBlock (adjSwap i))
  | i :: w, false :: ch, q, κ =>
      consSeq (q 0 * (factorProd w ch (fun j => q (j + 1)) * κ) (letterLeft i) (letterRight i))
        (chartPull w ch (fun j => q (j + 1)) (κ * shear (letterRight i) (letterLeft i) (q 0)))

/-- **The stabilizer hypothesis along a word:** at each selected letter `s_i`, the shear
`I + E_{i,i+1}(M)` fixes the flag of the product of the factors to its right, for every block
`M`. -/
def SelStable {Q : Type*} [Ring Q] : List (Fin (n - 1)) → List Bool → (ℕ → Q) → Prop
  | [], _, _ => True
  | _ :: _, [], _ => True
  | i :: w, true :: ch, q =>
      (∀ M : Q, ∃ β : Matrix (Fin n) (Fin n) Q, IsUpper β ∧
        (single (letterLeft i) (letterRight i) M : Matrix (Fin n) (Fin n) Q) * factorProd w ch q =
          factorProd w ch q * β) ∧ SelStable w ch q
  | _ :: w, false :: ch, q => SelStable w ch fun j => q (j + 1)

/-- The block trace against `E_{cp}(Y)`. -/
theorem btr_mul_single (N : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)) (c p : Fin n)
    (Y : Matrix (Fin h) (Fin h) R) : btr (N * single c p Y) = (N p c * Y).trace := by
  rw [btr, Finset.sum_eq_single p]
  · simp
  · intro k _ hk
    simp [mul_single_entry, Ne.symm hk]
  · simp

/-- The block trace against a block diagonal matrix. -/
theorem btr_mul_diagonal (N : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R))
    (d : Fin n → Matrix (Fin h) (Fin h) R) :
    btr (N * diagonal d) = ∑ k, (N k k * d k).trace := by
  simp [btr, Matrix.mul_diagonal]

/-- A selected letter forces the transported covector to vanish in the simple lower block: if
`I + E_{p,c}(M)` fixes the flag of `g` for every `M`, then `(g κ)_{c,p} = 0` for every covector
`κ` at `g`. -/
theorem mul_apply_eq_zero_of_stable {g κ : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)}
    {p c : Fin n}
    (hst : ∀ M : Matrix (Fin h) (Fin h) R, ∃ β : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R),
      IsUpper β ∧ (single p c M : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)) * g = g * β)
    (hκ : IsStrictUpperTri (κ * g)) : (g * κ) c p = 0 := by
  refine eq_zero_of_trace_mul fun M => ?_
  obtain ⟨β, hβ, e⟩ := hst M
  have h1 : btr (κ * (single p c M * g)) = ((g * κ) c p * M).trace := by
    rw [← Matrix.mul_assoc, btr_mul_comm, ← Matrix.mul_assoc, btr_mul_single]
  rw [← h1, e, ← Matrix.mul_assoc]
  exact btr_mul_eq_zero_of_strictUpper hκ hβ

/-- **The diagonal blocks of `g κ`** for a covector `κ` at the chart point `g`: they are
`Γ* (dΦ* κ)`, read at the relabeled position. -/
theorem factorProd_mul_apply_diag (σ : Equiv.Perm (Fin n)) (w : List (Fin (n - 1)))
    (ch : List Bool) (u : ℕ → (Matrix (Fin h) (Fin h) R)ˣ)
    (κ : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R))
    (hκ : IsStrictUpperTri (κ * factorProd w ch (unitVals u))) (k : Fin n) :
    (factorProd w ch (unitVals u) * κ) k k =
      listAdj (chartRows σ w ch u) (chartPull w ch (unitVals u) κ) (σ k) := by
  induction w generalizing σ ch u κ k with
  | nil =>
    simp only [factorProd, Matrix.mul_one] at hκ
    simp [factorProd, chartRows, listAdj, hκ k k le_rfl]
  | cons i w ih =>
    cases ch with
    | nil =>
      simp only [factorProd, Matrix.mul_one] at hκ
      simp [factorProd, chartRows, listAdj, hκ k k le_rfl]
    | cons b ch =>
      cases b with
      | true =>
        simp only [factorProd, chartRows, chartPull] at hκ ⊢
        have hs : (adjSwap i).symm = adjSwap i := Equiv.symm_swap _ _
        have e := ih (σ * adjSwap i) ch u (κ * permBlock (adjSwap i))
          (by rw [Matrix.mul_assoc]; exact hκ) (adjSwap i k)
        rw [← Matrix.mul_assoc, mul_permBlock_apply, Equiv.Perm.mul_apply, adjSwap,
          Equiv.swap_apply_self, ← adjSwap] at e
        rw [Matrix.mul_assoc, permBlock_mul_apply, hs, e]
      | false =>
        simp only [factorProd, chartRows, chartPull, listAdj] at hκ ⊢
        set g := factorProd w ch fun j => unitVals u (j + 1)
        have hcp : letterRight i ≠ letterLeft i := (letterLeft_ne_letterRight i).symm
        have e := ih σ ch (fun j => u (j + 1))
          (κ * shear (letterRight i) (letterLeft i) (unitVals u 0))
          (by rw [Matrix.mul_assoc]; exact hκ) k
        change (g * (κ * shear (letterRight i) (letterLeft i) (unitVals u 0))) k k =
          listAdj (chartRows σ w ch fun j => u (j + 1)) (chartPull w ch
            (fun j => unitVals u (j + 1)) (κ * shear (letterRight i) (letterLeft i)
              (unitVals u 0))) (σ k) at e
        simp only [Pi.add_apply, consSeq_zero, consSeq_succ_fun]
        rw [← e, rowAdj, Matrix.mul_assoc, ← Matrix.mul_assoc g]
        simp only [shear, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul,
          Matrix.add_apply, mul_single_entry, single_mul_entry,
          σ.injective.eq_iff, adConj_apply, inv_inv, unitVals]
        by_cases hkc : k = letterRight i
        · subst hkc
          simp [Ne.symm hcp, add_comm]
        · by_cases hkp : k = letterLeft i
          · subst hkp
            simp only [Ne.symm hkc, ite_true, ite_false, zero_sub, add_zero]
            rw [← Matrix.mul_assoc (↑(u 0)⁻¹ : Matrix (Fin h) (Fin h) R), Units.inv_mul,
              Matrix.one_mul]
            abel
          · simp [Ne.symm hkc, Ne.symm hkp]

end Counting
