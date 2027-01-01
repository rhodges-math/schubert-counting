module

public import SchubertCounting.Paper.CountingFPImpSearch

/-!
# The spans of the search as kernels of block matrices

The tests of the search for an improving product (`Counting.FPNormRank.impRun`) compare sums of
spaces `P(V_js)`, where `V_js` is the space of the points along the directions `js`
(`Counting.FPNormRank.chainSub`) and `P` is `M` or a direction `Δ_j`. Such a sum is the image of the
kernel of one block matrix (`Counting.FPNormRank.progMat`): one chain of equations
`M x_0 = 0`, `M x_{p+1} = Δ_{j_{p+1}} x_p` per summand, in `N` slots, and one more row of blocks
reading `P x_l` off each chain. Its dimension is then a difference of two ranks:

* `Counting.FPNormRank.mem_chainSub_iff_seq`: the points along `js` as ends of sequences;
* `Counting.FPNormRank.rightRank_progMat`: **`rank (with the reading row) = rank (without it) +
  dim Σ_i P_i(V_{js_i})`**.
-/

@[expose] public section

namespace Counting

namespace FPNormRank

open SkewFields Matrix Module

section Chains

variable {R : Type*} [DivisionRing R] {σ τ : Type*} [Fintype σ] [Fintype τ] {J : Type*}
  (M : Matrix τ σ R) (Δ : J → Matrix τ σ R)

omit [Fintype τ] in
/-- **The points along `js` are the ends `x_l` of the sequences with `M x_0 = 0` and
`M x_{p+1} = Δ_{j_{p+1}} x_p`**, the directions read in the order of application. -/
theorem mem_chainSub_iff_seq {js : List J} {x : σ → R} :
    x ∈ chainSub M Δ js ↔ ∃ xs : ℕ → σ → R, M *ᵥ xs 0 = 0 ∧
      (∀ p j, js.reverse[p]? = some j → M *ᵥ xs (p + 1) = Δ j *ᵥ xs p) ∧
      xs js.length = x := by
  induction js generalizing x with
  | nil =>
    constructor
    · intro h
      exact ⟨fun _ => x, mem_rightKer.1 h, fun p j hp => by simp at hp, rfl⟩
    · rintro ⟨xs, h0, -, rfl⟩
      exact mem_rightKer.2 h0
  | cons j js ih =>
    have hrev : ∀ p, (j :: js).reverse[p]? =
        if p < js.length then js.reverse[p]? else if p = js.length then some j else none := by
      intro p
      rw [List.reverse_cons]
      split_ifs with h1 h2
      · rw [List.getElem?_append_left (by simpa using h1)]
      · subst h2
        rw [List.getElem?_append_right (by simp)]
        simp
      · rw [List.getElem?_append_right (by simp; omega)]
        simp only [List.length_reverse, List.getElem?_singleton]
        rw [ite_eq_right (by omega)]
    constructor
    · rintro ⟨y, hy, hxy⟩
      obtain ⟨xs, h0, hs, hl⟩ := ih.1 hy
      refine ⟨fun p => if p = js.length + 1 then x else xs p, ?_, fun p j' hp => ?_, by simp⟩
      · simpa using h0
      · rw [hrev] at hp
        split_ifs at hp with h1 h2
        · simp only [show p + 1 ≠ js.length + 1 by omega, show p ≠ js.length + 1 by omega,
            ite_false]
          exact hs p j' hp
        · cases hp
          subst h2
          simp only [ite_true, show js.length ≠ js.length + 1 by omega, ite_false, hl]
          exact hxy.symm
    · rintro ⟨xs, h0, hs, hl⟩
      have hy : xs js.length ∈ chainSub M Δ js := ih.2 ⟨xs, h0, fun p j' hp => by
        have hp' : p < js.length := by
          by_contra hc
          rw [List.getElem?_eq_none (by simp; omega)] at hp
          cases hp
        exact hs p j' (by rw [hrev, ite_eq_left hp', hp]), rfl⟩
      refine ⟨_, hy, ?_⟩
      rw [mulVecRight_apply, mulVecRight_apply, ← hl]
      exact (hs js.length j (by rw [hrev]; simp)).symm

end Chains

section Blocks

variable {R : Type*} [Ring R] {σ τ J : Type*}
  (M : Matrix τ σ R) (Δ : J → Matrix τ σ R)

/-! ### The block matrix -/

/-- The block of the chain equations along `js` in slot `q`, column slot `q'`: `M` on the
diagonal and `-Δ_{j_q}` below it, for the slots `q ≤ |js|`. -/
def chainBlk (js : List J) {N : ℕ} (q q' : Fin N) : Matrix τ σ R :=
  if (q : ℕ) ≤ js.length ∧ q' = q then M
  else if (q : ℕ) ≤ js.length ∧ (q' : ℕ) + 1 = q then
    (js.reverse[(q' : ℕ)]?).elim 0 fun j => -Δ j
  else 0

/-- The reading map: `M` for `none`, `Δ_j` for `some j`. -/
def ptMat (o : Option J) : Matrix τ σ R := o.elim M Δ

/-- The blocks: chain `i` in the slots `some (i, q)`, the reading row in `none` (when `rd`). -/
def progBlk {r N : ℕ} (L : Fin r → List J × Option J) (rd : Bool) :
    Option (Fin r × Fin N) → Option (Fin r × Fin N) → Matrix τ σ R
  | some (i, q), some (i', q') => if i = i' then chainBlk M Δ (L i).1 q q' else 0
  | none, some (i', q') => if rd ∧ (q' : ℕ) = (L i').1.length then ptMat M Δ (L i').2 else 0
  | _, _ => 0

/-- **The block matrix of the chains `L i` with `N` slots**, with or without the reading row. -/
def progMat {r : ℕ} (N : ℕ) (L : Fin r → List J × Option J) (rd : Bool) :
    Matrix (Option (Fin r × Fin N) × τ) (Option (Fin r × Fin N) × σ) R :=
  fun p q => progBlk M Δ L rd p.1 q.1 p.2 q.2

/-- The reading row alone. -/
def ptRow {r : ℕ} (N : ℕ) (L : Fin r → List J × Option J) :
    Matrix τ (Option (Fin r × Fin N) × σ) R :=
  fun t q => progBlk M Δ L true none q.1 t q.2

end Blocks

variable {R : Type*} [DivisionRing R] {σ τ : Type*} [Fintype σ] [Fintype τ] {J : Type*}
  (M : Matrix τ σ R) (Δ : J → Matrix τ σ R)

omit [Fintype τ] in
/-- A matrix that is either `A` or zero acts on a vector as `A` or as zero. -/
theorem ite_mulVec_zero (c : Prop) [Decidable c] (A : Matrix τ σ R) (x : σ → R) :
    (if c then A else 0) *ᵥ x = if c then A *ᵥ x else 0 := by
  split_ifs <;> simp

variable {r N : ℕ} (L : Fin r → List J × Option J)

omit [Fintype τ] in
/-- Products with a block matrix, block by block. -/
theorem progMat_mulVec (rd : Bool) (X : Option (Fin r × Fin N) × σ → R) (u t) :
    (progMat M Δ N L rd *ᵥ X) (u, t) =
      ∑ v, (progBlk M Δ L rd u v *ᵥ fun s => X (v, s)) t := by
  simp only [mulVec, dotProduct, progMat, Fintype.sum_prod_type]

omit [Fintype τ] in
/-- Products with the reading row, block by block. -/
theorem ptRow_mulVec (X : Option (Fin r × Fin N) × σ → R) (t) :
    (ptRow M Δ N L *ᵥ X) t = ∑ v, (progBlk M Δ L true none v *ᵥ fun s => X (v, s)) t := by
  simp only [mulVec, dotProduct, ptRow, Fintype.sum_prod_type]

omit [Fintype τ] in
/-- **The kernel with the reading row is the kernel without it, cut by the reading row.** -/
theorem rightKer_progMat_true :
    rightKer (progMat M Δ N L true) =
      rightKer (progMat M Δ N L false) ⊓ rightKer (ptRow M Δ N L) := by
  ext X
  simp only [Submodule.mem_inf, mem_rightKer]
  have hs : ∀ a b t, (progMat M Δ N L true *ᵥ X) (some (a, b), t) =
      (progMat M Δ N L false *ᵥ X) (some (a, b), t) := by
    intro a b t
    simp only [progMat_mulVec, Fintype.sum_option]
    rfl
  have hn : ∀ t, (progMat M Δ N L true *ᵥ X) (none, t) = (ptRow M Δ N L *ᵥ X) t := by
    intro t
    rw [progMat_mulVec, ptRow_mulVec]
  have hn' : ∀ t, (progMat M Δ N L false *ᵥ X) (none, t) = 0 := by
    intro t
    simp only [progMat_mulVec, Fintype.sum_option, progBlk, Bool.false_eq_true, false_and,
      ite_false, zero_mulVec, Pi.zero_apply, Finset.sum_const_zero, add_zero]
  constructor
  · intro h
    refine ⟨funext fun ⟨u, t⟩ => ?_, funext fun t => ?_⟩
    · cases u with
      | none => exact hn' t
      | some ab => rw [← hs]; exact congrFun h _
    · rw [← hn]; exact congrFun h _
  · rintro ⟨h1, h2⟩
    funext ⟨u, t⟩
    cases u with
    | none => rw [hn]; exact congrFun h2 t
    | some ab => rw [hs]; exact congrFun h1 _

omit [Fintype τ] in
/-- **The rank with the reading row exceeds the rank without it by the dimension of the read
space.** -/
theorem rightRank_progMat_true :
    rightRank (progMat M Δ N L true) = rightRank (progMat M Δ N L false) +
      finrank Rᵐᵒᵖ
        ((rightKer (progMat M Δ N L false)).map (mulVecRight (ptRow M Δ N L))) := by
  have h1 := rightRank_add_rightNullity (progMat M Δ N L true)
  have h2 := rightRank_add_rightNullity (progMat M Δ N L false)
  have h3 := finrank_eq_map_add (ptRow M Δ N L) (rightKer (progMat M Δ N L false))
  have e1 : rightNullity (progMat M Δ N L true) = finrank Rᵐᵒᵖ
      (rightKer (progMat M Δ N L false) ⊓ rightKer (ptRow M Δ N L) :
        Submodule Rᵐᵒᵖ _) := by
    rw [rightNullity, rightKer_progMat_true]
  have e2 : rightNullity (progMat M Δ N L false) =
      finrank Rᵐᵒᵖ (rightKer (progMat M Δ N L false)) := rfl
  omega

/-! ### The read space -/

omit [Fintype τ] in
/-- A row of chain equations: `M x_q - Δ_{j_q} x_{q-1}` in the slots `q ≤ |js|`. -/
theorem sum_chainBlk (js : List J) (v : Fin N → σ → R) (q : Fin N) :
    ∑ q', chainBlk M Δ js q q' *ᵥ v q' = if (q : ℕ) ≤ js.length then
      M *ᵥ v q + (if h : 0 < (q : ℕ) then
        (js.reverse[(q : ℕ) - 1]?).elim 0 fun j => -(Δ j *ᵥ v ⟨q - 1, by omega⟩) else 0)
      else 0 := by
  by_cases hq : (q : ℕ) ≤ js.length
  · rw [ite_eq_left hq]
    have hsplit : ∀ q', chainBlk M Δ js q q' *ᵥ v q' = (if q' = q then M *ᵥ v q' else 0) +
        (if (q' : ℕ) + 1 = q then (js.reverse[(q' : ℕ)]?).elim 0 (fun j => -(Δ j *ᵥ v q'))
          else 0) := by
      intro q'
      unfold chainBlk
      by_cases h1 : q' = q
      · subst h1
        simp [hq]
      · simp only [hq, true_and, h1, ite_false, zero_add]
        split_ifs
        · cases js.reverse[(q' : ℕ)]? <;> simp [neg_mulVec]
        · simp
    rw [Finset.sum_congr rfl fun q' _ => hsplit q', Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]
    congr 1
    split_ifs with h0
    · have hc : ∀ q' : Fin N, ((q' : ℕ) + 1 = q) ↔ q' = ⟨q - 1, by omega⟩ := fun q' => by
        rw [Fin.ext_iff]; simp only; omega
      simp only [hc, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    · exact Finset.sum_eq_zero fun q' _ => by rw [ite_eq_right (by omega)]
  · rw [ite_eq_right hq]
    refine Finset.sum_eq_zero fun q' _ => ?_
    unfold chainBlk
    simp [hq]

/-- The slots of chain `i` as a sequence (zero past the last slot). -/
def slotSeq (X : Option (Fin r × Fin N) × σ → R) (i : Fin r) (p : ℕ) : σ → R :=
  if h : p < N then fun s => X (some (i, ⟨p, h⟩), s) else 0

omit [Fintype τ] in
/-- **The kernel without the reading row: every chain satisfies its equations.** -/
theorem mem_rightKer_progMat_false (X : Option (Fin r × Fin N) × σ → R) :
    X ∈ rightKer (progMat M Δ N L false) ↔ ∀ i (q : Fin N),
      ∑ q', chainBlk M Δ (L i).1 q q' *ᵥ (fun s => X (some (i, q'), s)) = 0 := by
  have hrow : ∀ i q t, (progMat M Δ N L false *ᵥ X) (some (i, q), t) =
      (∑ q', chainBlk M Δ (L i).1 q q' *ᵥ (fun s => X (some (i, q'), s))) t := by
    intro i q t
    rw [progMat_mulVec, Fintype.sum_option, Finset.sum_apply]
    simp only [progBlk, zero_mulVec, Pi.zero_apply, zero_add, Fintype.sum_prod_type,
      ite_mulVec_zero]
    rw [Finset.sum_eq_single i (fun i' _ h => by simp [Ne.symm h]) (by simp)]
    simp
  rw [mem_rightKer]
  constructor
  · intro h i q
    funext t
    rw [← hrow]
    exact congrFun h _
  · intro h
    funext ⟨u, t⟩
    cases u with
    | none =>
      simp [progMat_mulVec, Fintype.sum_option, progBlk]
    | some iq =>
      obtain ⟨i, q⟩ := iq
      rw [hrow, h i q]
      rfl

end FPNormRank

end Counting
