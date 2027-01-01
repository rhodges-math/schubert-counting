module

public import SchubertCounting.Paper.CountingDigitsTrialHoldsOps
public import SchubertCounting.Paper.CountingDigitsPowSub
public import SchubertCounting.Paper.CountingCompletionGenOpt

/-!
# One free rational function at two cost lists

`SysOut2 a a' N x x'`: `x = φ_a(f)` and `x' = φ_{a'}(f)` for one free rational function `f`, given
by a system affine in the signed letters with at most `N` unknowns. This is how the trial bases at
the next digit use the systems for the free rational matrices: the same system is read at the old
and at the new costs.
* closure: constants and letters (one unknown), constant multiples, negatives, sums (the unknowns
  add), products (the unknowns add, plus one), finite sums;
* `SysOut2.eq_zero`: a zero rational function stays zero; `SysOut2.ord_drop`: the order bound
  `ord φ_{a'}(f) ≥ m ord φ_a(f) - 2(N + 1)`;
* `SysOut2.piSub`: `π ↦ π^m` moves the value at `a` to the value at `ma`;
* matrices (`MatSys2`): products, identities and unitriangularity carry over from `a` to `a'`.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix CostChange

variable {k : Type} [Field k] {r : ℕ}

/-- The negative of an output: negate the output row. -/
theorem IsSysOutAt.neg (a : Fin r → ℤ) {n : Type} [Fintype n] [DecidableEq n]
    {Q : Option (Fin r × Bool) → Matrix n n k} {B : Option (Fin r × Bool) → Matrix n (Fin 1) k}
    {C : Option (Fin r × Bool) → Matrix (Fin 1) n k} {x : Laur (SkewD k r)}
    (h : IsSysOutAt a Q B C x) : IsSysOutAt a Q B (fun o => -C o) (-x) := by
  obtain ⟨hU, u, hu, rfl⟩ := h
  refine ⟨hU, u, hu, ?_⟩
  rw [sgnAt_neg, eq_comm, ← add_eq_zero_iff_eq_neg, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun z _ => by rw [Matrix.neg_apply, ← add_mul, neg_add_cancel, zero_mul]

/-- `π ↦ π^m` sends the output at the costs `a` to the output at the costs `ma`. -/
theorem IsSysOutAt.piSub (m : ℕ) (hm : 0 < m) {a : Fin r → ℤ} {n : Type} [Fintype n]
    [DecidableEq n] {Q : Option (Fin r × Bool) → Matrix n n k}
    {B : Option (Fin r × Bool) → Matrix n (Fin 1) k}
    {C : Option (Fin r × Bool) → Matrix (Fin 1) n k}
    {x : Laur (SkewD k r)} (h : IsSysOutAt a Q B C x) :
    IsSysOutAt (fun i => (m : ℤ) * a i) Q B C (Counting.piSub m hm x) := by
  have hP : ∀ {p q : Type} (M : Option (Fin r × Bool) → Matrix p q k),
      sgnAt (fun i => (m : ℤ) * a i) M = (sgnAt a M).map (Counting.piSub m hm) := fun M => by
    rw [sgnAt, sgnAt, sgnPencil_map]
    have h1 : (Counting.piSub m hm).comp (constL k r) = constL k r :=
      RingHom.ext fun c => piSub_constL m hm c
    have h2 : (fun i => Counting.piSub m hm (letterL k r a i)) =
        letterL k r fun i => (m : ℤ) * a i :=
      funext fun i => piSub_letterL m hm a i
    rw [h1, h2]
  obtain ⟨hU, u, hu, rfl⟩ := h
  refine ⟨by rw [hP]; exact hU.map (Counting.piSub m hm).mapMatrix,
    (Counting.piSub m hm) ∘ u, ?_, ?_⟩
  · rw [hP, hP]
    funext i
    rw [← RingHom.map_mulVec, hu]
    rfl
  · rw [hP, map_sum]
    simp [map_mul]

/-- **One free rational function at the costs `a` and `a'`**: `x` and `x'` are the outputs at `a`
and at `a'` of one system affine in the signed letters with at most `N` unknowns. -/
def SysOut2 (a a' : Fin r → ℤ) (N : ℕ) (x x' : Laur (SkewD k r)) : Prop :=
  ∃ (n : Type) (_ : Fintype n) (_ : DecidableEq n) (Q : Option (Fin r × Bool) → Matrix n n k)
    (B : Option (Fin r × Bool) → Matrix n (Fin 1) k)
    (C : Option (Fin r × Bool) → Matrix (Fin 1) n k),
    Fintype.card n ≤ N ∧ IsSysOutAt a Q B C x ∧ IsSysOutAt a' Q B C x'

namespace SysOut2

variable {a a' : Fin r → ℤ} {N N₁ N₂ : ℕ} {x x' y y' : Laur (SkewD k r)}

/-- A system with at most `N` unknowns has at most `N₁ ≥ N` unknowns. -/
theorem mono (h : SysOut2 a a' N x x') (hN : N ≤ N₁) : SysOut2 a a' N₁ x x' := by
  obtain ⟨n, _, _, Q, B, C, hn, h1, h2⟩ := h
  exact ⟨n, _, _, Q, B, C, hn.trans hN, h1, h2⟩

/-- A zero rational function stays zero. -/
theorem eq_zero (h : SysOut2 a a' N x x') (hx : x = 0) : x' = 0 := by
  obtain ⟨n, _, _, Q, B, C, -, h1, h2⟩ := h
  exact h1.eq_zero h2 hx

/-- Sums: at most `N₁ + N₂` unknowns. -/
theorem add (h₁ : SysOut2 a a' N₁ x x') (h₂ : SysOut2 a a' N₂ y y') :
    SysOut2 a a' (N₁ + N₂) (x + y) (x' + y') := by
  obtain ⟨n₁, _, _, Q₁, B₁, C₁, hn₁, h₁, h₁'⟩ := h₁
  obtain ⟨n₂, _, _, Q₂, B₂, C₂, hn₂, h₂, h₂'⟩ := h₂
  exact ⟨n₁ ⊕ n₂, _, _, _, _, _, by rw [Fintype.card_sum]; omega, h₁.add a h₂, h₁'.add a' h₂'⟩

/-- Products: at most `N₁ + N₂ + 1` unknowns. -/
theorem mul (h₁ : SysOut2 a a' N₁ x x') (h₂ : SysOut2 a a' N₂ y y') :
    SysOut2 a a' (N₁ + N₂ + 1) (x * y) (x' * y') := by
  obtain ⟨n₁, _, _, Q₁, B₁, C₁, hn₁, h₁, h₁'⟩ := h₁
  obtain ⟨n₂, _, _, Q₂, B₂, C₂, hn₂, h₂, h₂'⟩ := h₂
  exact ⟨n₁ ⊕ (Fin 1 ⊕ n₂), _, _, _, _, _,
    by rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin]; omega,
    h₁.mul a h₂, h₁'.mul a' h₂'⟩

/-- Negatives: the same number of unknowns. -/
theorem neg (h : SysOut2 a a' N x x') : SysOut2 a a' N (-x) (-x') := by
  obtain ⟨n, _, _, Q, B, C, hn, h1, h2⟩ := h
  exact ⟨n, _, _, _, _, _, hn, h1.neg a, h2.neg a'⟩

/-- Left multiplication by a constant: the same number of unknowns. -/
theorem smul (c : k) (h : SysOut2 a a' N x x') :
    SysOut2 a a' N (constL k r c * x) (constL k r c * x') := by
  obtain ⟨n, _, _, Q, B, C, hn, h1, h2⟩ := h
  exact ⟨n, _, _, _, _, _, hn, h1.smul a c, h2.smul a' c⟩

/-- Substituting `π ↦ π^m` multiplies the first cost list by `m`. -/
theorem piSub (m : ℕ) (hm : 0 < m) (h : SysOut2 a a' N x x') :
    SysOut2 (fun i => (m : ℤ) * a i) a' N (Counting.piSub m hm x) x' := by
  obtain ⟨n, _, _, Q, B, C, hn, h1, h2⟩ := h
  exact ⟨n, _, _, Q, B, C, hn, h1.piSub m hm, h2⟩

end SysOut2

variable (a a' : Fin r → ℤ)

/-- Zero has a system with no unknowns. -/
theorem sysOut2_zero (N : ℕ) : SysOut2 a a' N (0 : Laur (SkewD k r)) 0 :=
  ⟨Fin 0, _, _, _, _, _, by simp, isSysOutAt_zero a, isSysOutAt_zero a'⟩

/-- Constants have a system with one unknown. -/
theorem sysOut2_const (c : k) : SysOut2 a a' 1 (constL k r c) (constL k r c) :=
  ⟨Fin 1, _, _, _, _, _, by simp, isSysOutAt_const a c, isSysOutAt_const a' c⟩

/-- Letters have a system with one unknown. -/
theorem sysOut2_letter (i : Fin r) : SysOut2 a a' 1 (letterL k r a i) (letterL k r a' i) :=
  ⟨Fin 1, _, _, _, _, _, by simp, isSysOutAt_letter a (i, true), isSysOutAt_letter a' (i, true)⟩

/-- Finite sums: the unknowns add. -/
theorem sysOut2_sum {ι : Type*} [DecidableEq ι] (S : Finset ι) (N : ι → ℕ)
    {x x' : ι → Laur (SkewD k r)} (h : ∀ i ∈ S, SysOut2 a a' (N i) (x i) (x' i)) :
    SysOut2 a a' (∑ i ∈ S, N i) (∑ i ∈ S, x i) (∑ i ∈ S, x' i) := by
  induction S using Finset.induction_on with
  | empty => simpa using sysOut2_zero (k := k) a a' 0
  | insert j S hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- A word in the letters at the costs `a`: `1 + 2|w|` unknowns. -/
theorem sysOut2_word (l : List (Fin r)) :
    SysOut2 a a' (1 + 2 * l.length) (l.map (letterL k r a)).prod (l.map (letterL k r a')).prod := by
  induction l with
  | nil => simpa using sysOut2_const (k := k) a a' 1
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    exact ((sysOut2_letter a a' i).mul ih).mono (by omega)

/-- Entrywise systems for a matrix: `X = φ_a(L)` and `X' = φ_{a'}(L)`, each entry with at most `N`
unknowns. -/
def MatSys2 {ι κ : Type*} (N : ℕ) (X X' : Matrix ι κ (Laur (SkewD k r))) : Prop :=
  ∀ i j, SysOut2 a a' N (X i j) (X' i j)

variable {a a'} {s : ℕ}

/-- Products of matrices given entrywise by systems. -/
theorem MatSys2.mul {ι κ : Type*} {N₁ N₂ : ℕ} {X X' : Matrix ι (Fin s) (Laur (SkewD k r))}
    {Y Y' : Matrix (Fin s) κ (Laur (SkewD k r))} (hX : MatSys2 a a' N₁ X X')
    (hY : MatSys2 a a' N₂ Y Y') : MatSys2 a a' (s * (N₁ + N₂ + 1)) (X * Y) (X' * Y') :=
  fun i j => by
    have := sysOut2_sum a a' Finset.univ (fun _ => N₁ + N₂ + 1)
      (x := fun l => X i l * Y l j) (x' := fun l => X' i l * Y' l j)
      fun l _ => (hX i l).mul (hY l j)
    simpa [Matrix.mul_apply] using this

/-- Entrywise systems with at most `N` unknowns have at most `N' ≥ N`. -/
theorem MatSys2.mono {ι κ : Type*} {N N' : ℕ} {X X' : Matrix ι κ (Laur (SkewD k r))}
    (h : MatSys2 a a' N X X') (hN : N ≤ N') : MatSys2 a a' N' X X' := fun i j => (h i j).mono hN

/-- An identity entry is a constant. -/
theorem one_apply_eq_constL (i j : Fin s) :
    (1 : Matrix (Fin s) (Fin s) (Laur (SkewD k r))) i j =
      constL k r ((1 : Matrix (Fin s) (Fin s) k) i j) := by
  rw [Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

end Counting
