module

public import SchubertCounting.Paper.CountingChartsPivot

/-!
# One insertion block of the product of the factors of Construction 2.22

Factors with letters `s_i`, `i < l`, are the identity outside the top left square of positions
`0, …, l` (`FixesOutside`); factors with letters `i ≥ l` are the identity outside the bottom
right square of positions `l, l + 1, …` (`FixesBelow`).

For one insertion block `L`, the product of the factors of Construction 2.22 along `s_{m-1} ⋯ s_i`,
the corner block `L[m, i]` is the product of the parameters at the omissions, in the order of the
word (`factorProd_descBlock_corner`). This is the last block `q_{j_k} ⋯ q_{j_1} q_j` used in the
recovery of the chart parameters.
-/

@[expose] public section

namespace Counting

open Matrix

variable {Q : Type*} [Ring Q] {n : ℕ}

/-- `M` is the identity outside the top left square of the positions `0, …, l`. -/
def FixesOutside (l : ℕ) (M : Matrix (Fin n) (Fin n) Q) : Prop :=
  ∀ r c : Fin n, (l < r.val ∨ l < c.val) → M r c = (1 : Matrix (Fin n) (Fin n) Q) r c

/-- `M` is the identity outside the bottom right square of the positions `l, l + 1, …`. -/
def FixesBelow (l : ℕ) (M : Matrix (Fin n) (Fin n) Q) : Prop :=
  ∀ r c : Fin n, (r.val < l ∨ c.val < l) → M r c = (1 : Matrix (Fin n) (Fin n) Q) r c

/-- A product of matrices that agree with the identity on the rows and columns of a set agrees
with the identity there. -/
theorem mul_apply_of_fixes {M N : Matrix (Fin n) (Fin n) Q} {P : Fin n → Prop}
    (hM : ∀ r c, P r ∨ P c → M r c = (1 : Matrix (Fin n) (Fin n) Q) r c)
    (hN : ∀ r c, P r ∨ P c → N r c = (1 : Matrix (Fin n) (Fin n) Q) r c) (r c : Fin n)
    (h : P r ∨ P c) : (M * N) r c = (1 : Matrix (Fin n) (Fin n) Q) r c := by
  rcases h with h | h
  · have : (M * N) r c = ((1 : Matrix (Fin n) (Fin n) Q) * N) r c := by
      simp only [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun k _ => by rw [hM r k (Or.inl h)]
    rw [this, Matrix.one_mul, hN r c (Or.inl h)]
  · have : (M * N) r c = (M * (1 : Matrix (Fin n) (Fin n) Q)) r c := by
      simp only [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun k _ => by rw [hN k c (Or.inr h)]
    rw [this, Matrix.mul_one, hM r c (Or.inr h)]

/-- The exchange of the positions `i, i + 1` is the identity on the other positions. -/
theorem permBlock_adjSwap_apply_of_ne (i : Fin (n - 1)) (r c : Fin n)
    (h : (r ≠ letterLeft i ∧ r ≠ letterRight i) ∨ (c ≠ letterLeft i ∧ c ≠ letterRight i)) :
    (permBlock (adjSwap i) : Matrix (Fin n) (Fin n) Q) r c =
      (1 : Matrix (Fin n) (Fin n) Q) r c := by
  rw [permBlock_apply, Matrix.one_apply]
  congr 1
  apply propext
  unfold adjSwap
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · constructor
    · intro he
      rw [he, Equiv.swap_apply_def] at h1 h2 ⊢
      split_ifs at h1 h2 ⊢ <;> simp_all
    · rintro rfl
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- The shear `I + E_{i+1,i}(x)` is the identity on the other positions. -/
theorem shear_apply_of_ne (i : Fin (n - 1)) (x : Q) (r c : Fin n)
    (h : (r ≠ letterLeft i ∧ r ≠ letterRight i) ∨ (c ≠ letterLeft i ∧ c ≠ letterRight i)) :
    shear (letterRight i) (letterLeft i) x r c = (1 : Matrix (Fin n) (Fin n) Q) r c := by
  rw [shear, Matrix.add_apply, Matrix.single_apply_of_ne, add_zero]
  rintro ⟨rfl, rfl⟩
  tauto

/-- **Factors along letters below `l` fix the positions above `l`.** -/
theorem fixesOutside_factorProd (l : ℕ) (word : List (Fin (n - 1))) (cs : List Bool)
    (hw : ∀ i ∈ word, i.val < l) (q : ℕ → Q) : FixesOutside l (factorProd word cs q) := by
  induction word generalizing cs q with
  | nil => intro r c _; rfl
  | cons i word ih =>
    have hi : i.val < l := hw i (by simp)
    have hrest := fun cs q => ih cs (fun j hj => hw j (by simp [hj])) q
    have hne : ∀ r : Fin n, l < r.val → r ≠ letterLeft i ∧ r ≠ letterRight i := fun r hr =>
      ⟨fun h => by subst h; simp [letterLeft] at hr; omega,
        fun h => by subst h; simp [letterRight] at hr; omega⟩
    cases cs with
    | nil => intro r c _; rfl
    | cons b cs =>
      cases b
      · exact mul_apply_of_fixes (P := fun r : Fin n => l < r.val)
          (fun r c h => shear_apply_of_ne i _ r c (h.imp (hne r) (hne c))) (hrest cs _)
      · exact mul_apply_of_fixes (P := fun r : Fin n => l < r.val)
          (fun r c h => permBlock_adjSwap_apply_of_ne i r c (h.imp (hne r) (hne c)))
          (hrest cs _)

/-- **Factors along letters at least `l` fix the positions below `l`.** -/
theorem fixesBelow_factorProd (l : ℕ) (word : List (Fin (n - 1))) (cs : List Bool)
    (hw : ∀ i ∈ word, l ≤ i.val) (q : ℕ → Q) : FixesBelow l (factorProd word cs q) := by
  induction word generalizing cs q with
  | nil => intro r c _; rfl
  | cons i word ih =>
    have hi : l ≤ i.val := hw i (by simp)
    have hrest := fun cs q => ih cs (fun j hj => hw j (by simp [hj])) q
    have hne : ∀ r : Fin n, r.val < l → r ≠ letterLeft i ∧ r ≠ letterRight i := fun r hr =>
      ⟨fun h => by subst h; simp [letterLeft] at hr; omega,
        fun h => by subst h; simp [letterRight] at hr; omega⟩
    cases cs with
    | nil => intro r c _; rfl
    | cons b cs =>
      cases b
      · exact mul_apply_of_fixes (P := fun r : Fin n => r.val < l)
          (fun r c h => shear_apply_of_ne i _ r c (h.imp (hne r) (hne c))) (hrest cs _)
      · exact mul_apply_of_fixes (P := fun r : Fin n => r.val < l)
          (fun r c h => permBlock_adjSwap_apply_of_ne i r c (h.imp (hne r) (hne c)))
          (hrest cs _)

/-- The product of the parameters at the omissions, in the order of the word. -/
def prodOmit : List Bool → (ℕ → Q) → Q
  | [], _ => 1
  | true :: cs, q => prodOmit cs q
  | false :: cs, q => q 0 * prodOmit cs fun j => q (j + 1)

/-- With invertible parameters the product at the omissions is invertible. -/
theorem isUnit_prodOmit (cs : List Bool) {q : ℕ → Q} (hq : ∀ j, IsUnit (q j)) :
    IsUnit (prodOmit cs q) := by
  induction cs generalizing q with
  | nil => exact isUnit_one
  | cons b cs ih =>
    cases b
    · exact (hq 0).mul (ih fun j => hq (j + 1))
    · exact ih hq

/-- A descending block with one more letter starts with `s_{j-1}`. -/
theorem descBlock_succ (j : Fin n) (c : ℕ) (hc : c + 1 ≤ j.val) :
    descBlock j (c + 1) hc = ⟨j.val - 1, by omega⟩ ::
      descBlock (⟨j.val - 1, by omega⟩ : Fin n) c (by simp; omega) := by
  simp only [descBlock, List.ofFn_succ, Fin.val_zero, Fin.val_succ, List.cons.injEq]
  refine ⟨Fin.ext (by simp), ?_⟩
  congr 1
  funext t
  ext
  simp only
  omega

/-- **The corner of an insertion block.** In the product of the factors of Construction 2.22 along
`s_{m-1} ⋯ s_{m-c}`, the block in row `m` and column `m - c` is the product of the parameters
at the omissions. -/
theorem factorProd_descBlock_corner (c : ℕ) : ∀ (m : Fin n) (hc : c ≤ m.val) (cs : List Bool),
    cs.length = c → ∀ q : ℕ → Q,
      factorProd (descBlock m c hc) cs q m ⟨m.val - c, by omega⟩ = prodOmit cs q := by
  induction c with
  | zero =>
    intro m hc cs hlen q
    rw [List.length_eq_zero_iff] at hlen
    subst hlen
    simp [descBlock, factorProd, prodOmit]
  | succ c ih =>
    intro m hc cs hlen q
    obtain ⟨b, cs, rfl⟩ : ∃ b cs', cs = b :: cs' := by
      cases cs with
      | nil => simp at hlen
      | cons b cs' => exact ⟨b, cs', rfl⟩
    have hlen' : cs.length = c := by simpa using hlen
    set m' : Fin n := ⟨m.val - 1, by omega⟩
    have hR : letterRight (⟨m.val - 1, by omega⟩ : Fin (n - 1)) = m := by
      ext; simp [letterRight]; omega
    have hL : letterLeft (⟨m.val - 1, by omega⟩ : Fin (n - 1)) = m' := rfl
    have hcol : (⟨m.val - (c + 1), by omega⟩ : Fin n) = ⟨m'.val - c, by omega⟩ := by
      ext; simp [m']; omega
    have hfix := fixesOutside_factorProd (Q := Q) (m.val - 1)
      (descBlock m' c (by simp [m']; omega)) cs
      (fun i hi => by
        simp only [descBlock, List.mem_ofFn] at hi
        obtain ⟨t, rfl⟩ := hi
        simp [m']; omega)
    rw [descBlock_succ m c hc]
    cases b
    · simp only [factorProd, prodOmit]
      rw [hR, hL, shear, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply,
        Matrix.single_mul_apply_same, hcol, ih m' _ cs hlen', hfix _ _ _ (Or.inl (by omega)),
        Matrix.one_apply_ne (by simp [Fin.ext_iff, m']; omega), zero_add]
    · simp only [factorProd, prodOmit]
      rw [permBlock_mul_apply, hcol]
      have hsw : adjSwap (⟨m.val - 1, by omega⟩ : Fin (n - 1)) = Equiv.swap m' m := by
        rw [adjSwap, hL, hR]
      have : (adjSwap (⟨m.val - 1, by omega⟩ : Fin (n - 1))).symm m = m' := by
        rw [hsw, Equiv.symm_swap, Equiv.swap_apply_right]
      rw [this, ih m' _ cs hlen']

end Counting
