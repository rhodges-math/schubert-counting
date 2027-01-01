module

public import SchubertCounting.Paper.CountingChartsInverseBlock

/-!
# The last insertion of a flag (recovery of the chart parameters)

**Removing a descending block.** Let `X` be lower unitriangular and the identity beyond `m`, and let
the backwards scan of the block `s_{m-1} ⋯ s_{m-c}` from `y` end at `y'` with `y' m = m`. Suppose
row `m` of `X P_y` vanishes before the block, is invertible at its start and at every record of the
scan, and `X P_y ∈ B⁺ P_{α s_{m-1} ⋯ s_{m-c}} B⁺` with `α` fixing `m, m + 1, …`. Then
`X P_y = X' P_{y'} L(q) b` with `L(q)` the product of the factors of Construction 2.22 of the block
along the scan, invertible parameters `q`, `X'` lower unitriangular and the identity beyond `m - 1`,
`b` upper unitriangular, and `X' P_{y'} ∈ B⁺ P_α B⁺` (`exists_block_factor`).

This is the converse of the last-insertion step in the recovery of the chart parameters:
at each omission the parameter is the quotient of the record entries in row `m`, and the
columns of the shorter product are the columns of `X P_y` with row `m` cleared.
-/

@[expose] public section

namespace Counting

open Matrix

variable {Q : Type*} [Ring Q] {n : ℕ}

/-- **Removing the last insertion** (converse of the step of the recovery of the chart parameters).
-/
theorem exists_block_factor (m : ℕ) (hm : m < n) (α : Equiv.Perm (Fin n))
    (hα : ∀ x : Fin n, m ≤ x.val → α x = x) (c : ℕ) :
    ∀ (hc : c ≤ m) (y : Equiv.Perm (Fin n)) (X : Matrix (Fin n) (Fin n) Q),
      (∀ x : Fin n, m < x.val → y x = x) →
      (backwardScan (descBlock ⟨m, hm⟩ c hc) y).1 ⟨m, hm⟩ = ⟨m, hm⟩ →
      IsLowerUni X → FixesOutside m X →
      (∀ t : Fin n, t.val < m - c → X ⟨m, hm⟩ (y t) = 0) →
      IsUnit (X ⟨m, hm⟩ (y ⟨m - c, by omega⟩)) →
      (∀ (d : ℕ) (hd : d < (backwardScan (descBlock ⟨m, hm⟩ c hc) y).2.length),
        (backwardScan (descBlock ⟨m, hm⟩ c hc) y).2[d] = false →
          IsUnit (X ⟨m, hm⟩ (y ⟨m - d, by omega⟩))) →
      InUpperOrbit (α * wordPerm (descBlock ⟨m, hm⟩ c hc)) (X * permBlock y) →
      ∃ (X' : Matrix (Fin n) (Fin n) Q) (q : ℕ → Q) (b : Matrix (Fin n) (Fin n) Q),
        IsLowerUni X' ∧ FixesOutside (m - 1) X' ∧ (∀ j, IsUnit (q j)) ∧ IsUpperUni b ∧
        (∀ r k : Fin n, r.val < m - c → b r k = (1 : Matrix (Fin n) (Fin n) Q) r k) ∧
        InUpperOrbit α (X' * permBlock (backwardScan (descBlock ⟨m, hm⟩ c hc) y).1) ∧
        X * permBlock y = X' * permBlock (backwardScan (descBlock ⟨m, hm⟩ c hc) y).1 *
          factorProd (descBlock ⟨m, hm⟩ c hc) (backwardScan (descBlock ⟨m, hm⟩ c hc) y).2 q *
            b := by
  induction c with
  | zero =>
    intro hc y X hy hyend hX hXm hrow _ _ hup
    have h0 : descBlock (⟨m, hm⟩ : Fin n) 0 hc = [] := by simp [descBlock]
    simp only [h0, backwardScan, List.foldr_nil, wordPerm, List.map_nil, List.prod_nil,
      mul_one] at hyend hup ⊢
    refine ⟨X, fun _ => 1, 1, hX, fixesOutside_pred hm hX hXm fun k hk => ?_,
      fun _ => isUnit_one, ⟨fun r c h => Matrix.one_apply_ne h.ne', fun k => Matrix.one_apply_eq k⟩,
      fun r k _ => rfl, hup, by simp [factorProd]⟩
    have hk' : (y.symm k).val < m := by
      rcases Nat.lt_or_ge m (y.symm k).val with h2 | h2
      · have h3 := hy _ h2
        rw [Equiv.apply_symm_apply] at h3
        have : k.val = (y.symm k).val := congrArg Fin.val h3
        omega
      · rcases Nat.lt_or_ge (y.symm k).val m with h4 | h4
        · exact h4
        · have h3 : y.symm k = ⟨m, hm⟩ := Fin.ext (by simp only; omega)
          rw [Equiv.symm_apply_eq, hyend] at h3
          have : k.val = m := congrArg Fin.val h3
          omega
    have := hrow (y.symm k) (by omega)
    rwa [Equiv.apply_symm_apply] at this
  | succ c ih =>
    intro hc y X hy hyend hX hXm hrow hbase hrec hup
    set i : Fin (n - 1) := ⟨m - 1 - c, by omega⟩ with hi
    have hA := descBlock_eq_append (⟨m, hm⟩ : Fin n) c hc
    set A := descBlock (⟨m, hm⟩ : Fin n) c (show c ≤ m by omega) with hAdef
    have hL : letterLeft i = (⟨m - (c + 1), by omega⟩ : Fin n) :=
      Fin.ext (show m - 1 - c = m - (c + 1) by omega)
    have hR : letterRight i = (⟨m - c, by omega⟩ : Fin n) :=
      Fin.ext (show m - 1 - c + 1 = m - c by omega)
    have hLv : (letterLeft i).val = m - (c + 1) := by rw [hL]
    have hRv : (letterRight i).val = m - c := by rw [hR]
    have hRm : letterRight i ≤ ⟨m, hm⟩ := by rw [Fin.le_def, hRv]; exact Nat.sub_le _ _
    have hLR := letterLeft_lt_letterRight i
    have hne := letterLeft_ne_letterRight i
    have hlenA : ∀ z, (backwardScan A z).2.length = A.length := fun z => length_backwardScan _ _
    have hAl : A.length = c := length_descBlock _ _ _
    have hscan : backwardScan (descBlock ⟨m, hm⟩ (c + 1) hc) y =
        ((backwardScan A (scanStep i (y, [])).1).1,
          (backwardScan A (scanStep i (y, [])).1).2 ++ (scanStep i (y, [])).2) := by
      rw [hA, backwardScan_append]; rfl
    have hwp : wordPerm (descBlock ⟨m, hm⟩ (c + 1) hc) = wordPerm A * adjSwap i := by
      rw [hA, wordPerm_append, wordPerm_singleton]
    have ham : (α * wordPerm (descBlock ⟨m, hm⟩ (c + 1) hc)) (letterLeft i) = ⟨m, hm⟩ := by
      have h1 : wordPerm (descBlock ⟨m, hm⟩ (c + 1) hc) (letterLeft i) = ⟨m, hm⟩ := Fin.ext (by
        rw [descBlock_prod_apply, ite_eq_left (by rw [hLv])])
      rw [Equiv.Perm.mul_apply, h1, hα _ le_rfl]
    have hafix : ∀ x : Fin n, (⟨m, hm⟩ : Fin n) < x →
        (α * wordPerm (descBlock ⟨m, hm⟩ (c + 1) hc)) x = x := by
      intro x hx
      have hx' : m < x.val := hx
      have h1 : wordPerm (descBlock ⟨m, hm⟩ (c + 1) hc) x = x := Fin.ext (by
        rw [descBlock_prod_apply, ite_eq_right (by simp only; omega),
          ite_eq_right (by simp only; omega)])
      rw [Equiv.Perm.mul_apply, h1, hα x hx'.le]
    have haeq : α * wordPerm (descBlock ⟨m, hm⟩ (c + 1) hc) * adjSwap i = α * wordPerm A := by
      rw [hwp, mul_assoc, mul_assoc, adjSwap, Equiv.swap_mul_self, mul_one]
    have hyL : (y (letterLeft i)).val ≤ m := perm_val_le hy (by omega)
    have hyR : (y (letterRight i)).val ≤ m := perm_val_le hy (by omega)
    have hbase' : IsUnit (X ⟨m, hm⟩ (y (letterLeft i))) := by rw [hL]; exact hbase
    -- positions after the first letter of the block are neither `i` nor `i + 1`
    have hfar : ∀ d, d < c → (⟨m - d, by omega⟩ : Fin n) ≠ letterLeft i ∧
        (⟨m - d, by omega⟩ : Fin n) ≠ letterRight i := fun d hd =>
      ⟨fun h => by have := congrArg Fin.val h; simp only at this; omega,
        fun h => by have := congrArg Fin.val h; simp only at this; omega⟩
    have hSS : ∀ M : Matrix (Fin n) (Fin n) Q,
        permBlock (adjSwap i) * (permBlock (adjSwap i) * M) = M := fun M => by
      rw [← Matrix.mul_assoc, permBlock_adjSwap_mul_self, Matrix.one_mul]
    by_cases hsel : y (letterRight i) < y (letterLeft i)
    · -- the letter `s_i` is selected
      have hstep : scanStep i (y, []) = (y * adjSwap i, [true]) := by simp [scanStep, hsel]
      rw [hstep] at hscan
      set y₁ := y * adjSwap i with hy₁
      have hy₁L : y₁ (letterLeft i) = y (letterRight i) := by
        rw [hy₁, Equiv.Perm.mul_apply, adjSwap, Equiv.swap_apply_left]
      have hy₁R : y₁ (letterRight i) = y (letterLeft i) := by
        rw [hy₁, Equiv.Perm.mul_apply, adjSwap, Equiv.swap_apply_right]
      have hy₁o : ∀ t, t ≠ letterLeft i → t ≠ letterRight i → y₁ t = y t := fun t h1 h2 => by
        rw [hy₁, Equiv.Perm.mul_apply, adjSwap_apply_of_ne i h1 h2]
      set r : Q := ↑hbase'.unit⁻¹ * X ⟨m, hm⟩ (y (letterRight i))
      set Xt := X * shear (y (letterLeft i)) (y (letterRight i)) (-r) with hXt_def
      have hcol : ∀ k, k ≠ y (letterRight i) → ∀ r', Xt r' k = X r' k := fun k hk r' => by
        rw [hXt_def, mul_shear_entry, ite_eq_right hk, add_zero]
      have hzero : Xt ⟨m, hm⟩ (y (letterRight i)) = 0 := by
        rw [hXt_def, mul_shear_entry, ite_eq_left rfl, mul_neg, ← mul_assoc, IsUnit.mul_val_inv,
          one_mul, add_neg_cancel]
      have hyLR : y (letterLeft i) ≠ y (letterRight i) := fun h => hne (y.injective h)
      have hP : Xt * permBlock y₁ = X * permBlock y * shear (letterLeft i) (letterRight i) (-r) *
          permBlock (adjSwap i) := by
        rw [hy₁, ← permBlock_mul, hXt_def, Matrix.mul_assoc X, ← Matrix.mul_assoc (shear _ _ _),
          shear_mul_permBlock, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        simp only [Matrix.mul_assoc]
      have hback : X * permBlock y = Xt * permBlock y₁ * permBlock (adjSwap i) *
          shear (letterLeft i) (letterRight i) r := by
        rw [hP]
        simp only [Matrix.mul_assoc]
        rw [hSS, shear_mul_shear hne, neg_add_cancel, shear_zero, Matrix.mul_one]
      have hup₁ : InUpperOrbit (α * wordPerm A) (Xt * permBlock y₁) := by
        rw [hP, ← haeq]
        refine inUpperOrbit_of_sel i ham hRm hafix hup (-r) ?_
        rw [← hP, mul_permBlock_apply, hy₁L, hzero]
      rw [hscan] at hyend hrec
      obtain ⟨X', q, b, hX', hX'm, hq, hb, hbrow, hup', heq⟩ := ih (by omega) y₁ Xt
        (fun x hx => by
          rw [hy₁o x (fun h => by rw [h] at hx; omega) (fun h => by rw [h] at hx; omega), hy x hx])
        hyend (hX.mul (isLowerUni_shear hsel _)) (hXm.mul (fixesOutside_shear hyL hyR _))
        (fun t ht => by
          by_cases htL : t = letterLeft i
          · rw [htL, hy₁L, hzero]
          · have htR : t ≠ letterRight i := fun h => by rw [h, hRv] at ht; omega
            have ht' : t.val < m - (c + 1) := by
              have : t.val ≠ m - (c + 1) := fun h => htL (Fin.ext (by rw [h, hLv]))
              omega
            rw [hy₁o t htL htR, hcol _ (fun h => htR (y.injective h)), hrow t ht'])
        (by rw [← hR, hy₁R, hcol _ hyLR]; exact hbase')
        (fun d hd hf => by
          have hdc : d < c := by have h' := hd; rw [hlenA, hAl] at h'; exact h'
          have h := hrec d
            (by simp only [List.length_append, hlenA, hAl, List.length_singleton]; omega)
            (by rw [List.getElem_append_left hd]; exact hf)
          rw [hy₁o _ (hfar d hdc).1 (hfar d hdc).2, hcol _ (fun h' => (hfar d hdc).2
            (y.injective h'))]
          exact h)
        hup₁
      have hbLR : b (letterLeft i) (letterRight i) = 0 := by
        rw [hbrow _ _ (by omega), Matrix.one_apply_ne hne]
      rw [hscan]
      have hsymm : (adjSwap i).symm = adjSwap i := Equiv.symm_swap _ _
      refine ⟨X', q, permBlock (adjSwap i) * b * permBlock (adjSwap i) *
          shear (letterLeft i) (letterRight i) r, hX', hX'm, hq,
          IsUpperUni.mul ⟨(inUpperBorel_conj_adjSwap i hb.inUpperBorel hbLR).1, fun k => by
            rw [permBlock_mul_mul_permBlock_apply, hsymm, hb.2]⟩ (isUpperUni_shear hLR r),
          fun r' k hr' => ?_, hup', ?_⟩
      · have hr'L : r' ≠ letterLeft i := fun h => by rw [h, hLv] at hr'; omega
        have hr'R : r' ≠ letterRight i := fun h => by rw [h, hRv] at hr'; omega
        have hone : ∀ k', b r' (adjSwap i k') = (1 : Matrix (Fin n) (Fin n) Q) r' k' := by
          intro k'
          rw [hbrow _ _ (by omega)]
          by_cases hk : k' = r'
          · rw [hk, adjSwap_apply_of_ne i hr'L hr'R]
          · rw [Matrix.one_apply_ne (fun h => hk (by
              have h' := congrArg (adjSwap i) h
              rw [adjSwap_apply_of_ne i hr'L hr'R, ← Equiv.Perm.mul_apply, adjSwap,
                Equiv.swap_mul_self, Equiv.Perm.one_apply] at h'
              exact h'.symm)), Matrix.one_apply_ne (Ne.symm hk)]
        rw [mul_shear_entry, permBlock_mul_mul_permBlock_apply, permBlock_mul_mul_permBlock_apply,
          hsymm, adjSwap_apply_of_ne i hr'L hr'R, hone, hone, Matrix.one_apply_ne hr'L, zero_mul]
        simp
      · rw [hA, factorProd_append _ _ _ _ (by rw [hlenA]) q, hback, heq]
        simp only [factorProd, Matrix.mul_assoc, Matrix.mul_one]
        rw [hSS]
    · -- the letter `s_i` is omitted
      have hlt : y (letterLeft i) < y (letterRight i) :=
        lt_of_le_of_ne (not_lt.1 hsel) (fun h => hne (y.injective h))
      have hstep : scanStep i (y, []) = (y, [false]) := by simp [scanStep, hsel]
      rw [hstep] at hscan
      rw [hscan] at hyend hrec
      have hu : IsUnit (X ⟨m, hm⟩ (y (letterRight i))) := by
        rw [hR]
        exact hrec c (by simp only [List.length_append, hlenA, hAl, List.length_singleton]; omega)
          (by rw [List.getElem_append_right (by rw [hlenA, hAl])]; simp [hlenA, hAl])
      set ρ : Q := ↑hu.unit⁻¹ * X ⟨m, hm⟩ (y (letterLeft i))
      have hρ : IsUnit ρ := (Units.isUnit _).mul hbase'
      set Xh := X * shear (y (letterRight i)) (y (letterLeft i)) (-ρ) with hXh_def
      have hcol : ∀ k, k ≠ y (letterLeft i) → ∀ r', Xh r' k = X r' k := fun k hk r' => by
        rw [hXh_def, mul_shear_entry, ite_eq_right hk, add_zero]
      have hzero : Xh ⟨m, hm⟩ (y (letterLeft i)) = 0 := by
        rw [hXh_def, mul_shear_entry, ite_eq_left rfl, mul_neg, ← mul_assoc, IsUnit.mul_val_inv,
          one_mul, add_neg_cancel]
      have hP : Xh * permBlock y = X * permBlock y * shear (letterRight i) (letterLeft i) (-ρ) := by
        rw [hXh_def, Matrix.mul_assoc X, shear_mul_permBlock, Equiv.symm_apply_apply,
          Equiv.symm_apply_apply, Matrix.mul_assoc]
      have hback : X * permBlock y = Xh * permBlock y * shear (letterRight i) (letterLeft i) ρ := by
        rw [hP, Matrix.mul_assoc, shear_mul_shear hne.symm, neg_add_cancel, shear_zero,
          Matrix.mul_one]
      have hup₁ : InUpperOrbit (α * wordPerm A) (Xh * permBlock y) := by
        rw [hP, ← haeq]
        refine inUpperOrbit_of_omit i ham hRm hafix hup hρ.neg ?_
        rw [← hP, mul_permBlock_apply, hzero]
      obtain ⟨X', q, b, hX', hX'm, hq, hb, hbrow, hup', heq⟩ := ih (by omega) y Xh hy hyend
        (hX.mul (isLowerUni_shear hlt _)) (hXm.mul (fixesOutside_shear hyR hyL _))
        (fun t ht => by
          by_cases htL : t = letterLeft i
          · rw [htL, hzero]
          · have ht' : t.val < m - (c + 1) := by
              have : t.val ≠ m - (c + 1) := fun h => htL (Fin.ext (by rw [h, hLv]))
              omega
            rw [hcol _ (fun h => htL (y.injective h)), hrow t ht'])
        (by rw [← hR, hcol _ (fun h => hne (y.injective h).symm)]; exact hu)
        (fun d hd hf => by
          have hdc : d < c := by have h' := hd; rw [hlenA, hAl] at h'; exact h'
          have h := hrec d
            (by simp only [List.length_append, hlenA, hAl, List.length_singleton]; omega)
            (by rw [List.getElem_append_left hd]; exact hf)
          rw [hcol _ (fun h' => (hfar d hdc).1 (y.injective h'))]
          exact h)
        hup₁
      have hbLR : b (letterLeft i) (letterRight i) = 0 := by
        rw [hbrow _ _ (by omega), Matrix.one_apply_ne hne]
      rw [hscan]
      obtain ⟨hcu, hcd⟩ := isUpper_shear_conj i hb.1 hbLR (t := ρ) (t' := ρ)
        (by rw [hb.2, hb.2, one_mul, mul_one])
      set K := (backwardScan A y).2.count false
      refine ⟨X', fun j => if j < K then q j else ρ, shear (letterRight i) (letterLeft i) (-ρ) * b *
          shear (letterRight i) (letterLeft i) ρ, hX', hX'm,
          fun j => by dsimp only; split_ifs; exacts [hq j, hρ],
          ⟨hcu, fun k => by rw [hcd, hb.2]⟩, fun r' k hr' => ?_, hup', ?_⟩
      · have hr'R : r' ≠ letterRight i := fun h => by rw [h, hRv] at hr'; omega
        rw [mul_shear_entry, shear_mul_entry, shear_mul_entry, ite_eq_right hr'R,
          ite_eq_right hr'R, hbrow _ _ (by omega), hbrow _ _ (by omega),
          Matrix.one_apply_ne hr'R]
        simp
      · rw [hA, factorProd_append _ _ _ _ (by rw [hlenA]),
          factorProd_congr_count A _ (q' := q) (fun j hj => by simp only [K] at *; simp [hj]),
          hback, heq]
        simp only [factorProd, Matrix.mul_assoc, Matrix.mul_one, zero_add, K, lt_irrefl,
          ite_false]
        rw [← Matrix.mul_assoc (shear _ _ ρ), shear_mul_shear hne.symm, add_neg_cancel,
          shear_zero, Matrix.one_mul]

end Counting
