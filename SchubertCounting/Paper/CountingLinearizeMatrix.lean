module

public import SchubertCounting.Paper.CountingLinearizeRun
public import SchubertCounting.Paper.CountingIncidenceShears

/-! # The updates of `Lin(Σ)` compute `L_F⁻¹ g L_G`

For each factor `Id + xᵢ E_{aᵢbᵢ}` of `L_F`, the updates of step (i) of Construction 6.4 record
the row operation of left multiplication by `(Id + xᵢ E_{aᵢbᵢ})⁻¹ = Id - xᵢ E_{aᵢbᵢ}`; for each
factor of `L_G`, the updates of step (ii) record right multiplication by it. Hence after all
updates the array holds the lower triangular entries of `S = L_F⁻¹ g L_G`.

* `foldl_rowUpds`, `foldl_colUpds`: one factor.
* `ringInverse_facProd`: `L_F⁻¹ = ∏ (Id - xᵢ E_{aᵢbᵢ})`, in decreasing order of `i`.
* `foldl_upds`: all updates.
-/

@[expose] public section

namespace Counting.Linearize

open Matrix Incidence

noncomputable section

variable {n mF mG : ℕ} {𝔄 : Type*} [Ring 𝔄] {x : Fin mF → 𝔄} {y : Fin mG → 𝔄}

private theorem sum_map_filterMap {α β A : Type*} [AddMonoid A]
    (L : List α) (f : α → Option β) (w : β → A) :
    ((L.filterMap f).map w).sum = (L.map fun a => (f a).elim 0 w).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    cases h : f a <;> simp [h, ih]

private theorem sum_map_zero {α A : Type*} [AddMonoid A]
    (L : List α) (w : α → A) (h : ∀ a ∈ L, w a = 0) : (L.map w).sum = 0 := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.map_cons, List.sum_cons, h a List.mem_cons_self,
      ih (fun b hb => h b (List.mem_cons_of_mem _ hb)), add_zero]

private theorem sum_map_at {α A : Type*} [AddMonoid A]
    (L : List α) (w : α → A) (a : α) (hn : L.Nodup) (ha : a ∈ L)
    (h : ∀ b ∈ L, b ≠ a → w b = 0) : (L.map w).sum = w a := by
  induction L with
  | nil => cases ha
  | cons b L ih =>
    obtain ⟨hb, hnd⟩ := List.nodup_cons.mp hn
    rw [List.map_cons, List.sum_cons]
    by_cases he : b = a
    · subst b
      rw [sum_map_zero L w (fun c hc => h c (List.mem_cons_of_mem _ hc)
        (fun hca => hb (hca ▸ hc))), add_zero]
    · have hmem : a ∈ L := (List.mem_cons.mp ha).resolve_left (Ne.symm he)
      rw [h b List.mem_cons_self he,
        ih hnd hmem (fun c hc => h c (List.mem_cons_of_mem _ hc)), zero_add]

/-- When no update reads a position written by another, the updates act simultaneously. -/
theorem foldl_step_eq_sum (L : List (Upd n mF mG)) (A : LowerPos n → 𝔄) (e : LowerPos n)
    (hL : ∀ u ∈ L, ∀ u' ∈ L, u.src ≠ u'.tgt) :
    L.foldl (step x y) A e =
      A e - (L.map fun u => if e = u.tgt then letterTerm x y u.letter (A u.src) else 0).sum := by
  induction L generalizing A with
  | nil => simp
  | cons u L ih =>
    have hh : ∀ b ∈ L, ∀ d ∈ L, b.src ≠ d.tgt := fun b hb d hd =>
      hL b (List.mem_cons_of_mem _ hb) d (List.mem_cons_of_mem _ hd)
    rw [List.foldl_cons, ih _ hh]
    have ht : (L.map fun d => if e = d.tgt then letterTerm x y d.letter (step x y A u d.src)
        else 0) = L.map fun d => if e = d.tgt then letterTerm x y d.letter (A d.src) else 0 := by
      apply List.map_congr_left
      intro d hd
      rw [step, Function.update_of_ne (hL d (List.mem_cons_of_mem _ hd) u List.mem_cons_self)]
    rw [ht, List.map_cons, List.sum_cons, ← sub_sub]
    congr 1
    by_cases he : e = u.tgt
    · rw [ite_eq_left he, he, step, Function.update_self]
    · rw [ite_eq_right he, sub_zero, step, Function.update_of_ne he]

variable (F : Fin mF → Fin n × Fin n) (G : Fin mG → Fin n × Fin n)

private theorem rowUpds_rows {i : Fin mF} {u : Upd n mF mG} (hu : u ∈ rowUpds F i) :
    u.src.row = (F i).2 ∧ u.tgt.row = (F i).1 ∧ u.letter = .inl i := by
  unfold rowUpds at hu
  obtain ⟨_, _, h⟩ := List.mem_filterMap.mp hu
  split_ifs at h
  cases h
  exact ⟨rfl, rfl, rfl⟩

private theorem colUpds_cols {j : Fin mG} {u : Upd n mF mG} (hu : u ∈ colUpds G j) :
    u.src.col = (G j).1 ∧ u.tgt.col = (G j).2 ∧ u.letter = .inr j := by
  unfold colUpds at hu
  obtain ⟨_, _, h⟩ := List.mem_filterMap.mp hu
  split_ifs at h
  cases h
  exact ⟨rfl, rfl, rfl⟩

variable {F G}

/-- **One factor of step (i)**: the updates of the factor `i` multiply on the left by
`Id - xᵢ E_{aᵢbᵢ}`. -/
theorem foldl_rowUpds (i : Fin mF) (hi : (F i).2 < (F i).1) (M : Matrix (Fin n) (Fin n) 𝔄)
    (hM : ∀ r c, r < c → M r c = 0) :
    (rowUpds (mG := mG) F i).foldl (step x y) (lowerEntries M) =
      lowerEntries (shear (F i).1 (F i).2 (-x i) * M) := by
  have hL : ∀ u ∈ rowUpds (mG := mG) F i, ∀ u' ∈ rowUpds (mG := mG) F i, u.src ≠ u'.tgt := by
    intro u hu u' hu' h
    have he := congrArg LowerPos.row h
    rw [(rowUpds_rows F hu).1, (rowUpds_rows F hu').2.1] at he
    exact hi.ne he
  funext e
  rw [foldl_step_eq_sum _ _ _ hL, rowUpds, sum_map_filterMap]
  unfold lowerEntries
  rw [UpdSystem.shear_mul_rect]
  rw [sum_map_at _ _ e.col (List.nodup_finRange n) (by simp)]
  · by_cases he : e.row = (F i).1
    · by_cases hc : e.col ≤ (F i).2
      · have h : e = LowerPos.mk (F i).1 e.col (hc.trans hi.le) := LowerPos.ext he rfl
        rw [dite_eq_left ⟨hi, hc⟩, ite_eq_left he]
        change M e.row e.col - (if e = LowerPos.mk (F i).1 e.col _ then x i * _ else 0) = _
        rw [ite_eq_left h, neg_mul, sub_eq_add_neg]
        rfl
      · rw [dite_eq_right (fun h => hc h.2), ite_eq_left he, hM _ _ (lt_of_not_ge hc), mul_zero]
        simp
    · rw [ite_eq_right he]
      by_cases hc : e.col ≤ (F i).2
      · have hne : e ≠ LowerPos.mk (F i).1 e.col (hc.trans hi.le) :=
          fun h => he (congrArg LowerPos.row h)
        simp [hi, hc, hne]
      · simp [hc]
  · intro k _ hk
    by_cases hc : k ≤ (F i).2
    · have hne : e ≠ LowerPos.mk (F i).1 k (hc.trans hi.le) :=
        fun h => hk (congrArg LowerPos.col h).symm
      simp [hi, hc, hne]
    · simp [hc]

/-- **One factor of step (ii)**: the updates of the factor `j` multiply on the right by
`Id + yⱼ E_{cⱼdⱼ}`. -/
theorem foldl_colUpds (j : Fin mG) (hj : (G j).2 < (G j).1) (M : Matrix (Fin n) (Fin n) 𝔄)
    (hM : ∀ r c, r < c → M r c = 0) :
    (colUpds (mF := mF) G j).foldl (step x y) (lowerEntries M) =
      lowerEntries (M * shear (G j).1 (G j).2 (y j)) := by
  have hL : ∀ u ∈ colUpds (mF := mF) G j, ∀ u' ∈ colUpds (mF := mF) G j, u.src ≠ u'.tgt := by
    intro u hu u' hu' h
    have he := congrArg LowerPos.col h
    rw [(colUpds_cols G hu).1, (colUpds_cols G hu').2.1] at he
    exact hj.ne he.symm
  funext e
  rw [foldl_step_eq_sum _ _ _ hL, colUpds, sum_map_filterMap]
  unfold lowerEntries
  rw [ColSystem.mul_shear_apply]
  rw [sum_map_at _ _ e.row (List.nodup_finRange n) (by simp)]
  · by_cases he : e.col = (G j).2
    · by_cases hc : (G j).1 ≤ e.row
      · have h : e = LowerPos.mk e.row (G j).2 (hj.le.trans hc) := LowerPos.ext rfl he
        rw [dite_eq_left ⟨hj, hc⟩, ite_eq_left he]
        change M e.row e.col - (if e = LowerPos.mk e.row (G j).2 _ then -(_ * y j) else 0) = _
        rw [ite_eq_left h, sub_neg_eq_add]
        rfl
      · rw [dite_eq_right (fun h => hc h.2), ite_eq_left he, hM _ _ (lt_of_not_ge hc), zero_mul]
        simp
    · rw [ite_eq_right he]
      by_cases hc : (G j).1 ≤ e.row
      · have hne : e ≠ LowerPos.mk e.row (G j).2 (hj.le.trans hc) :=
          fun h => he (congrArg LowerPos.col h)
        simp [hj, hc, hne]
      · simp [hc]
  · intro k _ hk
    by_cases hc : (G j).1 ≤ k
    · have hne : e ≠ LowerPos.mk k (G j).2 (hj.le.trans hc) :=
        fun h => hk (congrArg LowerPos.row h).symm
      simp [hj, hc, hne]
    · simp [hc]

/-- Step (i) for a list of factors multiplies on the left by their inverses, last factor first. -/
theorem foldl_rowSteps (l : List (Fin mF)) (hF : ∀ i, (F i).2 < (F i).1)
    (M : Matrix (Fin n) (Fin n) 𝔄) (hM : ∀ r c, r < c → M r c = 0) :
    (l.flatMap (rowUpds (mG := mG) F)).foldl (step x y) (lowerEntries M) =
      lowerEntries ((l.map fun i => shear (F i).1 (F i).2 (-x i)).reverse.prod * M) := by
  induction l generalizing M with
  | nil => simp
  | cons i l ih =>
    rw [List.flatMap_cons, List.foldl_append, foldl_rowUpds i (hF i) M hM,
      ih _ (lower_mul (isLowerUni_shear (hF i) _).1 hM)]
    simp [List.reverse_cons, Matrix.mul_assoc]

/-- Step (ii) for a list of factors multiplies on the right by the factors, in order. -/
theorem foldl_colSteps (l : List (Fin mG)) (hG : ∀ j, (G j).2 < (G j).1)
    (M : Matrix (Fin n) (Fin n) 𝔄) (hM : ∀ r c, r < c → M r c = 0) :
    (l.flatMap (colUpds (mF := mF) G)).foldl (step x y) (lowerEntries M) =
      lowerEntries (M * (l.map fun j => shear (G j).1 (G j).2 (y j)).prod) := by
  induction l generalizing M with
  | nil => simp
  | cons j l ih =>
    rw [List.flatMap_cons, List.foldl_append, foldl_colUpds j (hG j) M hM,
      ih _ (lower_mul hM (isLowerUni_shear (hG j) _).1)]
    simp [Matrix.mul_assoc]

private theorem shear_neg_inv {a b : Fin n} (h : a ≠ b) (c : 𝔄) :
    shear a b c * shear a b (-c) = 1 ∧ shear a b (-c) * shear a b c = 1 := by
  rw [shear_mul_shear h, shear_mul_shear h, add_neg_cancel, neg_add_cancel, shear_zero]
  exact ⟨rfl, rfl⟩

private theorem prod_inv (l : List (Fin mF)) (hF : ∀ i, (F i).2 < (F i).1) :
    (l.map fun i => shear (F i).1 (F i).2 (x i)).prod *
        (l.map fun i => shear (F i).1 (F i).2 (-x i)).reverse.prod = 1 ∧
      (l.map fun i => shear (F i).1 (F i).2 (-x i)).reverse.prod *
        (l.map fun i => shear (F i).1 (F i).2 (x i)).prod = 1 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have hs := shear_neg_inv (hF i).ne' (x i)
    rw [List.map_cons, List.prod_cons, List.map_cons, List.reverse_cons, List.prod_append,
      List.prod_singleton]
    obtain ⟨h1, h2⟩ := ih
    refine ⟨?_, ?_⟩
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (List.prod _) (List.prod _), h1, Matrix.one_mul,
        hs.1]
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (shear _ _ (-x i)) (shear _ _ (x i)), hs.2,
        Matrix.one_mul, h2]

private theorem facProd_eq {R : Type*} [Ring R] {m : ℕ} (H : Fin m → Fin n × Fin n)
    (c : Fin m → R) :
    facProd H c = ((List.finRange m).map fun i => shear (H i).1 (H i).2 (c i)).prod := by
  rw [facProd, List.ofFn_eq_map]

/-- **`L_F⁻¹ = ∏ (Id - xᵢ E_{aᵢbᵢ})`**, in decreasing order of `i`, the inverse in the ring
`Mat_n(𝔄)`. -/
theorem ringInverse_facProd (hF : ∀ i, (F i).2 < (F i).1) :
    Ring.inverse (facProd F x) =
      ((List.finRange mF).map fun i => shear (F i).1 (F i).2 (-x i)).reverse.prod := by
  have h := prod_inv (x := x) (List.finRange mF) hF
  rw [← facProd_eq] at h
  rw [show facProd F x = ((⟨facProd F x, _, h.1, h.2⟩ : (Matrix (Fin n) (Fin n) 𝔄)ˣ) :
    Matrix (Fin n) (Fin n) 𝔄) from rfl, Ring.inverse_unit]
  rfl

/-- An ordered product (6.1) with all positions below the diagonal is lower unitriangular. -/
theorem isLowerUni_facProd {R : Type*} [Ring R] {m : ℕ} {H : Fin m → Fin n × Fin n}
    (hH : ∀ i, (H i).2 < (H i).1) (c : Fin m → R) : IsLowerUni (facProd H c) := by
  rw [facProd_eq]
  induction (List.finRange m) with
  | nil => exact isLowerUni_one
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons]
    exact (isLowerUni_shear (hH i) _).mul ih

/-- **After all updates the array holds `S = L_F⁻¹ g L_G`.** -/
theorem foldl_upds (hF : ∀ i, (F i).2 < (F i).1) (hG : ∀ j, (G j).2 < (G j).1)
    (M : Matrix (Fin n) (Fin n) 𝔄) (hM : ∀ r c, r < c → M r c = 0) :
    (upds F G).foldl (step x y) (lowerEntries M) =
      lowerEntries (Ring.inverse (facProd F x) * M * facProd G y) := by
  rw [upds, List.foldl_append, foldl_rowSteps _ hF M hM, ringInverse_facProd hF,
    foldl_colSteps _ hG _ (lower_mul ?_ hM), facProd_eq]
  rw [← ringInverse_facProd hF]
  exact (IncMap.lowerUni_ringInverse (isLowerUni_facProd hF x)).1

end

end Counting.Linearize
