module

public import SchubertCounting.Paper.CountingDifferentialPairDirs

/-!
# The alternating part of `𝒦` on the pair (the differential identity)

The tensor of the one-chart formula is the double sum
`∑_{k < k'} ⟨φ'_k, ρ_k ρ_{k'}^* φ_{k'}⟩ - (φ' ↔ φ)` (`piForm_eq_sum`). On lists supported on the
`x`- and `y`-positions of `Q` the alternating part of `𝒦` is the tensor of the chart of `F` on `x`
minus that of the chart of `G` on `y` (`kForm_alt_pair`): the blocks of `ΓΓ*` between `x` and `y`
vanish, since the rows act on the left and right factors respectively, and the reversal of `y` in
`Q` gives the sign.
-/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals BruhatIntervals.TypeA

variable {R : Type*} [CommRing R] {n h : ℕ}

/-- `ρ_r` commutes with negation. -/
theorem rowAct_neg (r : DiagRow (Fin n) R h) (l : Fin n → Matrix (Fin h) (Fin h) R) :
    rowAct r (-l) = -rowAct r l := by
  simp only [rowAct, Pi.neg_apply, map_neg]; abel

/-- `ρ_r*` commutes with negation. -/
theorem rowAdj_neg (r : DiagRow (Fin n) R h) (m : Matrix (Fin h) (Fin h) R) :
    rowAdj r (-m) = -rowAdj r m := by
  funext k; simp only [rowAdj, map_neg, Pi.neg_apply]; split_ifs <;> simp; abel

/-- `ρ_r` is additive. -/
theorem rowAct_sum (r : DiagRow (Fin n) R h) {ι : Type*} (s : Finset ι)
    (f : ι → Fin n → Matrix (Fin h) (Fin h) R) :
    rowAct r (∑ i ∈ s, f i) = ∑ i ∈ s, rowAct r (f i) := by
  simp only [rowAct, Finset.sum_apply, map_sum, Finset.sum_sub_distrib]

/-- `Γ*` of a list of rows is the sum of the adjoints of the rows. -/
theorem listAdj_eq_sum (L : List (DiagRow (Fin n) R h)) (φ : ℕ → Matrix (Fin h) (Fin h) R) :
    listAdj L φ = ∑ k : Fin L.length, rowAdj L[k] (φ k) := by
  induction L generalizing φ with
  | nil => simp [listAdj]
  | cons r L ih => simp [listAdj, ih, Fin.sum_univ_succ]

/-- The summand of the tensor of the one-chart formula. -/
def piTerm (r r' : DiagRow (Fin n) R h) (φ'k φk φ'k' φk' : Matrix (Fin h) (Fin h) R) : R :=
  (φ'k * rowAct r (rowAdj r' φk')).trace - (φk * rowAct r (rowAdj r' φ'k')).trace

/-- **The tensor of the one-chart formula as a double sum** over pairs `k < k'` of rows. -/
theorem piForm_eq_sum (L : List (DiagRow (Fin n) R h)) (φ' φ : ℕ → Matrix (Fin h) (Fin h) R) :
    piForm L φ' φ = ∑ k : Fin L.length, ∑ k' : Fin L.length,
      if k < k' then piTerm L[k] L[k'] (φ' k) (φ k) (φ' k') (φ k') else 0 := by
  induction L generalizing φ' φ with
  | nil => simp [piForm]
  | cons r L ih =>
    rw [piForm, ih]
    erw [Fin.sum_univ_succ]
    rw [listAdj_eq_sum, listAdj_eq_sum, rowAct_sum, rowAct_sum, Finset.mul_sum, Finset.mul_sum,
      trace_sum, trace_sum]
    simp only [lt_self_iff_false, ↓reduceIte, zero_add, Fin.succ_pos, Fin.succ_lt_succ_iff,
      Fin.sum_univ_succ, Fin.not_lt_zero, List.length_cons, Fin.getElem_fin, Fin.val_succ,
      Fin.val_zero, List.getElem_cons_succ, List.getElem_cons_zero, piTerm,
      Finset.sum_sub_distrib]
    abel

/-- `piForm_eq_sum` with the sums indexed by `Fin m`, `m` the length of the list. -/
theorem piForm_eq_sum_of_length {L : List (DiagRow (Fin n) R h)} {m : ℕ} (hm : L.length = m)
    (φ' φ : ℕ → Matrix (Fin h) (Fin h) R) :
    piForm L φ' φ = ∑ k : Fin m, ∑ k' : Fin m, if k < k' then
      piTerm (L[k.1]'(by rw [hm]; exact k.2)) (L[k'.1]'(by rw [hm]; exact k'.2)) (φ' k) (φ k)
        (φ' k') (φ k') else 0 := by
  subst hm; exact piForm_eq_sum L φ' φ

/-- `piForm` only reads the first `L.length` entries. -/
theorem piForm_congr (L : List (DiagRow (Fin n) R h)) {φ' φ ψ' ψ : ℕ → Matrix (Fin h) (Fin h) R}
    (h' : ∀ k < L.length, φ' k = ψ' k) (h1 : ∀ k < L.length, φ k = ψ k) :
    piForm L φ' φ = piForm L ψ' ψ := by
  rw [piForm_eq_sum, piForm_eq_sum]
  simp only [h' _ (Fin.is_lt _), h1 _ (Fin.is_lt _)]

/-- The tensor of the one-chart formula is unchanged when both lists are negated. -/
theorem piForm_neg_neg (L : List (DiagRow (Fin n) R h)) (φ' φ : ℕ → Matrix (Fin h) (Fin h) R) :
    piForm L (fun k => -φ' k) (fun k => -φ k) = piForm L φ' φ := by
  rw [piForm_eq_sum, piForm_eq_sum]
  simp only [piTerm, rowAdj_neg, rowAct_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]

/-- The tensor of the one-chart formula is alternating. -/
theorem piForm_swap (L : List (DiagRow (Fin n) R h)) (φ' φ : ℕ → Matrix (Fin h) (Fin h) R) :
    piForm L φ φ' = -piForm L φ' φ := by
  rw [piForm_eq_sum, piForm_eq_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k' _ => ?_
  split_ifs <;> simp [piTerm]

section Blocks

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- The alternating part of `𝒦` as a double sum over `i < j`. -/
theorem lpair_kForm_sub (rows : ι → DiagRow (Fin n ⊕ Fin n) R h)
    (φ ψ : ι → Matrix (Fin h) (Fin h) R) :
    lpair φ (kForm rows ψ) - lpair ψ (kForm rows φ) = ∑ i, ∑ j, if i < j then
      (φ i * diagBlock rows i j (ψ j)).trace - (ψ i * diagBlock rows i j (φ j)).trace
      else 0 := by
  have e : ∀ f g : ι → Matrix (Fin h) (Fin h) R, lpair f (kForm rows g) = lpair f g +
      ∑ i, ∑ j, if i < j then (f i * diagBlock rows i j (g j)).trace else 0 := fun f g => by
    simp only [lpair, kForm, Matrix.mul_add, trace_add, Finset.sum_add_distrib, Finset.mul_sum,
      trace_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  rw [e, e, lpair_comm ψ φ, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

end Blocks

/-- A block of `ΓΓ*` between two rows on the left factor. -/
theorem diagBlock_inl_inl {ι : Type*} [Fintype ι] [DecidableEq ι]
    (rows : ι → DiagRow (Fin n ⊕ Fin n) R h)
    {i j : ι} {r r' : DiagRow (Fin n) R h} (hi : rows i = r.inl) (hj : rows j = r'.inl)
    (m : Matrix (Fin h) (Fin h) R) : diagBlock rows i j m = rowAct r (rowAdj r' m) := by
  simp only [diagBlock, diagAct, diagActAdj_single, hi, hj, DiagRow.inl, rowAct, rowAdj,
    Sum.inl.injEq]

/-- A block of `ΓΓ*` between two rows on the right factor. -/
theorem diagBlock_inr_inr {ι : Type*} [Fintype ι] [DecidableEq ι]
    (rows : ι → DiagRow (Fin n ⊕ Fin n) R h)
    {i j : ι} {r r' : DiagRow (Fin n) R h} (hi : rows i = r.inr) (hj : rows j = r'.inr)
    (m : Matrix (Fin h) (Fin h) R) : diagBlock rows i j m = rowAct r (rowAdj r' m) := by
  simp only [diagBlock, diagAct, diagActAdj_single, hi, hj, DiagRow.inr, rowAct, rowAdj,
    Sum.inr.injEq]

/-- The block of `ΓΓ*` from a left row to a right row vanishes. -/
theorem diagBlock_inr_inl {ι : Type*} [Fintype ι] [DecidableEq ι]
    (rows : ι → DiagRow (Fin n ⊕ Fin n) R h)
    {i j : ι} {r r' : DiagRow (Fin n) R h} (hi : rows i = r.inr) (hj : rows j = r'.inl)
    (m : Matrix (Fin h) (Fin h) R) : diagBlock rows i j m = 0 := by
  simp [diagBlock, diagAct, diagActAdj_single, hi, hj, DiagRow.inl, DiagRow.inr]

variable {a a' z : Equiv.Perm (Fin n)}

/-- The `x`- and `y`-positions of `Q`. -/
def IsXPos (i : Fin (outLen n a a' z)) : Prop :=
  i.val < paramCount a' z ∨ paramCount a' z + n + paramCount a (Fin.revPerm * a') ≤ i.val

/-- The `x`- and `y`-positions are decidable. -/
instance (i : Fin (outLen n a a' z)) : Decidable (IsXPos i) := by
  unfold IsXPos; infer_instance

/-- A sum over `Q` of terms vanishing off the `x`- and `y`-positions. -/
theorem sum_xPos {M : Type*} [AddCommMonoid M] (F : Fin (outLen n a a' z) → M)
    (hF : ∀ i, ¬ IsXPos i → F i = 0) :
    ∑ i, F i = ∑ k : Fin (paramCount a z), F (xIdx k.1 k.2) +
      ∑ k : Fin (paramCount a' z), F (yIdx k.1 k.2) := by
  have e := Fintype.sum_sum_type (Sum.elim (fun k : Fin (paramCount a z) => F (xIdx k.1 k.2))
    (fun k : Fin (paramCount a' z) => F (yIdx k.1 k.2)))
  simp only [Sum.elim_inl, Sum.elim_inr] at e
  rw [← e]
  symm
  refine Fintype.sum_of_injective (Sum.elim (fun k : Fin (paramCount a z) => xIdx k.1 k.2)
    (fun k : Fin (paramCount a' z) => yIdx (a := a) k.1 k.2)) ?_ _ _ (fun i hi => hF i ?_)
    (fun k => by rcases k with k | k <;> rfl)
  · rintro (k | k) (k' | k') e <;>
      simp only [Sum.elim_inl, Sum.elim_inr, xIdx, yIdx, Fin.ext_iff] at e <;>
      first | (congr 1; ext; omega) | (exfalso; omega)
  · have hi2 : i.val < paramCount a' z + n + paramCount a (Fin.revPerm * a') + paramCount a z :=
      i.2
    rintro (h1 | h1)
    · exact hi ⟨Sum.inr ⟨paramCount a' z - 1 - i.val, by omega⟩, Fin.ext (by simp [yIdx]; omega)⟩
    · exact hi ⟨Sum.inl ⟨i.val - (paramCount a' z + n + paramCount a (Fin.revPerm * a')),
        by omega⟩, Fin.ext (by simp [xIdx]; omega)⟩

/-- **The alternating part of `𝒦` on the pair**: for lists supported on the `x`- and
`y`-positions it is `π_F` on `x` minus `π_G` on `y` (the differential identity, the pair). -/
theorem kForm_alt_pair (p : ChartPoint R n h a a' z)
    {φ ψ : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R}
    (hφ : SupportedOn IsXPos φ) (hψ : SupportedOn IsXPos ψ) :
    lpair φ (kForm p.rows ψ) - lpair ψ (kForm p.rows φ) =
      piForm p.rowsX (outX φ) (outX ψ) - piForm p.rowsY (outY φ) (outY ψ) := by
  rw [lpair_kForm_sub]
  set G : Fin (outLen n a a' z) → Fin (outLen n a a' z) → R := fun i j => if i < j then
    (φ i * diagBlock p.rows i j (ψ j)).trace - (ψ i * diagBlock p.rows i j (φ j)).trace
    else 0 with hG
  have hrow : ∀ i, ¬ IsXPos i → ∀ j, G i j = 0 := fun i hi j => by
    simp [hG, hφ i hi, hψ i hi]
  have hcol : ∀ j, ¬ IsXPos j → ∀ i, G i j = 0 := fun j hj i => by
    simp [hG, hφ j hj, hψ j hj, diagBlock_zero]
  have ex : ∀ (f : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R) (k : Fin (paramCount a z)),
      f (xIdx k.1 k.2) = outX f k := fun f k => by simp [outX, k.2]
  have ey : ∀ (f : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R) (k : Fin (paramCount a' z)),
      f (yIdx k.1 k.2) = outY f k := fun f k => by simp [outY, k.2]
  have hxx : ∀ k k' : Fin (paramCount a z), G (xIdx k.1 k.2) (xIdx k'.1 k'.2) =
      if k < k' then piTerm (p.rowsX[k.1]'(by rw [p.rowsX_length]; exact k.2))
        (p.rowsX[k'.1]'(by rw [p.rowsX_length]; exact k'.2)) (outX φ k) (outX ψ k)
        (outX φ k') (outX ψ k') else 0 := fun k k' => by
    have e1 : xIdx (a' := a') k.1 k.2 < xIdx k'.1 k'.2 ↔ k < k' := by
      rw [Fin.lt_def, Fin.lt_def]; simp [xIdx]
    simp only [hG, e1, diagBlock_inl_inl p.rows (p.rows_xIdx k k.2) (p.rows_xIdx k' k'.2),
      ex, piTerm]
  have hxy : ∀ (k : Fin (paramCount a z)) (k' : Fin (paramCount a' z)),
      G (xIdx k.1 k.2) (yIdx k'.1 k'.2) = 0 := fun k k' => by
    have e1 : ¬ xIdx (a' := a') k.1 k.2 < yIdx (a := a) k'.1 k'.2 := by
      rw [Fin.lt_def]; simp only [xIdx, yIdx]; omega
    simp only [hG, e1, ↓reduceIte]
  have hyx : ∀ (k : Fin (paramCount a' z)) (k' : Fin (paramCount a z)),
      G (yIdx k.1 k.2) (xIdx k'.1 k'.2) = 0 := fun k k' => by
    simp [hG, diagBlock_inr_inl p.rows (p.rows_yIdx k k.2) (p.rows_xIdx k' k'.2)]
  have hyy : ∀ k k' : Fin (paramCount a' z), G (yIdx k.1 k.2) (yIdx k'.1 k'.2) =
      if k' < k then piTerm (p.rowsY[k'.1]'(by rw [p.rowsY_length]; exact k'.2))
        (p.rowsY[k.1]'(by rw [p.rowsY_length]; exact k.2)) (outY ψ k') (outY φ k')
        (outY ψ k) (outY φ k) else 0 := fun k k' => by
    have e1 : yIdx (a := a) k.1 k.2 < yIdx k'.1 k'.2 ↔ k' < k := by
      rw [Fin.lt_def, Fin.lt_def]; simp only [yIdx]; omega
    have e2 : ∀ (f g : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R) i j,
        (f i * diagBlock p.rows i j (g j)).trace = (g j * diagBlock p.rows j i (f i)).trace :=
      fun f g i j => by rw [Matrix.trace_mul_comm, trace_diagBlock_mul]
    simp only [hG, e1]
    rw [e2 φ ψ (yIdx k.1 k.2) (yIdx k'.1 k'.2), e2 ψ φ (yIdx k.1 k.2) (yIdx k'.1 k'.2)]
    simp only [diagBlock_inr_inr p.rows (p.rows_yIdx k' k'.2) (p.rows_yIdx k k.2), ey, piTerm]
  calc (∑ i, ∑ j, G i j)
      = ∑ i, (∑ k : Fin (paramCount a z), G i (xIdx k.1 k.2) +
          ∑ k : Fin (paramCount a' z), G i (yIdx k.1 k.2)) :=
        Finset.sum_congr rfl fun i _ => sum_xPos (G i) fun j hj => hcol j hj i
    _ = ∑ k : Fin (paramCount a z), ∑ k' : Fin (paramCount a z), G (xIdx k.1 k.2)
          (xIdx k'.1 k'.2) + ∑ k : Fin (paramCount a' z), ∑ k' : Fin (paramCount a' z),
          G (yIdx k.1 k.2) (yIdx k'.1 k'.2) := by
        rw [sum_xPos _ fun i hi => by simp [hrow i hi]]
        simp only [hxy, hyx, Finset.sum_const_zero, add_zero, zero_add]
    _ = _ := by
        rw [sub_eq_add_neg, ← piForm_swap, piForm_eq_sum_of_length p.rowsX_length,
          piForm_eq_sum_of_length p.rowsY_length]
        simp only [hxx, hyy]
        rw [Finset.sum_comm (f := fun k k' : Fin (paramCount a' z) => if k' < k then _ else _)]

end Counting
