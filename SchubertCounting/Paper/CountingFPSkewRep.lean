module

public import SchubertCounting.Paper.CountingFPSkewCode

/-!
# Building representations on codes: differences and affine entries

Two representations needed before a canonical form is computed are written directly on codes,
in polynomial time:

* the difference of two full canonical forms, as the direct sum with the second terminal column
  negated (`Counting.SkewFP.diffRepS`, `Counting.SkewFP.diffRepS_eq`; its function is the
  difference by `Counting.wordCoeff_diff_rep`);
* the representation of dimension `2` of an entry `c₀ + ∑_ℓ c_ℓ [ℓ]` of an affine pencil
  (`Counting.SkewFP.affRepS`, `Counting.SkewFP.affRepS_eq`, the representation `Counting.affRep`).
-/

@[expose] public section

namespace Counting

namespace SkewFP

open SkewFields FPLinearAlgebra LinearProgramming Complexity Matrix

/-! ### Padding of direct sums -/

/-- The finite-sum equivalence on an index below `n₁ + n₂`. -/
theorem finSumFinEquiv_symm_mk {n₁ n₂ x : ℕ} (hx : x < n₁ + n₂) :
    finSumFinEquiv.symm (⟨x, hx⟩ : Fin (n₁ + n₂)) =
      if h : x < n₁ then Sum.inl ⟨x, h⟩ else Sum.inr ⟨x - n₁, by omega⟩ := by
  split_ifs with h
  · rw [show (⟨x, hx⟩ : Fin (n₁ + n₂)) = Fin.castAdd n₂ ⟨x, h⟩ from rfl,
      finSumFinEquiv_symm_apply_castAdd]
  · rw [show (⟨x, hx⟩ : Fin (n₁ + n₂)) = Fin.natAdd n₁ ⟨x - n₁, by omega⟩ from
      Fin.ext (by simp only [Fin.natAdd_mk]; omega), finSumFinEquiv_symm_apply_natAdd]

section Pad

variable {K : Type*} [Zero K]

/-- Padding the concatenation of two vectors. -/
theorem padVec_sumElim {n₁ n₂ : ℕ} (α₁ : Fin n₁ → K) (α₂ : Fin n₂ → K) (t : ℕ) :
    padVec (Sum.elim α₁ α₂ ∘ finSumFinEquiv.symm) t =
      if t < n₁ then padVec α₁ t else if t < n₁ + n₂ then padVec α₂ (t - n₁) else 0 := by
  unfold padVec
  by_cases h2 : t < n₁ + n₂
  · rw [dite_eq_left h2, Function.comp_apply, finSumFinEquiv_symm_mk h2]
    by_cases h1 : t < n₁
    · rw [dite_eq_left h1, ite_eq_left h1, dite_eq_left h1, Sum.elim_inl]
    · rw [dite_eq_right h1, ite_eq_right h1, ite_eq_left h2, dite_eq_left (by omega),
        Sum.elim_inr]
  · rw [dite_eq_right h2, ite_eq_right (by omega), ite_eq_right h2]

/-- Padding a block-diagonal matrix. -/
theorem padMat_sumBlocks {n₁ n₂ : ℕ} (A : Matrix (Fin n₁) (Fin n₁) K)
    (B : Matrix (Fin n₂) (Fin n₂) K) (i j : ℕ) :
    padMat (reindex finSumFinEquiv finSumFinEquiv (fromBlocks A 0 0 B)) i j =
      if i < n₁ ∧ j < n₁ then padMat A i j
      else if n₁ ≤ i ∧ i < n₁ + n₂ ∧ n₁ ≤ j ∧ j < n₁ + n₂ then padMat B (i - n₁) (j - n₁)
      else 0 := by
  unfold padMat
  by_cases h : i < n₁ + n₂ ∧ j < n₁ + n₂
  · rw [dite_eq_left h, reindex_apply, submatrix_apply, finSumFinEquiv_symm_mk h.1,
      finSumFinEquiv_symm_mk h.2]
    by_cases hi : i < n₁ <;> by_cases hj : j < n₁
    · simp [hi, hj]
    · have : j - n₁ < n₂ := by omega
      simp [hi, hj]
    · have : i - n₁ < n₂ := by omega
      simp [hi, hj]
    · have h1 : i - n₁ < n₂ := by omega
      have h2 : j - n₁ < n₂ := by omega
      simp [hi, hj, h1, h2]
      omega
  · rw [dite_eq_right h, ite_eq_right (by omega), ite_eq_right (by omega)]

end Pad

variable (F : FieldCode)

/-! ### Differences -/

/-- Entry `u` (flat index) of the transition matrices of the difference representation of two
codes, of dimension at most `2D`. -/
def diffTransEnt (z : List Bool) (g D : ℕ) (s₁ s₂ : List Bool) (u : ℕ) : List Bool :=
  if u % (2 * D * (2 * D)) / (2 * D) < uval s₁ ∧ u % (2 * D * (2 * D)) % (2 * D) < uval s₁ then
    entAt F z s₁ (transOff F z g D) (u / (2 * D * (2 * D)) * (D * D) +
      (u % (2 * D * (2 * D)) / (2 * D) * D + u % (2 * D * (2 * D)) % (2 * D)))
  else if uval s₁ ≤ u % (2 * D * (2 * D)) / (2 * D) ∧
      u % (2 * D * (2 * D)) / (2 * D) < uval s₁ + uval s₂ ∧
      uval s₁ ≤ u % (2 * D * (2 * D)) % (2 * D) ∧
      u % (2 * D * (2 * D)) % (2 * D) < uval s₁ + uval s₂ then
    entAt F z s₂ (transOff F z g D) (u / (2 * D * (2 * D)) * (D * D) +
      ((u % (2 * D * (2 * D)) / (2 * D) - uval s₁) * D +
        (u % (2 * D * (2 * D)) % (2 * D) - uval s₁)))
  else F.zero z

/-- **The difference representation on codes**: from the codes of two full canonical forms, the
code (at width `2D`) of their direct sum with the second terminal column negated. -/
def diffRepS (z : List Bool) (g D : ℕ) (s₁ s₂ : List Bool) : List Bool :=
  ucode (2 * D + 1) (uval s₁ + uval s₂) ++
    ((List.range (2 * D)).flatMap fun t =>
      if t < uval s₁ then entAt F z s₁ (startOff g D) t
      else if t < uval s₁ + uval s₂ then entAt F z s₂ (startOff g D) (t - uval s₁)
      else F.zero z) ++
    ((List.range (2 * g * (2 * D * (2 * D)))).flatMap (diffTransEnt F z g D s₁ s₂)) ++
    ((List.range (2 * D)).flatMap fun t =>
      if t < uval s₁ then entAt F z s₁ (termOff F z g D) t
      else if t < uval s₁ + uval s₂ then
        F.sub z (F.zero z) (entAt F z s₂ (termOff F z g D) (t - uval s₁))
      else F.zero z)

variable {F}

/-- The difference representation of two full canonical forms. -/
def diffRep {z : List Bool} {g : ℕ} (X₁ X₂ : CanonData (Fin g × Bool) (F.K z)) :
    LinRep (F.K z) (Fin g × Bool) (Fin (X₁.dim + X₂.dim)) :=
  LinRep.ofData (sumStart X₁.rep.start X₂.rep.start) (sumTrans X₁.rep.trans X₂.rep.trans)
    (sumTerm X₁.rep.term (-X₂.rep.term))

/-- A flat index of a matrix of a letter is in range. -/
theorem flat_lt {g D l i j : ℕ} (hl : l < 2 * g) (hi : i < D) (hj : j < D) :
    l * (D * D) + (i * D + j) < 2 * g * (D * D) := by
  have hij : i * D + j < D * D := by nlinarith
  have : (l + 1) * (D * D) ≤ 2 * g * (D * D) := Nat.mul_le_mul_right _ hl
  nlinarith

/-- Padding commutes with negation. -/
theorem padVec_neg {K : Type*} [AddGroup K] {d : ℕ} (v : Fin d → K) (t : ℕ) :
    padVec (-v) t = -padVec v t := by
  unfold padVec; split_ifs <;> simp

/-- **The difference representation on codes computes the direct sum.** -/
theorem diffRepS_eq {z : List Bool} {g D : ℕ} (X₁ X₂ : CanonData (Fin g × Bool) (F.K z))
    (h₁ : X₁.dim ≤ D) (h₂ : X₂.dim ≤ D) :
    diffRepS F z g D (canonCode F z g D X₁) (canonCode F z g D X₂) =
      repCode F z g (2 * D) (diffRep X₁ X₂) := by
  unfold diffRepS repCode FieldCode.vecEnc transCode diffTransEnt
  simp only [uval_canonCode X₁ h₁, uval_canonCode X₂ h₂]
  congr 1
  congr 1
  congr 1
  · refine List.flatMap_congr fun t ht => ?_
    have ht' := List.mem_range.1 ht
    simp only [diffRep, LinRep.ofData, sumStart]
    rw [padVec_sumElim]
    split_ifs with hA hB
    · exact entAt_start X₁ h₁ (by omega)
    · exact entAt_start X₂ h₂ (by omega)
    · exact F.zero_eq z
  · refine List.flatMap_congr fun u hu => ?_
    have hu' := List.mem_range.1 hu
    have hpos : 0 < 2 * D * (2 * D) := by
      rcases Nat.eq_zero_or_pos D with h0 | h0
      · subst h0; simp at hu'
      · positivity
    have hl : u / (2 * D * (2 * D)) < 2 * g := by
      rw [Nat.div_lt_iff_lt_mul hpos]; linarith
    simp only [diffRep, LinRep.ofData, padTrans, dite_eq_left hl, sumTrans]
    rw [padMat_sumBlocks]
    split_ifs with hA hB
    · obtain ⟨e1, e2, e3⟩ := flat_div_mod (D := D) (l := u / (2 * D * (2 * D)))
        (i := u % (2 * D * (2 * D)) / (2 * D)) (j := u % (2 * D * (2 * D)) % (2 * D))
        (by omega) (by omega)
      rw [entAt_trans X₁ h₁ (flat_lt hl (by omega) (by omega)), e1, e2, e3, padTrans,
        dite_eq_left hl]
    · obtain ⟨e1, e2, e3⟩ := flat_div_mod (D := D) (l := u / (2 * D * (2 * D)))
        (i := u % (2 * D * (2 * D)) / (2 * D) - X₁.dim)
        (j := u % (2 * D * (2 * D)) % (2 * D) - X₁.dim) (by omega) (by omega)
      rw [entAt_trans X₂ h₂ (flat_lt hl (by omega) (by omega)), e1, e2, e3, padTrans,
        dite_eq_left hl]
    · exact F.zero_eq z
  · refine List.flatMap_congr fun t ht => ?_
    have ht' := List.mem_range.1 ht
    simp only [diffRep, LinRep.ofData, sumTerm]
    rw [padVec_sumElim]
    split_ifs with hA hB
    · exact entAt_term X₁ h₁ (by omega)
    · rw [entAt_term X₂ h₂ (by omega), F.zero_eq, F.sub_enc, zero_sub, padVec_neg]
    · exact F.zero_eq z

/-! ### Affine entries -/

variable (F) in
/-- **The representation of `c₀ + ∑_ℓ c_ℓ [ℓ]` on codes** (`Counting.affRep`), from the code
`c₀` and the codes `cs l` of the coefficients of the letters of index `l`, at width `R ≥ 2`. -/
def affRepS (z : List Bool) (g R : ℕ) (c₀ : List Bool) (cs : ℕ → List Bool) : List Bool :=
  ucode (R + 1) 2 ++ ((List.range R).flatMap fun t => if t = 0 then F.one z else F.zero z) ++
    ((List.range (2 * g * (R * R))).flatMap fun u =>
      if u % (R * R) = 1 then cs (u / (R * R)) else F.zero z) ++
    ((List.range R).flatMap fun t =>
      if t = 0 then c₀ else if t = 1 then F.one z else F.zero z)

/-- Padding a vector of length `2`. -/
theorem padVec_two {K : Type*} [Zero K] (x y : K) (t : ℕ) :
    padVec ![x, y] t = if t = 0 then x else if t = 1 then y else 0 := by
  unfold padVec
  rcases t with _ | _ | t <;> simp

/-- Padding the matrix with one corner entry. -/
theorem padMat_corner {K : Type*} [Zero K] (c : K) {R : ℕ} (hR : 2 ≤ R) (v : ℕ) :
    padMat !![0, c; 0, 0] (v / R) (v % R) = if v = 1 then c else 0 := by
  have hv1 : v / R * R + v % R = v := Nat.div_add_mod' v R
  have hm : v % R < R := Nat.mod_lt _ (by omega)
  unfold padMat
  generalize v / R = q at *
  generalize v % R = r at *
  subst hv1
  by_cases h : q < 2 ∧ r < 2
  · rw [dite_eq_left h]
    obtain ⟨hq, hr⟩ := h
    interval_cases q <;> interval_cases r <;> simp <;> omega
  · rw [dite_eq_right h, ite_eq_right]
    have : 2 * q ≤ q * R := by nlinarith
    omega

/-- **The affine representation on codes** computes the code of `Counting.affRep`. -/
theorem affRepS_eq {z : List Bool} {g R : ℕ} (hR : 2 ≤ R) (c₀ : F.K z)
    (c : Fin g × Bool → F.K z) {cs : ℕ → List Bool}
    (hcs : ∀ l (h : l < 2 * g), cs l = F.enc z (c (letOf l h))) :
    affRepS F z g R (F.enc z c₀) cs = repCode F z g R (affRep c₀ c) := by
  unfold affRepS repCode FieldCode.vecEnc transCode
  congr 1
  congr 1
  congr 1
  · refine List.flatMap_congr fun t _ => ?_
    simp only [affRep, padVec_two]
    split_ifs <;> simp [F.one_eq, F.zero_eq]
  · refine List.flatMap_congr fun u hu => ?_
    have hu' := List.mem_range.1 hu
    have hpos : 0 < R * R := by positivity
    have hl : u / (R * R) < 2 * g := by rw [Nat.div_lt_iff_lt_mul hpos]; linarith
    simp only [affRep, padTrans, dite_eq_left hl]
    rw [padMat_corner _ hR]
    split_ifs
    · exact hcs _ hl
    · exact F.zero_eq z
  · refine List.flatMap_congr fun t _ => ?_
    simp only [affRep, padVec_two]
    split_ifs <;> simp [F.one_eq, F.zero_eq]

/-! ### Polynomial time -/

/-- The offset of the start vector is a polynomial-time number. -/
theorem startOff_unary {G Dd : List Bool → ℕ} (hG : UnaryFn G) (hD : UnaryFn Dd) :
    UnaryFn fun q => startOff (G q) (Dd q) :=
  ((hD.add (UnaryFn.const 1)).add (hD.mul (hD.mul (((UnaryFn.const 2).mul hG).add
    (UnaryFn.const 1))))).of_eq fun _ => rfl

/-- The offset of the transition matrices is a polynomial-time number. -/
theorem transOff_unary {Z : List Bool → List Bool} {G Dd : List Bool → ℕ} (hZ : Z ∈ FP)
    (hG : UnaryFn G) (hD : UnaryFn Dd) : UnaryFn fun q => transOff F (Z q) (G q) (Dd q) :=
  ((startOff_unary hG hD).add (hD.mul (F.w_unary.comp hZ))).of_eq fun _ => rfl

/-- Reading an entry of a code is polynomial-time. -/
theorem entAt_FP {Z S : List Bool → List Bool} {Off T : List Bool → ℕ} (hZ : Z ∈ FP)
    (hS : S ∈ FP) (hOff : UnaryFn Off) (hT : UnaryFn T) :
    (fun q => entAt F (Z q) (S q) (Off q) (T q)) ∈ FP :=
  blockOf_mem_FP (F.w_unary.comp hZ) (drop_mem_FP hS hOff) hT

end SkewFP

end Counting
