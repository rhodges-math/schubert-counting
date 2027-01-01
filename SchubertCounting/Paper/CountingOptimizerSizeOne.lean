module

public import SchubertCounting.Paper.CountingOptimizerSpan

/-!
# The pair iteration at size one and the generators

If `H = ∑_f A_f` attains the minimum at size one, the only inverse slice in the pair iteration
`R_0 = Σ𝒪^s`, `V_l = ∑_{i,j} K_{ij} R_l`, `R_{l+1} = R_0 + ∑_f A_f V_l` is `H⁻¹`, and expanding
`V_{s-1}` in that recurrence gives the generators `(H⁻¹A_{f_r}) ⋯ (H⁻¹A_{f_1}) H⁻¹ Σ e_j`. Here
`oneR`, `oneV` are the iteration with `H(Y) = H` (`h = 1`, `K = 𝕜`, `Y_f = 1`), identified with
`pairR`, `pairV` (`pairR_one`, `pairV_one`), and

* `oneV_eq_rSpan_gens`: `V_l` is the right `𝒪`-span of the generators for words of length at
  most `l`;
* `OptData.sizeOne_of_leastPairAt`: the size-one clause of the lattice optimizer
  (`OptData.SizeOne`) follows from the conclusions on the least maximizing pair
  (`OptData.LeastPairAt`).
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

variable {k : Type} [Field k] {r s : ℕ} {F : Type} [Fintype F]

/-- Extension of constants from `𝕜` to itself is the identity. -/
theorem extendD_self : extendD k r (k := k) = RingHom.id _ := by
  ext x g
  show (extendConst (K := k) 0 x.1).coeff g = x.1.coeff g
  simp [extendConst, MNSeries.coeff_mapCoeffHom]

/-- Extension of constants from `𝕜` to itself is the identity on `𝔻((π))`. -/
private theorem extendL_self (x : Laur (SkewD k r)) : extendL k r x = x :=
  laur_ext fun a => by rw [extendL_eq_mapL, coeffL_mapL, extendD_self]; rfl

/-- The extension of a right `𝒪`-closed set from `𝕜` to itself is the set itself. -/
theorem extendSet_self {V : Set (Fin s → Laur (SkewD k r))} (hV : IsRClosed V) :
    extendSet k V = V := by
  simp only [extendSet, extendL_self, Set.image_id']
  exact rSpan_eq_self hV

/-- A lattice is right `𝒪`-closed. -/
theorem IsLattice.isRClosed {V : Set (Fin s → Laur (SkewD k r))} (hV : IsLattice V) :
    IsRClosed V := by
  obtain ⟨G, -, rfl⟩ := hV
  exact isRClosed_latOf G

/-- `Fin s × Fin 1 ≃ Fin s`. -/
def oneEquiv (s : ℕ) : Fin s × Fin 1 ≃ Fin s := Equiv.prodUnique (Fin s) (Fin 1)

/-- The slices of `H⁻¹` at size one are `H⁻¹` itself. -/
theorem invSlice_one (Hi : Matrix (Fin s) (Fin s) (Laur (SkewD k r))) (i j : Fin 1)
    (x : Fin s → Laur (SkewD k r)) :
    invSlice (Hi.submatrix (oneEquiv s) (oneEquiv s)) i j x = Hi *ᵥ x := by
  obtain rfl : j = 0 := Subsingleton.elim _ _
  ext p
  simp [invSlice, mulVec, dotProduct, Fintype.sum_prod_type, oneEquiv]

namespace OptData

variable (P : OptData k r s F)

/-- `H(Y)` at size one with `Y_f = 1` is `H = ∑_f A_f`. -/
theorem secondPencil_one :
    P.secondPencil k (fun _ => (1 : Matrix (Fin 1) (Fin 1) k)) =
      P.pencilSum.submatrix (oneEquiv s) (oneEquiv s) := by
  refine Matrix.ext fun p q => ?_
  have hpq : p.2 = q.2 := Subsingleton.elim _ _
  simp only [secondPencil, submatrix_apply, pencilSum, Matrix.sum_apply, oneEquiv,
    Equiv.prodUnique_apply]
  rw [hpq, one_apply_eq, map_one]
  simp only [mul_one]

/-- The row lattices of the pair iteration at size one: `R_0 = Σ𝒪^s`,
`R_{l+1} = R_0 + ∑_f A_f H⁻¹ R_l`. -/
noncomputable def oneR (Hi : Matrix (Fin s) (Fin s) (Laur (SkewD k r))) :
    ℕ → Set (Fin s → Laur (SkewD k r))
  | 0 => latOf P.sigmaMat
  | l + 1 => rSpan (latOf P.sigmaMat ∪ famImg (P.rawMat k) (rSpan ((Hi *ᵥ ·) '' oneR Hi l)))

/-- The variable lattices of the pair iteration at size one: `V_l = H⁻¹ R_l`. -/
noncomputable def oneV (Hi : Matrix (Fin s) (Fin s) (Laur (SkewD k r))) (l : ℕ) :
    Set (Fin s → Laur (SkewD k r)) :=
  rSpan ((Hi *ᵥ ·) '' P.oneR Hi l)

/-- The slices at size one. -/
theorem invSlice_set_one (Hi : Matrix (Fin s) (Fin s) (Laur (SkewD k r)))
    (R : Set (Fin s → Laur (SkewD k r))) :
    {z | ∃ i j w, w ∈ R ∧ z = invSlice (Hi.submatrix (oneEquiv s) (oneEquiv s)) i j w} =
      (Hi *ᵥ ·) '' R := by
  ext z
  simp only [invSlice_one, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨-, -, w, hw, rfl⟩; exact ⟨w, hw, rfl⟩
  · rintro ⟨w, hw, rfl⟩; exact ⟨0, 0, w, hw, rfl⟩

omit [Fintype F] in
/-- The row lattices `pairR` of the pair iteration at size one are `oneR`. -/
theorem pairR_one (Hi : Matrix (Fin s) (Fin s) (Laur (SkewD k r))) (l : ℕ) :
    P.pairR (Hi.submatrix (oneEquiv s) (oneEquiv s)) l = P.oneR Hi l := by
  have hS : P.sigmaMat.map (extendL k r) = P.sigmaMat := by
    refine Matrix.ext fun i j => ?_
    simp [extendL_self]
  induction l with
  | zero => simp only [pairR, oneR, hS]
  | succ l ih =>
    simp only [pairR, oneR, hS, ih, invSlice_set_one]
    rfl

omit [Fintype F] in
/-- The variable lattices `pairV` of the pair iteration at size one are `oneV`. -/
theorem pairV_one (Hi : Matrix (Fin s) (Fin s) (Laur (SkewD k r))) (l : ℕ) :
    P.pairV (Hi.submatrix (oneEquiv s) (oneEquiv s)) l = P.oneV Hi l := by
  simp only [pairV, pairR_one, invSlice_set_one]
  rfl

omit [Fintype F] in
/-- The row lattices `R_l` are right `𝒪`-closed. -/
theorem isRClosed_oneR (Hi : Matrix (Fin s) (Fin s) (Laur (SkewD k r))) (l : ℕ) :
    IsRClosed (P.oneR Hi l) := by
  cases l with
  | zero => exact isRClosed_latOf _
  | succ l => exact isRClosed_rSpan _

/-- The generators `(H⁻¹A_{f_r}) ⋯ (H⁻¹A_{f_1}) H⁻¹ Σ e_j` for words of length at most `l`. -/
def gens (Hi : Matrix (Fin s) (Fin s) (Laur (SkewD k r))) (l : ℕ) :
    Set (Fin s → Laur (SkewD k r)) :=
  {x | ∃ (w : List F) (j : Fin s), w.length ≤ l ∧ x = P.anchorGen Hi w j}

omit [Fintype F] in
/-- `(H⁻¹A_f) ⋯ (H⁻¹A_{f_1}) H⁻¹Σe_j` for `w f` is `H⁻¹A_f` applied to the column for `w`. -/
theorem anchorGen_concat (Hi : Matrix (Fin s) (Fin s) (Laur (SkewD k r))) (w : List F) (f : F)
    (j : Fin s) : P.anchorGen Hi (w ++ [f]) j = (Hi * P.rawMat k f) *ᵥ P.anchorGen Hi w j := by
  simp [anchorGen, List.foldl_append, mulVec_mulVec]

omit [Fintype F] in
/-- The columns of `H⁻¹Σ` are the generators of the empty word. -/
theorem image_colSet_sigma (Hi : Matrix (Fin s) (Fin s) (Laur (SkewD k r))) :
    (Hi *ᵥ ·) '' colSet P.sigmaMat = P.gens Hi 0 := by
  ext x
  simp only [colSet, gens, Set.mem_image, Set.mem_range, Set.mem_ofPred_eq, Nat.le_zero,
    List.length_eq_zero_iff]
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
    refine ⟨[], j, rfl, ?_⟩
    ext i; simp [anchorGen, mulVec, dotProduct, Matrix.mul_apply]
  · rintro ⟨w, j, rfl, rfl⟩
    refine ⟨_, ⟨j, rfl⟩, ?_⟩
    ext i; simp [anchorGen, mulVec, dotProduct, Matrix.mul_apply]

omit [Fintype F] in
/-- Words of length at most `l + 1` are the empty word and words `w f` with `|w| ≤ l`. -/
theorem gens_succ (Hi : Matrix (Fin s) (Fin s) (Laur (SkewD k r))) (l : ℕ) :
    P.gens Hi (l + 1) = P.gens Hi 0 ∪ famImg (fun f => Hi * P.rawMat k f) (P.gens Hi l) := by
  ext x
  simp only [gens, famImg, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w, j, hw, rfl⟩
    rcases w.eq_nil_or_concat with rfl | ⟨w', f, rfl⟩
    · exact Or.inl ⟨[], j, le_rfl, rfl⟩
    · rw [List.concat_eq_append, List.length_append, List.length_singleton] at hw
      rw [List.concat_eq_append]
      exact Or.inr ⟨f, _, ⟨w', j, by omega, rfl⟩, P.anchorGen_concat Hi w' f j⟩
  · rintro (⟨w, j, hw, rfl⟩ | ⟨f, _, ⟨w, j, hw, rfl⟩, rfl⟩)
    · exact ⟨w, j, by omega, rfl⟩
    · refine ⟨w ++ [f], j, ?_, (P.anchorGen_concat Hi w f j).symm⟩
      rw [List.length_append, List.length_singleton]; omega

omit [Fintype F] in
/-- **Expanding the pair iteration at size one**: `V_l` is the right `𝒪`-span of the generators
for the words of length at most `l`. -/
theorem oneV_eq_rSpan_gens (Hi : Matrix (Fin s) (Fin s) (Laur (SkewD k r))) (l : ℕ) :
    P.oneV Hi l = rSpan (P.gens Hi l) := by
  have h0 : P.oneV Hi 0 = rSpan (P.gens Hi 0) := by
    rw [oneV, oneR, latOf_eq_rSpan, rSpan_image_mulVec, image_colSet_sigma]
  induction l with
  | zero => exact h0
  | succ l ih =>
    have e : P.oneV Hi (l + 1) = rSpan ((Hi *ᵥ ·) '' latOf P.sigmaMat ∪
        famImg (fun f => Hi * P.rawMat k f) (P.oneV Hi l)) := by
      rw [oneV, oneR, rSpan_image_mulVec, Set.image_union, image_famImg]; rfl
    have hA : rSpan ((Hi *ᵥ ·) '' latOf P.sigmaMat) = rSpan (P.gens Hi 0) := h0
    have hB : rSpan (famImg (fun f => Hi * P.rawMat k f) (P.oneV Hi l)) =
        rSpan (famImg (fun f => Hi * P.rawMat k f) (P.gens Hi l)) := by
      rw [ih, rSpan_famImg]
    rw [e, ← rSpan_union_rSpan, hA, hB, rSpan_union_rSpan, gens_succ]

/-- **The size-one clause** from the conclusions on the least maximizing pair: if `H = ∑_f A_f`
attains the minimum `d` at size one, then `R_* = H V_*`, and `V_*` is the right `𝒪`-span of the
generators. The only inverse slice in the pair iteration is `H⁻¹`; `R_{s-1} = H V_{s-1}`, and
expanding `V_{s-1}` gives the generators for the words of length less than `s`. -/
theorem sizeOne_of_leastPairAt {d : ℤ} {Vs Rs : Set (Fin s → Laur (SkewD k r))}
    (hL : P.LeastPairAt d Vs Rs) : P.SizeOne d Vs Rs := by
  intro hH Hi h1 h2
  have hY : IsOrdDet (P.secondPencil k (fun _ => (1 : Matrix (Fin 1) (Fin 1) k)))
      ((1 : ℕ) * d) := by
    rw [secondPencil_one, Nat.cast_one, one_mul]; exact hH.submatrix (oneEquiv s)
  have hm1 : P.secondPencil k (fun _ => (1 : Matrix (Fin 1) (Fin 1) k)) *
      Hi.submatrix (oneEquiv s) (oneEquiv s) = 1 := by
    rw [secondPencil_one, submatrix_mul_equiv, h1, submatrix_one_equiv]
  have hm2 : Hi.submatrix (oneEquiv s) (oneEquiv s) *
      P.secondPencil k (fun _ => (1 : Matrix (Fin 1) (Fin 1) k)) = 1 := by
    rw [secondPencil_one, submatrix_mul_equiv, h2, submatrix_one_equiv]
  obtain ⟨hR, hV, -⟩ := hL.2.1 1 k (fun _ => 1) _ one_pos hY hm1 hm2
  have hfeas := hL.1.1.1
  rw [extendSet_self hfeas.2.1.isRClosed, pairR_one] at hR
  rw [extendSet_self hfeas.1.isRClosed, pairV_one] at hV
  refine ⟨?_, ?_⟩
  · rw [hR, hV, oneV]
    have hc := P.isRClosed_oneR Hi (s - 1)
    apply subset_antisymm
    · intro y hy
      refine ⟨Hi *ᵥ y, subset_rSpan _ ⟨y, hy, rfl⟩, ?_⟩
      show P.pencilSum *ᵥ (Hi *ᵥ y) = y
      rw [mulVec_mulVec, h1, one_mulVec]
    · rintro _ ⟨x, hx, rfl⟩
      have := image_mulVec_rSpan_subset P.pencilSum _ ⟨x, hx, rfl⟩
      rw [Set.image_image] at this
      simp only [mulVec_mulVec, h1, one_mulVec, Set.image_id'] at this
      exact rSpan_eq_self hc ▸ this
  · rw [hV, oneV_eq_rSpan_gens]
    congr 1
    ext x
    simp only [gens, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨w, j, hw, rfl⟩; exact ⟨w, j, by have := j.2; omega, rfl⟩
    · rintro ⟨w, j, hw, rfl⟩; exact ⟨w, j, by omega, rfl⟩

end OptData

end Counting
