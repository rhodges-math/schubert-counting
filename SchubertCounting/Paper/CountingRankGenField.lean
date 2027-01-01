module

public import SchubertCounting.Paper.CountingRankGenDescent
public import SchubertCounting.Paper.CountingDigitsInteriorBound
public import SchubertCounting.Paper.CountingDigitsTrialPair

/-!
# Maximizing pairs over the field of a minimizing substitution

By the optimum formula, any maximizing pair `(V, R)` with the required inputs satisfies
`K_{ij} R ⊆ V` for every `i, j`. It therefore contains both sequences of the pair iteration.

Over a finite extension `K` holding a minimizing substitution `Y` of size `h` (`orddet H(Y) = h d`),
the lattices over `𝔻_K` are compared with the incidences `A_f` over `𝔻_K`:

* `volume_bound_K`: the volume bound `h (vol R - vol V) ≤ orddet H(Y)` over `K`, so `d` bounds
  `vol R - vol V` for pairs over `𝔻_K`;
* `isIntUnit_conj_K`: a pair over `𝔻_K` attaining `d` has `(G_R⁻¹ ⊗ I) H(Y) (G_V ⊗ I)` a unit
  over `𝒪_K` (as in the optimum formula);
* `invSlice_mem`: then `K_{ij} R ⊆ V`;
* `pair_subset`: every such pair with `Σ𝒪^s ⊆ R` contains the sequences `R_l`, `V_l` of the pair
  iteration.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

/-- Extension of constants from `K` to itself is the identity. -/
theorem extendL_self {K : Type} [Field K] {r : ℕ} (x : Laur (SkewD K r)) :
    extendL (k := K) K r x = x := by
  refine laur_ext fun a => ?_
  rw [extendL_eq_mapL, coeffL_mapL]
  exact Subtype.ext (MNSeries.ext (funext fun g => by
    rw [coeff_extendD]
    rfl))

section Slice

variable {D : Type*} [DivisionRing D] {s h : ℕ}

/-- **`K_{ij} R ⊆ V`.** If `(G_R⁻¹ ⊗ I) H (G_V ⊗ I)` is a unit over `𝒪` and `H Hi = 1`, then
`K_{ij}` (for `Hi`) maps `latOf G_R` into `latOf G_V`. -/
theorem invSlice_mem {GV GVi GR GRi : Matrix (Fin s) (Fin s) (Laur D)} (hV : GV * GVi = 1)
    (hRi : GRi * GR = 1) (hR : GR * GRi = 1)
    {H Hi : Matrix (Fin s × Fin h) (Fin s × Fin h) (Laur D)} (hHi : H * Hi = 1)
    (hX : IsIntUnit (kronId GRi * H * kronId GV)) (i j : Fin h) {w : Fin s → Laur D}
    (hw : w ∈ latOf GR) : genSlice Hi i j w ∈ latOf GV := by
  obtain ⟨-, X', hX', h1, h2⟩ := hX
  have hXX : kronId GRi * H * kronId GV * (kronId GVi * Hi * kronId GR) = 1 := by
    have : kronId GRi * H * kronId GV * (kronId GVi * Hi * kronId GR) =
        kronId GRi * (H * (kronId (GV * GVi) * Hi)) * kronId GR := by
      rw [kronId_mul]; simp only [Matrix.mul_assoc]
    rw [this, hV, kronId_one, Matrix.one_mul, hHi, Matrix.mul_one, ← kronId_mul, hRi, kronId_one]
  have hX'e : X' = kronId GVi * Hi * kronId GR := by
    calc X' = X' * (kronId GRi * H * kronId GV * (kronId GVi * Hi * kronId GR)) := by
          rw [hXX, Matrix.mul_one]
      _ = kronId GVi * Hi * kronId GR := by rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
  obtain ⟨c, hc, rfl⟩ := hw
  have hconj := genSlice_conj (SVi := GVi) hR Hi i j (GR *ᵥ c)
  rw [← hX'e, Matrix.mulVec_mulVec, hRi, Matrix.one_mulVec] at hconj
  refine ⟨genSlice X' i j c, fun p => ?_, ?_⟩
  · exact isIntL_mulVec hX' (fun q => by split_ifs; exacts [hc _, isIntL_zero]) _
  · rw [hconj, Matrix.mulVec_mulVec]
    have hV' : GVi * GV = 1 := mul_eq_one_comm_of_divisionRing hV
    rw [show GV * GVi = 1 from hV, Matrix.one_mulVec]

end Slice

namespace OptData

variable {k : Type} [Field k] {r s : ℕ} {F : Type} [Fintype F] (P : OptData k r s F)
  {K : Type} [Field K] [Algebra k K] {h : ℕ}

/-- `H(Y)` as the pencil of the incidences over `𝔻_K`. -/
theorem matPencil_rawMat (Y : F → Matrix (Fin h) (Fin h) K) :
    matPencil K (P.rawMat K) Y = P.secondPencil K Y := by
  refine Matrix.ext fun p q => ?_
  simp only [matPencil, secondPencil, extendL_self]

/-- **The volume bound over `K`.** If `orddet H(Y) = h d` with `h > 0`, every feasible pair over
`𝔻_K` has `vol R - vol V ≤ d`. -/
theorem volume_bound_K {Y : F → Matrix (Fin h) (Fin h) K} (hh : 0 < h) {d : ℤ}
    (hY : IsOrdDet (P.secondPencil K Y) (h * d)) {V R : Set (Fin s → Laur (SkewD K r))}
    {vV vR : ℤ} (hf : IsFeasPair (P.rawMat K) V R) (hV : HasVol V vV) (hR : HasVol R vR) :
    vR - vV ≤ d := by
  have := volume_bound_mat hf hV hR Y (by rwa [matPencil_rawMat])
  exact le_of_mul_le_mul_left this (by exact_mod_cast hh)

omit [Fintype F] in
/-- Extension of constants from `K` to itself fixes matrices. -/
theorem map_extendL_self (G : Matrix (Fin s) (Fin s) (Laur (SkewD K r))) :
    G.map (extendL (k := K) K r) = G :=
  Matrix.ext fun _ _ => extendL_self _

/-- **The optimum formula over `K`.** A feasible pair over `𝔻_K` attaining `d` makes the conjugated
pencil at a minimizing substitution a unit over `𝒪_K`. -/
theorem isIntUnit_conj_K {Y : F → Matrix (Fin h) (Fin h) K} {d : ℤ}
    (hY : IsOrdDet (P.secondPencil K Y) (h * d)) {V R : Set (Fin s → Laur (SkewD K r))}
    {vV vR : ℤ} (hf : IsFeasPair (P.rawMat K) V R) (hV : HasVol V vV) (hR : HasVol R vR)
    (he : vR - vV = d) {GV GR GRi : Matrix (Fin s) (Fin s) (Laur (SkewD K r))}
    (hGV : latOf GV = V) (hGR : latOf GR = R) (hRi : GRi * GR = 1) :
    IsIntUnit (kronId GRi * P.secondPencil K Y * kronId GV) := by
  have h1 := isOrdDet_conjMat (A := P.rawMat K) hV hR hGV hGR hRi Y (by rwa [matPencil_rawMat])
  have h2 := isIntMat_conjMat hf hGV hGR hRi Y
  rw [he, sub_self, map_extendL_self, map_extendL_self, matPencil_rawMat] at h1
  rw [map_extendL_self, map_extendL_self, matPencil_rawMat] at h2
  exact (isOrdDet_zero_iff h2).mp h1

omit [Fintype F] in
/-- `pairR` at `l + 1`. -/
theorem pairR_succ (Hi : Matrix (Fin s × Fin h) (Fin s × Fin h) (Laur (SkewD K r))) (l : ℕ) :
    P.pairR Hi (l + 1) = rSpan (latOf (P.sigmaMat.map (extendL K r)) ∪
      {y | ∃ f x, x ∈ P.pairV Hi l ∧ y = P.rawMat K f *ᵥ x}) := rfl

omit [Fintype F] in
/-- **The sequences of the pair iteration lie in every pair** `(V, R)` over `𝔻_K` with `Σ𝒪^s ⊆ R`,
`A_f V ⊆ R` and `K_{ij} R ⊆ V`. -/
theorem pair_subset (Hi : Matrix (Fin s × Fin h) (Fin s × Fin h) (Laur (SkewD K r)))
    {V R : Set (Fin s → Laur (SkewD K r))} (hVc : IsRClosed V) (hRc : IsRClosed R)
    (hS : latOf (P.sigmaMat.map (extendL K r)) ⊆ R) (hA : ∀ f, ∀ x ∈ V, P.rawMat K f *ᵥ x ∈ R)
    (hK : ∀ i j, ∀ w ∈ R, invSlice Hi i j w ∈ V) (l : ℕ) :
    P.pairR Hi l ⊆ R ∧ P.pairV Hi l ⊆ V := by
  have hV : ∀ l, P.pairR Hi l ⊆ R → P.pairV Hi l ⊆ V := fun l hl =>
    rSpan_min hVc fun _ ⟨i, j, w, hw, he⟩ => he ▸ hK i j w (hl hw)
  induction l with
  | zero => exact ⟨hS, hV 0 hS⟩
  | succ l ih =>
    have hR : P.pairR Hi (l + 1) ⊆ R := by
      rw [pairR_succ]
      refine rSpan_min hRc (Set.union_subset hS ?_)
      rintro _ ⟨f, x, hx, rfl⟩
      exact hA f x (ih.2 hx)
    exact ⟨hR, hV _ hR⟩

end OptData

end Counting
