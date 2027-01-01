module

public import SchubertCounting.Paper.CountingOptimizerSizeOne

/-!
# The lattice optimizer (mathematical content)

The optimum formula identifies the maximum of `vol R - vol V` over feasible pairs with the minimum
normalized determinant order (the min formula), the least maximizing pair is given by the pair
iteration `R_0 = Σ𝒪^s`, `V_l = ∑_{i,j} K_{ij} R_l`, `R_{l+1} = R_0 + ∑_f A_f V_l`, and if
`H = ∑_f A_f` attains the minimum at size one, the only inverse slice in the iteration is `H⁻¹`
and expanding `V_{s-1}` gives the generators `(H⁻¹A_{f_r}) ⋯ (H⁻¹A_{f_1}) H⁻¹ Σ e_j`
(`OptData.sizeOne_of_leastPairAt`). Each member of the least pair has a strictly normalized
lower triangular basis `L° D_0`, and every entry of `L°` is the image under `φ_a` of
an element of `𝔻`; this is a basis `φ_a(L) D_0` of the normal form.

The following results are taken as hypotheses (`Prop` interfaces):
* `OptimumFormula`: the optimum formula (derived from the rank formula for the maximum normalized
  rank by `optimumFormula_of_secondRank`);
* `LeastPairMax`: the least maximizing pair for the maximum `d`;
* `ExistsStrictBasis`: the strictly normalized lower triangular basis of a lattice;
* `StrictWeight`: the homogeneity of the strictly normalized bases.

`latticeOptimizer_of` proves `LatticeOptimizer` from them. The mathematical steps of the
digit-by-digit computation are in the files `CountingDigits*`.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

section Bases

variable {D : Type*} [DivisionRing D] {s : ℕ}

/-- `L° D_0` is the **strictly normalized basis** of the lattice `W`: `L°` is lower
unitriangular, `D_0 = diag(π^{d_i})`, the columns of `L° D_0` span `W`, and below the diagonal
`L°_{ij}` has only terms of order less than `d_i - d_j`. -/
def IsStrictBasis (W : Set (Fin s → Laur D)) (Lc : Matrix (Fin s) (Fin s) (Laur D))
    (dd : Fin s → ℤ) : Prop :=
  latOf (Lc * diagonal fun i => piPow (dd i)) = W ∧ (∀ i j, i < j → Lc i j = 0) ∧
    (∀ i, Lc i i = 1) ∧ ∀ i j, j < i → ∀ t : ℤ, dd i - dd j ≤ t → coeffL (Lc i j) t = 0

end Bases

/-- **Strictly normalized bases**: every lattice in `D((π))^s` has a strictly normalized lower
triangular basis `L° D_0`. -/
def ExistsStrictBasis : Prop :=
  ∀ (D : Type) [DivisionRing D] (s : ℕ) (W : Set (Fin s → Laur D)), IsLattice W →
    ∃ Lc dd, IsStrictBasis W Lc dd

/-- **The least maximizing pair** for the maximum `d` of `vol R - vol V` over feasible pairs: the
least maximizing pair exists, with the conclusions `OptData.LeastPairAt d`. -/
def LeastPairMax : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (r s : ℕ) (F : Type) [Fintype F] (P : OptData k r s F),
    P.HasFull → ∀ d, P.IsMaxValue d → ∃ Vs Rs, P.LeastPairAt d Vs Rs

/-- **Homogeneity of the strictly normalized bases** (last assertion): for either lattice `W` of the
least pair, every entry of its strictly normalized basis factor `L°` is the image under `φ_a` of
an element of `𝔻`, i.e. the value at the letters `π^{a_i} U_i` of a rational expression defined
over `𝔻`. -/
def StrictWeight : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (r s : ℕ) (F : Type) [Fintype F] (P : OptData k r s F)
    (d : ℤ) (Vs Rs : Set (Fin s → Laur (SkewD k r))), P.HasFull → P.IsMaxValue d →
    P.IsLeastMaxPair d Vs Rs → ∀ W, (W = Vs ∨ W = Rs) →
    ∀ Lc dd, IsStrictBasis W Lc dd → ∀ i j, ∃ (e : RatExpr k (Fin r)) (u : SkewD k r),
      e.Eval (constD k r) (letterD k r) u ∧ e.Eval (constL k r) (letterL k r P.a) (Lc i j)

variable {k : Type} [Field k] {r s : ℕ}

/-- A strictly normalized basis whose entries are images under `φ_a` of elements of `𝔻` is a
basis `φ_a(L) D_0` of the normal form. -/
theorem hasNormalBasis_of_strict {a : Fin r → ℤ} {W : Set (Fin s → Laur (SkewD k r))}
    {Lc : Matrix (Fin s) (Fin s) (Laur (SkewD k r))} {dd : Fin s → ℤ}
    (hB : IsStrictBasis W Lc dd)
    (hE : ∀ i j, ∃ (e : RatExpr k (Fin r)) (u : SkewD k r),
      e.Eval (constD k r) (letterD k r) u ∧ e.Eval (constL k r) (letterL k r a) (Lc i j)) :
    HasNormalBasis a W := by
  classical
  choose e u he hu using hE
  refine ⟨fun i j => if i < j then .const 0 else if i = j then .const 1 else e i j,
    fun i j => if i < j then 0 else if i = j then 1 else u i j, Lc, dd, ?_, ?_, ?_, hB.1⟩
  · intro i j
    refine ⟨fun h => by simp [h], fun h => by subst h; simp⟩
  · intro i j
    by_cases h : i < j
    · simpa [h] using RatExpr.Eval.const (c := constD k r) (X := letterD k r) 0
    · by_cases h' : i = j
      · subst h'; simpa using RatExpr.Eval.const (c := constD k r) (X := letterD k r) 1
      · simpa [h, h'] using he i j
  · intro i j
    by_cases h : i < j
    · simpa [h, hB.2.1 i j h] using
        RatExpr.Eval.const (c := constL k r) (X := letterL k r a) 0
    · by_cases h' : i = j
      · subst h'
        simpa [hB.2.2.1 i] using RatExpr.Eval.const (c := constL k r) (X := letterL k r a) 1
      · simpa [h, h'] using hu i j

/-- **The lattice optimizer** (mathematical content, `LatticeOptimizer`) from the optimum formula,
the least maximizing pair, the strictly normalized bases and their homogeneity. -/
theorem latticeOptimizer_of (hO : OptimumFormula) (hL : LeastPairMax)
    (hB : ExistsStrictBasis) (hW : StrictWeight) : LatticeOptimizer := by
  intro k _ _ r s F _ P hP
  obtain ⟨d, hd⟩ := hO k r s F P hP
  obtain ⟨Vs, Rs, hLP⟩ := hL k r s F P hP d hd.1
  have hbasis : ∀ W, (W = Vs ∨ W = Rs) → HasNormalBasis P.a W := by
    intro W hWm
    have hlat : IsLattice W := by
      rcases hWm with rfl | rfl
      exacts [hLP.1.1.1.1, hLP.1.1.1.2.1]
    obtain ⟨Lc, dd, hs⟩ := hB _ s W hlat
    exact hasNormalBasis_of_strict hs (hW k r s F P d Vs Rs hP hd.1 hLP.1 W hWm Lc dd hs)
  exact ⟨d, Vs, Rs, hd.1, hd.2.1, hLP.1, hbasis Vs (Or.inl rfl), hbasis Rs (Or.inr rfl),
    P.sizeOne_of_leastPairAt hLP⟩

end Counting
