module

public import SchubertCounting.Paper.CountingIndependenceCore
public import SchubertCounting.Paper.CountingIndependenceSetup
public import SchubertCounting.Paper.CountingFormulaBruhat

/-!
# Independence at every solution

At every solution of (2.7) at a valued target `g` over `𝔽` (values `ω` independent over `ℚ`
and strictly Monge (2.46)), the values of the `N` entries of the list `Q = (y^rev, τ, ζ^rev, x)`
are linearly independent over `ℚ` (`linearIndependent_outBlocks`; compare Theorem 4.5 (ii)); in
particular those of the chart parameters `q = (x, y)` (`paramIndependence`, the interface
`ParamIndependence` used for Theorem 1.5). Indices are zero-based.

The proof uses the Euler derivations. Apply them to `g` and to `Q`; uniqueness of the
tangent lift gives `L_Q = D L_g`, and `L_g` has an integral right inverse
(`exists_isDiff_euler`; for `N` variables `L_g` is a unit). Suppose
`∑ c_j ν Q_j = 0` with rational `c`, and let `φ` be the constant covector `c`. Then
`⟨φ, (∂_s Q) / Q⟩` reduces to `∑ c_j (ν Q_j)_s = 0` for every `s`, so the
relative entries of `D*φ` reduce to zero. For every constant `ψ`, the entries of `D*ψ` are
integral, and the relative coefficients of the target form `R_g` are integral by (2.46); so
`⟨φ, D R_g D* ψ⟩` reduces to zero (`val_btr_targetForm_pos`). By the identity `D R_g D* = 𝒦` this
is `⟨φ, 𝒦 ψ⟩`, a constant, since at blocks of size `1` the form `𝒦` has constant entries; so it
vanishes. As `𝒦` is invertible, `φ = 0`, i.e. `c = 0`. This is the reduction of the identity
`D R_g D* = 𝒦` showing that `D̄` and hence `L̄_Q` are invertible.

The tangent isomorphisms at the local solutions enter through `LocalTangentIso`
(`CountingIndependenceSetup`).

Neither the statement nor the proof depends on the number `m` of variables of `𝔽 =
IterPuiseux m` (values `ω ∈ ℚ^m`): with `m` Euler derivations, `L_g` has an integral right
inverse. `ParamIndependenceAt m`, `paramIndependenceAt` are the forms in `m` variables;
`ParamIndependence`, `paramIndependence` are the case `m = N`.
-/

@[expose] public section

namespace Counting

open SeriesFields SeriesFields.IterPuiseux Matrix BruhatIntervals BruhatIntervals.TypeA

variable {n m : ℕ} {a a' z : Equiv.Perm (Fin n)}

/-- **Independence of the chart parameters at a point**: the values of `q = (x, y)` are
linearly independent over `ℚ` (they are entries of `Q`). -/
theorem linearIndependent_params {ω : LowerPos n → Fin m → ℚ}
    (hω : LinearIndependent ℚ ω) (hM : IsStrictMonge ω)
    {T : Matrix (Fin n) (Fin n) (IterPuiseux m)} (hT : IsValuedTarget ω T)
    {q : Fin (numParams a a' z) → IterPuiseux m}
    (p : ChartPoint (IterPuiseux m) n 1 a a' z)
    (hpT : p.T = T.map (Matrix.scalar (Fin 1)))
    (hpx : ∀ j, j < paramCount a z → p.x j = Matrix.scalar (Fin 1) (xPart (paramCount a z) q j))
    (hpy : ∀ j, j < paramCount a' z →
      p.y j = Matrix.scalar (Fin 1) (yPart (paramCount a z) q j))
    (hpair : PairTangentIso p) (hupper : UpperTangentIso p) (hcover : ChartTangentCover p)
    (hzA : (permutationCoxeterSystem n).BruhatLE z a)
    (hzB : (permutationCoxeterSystem n).BruhatLE z a')
    (hzC : (permutationCoxeterSystem n).BruhatLE (Fin.revPerm * a') a) :
    LinearIndependent ℚ fun i => valVec m (q i) := by
  have h := (linearIndependent_outBlocks hω hM hT p hpT hpair hupper hcover hzA hzB hzC).comp
    paramIdx paramIdx_injective
  simpa only [Function.comp_def, outBlocks_paramIdx p hpx hpy] using h

/-- **Independence of the shear parameters, in `m` variables**: at every chart solution at a
valued target over `IterPuiseux m` with independent strictly Monge values in `ℚ^m`, the values
of the parameters `q = (x, y)` are linearly independent over `ℚ`. -/
def ParamIndependenceAt (m : ℕ) (a a' z : Equiv.Perm (Fin n)) : Prop :=
  ∀ ω : LowerPos n → Fin m → ℚ, LinearIndependent ℚ ω → IsStrictMonge ω →
    ∀ T, IsValuedTarget ω T → ∀ q, ChartSolution a a' z T q →
      LinearIndependent ℚ fun i => IterPuiseux.valVec m (q i)

/-- **Independence of the shear parameters, in `m` variables**: for `z ≤ a`, `z ≤ a'` and the
local solutions over `IterPuiseux m` (`LocalTangentIsoAt`), at every chart solution
at a valued target with independent strictly Monge values the values of `q = (x, y)` are linearly
independent over `ℚ`. -/
theorem paramIndependenceAt (hzA : (permutationCoxeterSystem n).BruhatLE z a)
    (hzB : (permutationCoxeterSystem n).BruhatLE z a') (hloc : LocalTangentIsoAt m a a' z) :
    ParamIndependenceAt m a a' z := by
  intro ω hω hM T hT q hq
  obtain ⟨hzC, p, hpT, hpx, hpy, hpair, hupper, hcover⟩ := hloc ω hω hM T hT q hq
  exact linearIndependent_params hω hM hT p hpT hpx hpy hpair hupper hcover hzA hzB hzC

/-- **Independence of the shear parameters** (the interface `ParamIndependence`): for
`z ≤ a`, `z ≤ a'` and the local solutions (`LocalTangentIso`), at every chart
solution at a valued target with independent strictly Monge values the values of `q = (x, y)` are
linearly independent over `ℚ`. -/
theorem paramIndependence (hzA : (permutationCoxeterSystem n).BruhatLE z a)
    (hzB : (permutationCoxeterSystem n).BruhatLE z a') (hloc : LocalTangentIso a a' z) :
    ParamIndependence a a' z :=
  paramIndependenceAt (m := numLower n) hzA hzB hloc

end Counting
