module

public import SchubertCounting.Paper.CountingLocalUpper
public import SchubertCounting.Paper.CountingLocalMinors
public import SchubertCounting.Paper.CountingIndependenceDiff
public import SchubertCounting.Paper.CountingIndependenceSetup
public import SchubertCounting.SeriesFields.ValueIndependence

/-!
# Local solutions at a valued target

Every solution of (2.7) at a general target lies in the three charts, and at it the tangent map
`(v₁, v₂) ↦ v₁ - g_* v₂` and its upper analogue are isomorphisms. At a valued target `g` over `𝔽`
with values independent over `ℚ`, the entries of `g` are algebraically independent over `ℂ`
(`algebraicIndependent_of_valVec`), so (4.3) exists (`exists_factor_of_indep`) and the third flag
lies in the chart of `H` (`thirdChart_balanced`). The Euler derivations give tangent points over
every lower variation of `g`, so the tangent map is an isomorphism
(`pairTangentIso_of_linTangent`); its upper analogue follows (`upperTangentIso_of_pair`), and the
chart of `F` covers the tangent intersection (`chartTangentCover`). This is `LocalTangentIso`, the
input of the proof of independence at every solution. The argument does not
depend on the number `m` of variables of `𝔽`: `localTangentIsoAt` is the statement over
`IterPuiseux m` for every `m`.
-/

@[expose] public section

namespace Counting

open Matrix SeriesFields BruhatIntervals BruhatIntervals.TypeA

variable {n : ℕ}

section Scalar

variable {K : Type*} [Field K] {a a' z : Equiv.Perm (Fin n)}

/-- **A point of the three charts with blocks of size `1`**, from scalar data. -/
noncomputable def scalarChartPoint (x y ζ : ℕ → K) (T U τ V b c : Matrix (Fin n) (Fin n) K)
    (hx : ∀ k, IsUnit (x k)) (hy : ∀ k, IsUnit (y k)) (hζ : ∀ k, IsUnit (ζ k))
    (hT : IsLowerTri T) (hb : InUpperBorel b)
    (hpair : T * chartMatrix a' z y = chartMatrix a z x * b)
    (hU : IsUpperUni U) (hτ : IsDiagUnit τ) (hV : IsUpperUni V)
    (hf : T = U * permBlock Fin.revPerm * τ * V) (hc : InUpperBorel c)
    (h3 : chartMatrix a z x = U * chartMatrix a (Fin.revPerm * a') ζ * c) :
    ChartPoint K n 1 a a' z where
  x k := Matrix.scalar (Fin 1) (x k)
  y k := Matrix.scalar (Fin 1) (y k)
  ζ k := Matrix.scalar (Fin 1) (ζ k)
  T := T.map (Matrix.scalar (Fin 1))
  U := U.map (Matrix.scalar (Fin 1))
  τ := τ.map (Matrix.scalar (Fin 1))
  V := V.map (Matrix.scalar (Fin 1))
  b := b.map (Matrix.scalar (Fin 1))
  c := c.map (Matrix.scalar (Fin 1))
  unit_x k := (hx k).map _
  unit_y k := (hy k).map _
  unit_ζ k := (hζ k).map _
  lower := isLowerTri_map_hom _ hT
  borel_b := inUpperBorel_map_hom _ hb
  pair := by
    rw [← chartMatrix_map_hom, ← chartMatrix_map_hom, ← Matrix.map_mul, ← Matrix.map_mul, hpair]
  upper_U := isUpperUni_map_hom _ hU
  diag_τ := isDiagUnit_map_hom _ hτ
  upper_V := isUpperUni_map_hom _ hV
  factor := by
    rw [hf, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, permBlock_map_hom]
  borel_c := inUpperBorel_map_hom _ hc
  third := by
    rw [← chartMatrix_map_hom, ← chartMatrix_map_hom, ← Matrix.map_mul, ← Matrix.map_mul, h3]

end Scalar

/-- The count of the upper analogue of the tangent map:
`ℓ(a) - ℓ(z) + ℓ(a) - ℓ(v) + dim 𝒮⁺ = N` for `a = w₀u`, `a' = w₀v`, `z = w₀w` with
`ℓ(w) = ℓ(u) + ℓ(v)`. -/
theorem paramCount_add_upperAllowed (u v w : Equiv.Perm (Fin n))
    (hbal : (permutationCoxeterSystem n).length w =
      (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
    (hz : (permutationCoxeterSystem n).BruhatLE (Fin.revPerm * w) (Fin.revPerm * u))
    (hva : (permutationCoxeterSystem n).BruhatLE (Fin.revPerm * (Fin.revPerm * v))
      (Fin.revPerm * u)) :
    paramCount (Fin.revPerm * u) (Fin.revPerm * w) +
      paramCount (Fin.revPerm * u) (Fin.revPerm * (Fin.revPerm * v)) +
        Fintype.card (UpperAllowed (Fin.revPerm * u)) = numLower n := by
  rw [paramCount_eq hz, paramCount_eq hva]
  have h1 := hz.length_le
  have h2 := hva.length_le
  have h3 := card_upperAllowed_add (Fin.revPerm * u)
  have hu := length_rev_mul_add u
  have hv := length_rev_mul_add v
  have hv' := length_rev_mul_add (Fin.revPerm * v)
  have hw := length_rev_mul_add w
  omega

/-- **The local solutions at a valued target, over `IterPuiseux m`** (for any number `m` of
variables): for `ℓ(w) = ℓ(u) + ℓ(v)`, `u ≤ w`, `v ≤ w`, every chart solution at a valued target
with independent strictly Monge values in `ℚ^m` lies in the three charts, with `v ≤ w₀u`, and
there the tangent map and its upper analogue are isomorphisms and the chart of `F` covers the
tangent intersection. -/
theorem localTangentIsoAt (m : ℕ) (u v w : Equiv.Perm (Fin n))
    (hbal : (permutationCoxeterSystem n).length w =
      (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
    (hu : (permutationCoxeterSystem n).BruhatLE u w)
    (hv : (permutationCoxeterSystem n).BruhatLE v w) :
    LocalTangentIsoAt m (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w) := by
  intro ω hω _ T hT q hq
  have hz := bruhatLE_rev_mul_iff.2 hu
  have hz' := bruhatLE_rev_mul_iff.2 hv
  have hTl : ∀ r c, r < c → T r c = 0 := hT.1
  have hind : AlgebraicIndependent ℂ fun e : LowerPos n => T e.row e.col := by
    refine IterPuiseux.algebraicIndependent_of_valVec _ _ (fun e => (hT.2 e).1) ?_
    have hfun : (fun e : LowerPos n => IterPuiseux.valVec m (T e.row e.col)) = ω :=
      funext fun e => (hT.2 e).2
    rw [hfun]
    exact hω
  obtain ⟨U, τ, V, hU, hτ, hV, hfac⟩ := exists_factor_of_indep hTl hind
  obtain ⟨hq0, b, hb, e⟩ := hq
  obtain ⟨bi, hbi, -, hbr⟩ := hb.exists_inv
  set dx := paramCount (Fin.revPerm * u) (Fin.revPerm * w)
  have hs : IsPairSolution (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w) T
      (chartMatrix (Fin.revPerm * u) (Fin.revPerm * w) (xPart dx q))
      (chartMatrix (Fin.revPerm * v) (Fin.revPerm * w) (yPart dx q)) := by
    refine ⟨inRichardson_chartMatrix hz (isUnit_xPart hq0), inRichardson_chartMatrix hz'
      (isUnit_yPart hq0), bi, hbi, ?_⟩
    rw [e, Matrix.mul_assoc, hbr, Matrix.mul_one]
  obtain ⟨hva, ζ, hζ, c, hc, hF⟩ :=
    thirdChart_balanced (k := ℂ) u v w hbal hv hTl hind hU hτ hV hfac hs
  refine ⟨hva, ?_⟩
  set p : ChartPoint (IterPuiseux m) n 1 (Fin.revPerm * u) (Fin.revPerm * v)
      (Fin.revPerm * w) :=
    scalarChartPoint (xPart dx q) (yPart dx q) ζ T U τ V b c (isUnit_xPart hq0) (isUnit_yPart hq0)
      (fun k => isUnit_iff_ne_zero.2 (hζ k)) (fun r c' hrc => hTl r c' hrc) hb e hU hτ hV hfac
      hc hF with hp
  have hpair : PairTangentIso p := by
    refine pairTangentIso_of_linTangent p hz (card_allowedPos_add_numParams u v w hbal hz hz')
      fun δT hl => ?_
    obtain ⟨Linv, -, hL⟩ := exists_eulerLogMatrix_inv hω hT
    obtain ⟨cs, hcs⟩ := exists_eq_sum_eulerTarget p hT rfl hL δT hl
    exact ⟨_, hcs ▸ LinTangent.sum Finset.univ cs fun i _ => linTangent_euler p i⟩
  refine ⟨p, rfl, fun j _ => rfl, fun j _ => rfl, hpair, ?_, chartTangentCover p hz⟩
  exact upperTangentIso_of_pair p hpair hz hz' hva (paramCount_add_upperAllowed u v w hbal hz hva)

end Counting
