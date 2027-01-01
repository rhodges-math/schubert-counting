module

public import SchubertCounting.Paper.CountingRankParamSpec

/-!
# Choosing the point of specialization (the common domain with parameters)

Let `k ≅ 𝕜(Y)` be the field of rational functions in finitely many commuting parameters over a
finite field `𝕜`. For finitely many invertible affine pencils over `𝔻_k` there are a finite
extension `K'` of `𝕜` and a point `y₀ ∈ K'^σ` at which all coefficients of the pencils are
defined and the specialized pencils are invertible over `𝔻_{K'}` (`Counting.exists_spec_point`).

As in the remark, the point avoids the poles of the input coefficients and the zeros of the
finitely many leading coefficients inverted in the series computation of the inverses
(`Counting.exists_serSub_eval`); `Counting.exists_point_mem` supplies it.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix MvPolynomial

variable {𝕜 σ : Type} [Field 𝕜] {k : Type} [Field k]
  (e : k ≃+* FractionRing (MvPolynomial σ 𝕜)) {K' : Type} [Field K'] [Algebra 𝕜 K']
  (y₀ : σ → K')

/-- The elements of `k` defined at `y₀`, through `k ≅ 𝕜(Y)`. -/
noncomputable def specComap : Subring k := (specSub 𝕜 y₀).comap e.toRingHom

/-- Evaluation at `y₀` on `specComap e y₀`. -/
noncomputable def specComp : specComap e y₀ →+* K' :=
  (specHom 𝕜 y₀).comp ((e.toRingHom.comp (Subring.subtype _)).codRestrict _ fun x => x.2)

/-- **The specialization point.** Finitely many invertible affine pencils over `𝔻_k`,
`k ≅ 𝕜(Y)`, specialize at some point `y₀` over a finite extension `K'` of `𝕜` to invertible
pencils over `𝔻_{K'}`. -/
theorem exists_spec_point [Finite 𝕜] [Finite σ] {r : ℕ} {κ : Type} [Fintype κ] {m : κ → ℕ}
    (B : (t : κ) → Option (Fin r) → Matrix (Fin (m t)) (Fin (m t)) k)
    (hB : ∀ t, IsUnit (evalPencil (B t) (letterD k r))) :
    ∃ (K' : Type) (_ : Field K') (_ : Fintype K') (_ : Algebra 𝕜 K') (y₀ : σ → K')
      (hO : ∀ t j x y, B t j x y ∈ specComap e y₀),
      ∀ t, IsUnit (evalPencil (specPencil _ (specComp e y₀) (B t) (hO t)) (letterD K' r)) := by
  classical
  set cs := (rationalClosure k (Fin r) 0).subtype
  let Q' : (t : κ) → Matrix (Fin (m t)) (Fin (m t)) (SkewD k r) := fun t => ↑(hB t).unit⁻¹
  have hQ1 : ∀ t, evalPencil (B t) (letterD k r) * Q' t = 1 := fun t => (hB t).mul_val_inv
  have hQ2 : ∀ t, Q' t * evalPencil (B t) (letterD k r) = 1 := fun t => (hB t).val_inv_mul
  let I := Σ t, Fin (m t) × Fin (m t)
  choose ex hex using fun p : I => exists_eval_skewD (Q' p.1 p.2.1 p.2.2)
  have hexS : ∀ p : I, (ex p).Eval (algebraMap k (SeriesField k (Fin r) 0)) (SeriesField.U 0)
      (cs (Q' p.1 p.2.1 p.2.2)) := fun p => (hex p).map cs
  choose T hT using fun p : I => exists_serSub_eval (hexS p)
  let J := Σ t, Option (Fin r) × Fin (m t) × Fin (m t)
  let L : List k := ((Finset.univ : Finset I).toList.flatMap fun p => T p ++ ratConsts (ex p)) ++
    (Finset.univ : Finset J).toList.map fun q => B q.1 q.2.1 q.2.2.1 q.2.2.2
  obtain ⟨K', _, _, _, y₀, hy⟩ := exists_point_mem (L.map e)
  have hL : ∀ z ∈ L, z ∈ specComap e y₀ := fun z hz =>
    Subring.mem_comap.mpr (hy _ (List.mem_map_of_mem hz))
  have hO : ∀ t j x y, B t j x y ∈ specComap e y₀ := fun t j x y =>
    hL _ (List.mem_append_right _ (List.mem_map.mpr ⟨⟨t, j, x, y⟩, Finset.mem_toList.mpr
      (Finset.mem_univ _), rfl⟩))
  have hp : ∀ p : I, ∀ z ∈ T p ++ ratConsts (ex p), z ∈ specComap e y₀ := fun p z hz =>
    hL _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨p, Finset.mem_toList.mpr
      (Finset.mem_univ _), hz⟩))
  refine ⟨K', inferInstance, inferInstance, inferInstance, y₀, hO, fun t => ?_⟩
  refine isUnit_specPencil _ (specComp e y₀) (hO t) (hQ1 t) (hQ2 t) fun x y => ?_
  obtain ⟨hx, -⟩ := hT ⟨t, x, y⟩ (specComap e y₀)
    (fun z hz => hp ⟨t, x, y⟩ z (List.mem_append_left _ hz))
    (fun κ hκ => single_mem_serSub 1 (hp ⟨t, x, y⟩ κ (List.mem_append_right _ hκ)))
    (fun i => single_mem_serSub _ (Subring.one_mem _))
  exact hx

end Counting
