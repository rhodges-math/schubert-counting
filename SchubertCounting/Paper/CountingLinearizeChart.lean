module

public import SchubertCounting.Paper.CountingLinearizeLemma
public import SchubertCounting.Paper.CountingPerturbCompareShear
public import SchubertCounting.Paper.CountingIncidenceSchedule

/-! # The ordered factorizations of a chart

By Construction 2.26 and (2.25), the shear product `X(q)` of the chart for `(a, z)` with `z ≤ a`
is an ordered factorization (6.1): the product, in order, of the shears `Id + qᵢ E_{cᵢ pᵢ}` at
the positions `chartPairs a z`, with `cᵢ > pᵢ`.

* `chartFac`: the positions of the factors, indexed by the parameters.
* `chartFac_lt`: each position lies below the diagonal.
* `facProd_chartFac`: the ordered product is `X(q)`.
* `coeffs_map`: the pencil of `Lin(Σ)` has integer entries, so it is compatible with every ring
  homomorphism.
-/

@[expose] public section

namespace Counting.Linearize

open Matrix Incidence BruhatIntervals BruhatIntervals.TypeA

variable {n : ℕ}

/-- The positions of `shearPairs` are those of the recorded steps, in reverse order. -/
theorem shearPairs_eq_invSteps (σ : Equiv.Perm (Fin n)) (word : List (Fin (n - 1)))
    (choices : List Bool) :
    shearPairs σ word choices =
      ((invSteps σ word choices).map fun st => (st.1, st.2.1)).reverse := by
  induction word generalizing σ choices with
  | nil => simp [shearPairs, invSteps]
  | cons i word ih =>
    cases choices with
    | nil => simp [shearPairs, invSteps]
    | cons c choices =>
      cases c with
      | true => simp only [shearPairs, invSteps]; exact ih _ _
      | false =>
        simp only [shearPairs, invSteps, List.map_append, List.map_map, List.reverse_append,
          List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append]
        rw [ih]
        rfl

/-- The positions of the shears of a chart lie below the diagonal. -/
theorem chartPairs_lt {a z : Equiv.Perm (Fin n)}
    (hz : (permutationCoxeterSystem n).BruhatLE z a) : ∀ p ∈ chartPairs a z, p.2 < p.1 := by
  intro p hp
  rw [chartPairs, shearPairs_eq_invSteps, List.mem_reverse, List.mem_map] at hp
  obtain ⟨st, hst, rfl⟩ := hp
  exact Incidence.chartSteps_lt hz st hst

/-- **The positions `(cᵢ, pᵢ)` of the factors** of the ordered factorization of `X(q)`. -/
def chartFac (a z : Equiv.Perm (Fin n)) (i : Fin (paramCount a z)) : Fin n × Fin n :=
  (chartPairs a z)[i.val]'(by rw [length_chartPairs]; exact i.2)

/-- Each factor of the chart is at a position below the diagonal. -/
theorem chartFac_lt {a z : Equiv.Perm (Fin n)} (hz : (permutationCoxeterSystem n).BruhatLE z a)
    (i : Fin (paramCount a z)) : (chartFac a z i).2 < (chartFac a z i).1 :=
  chartPairs_lt hz _ (List.getElem_mem _)

/-- **`X(q)` is the ordered product (6.1)** of the shears at `chartFac`. -/
theorem facProd_chartFac {Q : Type*} [Ring Q] (a z : Equiv.Perm (Fin n)) (q : ℕ → Q) :
    facProd (chartFac a z) (fun i => q i) = shearX a z q := by
  rw [shearX_eq_shearProd, shearProd, facProd, List.ofFn_congr (length_chartPairs a z).symm]
  rfl

variable {mF mG : ℕ} {z : Equiv.Perm (Fin n)}

/-- The signs of the variables are compatible with ring homomorphisms. -/
theorem map_letterSign {R S : Type*} [Ring R] [Ring S] (φ : R →+* S) (l : Fin mF ⊕ Fin mG) :
    φ (letterSign R l) = letterSign S l := by
  rcases l with i | j
  · exact map_one φ
  · exact (map_neg φ 1).trans (congrArg _ (map_one φ))

/-- **The pencil of `Lin(Σ)` is defined over `ℤ`**: it is compatible with ring
homomorphisms. -/
theorem coeffs_map {R S : Type*} [Ring R] [Ring S] (φ : R →+* S) (I : AllowedPos z → LowerPos n)
    (U : List (Upd n mF mG)) (l : Option (Fin mF ⊕ Fin mG)) :
    (coeffs R I U l).map φ = coeffs S I U l := by
  ext e u
  rcases l with _ | l <;> rcases e with (f | k) | p <;>
    simp only [Matrix.map_apply, coeffs, coeffEntry, apply_ite φ, map_one, map_zero, map_sub,
      map_letterSign]

end Counting.Linearize
