import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Data.Finset.Powerset

/-!
# Connected unions of connected blocks in a graph quotient

The quotient graph has an edge only when an original graph edge
crosses two blocks. Connectivity of a collection of quotient vertices
therefore lifts to connectivity of the union of their original blocks.
-/

noncomputable section

namespace ReductiveGroups

variable {V I : Type*}
attribute [local instance] Classical.decEq

/-- Quotient adjacency is witnessed by a graph edge crossing
two blocks. The blocks need not be disjoint for this connectivity lemma. -/
def supportQuotientGraph (G : SimpleGraph V) (B : I → Set V) : SimpleGraph I :=
  SimpleGraph.fromRel (fun i j => ∃ u ∈ B i, ∃ v ∈ B j, G.Adj u v)

/-- There exist elements satisfying

```lean
∃ u ∈ B i, ∃ v ∈ B j, G.Adj u v
```
-/
theorem supportQuotientGraph_adj_crossing
    (G : SimpleGraph V) (B : I → Set V) {i j : I}
    (h : (supportQuotientGraph G B).Adj i j) :
    ∃ u ∈ B i, ∃ v ∈ B j, G.Adj u v := by
  rcases ((SimpleGraph.fromRel_adj _ i j).mp h).2 with h | h
  · exact h
  · obtain ⟨v, hv, u, hu, hvu⟩ := h
    exact ⟨u, hu, v, hv, hvu.symm⟩

/-- The union of blocks indexed by a finite set. -/
def supportBlockUnion (B : I → Set V) (S : Finset I) : Set V :=
  ⋃ i ∈ S, B i

/-- The equality is

```lean
supportBlockUnion B {i} = B i
```
-/
@[simp] theorem supportBlockUnion_singleton (B : I → Set V) (i : I) :
    supportBlockUnion B {i} = B i := by
  ext v
  simp [supportBlockUnion]

/-- The equality is

```lean
supportBlockUnion B (insert i S) = B i ∪ supportBlockUnion B S
```
-/
@[simp] theorem supportBlockUnion_insert (B : I → Set V) (S : Finset I) (i : I) :
    supportBlockUnion B (insert i S) = B i ∪ supportBlockUnion B S := by
  ext v
  simp [supportBlockUnion]

end ReductiveGroups
