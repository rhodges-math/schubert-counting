module

public import SchubertCounting.Paper.CountingOptimizerFP

/-!
# Layered acyclic descriptions of matrix products

An entry of a product `M_0 M_1 ⋯ M_{T-1}` of `n × n` matrices, each the identity plus one
labelled entry, is the sum over the paths through `T + 1` layers of `n` vertices of the products
of the labels: the acyclic description `Counting.AcycDesc.layDesc` has a source, the vertices
`(t, x)` numbered `1 + tn + x`, and a sink; its value is the entry
(`Counting.AcycDesc.val_layDesc`). Its size is `O(Tn)`.
-/

@[expose] public section

namespace Counting

namespace AcycDesc

open Matrix

variable {p r : ℕ} [Fact p.Prime]

/-- The vertex `(t, x)` of the layered graph. -/
def layNode (n t x : ℕ) : ℕ := 1 + t * n + x

/-- Distinct vertices of the layered graph have distinct numbers. -/
theorem layNode_inj {n t t' x x' : ℕ} (hx : x < n) (hx' : x' < n)
    (h : layNode n t x = layNode n t' x') : t = t' ∧ x = x' := by
  have hn : 0 < n := by omega
  have e : x + n * t = x' + n * t' := by unfold layNode at h; linarith [mul_comm t n, mul_comm t' n]
  have h1 := congrArg (· / n) e
  have h2 := congrArg (· % n) e
  simp only [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hx',
    zero_add] at h1
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hx'] at h2
  exact ⟨h1, h2⟩

/-- Vertices of earlier layers have smaller numbers. -/
theorem layNode_lt {n t t' x x' : ℕ} (hx : x < n) (h : t < t') :
    layNode n t x < layNode n t' x' := by
  have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt h)
  rw [Nat.succ_mul] at this
  unfold layNode; omega

/-- The constant `1` as a label. -/
theorem labVal_one : labVal (p := p) (r := r) (.inl 1) = 1 := by
  simp [labVal, MonoidAlgebra.one_def]

/-- The layer matrix of a labelled entry `(x, y, λ)`: the identity plus `λ` at `(x, y)`. -/
noncomputable def layerMat (n : ℕ) (e : ℕ × ℕ × (ℕ ⊕ Fin r)) :
    Matrix (Fin n) (Fin n) (NCPoly (ZMod p) r) :=
  Matrix.of fun a b => (if a = b then 1 else 0) + if a.val = e.1 ∧ b.val = e.2.1 then labVal e.2.2
    else 0

/-- The edges of the layers from layer `t`: the identity edges and the labelled edge of each
layer. -/
def layerEdges (n : ℕ) : ℕ → List (ℕ × ℕ × (ℕ ⊕ Fin r)) → List (ℕ × ℕ × (ℕ ⊕ Fin r))
  | _, [] => []
  | t, e :: st => ((List.range n).map fun x => (layNode n t x, layNode n (t + 1) x, .inl 1)) ++
      (layNode n t e.1, layNode n (t + 1) e.2.1, e.2.2) :: layerEdges n (t + 1) st

/-- **The layered description** of the entry `(i, j)` of the product of the layer matrices of
`st`: a source joined to `(0, i)`, the layers, and `(T, j)` joined to the sink. -/
def layDesc (n : ℕ) (st : List (ℕ × ℕ × (ℕ ⊕ Fin r))) (i j : ℕ) : AcycDesc p r where
  V := (st.length + 1) * n + 2
  edges := (0, layNode n 0 i, .inl 1) ::
    (layNode n st.length j, (st.length + 1) * n + 1, .inl 1) :: layerEdges n 0 st

/-- The sum of a list over `List.range n` is the sum over `Finset.range n`. -/
theorem sum_map_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range n).map f).sum = ∑ x ∈ Finset.range n, f x := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]; simp

/-- No edge of the layers from `t₀` leaves a vertex outside them. -/
theorem sum_layerEdges_eq_zero (n V : ℕ) (W : ℕ → NCPoly (ZMod p) r) (v : ℕ) :
    ∀ (st : List (ℕ × ℕ × (ℕ ⊕ Fin r))) (t₀ : ℕ), (∀ e ∈ st, e.1 < n) →
    (∀ t x, t₀ ≤ t → t < t₀ + st.length → x < n → v ≠ layNode n t x) →
    ((layerEdges n t₀ st).map fun e => if e.1 = v ∧ v < e.2.1 ∧ e.2.1 < V then
      labVal e.2.2 * W e.2.1 else 0).sum = 0
  | [], _, _, _ => by simp [layerEdges]
  | e :: st, t₀, hst, hv => by
    rw [layerEdges, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      sum_layerEdges_eq_zero n V W v st (t₀ + 1) (fun e he => hst e (List.mem_cons_of_mem _ he))
        (fun t x h1 h2 hx => hv t x (by omega) (by simp; omega) hx),
      ite_eq_right (fun h => hv t₀ e.1 le_rfl (by simp) (hst e (by simp)) h.1.symm)]
    rw [List.sum_eq_zero]
    · simp
    · intro y hy
      simp only [List.map_map, List.mem_map, Function.comp_apply] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact ite_eq_right fun h => hv t₀ x le_rfl (by simp) (List.mem_range.mp hx) h.1.symm

/-- The edges leaving the vertex `(t₀ + d, x)`: the identity edge and the labelled edge of layer
`t₀ + d` when it starts at `x`. -/
theorem sum_layerEdges_node (n V : ℕ) (W : ℕ → NCPoly (ZMod p) r) (x : ℕ) (hx : x < n) :
    ∀ (st : List (ℕ × ℕ × (ℕ ⊕ Fin r))) (t₀ d : ℕ) (s : ℕ × ℕ × (ℕ ⊕ Fin r)) post,
    (∀ e ∈ st, e.1 < n ∧ e.2.1 < n) → st.drop d = s :: post → 1 + (t₀ + d + 1) * n + n ≤ V →
    ((layerEdges n t₀ st).map fun e => if e.1 = layNode n (t₀ + d) x ∧
      layNode n (t₀ + d) x < e.2.1 ∧ e.2.1 < V then labVal e.2.2 * W e.2.1 else 0).sum =
      W (layNode n (t₀ + d + 1) x) +
        if x = s.1 then labVal s.2.2 * W (layNode n (t₀ + d + 1) s.2.1) else 0
  | [], _, _, _, _, _, h, _ => by simp at h
  | e :: st, t₀, 0, s, post, hst, h, hV => by
    simp only [List.drop_zero, List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [add_zero] at hV ⊢
    have hs := hst e (by simp)
    rw [layerEdges, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      sum_layerEdges_eq_zero n V W _ st (t₀ + 1) (fun e he => (hst e (List.mem_cons_of_mem _ he)).1)
        (fun t y h1 _ hy h => by have := layNode_inj hx hy h; omega), add_zero, List.map_map,
      sum_map_range]
    simp only [Function.comp_apply]
    congr 1
    · rw [Finset.sum_eq_single x]
      · rw [ite_eq_left ⟨rfl, layNode_lt hx (Nat.lt_succ_self _), by unfold layNode; omega⟩,
          labVal_one, one_mul]
      · intro y _ hyx
        exact ite_eq_right fun h => hyx (layNode_inj (Finset.mem_range.mp ‹_›) hx h.1).2
      · intro h; exact absurd (Finset.mem_range.mpr hx) h
    · by_cases hxs : x = e.1
      · subst hxs
        rw [ite_eq_left rfl,
          ite_eq_left ⟨rfl, layNode_lt hx (Nat.lt_succ_self _), by unfold layNode; omega⟩]
      · rw [ite_eq_right hxs, ite_eq_right fun h => hxs (layNode_inj hs.1 hx h.1).2.symm]
  | e :: st, t₀, d + 1, s, post, hst, h, hV => by
    have hs := hst e (by simp)
    rw [layerEdges, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      ite_eq_right fun h => by have := layNode_inj hs.1 hx h.1; omega]
    rw [List.sum_eq_zero (fun y hy => by
      simp only [List.map_map, List.mem_map, Function.comp_apply] at hy
      obtain ⟨y, hy, rfl⟩ := hy
      exact ite_eq_right fun h => by have := layNode_inj (List.mem_range.mp hy) hx h.1; omega)]
    have := sum_layerEdges_node n V W x hx st (t₀ + 1) d s post
      (fun e he => hst e (List.mem_cons_of_mem _ he)) (by simpa using h) (by
        rw [show t₀ + 1 + d + 1 = t₀ + (d + 1) + 1 by ring]; exact hV)
    rw [show t₀ + 1 + d = t₀ + (d + 1) by ring] at this
    rw [this, zero_add, zero_add]

/-- One layer: `(L_s R)_{xj} = R_{xj} + [x = s_1] λ_s R_{s_2 j}`. -/
theorem layerMat_mul_apply {n : ℕ} (s : ℕ × ℕ × (ℕ ⊕ Fin r)) (hs : s.2.1 < n)
    (R : Matrix (Fin n) (Fin n) (NCPoly (ZMod p) r)) (x j : Fin n) :
    (layerMat (p := p) n s * R) x j =
      R x j + if x.val = s.1 then labVal s.2.2 * R ⟨s.2.1, hs⟩ j else 0 := by
  rw [Matrix.mul_apply]
  simp only [layerMat, of_apply, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  congr 1
  by_cases hx : x.val = s.1
  · rw [ite_eq_left hx, Finset.sum_eq_single ⟨s.2.1, hs⟩]
    · rw [ite_eq_left ⟨hx, rfl⟩]
    · intro b _ hb
      exact ite_eq_right fun h => hb (Fin.ext h.2)
    · simp
  · rw [ite_eq_right hx]
    exact Finset.sum_eq_zero fun b _ => ite_eq_right fun h => hx h.1

/-- From the last vertex the only path is the empty one. -/
theorem walk_last (D : AcycDesc p r) (hV : 0 < D.V) (k : ℕ) : D.walk k (D.V - 1) = 1 := by
  cases k with
  | zero => rw [walk, ite_eq_left (by omega)]
  | succ k =>
    rw [walk, ite_eq_left (by omega), List.sum_eq_zero, add_zero]
    intro y hy
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp hy
    exact ite_eq_right (by omega)

variable {n : ℕ} (st : List (ℕ × ℕ × (ℕ ⊕ Fin r))) (hst : ∀ e ∈ st, e.1 < n ∧ e.2.1 < n)
include hst

/-- The paths from `(t, x)` to the sink sum to `(L_t ⋯ L_{T-1})_{xj}`. -/
theorem walk_layDesc (i j : Fin n) :
    ∀ d t (x : Fin n), t + d = st.length → ∀ k, d + 1 ≤ k →
      (layDesc (p := p) n st i j).walk k (layNode n t x) =
        ((st.drop t).map (layerMat n)).prod x j := by
  have hE : (layDesc (p := p) n st i j).edges = (0, layNode n 0 i, .inl 1) ::
      (layNode n st.length j, (st.length + 1) * n + 1, .inl 1) :: layerEdges n 0 st := rfl
  have hV : (layDesc (p := p) n st i j).V = (st.length + 1) * n + 2 := rfl
  have hn : (st.length + 1) * n = st.length * n + n := by ring
  intro d
  induction d with
  | zero =>
    intro t x ht k hk
    obtain rfl : t = st.length := by omega
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hx := x.2
    have hw := walk_last (layDesc (p := p) n st i j) (by rw [hV]; omega) k
    rw [hV, show (st.length + 1) * n + 2 - 1 = (st.length + 1) * n + 1 by omega] at hw
    rw [walk, hE, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, hV,
      sum_layerEdges_eq_zero n ((st.length + 1) * n + 2) ((layDesc (p := p) n st i j).walk k)
        (layNode n st.length x) st 0 (fun e he => (hst e he).1)
        (fun t' y _ h2 hy h => by have := layNode_inj x.2 hy h; omega)]
    dsimp only
    rw [ite_eq_right (by unfold layNode; omega), ite_eq_right (by unfold layNode; omega)]
    rw [List.drop_length, List.map_nil, List.prod_nil, Matrix.one_apply]
    by_cases hxj : x = j
    · subst hxj
      rw [ite_eq_left ⟨rfl, by unfold layNode; omega, by omega⟩, labVal_one, one_mul,
        ite_eq_left rfl, hw]
      simp
    · rw [ite_eq_right fun h => hxj (Fin.ext (layNode_inj j.2 x.2 h.1).2.symm), ite_eq_right hxj]
      simp
  | succ d ih =>
    intro t x ht k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hx := x.2
    have htl : t < st.length := by omega
    have hdrop := List.drop_eq_getElem_cons htl
    have hs := hst _ (List.getElem_mem htl)
    have hT := Nat.mul_le_mul_right n (show t + 1 + 1 ≤ st.length + 1 by omega)
    have hT' : (t + 1 + 1) * n = t * n + n + n := by ring
    have h3 := sum_layerEdges_node n ((st.length + 1) * n + 2)
      ((layDesc (p := p) n st i j).walk k) x x.2 st 0 t _ _ hst hdrop (by
        rw [zero_add]; linarith)
    simp only [zero_add] at h3
    rw [walk, hE, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, hV, h3]
    dsimp only
    rw [ite_eq_right (by unfold layNode; omega), ite_eq_right (by unfold layNode; omega),
      ite_eq_right fun h => by have := layNode_inj j.2 x.2 h.1; omega]
    simp only [zero_add]
    rw [hdrop, List.map_cons, List.prod_cons, layerMat_mul_apply _ hs.2]
    have e1 := ih (t + 1) x (by omega) k (by omega)
    have e2 := ih (t + 1) ⟨_, hs.2⟩ (by omega) k (by omega)
    rw [e1]
    congr 1
    by_cases hxs : x.val = st[t].1
    · rw [ite_eq_left hxs, ite_eq_left hxs, ← e2]
    · rw [ite_eq_right hxs, ite_eq_right hxs]

/-- **The value of the layered description** is the entry of the product of the layer
matrices. -/
theorem val_layDesc (i j : Fin n) :
    (layDesc (p := p) n st i j).val = ((st.map (layerMat n)).prod) i j := by
  have hE : (layDesc (p := p) n st i j).edges = (0, layNode n 0 i, .inl 1) ::
      (layNode n st.length j, (st.length + 1) * n + 1, .inl 1) :: layerEdges n 0 st := rfl
  have hV : (layDesc (p := p) n st i j).V = (st.length + 1) * n + 1 + 1 := rfl
  have hi := i.2
  have hn : (st.length + 1) * n = st.length * n + n := by ring
  have hle : st.length + 1 ≤ (st.length + 1) * n := Nat.le_mul_of_pos_right _ (by omega)
  rw [val, hV, walk, hE, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, hV,
    sum_layerEdges_eq_zero n ((st.length + 1) * n + 1 + 1)
      ((layDesc (p := p) n st i j).walk ((st.length + 1) * n + 1)) 0 st 0
      (fun e he => (hst e he).1) (fun t y _ _ _ h => by unfold layNode at h; omega)]
  dsimp only
  rw [ite_eq_right (show ¬(0 + 1 = (st.length + 1) * n + 1 + 1) by omega),
    ite_eq_right (show ¬(layNode n st.length j = 0 ∧ _) from fun h => by
      unfold layNode at h; omega),
    ite_eq_left (show 0 = 0 ∧ 0 < layNode n 0 i ∧ layNode n 0 i < (st.length + 1) * n + 1 + 1
      from ⟨rfl, by unfold layNode; omega, by unfold layNode; omega⟩), labVal_one, one_mul]
  have := walk_layDesc (p := p) st hst i j st.length 0 i (by simp) ((st.length + 1) * n + 1)
    (by omega)
  rw [List.drop_zero] at this
  rw [this]
  simp

end AcycDesc

end Counting
