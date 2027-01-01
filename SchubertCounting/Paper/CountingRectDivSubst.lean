module

public import SchubertCounting.Paper.CountingFoldedPositions
public import SchubertCounting.SkewFields.RightRank
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Star.Pi
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid

/-! # The rectangular substitution

Construction 7.6. A stretch of length `n` is a sequence `(γ^a, γ^{a+1}, …, γ^{a+n-1})` of
consecutive powers of `γ` (`foldedNodes γ a n`). The collection
`𝒮 = {𝒮_in, 𝒮_out, 𝒮₀, …, 𝒮_{m-1}}` consists of the input stretch `δ_in` of length `bc`, the
output stretch `δ_out` of length `br`, and private stretches `𝒮ᵢ` of arbitrary lengths; its
entries are pairwise distinct (`RectLayout.Distinct`). The polynomial `L_{i,j} ∈ k[x]` is the
Lagrange basis polynomial of degree below `bc + |𝒮ᵢ|` with `L_{i,j}(δ_{in,r}) = δ_{rj}` and
`L_{i,j}|_{𝒮ᵢ} = 0`, and `(Hᵢ)_{rj} = L_{i,j}(δ_{out,r})`.

For a row `z ∈ E^{1×bc}` put `fᵢ = ∑ⱼ zⱼ L_{i,j}` (`rectDivInterp`); then (7.7)
`z Hᵢᵀ = (fᵢ(δ_{out,1}), …, fᵢ(δ_{out,br}))`, and each `Hᵢ` is injective when `bc ≤ br`.
`rectDivStd m bc br` is the choice made before Proposition 7.16: the first `(m+1) br + bc`
positive powers of `γ`, in increasing order of exponent, form the input stretch, the output
stretch and the private stretches `𝒮₀, …, 𝒮_{m-1}`, each of length `br`.
-/

@[expose] public section

namespace Counting

open Matrix Polynomial SkewFields

variable {k E : Type*} [Field k] [DivisionRing E] [Algebra k E]
variable {m : ℕ}

/-- The stretches of Construction 7.6: the input stretch, the output stretch and the private
stretch `𝒮ᵢ` for each `i < m`. -/
inductive RectSlot (m : ℕ) where
  /-- The input stretch `𝒮_in`. -/
  | input
  /-- The output stretch `𝒮_out`. -/
  | output
  /-- The private stretch `𝒮ᵢ`. -/
  | priv (i : Fin m)
  deriving DecidableEq

/-- The stretches of Construction 7.6 as `Option (Option (Fin m))`. -/
def RectSlot.equiv : RectSlot m ≃ Option (Option (Fin m)) where
  toFun
    | .input => none
    | .output => some none
    | .priv i => some (some i)
  invFun
    | none => .input
    | some none => .output
    | some (some i) => .priv i
  left_inv S := by cases S <;> rfl
  right_inv S := by rcases S with _ | _ | _ <;> rfl

/-- There are `m + 2` stretches. -/
instance : Fintype (RectSlot m) := Fintype.ofEquiv _ RectSlot.equiv.symm

/-- The positions of the stretches of Construction 7.6: the lengths `bc` and `br` of the input
and output stretches, the starting exponents, and the starting exponents and lengths of the
private stretches. -/
structure RectLayout (m : ℕ) where
  /-- The length `bc` of the input stretch. -/
  bc : ℕ
  /-- The length `br` of the output stretch. -/
  br : ℕ
  /-- The starting exponent of the input stretch. -/
  inStart : ℕ
  /-- The starting exponent of the output stretch. -/
  outStart : ℕ
  /-- The starting exponents of the private stretches. -/
  privStart : Fin m → ℕ
  /-- The lengths of the private stretches. -/
  privLen : Fin m → ℕ

namespace RectLayout

/-- The starting exponent of each stretch. -/
def start (L : RectLayout m) : RectSlot m → ℕ
  | .input => L.inStart
  | .output => L.outStart
  | .priv i => L.privStart i

/-- The length of each stretch. -/
def len (L : RectLayout m) : RectSlot m → ℕ
  | .input => L.bc
  | .output => L.br
  | .priv i => L.privLen i

/-- The entries of the stretches of `𝒮` are pairwise distinct. -/
def Distinct (L : RectLayout m) (γ : k) : Prop :=
  Function.Injective fun w : (S : RectSlot m) × Fin (L.len S) => γ ^ (L.start w.1 + w.2.val)

/-- Equal entries of distinct stretches lie in the same stretch at the same position. -/
theorem Distinct.eq {L : RectLayout m} {γ : k} (hL : L.Distinct γ) {S T : RectSlot m}
    {u v : ℕ} (hu : u < L.len S) (hv : v < L.len T)
    (he : γ ^ (L.start S + u) = γ ^ (L.start T + v)) : S = T ∧ u = v := by
  have h := @hL ⟨S, ⟨u, hu⟩⟩ ⟨T, ⟨v, hv⟩⟩ he
  obtain ⟨hST, huv⟩ := Sigma.mk.inj_iff.mp h
  subst hST
  exact ⟨rfl, congrArg Fin.val (eq_of_heq huv)⟩

end RectLayout

/-- The input stretch `δ_in = (δ_{in,1}, …, δ_{in,bc})`. -/
def rectDivIn (L : RectLayout m) (γ : k) : Fin L.bc → k := foldedNodes γ L.inStart L.bc

/-- The output stretch `δ_out = (δ_{out,1}, …, δ_{out,br})`. -/
def rectDivOut (L : RectLayout m) (γ : k) : Fin L.br → k := foldedNodes γ L.outStart L.br

/-- The private stretch `𝒮ᵢ`. -/
def rectDivPriv (L : RectLayout m) (γ : k) (i : Fin m) : Fin (L.privLen i) → k :=
  foldedNodes γ (L.privStart i) (L.privLen i)

/-- The `bc + |𝒮ᵢ|` interpolation nodes of `L_{i,j}`: the input stretch followed by `𝒮ᵢ`. -/
def rectDivNodes (L : RectLayout m) (γ : k) (i : Fin m) : Fin (L.bc + L.privLen i) → k :=
  Fin.append (rectDivIn L γ) (rectDivPriv L γ i)

/-- The Lagrange basis polynomial `L_{i,j}` at the nodes of `δ_in` and `𝒮ᵢ`. -/
noncomputable def rectDivLagrange (L : RectLayout m) (γ : k) (i : Fin m) (j : Fin L.bc) : k[X] :=
  Lagrange.basis Finset.univ (rectDivNodes L γ i) (Fin.castAdd (L.privLen i) j)

/-- The matrix `Hᵢ ∈ Mat_{br×bc}(k)` of Construction 7.6, `(Hᵢ)_{rj} = L_{i,j}(δ_{out,r})`. -/
noncomputable def rectDivSubst (L : RectLayout m) (γ : k) (i : Fin m) :
    Matrix (Fin L.br) (Fin L.bc) k :=
  Matrix.of fun r j => (rectDivLagrange L γ i j).eval (rectDivOut L γ r)

/-- The interpolant `fᵢ = ∑ⱼ zⱼ L_{i,j}` of a row `z ∈ E^{1×bc}`, left `E`-linear in `z`. -/
noncomputable def rectDivInterp (L : RectLayout m) (γ : k) (i : Fin m) :
    (Fin L.bc → E) →ₗ[E] E[X] where
  toFun z := ∑ j, z j • (rectDivLagrange L γ i j).map (algebraMap k E)
  map_add' z w := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c z := by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum,
    RingHom.id_apply]

section Nodes

variable {L : RectLayout m} {γ : k}

/-- The interpolation nodes of `L_{i,j}` are pairwise distinct. -/
theorem rectDivNodes_injective (hL : L.Distinct γ) (i : Fin m) :
    Function.Injective (rectDivNodes L γ i) := by
  refine Fin.append_injective_iff.mpr ⟨fun u v he => ?_, fun u v he => ?_, fun u v he => ?_⟩
  · exact Fin.ext (hL.eq (S := .input) (T := .input) u.isLt v.isLt he).2
  · exact Fin.ext (hL.eq (S := .priv i) (T := .priv i) u.isLt v.isLt he).2
  · have h := (hL.eq (S := .input) (T := .priv i) u.isLt v.isLt he).1
    cases h

/-- The private stretch `𝒮ᵢ` and the output stretch together are `|𝒮ᵢ| + br` distinct
points. -/
theorem rectDivPrivOut_injective (hL : L.Distinct γ) (i : Fin m) :
    Function.Injective (Sum.elim (rectDivPriv L γ i) (rectDivOut L γ)) := by
  rintro (u | u) (v | v) he
  · exact congrArg Sum.inl (Fin.ext (hL.eq (S := .priv i) (T := .priv i) u.isLt v.isLt he).2)
  · have h := (hL.eq (S := .priv i) (T := .output) u.isLt v.isLt he).1
    cases h
  · have h := (hL.eq (S := .output) (T := .priv i) u.isLt v.isLt he).1
    cases h
  · exact congrArg Sum.inr (Fin.ext (hL.eq (S := .output) (T := .output) u.isLt v.isLt he).2)

end Nodes

section Lagrange

variable {L : RectLayout m} {γ : k}

private theorem rectDivNodes_injOn (hL : L.Distinct γ) (i : Fin m) :
    Set.InjOn (rectDivNodes L γ i)
      ((Finset.univ : Finset (Fin (L.bc + L.privLen i))) : Set (Fin (L.bc + L.privLen i))) :=
  (rectDivNodes_injective hL i).injOn

/-- `L_{i,j}(δ_{in,r})` is `1` for `r = j` and `0` otherwise. -/
theorem rectDivLagrange_input (hL : L.Distinct γ) (i : Fin m) (j r : Fin L.bc) :
    (rectDivLagrange L γ i j).eval (rectDivIn L γ r) = if r = j then 1 else 0 := by
  have hr : rectDivIn L γ r = rectDivNodes L γ i (Fin.castAdd (L.privLen i) r) := by
    simp [rectDivNodes]
  rw [hr, rectDivLagrange]
  split_ifs with hrj
  · subst hrj
    exact Lagrange.eval_basis_self (rectDivNodes_injOn hL i) (Finset.mem_univ _)
  · exact Lagrange.eval_basis_of_ne (fun he => hrj (Fin.castAdd_injective _ _ he).symm)
      (Finset.mem_univ _)

/-- `L_{i,j}` vanishes on the private stretch `𝒮ᵢ`. -/
theorem rectDivLagrange_private (i : Fin m) (j : Fin L.bc) (r : Fin (L.privLen i)) :
    (rectDivLagrange L γ i j).eval (rectDivPriv L γ i r) = 0 := by
  have hr : rectDivPriv L γ i r = rectDivNodes L γ i (Fin.natAdd L.bc r) := by
    simp [rectDivNodes]
  rw [hr, rectDivLagrange]
  refine Lagrange.eval_basis_of_ne (fun he => ?_) (Finset.mem_univ _)
  have hv := congrArg Fin.val he
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
  omega

/-- `L_{i,j}` has degree below `bc + |𝒮ᵢ|`. -/
theorem rectDivLagrange_degree (hL : L.Distinct γ) (i : Fin m) (j : Fin L.bc) :
    (rectDivLagrange L γ i j).degree < ↑(L.bc + L.privLen i) := by
  rw [rectDivLagrange, Lagrange.degree_basis (rectDivNodes_injOn hL i) (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin]
  have hj := j.isLt
  exact_mod_cast (show L.bc + L.privLen i - 1 < L.bc + L.privLen i by omega)

/-- Uniqueness of `L_{i,j}`: a polynomial of degree below `bc + |𝒮ᵢ|` with the values of
`L_{i,j}` on `δ_in` and `𝒮ᵢ` is `L_{i,j}`. -/
theorem rectDivLagrange_unique (hL : L.Distinct γ) (i : Fin m) (j : Fin L.bc) (f : k[X])
    (hf : f.degree < ↑(L.bc + L.privLen i))
    (hin : ∀ r, f.eval (rectDivIn L γ r) = if r = j then 1 else 0)
    (hpriv : ∀ r, f.eval (rectDivPriv L γ i r) = 0) : f = rectDivLagrange L γ i j := by
  have hcard : ((Finset.univ : Finset (Fin (L.bc + L.privLen i))).card : WithBot ℕ) =
      ↑(L.bc + L.privLen i) := by
    rw [Finset.card_univ, Fintype.card_fin]
  refine Polynomial.eq_of_degrees_lt_of_eval_index_eq _ (rectDivNodes_injOn hL i)
    (hcard ▸ hf) (hcard ▸ rectDivLagrange_degree hL i j) fun q _ => ?_
  refine Fin.addCases (fun r => ?_) (fun r => ?_) q
  · simp only [rectDivNodes, Fin.append_left]
    rw [hin, rectDivLagrange_input hL]
  · simp only [rectDivNodes, Fin.append_right]
    rw [hpriv, rectDivLagrange_private]

/-- The value of the interpolant `fᵢ` at a central point. -/
theorem rectDivInterp_eval (i : Fin m) (z : Fin L.bc → E) (y : k) :
    (rectDivInterp L γ i z).eval (algebraMap k E y) =
      ∑ j, z j * algebraMap k E ((rectDivLagrange L γ i j).eval y) := by
  change (∑ j, z j • (rectDivLagrange L γ i j).map (algebraMap k E)).eval _ = _
  rw [eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eval_smul, smul_eq_mul, eval_map, eval₂_at_apply]

/-- `fᵢ(δ_{in,j}) = zⱼ`. -/
theorem rectDivInterp_input (hL : L.Distinct γ) (i : Fin m) (z : Fin L.bc → E)
    (r : Fin L.bc) : (rectDivInterp L γ i z).eval (algebraMap k E (rectDivIn L γ r)) = z r := by
  simp only [rectDivInterp_eval, rectDivLagrange_input hL, apply_ite (algebraMap k E),
    map_one, map_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]

/-- `fᵢ` vanishes on `𝒮ᵢ`. -/
theorem rectDivInterp_private (i : Fin m) (z : Fin L.bc → E) (r : Fin (L.privLen i)) :
    (rectDivInterp L γ i z).eval (algebraMap k E (rectDivPriv L γ i r)) = 0 := by
  simp [rectDivInterp_eval, rectDivLagrange_private]

/-- `fᵢ` has degree below `bc + |𝒮ᵢ|`. -/
theorem rectDivInterp_mem (hL : L.Distinct γ) (i : Fin m) (z : Fin L.bc → E) :
    rectDivInterp L γ i z ∈ degreeLT E (L.bc + L.privLen i) := by
  change (∑ j, z j • (rectDivLagrange L γ i j).map (algebraMap k E)) ∈ _
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  rw [mem_degreeLT]
  exact (degree_map_le).trans_lt (rectDivLagrange_degree hL i j)

end Lagrange

/-- **(7.7).** For `z ∈ E^{1×bc}`, `z Hᵢᵀ = (fᵢ(δ_{out,1}), …, fᵢ(δ_{out,br}))`. -/
theorem rectDivSubst_eval (L : RectLayout m) (γ : k) (i : Fin m) (z : Fin L.bc → E) :
    z ᵥ* ((rectDivSubst L γ i).map (algebraMap k E))ᵀ =
      fun r => (rectDivInterp L γ i z).eval (algebraMap k E (rectDivOut L γ r)) := by
  funext r
  rw [rectDivInterp_eval]
  simp [Matrix.vecMul, dotProduct, rectDivSubst]

/-- A polynomial of degree below `N` vanishing at `N` distinct central points is zero. -/
theorem rectDiv_poly_eq_zero {ι : Type*} [Fintype ι] {N : ℕ} (x : ι → k)
    (hx : Function.Injective x) (hN : N ≤ Fintype.card ι) (f : E[X])
    (hf : f ∈ degreeLT E N) (h0 : ∀ p, f.eval (algebraMap k E (x p)) = 0) : f = 0 := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin N) ≤ Fintype.card ι by rwa [Fintype.card_fin])
  let y := x ∘ e
  have hy : Function.Injective y := hx.comp e.injective
  let c : Fin N → E := fun n => f.coeff n
  have heval (p : Fin N) : f.eval (algebraMap k E (y p)) =
      ((vandermonde y).map (algebraMap k E) *ᵥ c) p := by
    by_cases hf0 : f = 0
    · simp [hf0, c, Matrix.mulVec, dotProduct]
    have hn : f.natDegree < N := (natDegree_lt_iff_degree_lt hf0).mpr (mem_degreeLT.mp hf)
    rw [eval_eq_sum_range' hn, ← Fin.sum_univ_eq_sum_range]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, vandermonde_apply, c]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← map_pow, Algebra.commutes]
  have hv : (vandermonde y).map (algebraMap k E) *ᵥ c = 0 := by
    funext p
    rw [← heval]
    exact h0 (e p)
  have hV : IsUnit (vandermonde y).det :=
    isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr hy)
  have hmat : (vandermonde y)⁻¹.map (algebraMap k E) * (vandermonde y).map (algebraMap k E) =
      1 := by
    rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ hV,
      Matrix.map_one _ (map_zero _) (map_one _)]
  have hc : c = 0 := by
    have hh := congrArg (fun g => (vandermonde y)⁻¹.map (algebraMap k E) *ᵥ g) hv
    simpa only [Matrix.mulVec_mulVec, hmat, Matrix.one_mulVec, Matrix.mulVec_zero] using hh
  ext n
  by_cases hn : n < N
  · exact congrFun hc ⟨n, hn⟩
  · have hle : (N : WithBot ℕ) ≤ n := by exact_mod_cast not_lt.mp hn
    rw [coeff_zero]
    exact coeff_eq_zero_of_degree_lt ((mem_degreeLT.mp hf).trans_le hle)

/-- Each `Hᵢ` is injective on `E^{bc}` when `bc ≤ br`: if `Hᵢ zᵀ = 0`, then `fᵢ` vanishes on
the `br + |𝒮ᵢ|` distinct points of `𝒮ᵢ` and `𝒮_out` while its degree is below
`bc + |𝒮ᵢ|`. -/
theorem rectDivSubst_injective (L : RectLayout m) (γ : k) (hL : L.Distinct γ)
    (hbc : L.bc ≤ L.br) (i : Fin m) :
    Function.Injective (mulVecRight ((rectDivSubst L γ i).map (algebraMap k E))) := by
  rw [← LinearMap.ker_eq_bot]
  refine LinearMap.ker_eq_bot'.mpr fun z hz => ?_
  have hrow : z ᵥ* ((rectDivSubst L γ i).map (algebraMap k E))ᵀ = 0 := by
    funext r
    have h := congrFun hz r
    simp only [mulVecRight_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Pi.zero_apply] at h
    simp only [Matrix.vecMul, dotProduct, Matrix.transpose_apply, Matrix.map_apply,
      Pi.zero_apply]
    rw [← h]
    exact Finset.sum_congr rfl fun j _ => (Algebra.commutes _ _).symm
  rw [rectDivSubst_eval] at hrow
  have hf : rectDivInterp L γ i z = 0 := by
    refine rectDiv_poly_eq_zero (Sum.elim (rectDivPriv L γ i) (rectDivOut L γ))
      (rectDivPrivOut_injective hL i) (by simp; omega) _ (rectDivInterp_mem hL i z) ?_
    rintro (r | r)
    · exact rectDivInterp_private i z r
    · exact congrFun hrow r
  funext r
  rw [← rectDivInterp_input hL i z r, hf, eval_zero, Pi.zero_apply]

/-- The stretches chosen before Proposition 7.16: the first `(m+1) br + bc` positive powers
of `γ`, in increasing order of exponent, form the input stretch of length `bc`, the output
stretch of length `br` and the private stretches `𝒮₀, …, 𝒮_{m-1}` of length `br`. -/
def rectDivStd (m bc br : ℕ) : RectLayout m where
  bc := bc
  br := br
  inStart := 1
  outStart := 1 + bc
  privStart i := 1 + bc + br + i.val * br
  privLen _ := br

private theorem rectDivStd_slot {m br : ℕ} (i i' : Fin m) (u v : ℕ) (hu : u < br)
    (hv : v < br) (he : i.val * br + u = i'.val * br + v) : i = i' ∧ u = v := by
  have hbr : 0 < br := by omega
  have h1 : (i.val * br + u) / br = i.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hbr, Nat.div_eq_of_lt hu, Nat.zero_add]
  have h2 : (i'.val * br + v) / br = i'.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hbr, Nat.div_eq_of_lt hv, Nat.zero_add]
  have hii : i = i' := Fin.ext (by rw [← h1, he, h2])
  subst hii
  exact ⟨rfl, by omega⟩

/-- The stretches of `rectDivStd` have pairwise distinct entries when the multiplicative order
of `γ` exceeds `(m+1) br + bc`. -/
theorem rectDivStd_distinct {bc br : ℕ} (γ : k) (hγ : (m + 1) * br + bc < orderOf γ) :
    (rectDivStd m bc br).Distinct γ := by
  have hlast (i : Fin m) : i.val * br + br ≤ m * br := by
    have := Nat.mul_le_mul_right br (Nat.succ_le_of_lt i.isLt)
    rw [Nat.succ_mul] at this
    exact this
  have hbound (S : RectSlot m) (u : Fin ((rectDivStd m bc br).len S)) :
      (rectDivStd m bc br).start S + u.val < orderOf γ := by
    have hm : (m + 1) * br = m * br + br := Nat.succ_mul m br
    rcases S with _ | _ | i
    · have := u.isLt
      change 1 + u.val < _
      change u.val < bc at this
      omega
    · have := u.isLt
      change 1 + bc + u.val < _
      change u.val < br at this
      omega
    · have := u.isLt
      have hl := hlast i
      change 1 + bc + br + i.val * br + u.val < _
      change u.val < br at this
      omega
  rintro ⟨S, u⟩ ⟨T, v⟩ he
  have hexp := pow_injOn_Iio_orderOf (hbound S u) (hbound T v) he
  have hu := u.isLt
  have hv := v.isLt
  have key : S = T ∧ u.val = v.val := by
    rcases S with _ | _ | i <;> rcases T with _ | _ | i' <;>
      simp only [RectLayout.start, RectLayout.len, rectDivStd] at hexp hu hv
    · exact ⟨rfl, by omega⟩
    · omega
    · omega
    · omega
    · exact ⟨rfl, by omega⟩
    · omega
    · omega
    · omega
    · obtain ⟨hii, huv⟩ := rectDivStd_slot i i' u.val v.val hu hv (by omega)
      exact ⟨congrArg RectSlot.priv hii, huv⟩
  obtain ⟨hST, huv⟩ := key
  subst hST
  exact Sigma.ext rfl (heq_of_eq (Fin.ext huv))

end Counting
