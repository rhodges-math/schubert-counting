module

public import SchubertCounting.Paper.CountingGaussTransferChart
public import SchubertCounting.Paper.CountingChartsInverseRead
public import Mathlib.RingTheory.Nilpotent.Basic

/-! # The incidence map over a unital algebra (§2.3)

Fix a field `K`, a unital associative `K`-algebra `𝔄` and the permutation `z = w₀w`. The
positions `I_w` are the lower triangular positions `(i, j)` with `z⁻¹(i) ≤ z⁻¹(j)`, the type
`AllowedPos z`; the lower triangular positions form the type `LowerPos n`, ordered
lexicographically. Tuples indexed by these two types are the spaces `𝔄^M` and `𝔄^N`. A family
`I : ι → LowerPos n` of positions gives the coordinate projection `π_I`; a set of positions listed
in lexicographic order is the case of an order embedding.

* `lowerSpace K 𝔄 n`: the `K`-space `𝔟⁻(𝔄)` of lower triangular matrices in `Mat_n(𝔄)`.
* `prW K 𝔄 z`: the coordinate projection `pr_w` (Definition 2.11).
* `incMap K 𝔄 z L_F L_G`: **the incidence map** `ι_{L_F,L_G}(S) = L_F S L_G⁻¹` on `im(pr_w)`
  (Definition 2.11), with `L_G⁻¹` the inverse in the ring `Mat_n(𝔄)`.
* `lex`, `lexOn I`: the isomorphism `lex : 𝔟⁻(𝔄) → 𝔄^N` and `lex_I = π_I ∘ lex`.
* `incA`, `incAOn I`: the map `Inc^𝔄 : 𝔄^M → 𝔄^N` induced by `ι` (`incA_lexOn`) and
  `Inc^𝔄_I = π_I ∘ Inc^𝔄`.
* `incMap_entry`: **(2.14)**.
* `incMap_injective`, `incAOn_allowed_bijective`: **Lemma 2.13 (i)**.
* `existsUnique_lexOn`: **Lemma 2.13 (ii)**.
-/

@[expose] public section

namespace Counting.IncMap

open Matrix Incidence

noncomputable section

variable {n : ℕ}

section Inverse

variable {R : Type*} [Ring R]

/-- A lower unitriangular matrix over a ring is a unit. -/
theorem isUnit_lowerUni {L : Matrix (Fin n) (Fin n) R} (hL : IsLowerUni L) : IsUnit L := by
  obtain ⟨Y, -, h1, h2⟩ := hL.exists_lowerUni_inv
  exact ⟨⟨L, Y, h2, h1⟩, rfl⟩

/-- The inverse of a lower unitriangular matrix over a ring is lower unitriangular. -/
theorem lowerUni_ringInverse {L : Matrix (Fin n) (Fin n) R} (hL : IsLowerUni L) :
    IsLowerUni (Ring.inverse L) := by
  obtain ⟨Y, hY, h1, h2⟩ := hL.exists_lowerUni_inv
  have h : Ring.inverse L = Y := by
    rw [show L = ((⟨L, Y, h2, h1⟩ : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R)
      from rfl, Ring.inverse_unit]
    rfl
  rwa [h]

/-- A supported matrix has the given entry at each allowed position. -/
theorem supportedMatrix_apply_allowed {z : Equiv.Perm (Fin n)} (s : AllowedPos z → R)
    (f : AllowedPos z) : supportedMatrix s f.1.row f.1.col = s f := by
  rw [supportedMatrix, Finset.sum_eq_single f]
  · simp
  · intro g _ hg
    rw [ite_eq_right_iff]
    exact fun h => absurd (Subtype.ext (LowerPos.ext h.1 h.2)) hg
  · simp

end Inverse

variable (K 𝔄 : Type*) [Field K] [Ring 𝔄] [Algebra K 𝔄]

/-- **The space `𝔟⁻(𝔄)`** of lower triangular matrices in `Mat_n(𝔄)` (Definition 2.11). -/
def lowerSpace (n : ℕ) : Submodule K (Matrix (Fin n) (Fin n) 𝔄) where
  carrier := {S | ∀ i j : Fin n, i < j → S i j = 0}
  add_mem' {S T} hS hT := by
    intro i j h
    rw [Matrix.add_apply, hS i j h, hT i j h, add_zero]
  zero_mem' := by
    intro i j _
    rfl
  smul_mem' c S hS := by
    intro i j h
    rw [Matrix.smul_apply, hS i j h, smul_zero]

/-- **The coordinate projection `pr_w`** of Definition 2.11: it keeps the entries at the positions
`(i, j)` with `z⁻¹(i) ≤ z⁻¹(j)` and replaces the other entries by zero. -/
def prW (z : Equiv.Perm (Fin n)) : lowerSpace K 𝔄 n →ₗ[K] lowerSpace K 𝔄 n where
  toFun S := ⟨fun i j => if z.symm i ≤ z.symm j then S.1 i j else 0, by
    intro i j h
    change (if z.symm i ≤ z.symm j then S.1 i j else 0) = 0
    split_ifs
    · exact S.2 i j h
    · rfl⟩
  map_add' S T := by
    refine Subtype.ext (Matrix.ext fun i j => ?_)
    show (if z.symm i ≤ z.symm j then (S.1 + T.1) i j else 0) =
      (if z.symm i ≤ z.symm j then S.1 i j else 0) + (if z.symm i ≤ z.symm j then T.1 i j else 0)
    split_ifs <;> simp
  map_smul' c S := by
    refine Subtype.ext (Matrix.ext fun i j => ?_)
    show (if z.symm i ≤ z.symm j then (c • S.1) i j else 0) =
      c • (if z.symm i ≤ z.symm j then S.1 i j else 0)
    split_ifs <;> simp

variable {K 𝔄}

/-- The entries of `pr_w(S)`. -/
theorem prW_apply (z : Equiv.Perm (Fin n)) (S : lowerSpace K 𝔄 n) (i j : Fin n) :
    (prW K 𝔄 z S).1 i j = if z.symm i ≤ z.symm j then S.1 i j else 0 := rfl

/-- A matrix in `im(pr_w)` vanishes outside the positions `I_w`. -/
theorem range_prW_apply {z : Equiv.Perm (Fin n)} (S : LinearMap.range (prW K 𝔄 z))
    {i j : Fin n} (h : ¬ z.symm i ≤ z.symm j) : S.1.1 i j = 0 := by
  obtain ⟨S₀, hS₀⟩ := S.2
  rw [← hS₀, prW_apply]
  simp [h]

/-- The matrix with free entries `s` at the positions `I_w`, an element of `im(pr_w)`. -/
def supported {z : Equiv.Perm (Fin n)} (s : AllowedPos z → 𝔄) :
    LinearMap.range (prW K 𝔄 z) :=
  ⟨⟨supportedMatrix s, fun _ _ h => supportedMatrix_lower s h⟩, by
    refine ⟨⟨supportedMatrix s, fun _ _ h => supportedMatrix_lower s h⟩,
      Subtype.ext (Matrix.ext fun i j => ?_)⟩
    rw [prW_apply]
    split_ifs with h
    · rfl
    · have h' := supportedMatrix_perm_upper s (not_le.mp h)
      simp only [Equiv.apply_symm_apply] at h'
      exact h'.symm⟩

variable (K 𝔄)

/-- **`lex : 𝔟⁻(𝔄) → 𝔄^N`**, the lower triangular entries in lexicographic order. -/
def lex : lowerSpace K 𝔄 n →ₗ[K] (LowerPos n → 𝔄) where
  toFun g e := g.1 e.row e.col
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **`lex_I = π_I ∘ lex`** for a family `I` of lower triangular positions. -/
def lexOn {ι : Type*} (I : ι → LowerPos n) : lowerSpace K 𝔄 n →ₗ[K] (ι → 𝔄) :=
  LinearMap.funLeft K 𝔄 I ∘ₗ lex K 𝔄

/-- **The incidence map** `ι_{L_F,L_G}(S) = L_F S L_G⁻¹` of Definition 2.11 on `im(pr_w)`, for
lower unitriangular `L_F, L_G ∈ Mat_n(𝔄)`; `L_G⁻¹` is the inverse in the ring `Mat_n(𝔄)`. -/
def incMap (z : Equiv.Perm (Fin n)) (LF LG : Matrix (Fin n) (Fin n) 𝔄) (hF : IsLowerUni LF)
    (hG : IsLowerUni LG) : LinearMap.range (prW K 𝔄 z) →ₗ[K] lowerSpace K 𝔄 n where
  toFun S := ⟨LF * S.1.1 * Ring.inverse LG,
    lower_mul (lower_mul hF.1 S.1.2) (lowerUni_ringInverse hG).1⟩
  map_add' S T := Subtype.ext (by
    change LF * (S.1.1 + T.1.1) * _ = LF * S.1.1 * _ + LF * T.1.1 * _
    rw [Matrix.mul_add, Matrix.add_mul])
  map_smul' c S := Subtype.ext (by
    change LF * (c • S.1.1) * _ = c • (LF * S.1.1 * _)
    rw [Matrix.mul_smul, Matrix.smul_mul])

/-- **The map `Inc^𝔄 : 𝔄^M → 𝔄^N`** of §2.3: `s ↦ lex(L_F S L_G⁻¹)` for the matrix
`S ∈ im(pr_w)` with free entries `s`. -/
def incA (z : Equiv.Perm (Fin n)) (LF LG : Matrix (Fin n) (Fin n) 𝔄) :
    (AllowedPos z → 𝔄) →ₗ[K] (LowerPos n → 𝔄) where
  toFun s e := (LF * supportedMatrix s * Ring.inverse LG) e.row e.col
  map_add' s t := by
    funext e
    simp only [Pi.add_apply, mul_supportedMatrix_mul_apply, ← Finset.sum_add_distrib, mul_add,
      add_mul]
  map_smul' c s := by
    funext e
    simp only [Pi.smul_apply, RingHom.id_apply, mul_supportedMatrix_mul_apply, Finset.smul_sum,
      mul_smul_comm, smul_mul_assoc]

/-- **`Inc^𝔄_I = π_I ∘ Inc^𝔄`** for a family `I` of lower triangular positions. -/
def incAOn (z : Equiv.Perm (Fin n)) (LF LG : Matrix (Fin n) (Fin n) 𝔄) {ι : Type*}
    (I : ι → LowerPos n) : (AllowedPos z → 𝔄) →ₗ[K] (ι → 𝔄) :=
  LinearMap.funLeft K 𝔄 I ∘ₗ incA K 𝔄 z LF LG

variable {K 𝔄} {z : Equiv.Perm (Fin n)} {LF LG : Matrix (Fin n) (Fin n) 𝔄}

/-- The entries of `Inc^𝔄 s`, with the multiplication order retained. -/
theorem incA_apply (s : AllowedPos z → 𝔄) (e : LowerPos n) :
    incA K 𝔄 z LF LG s e =
      ∑ f : AllowedPos z, LF e.row f.1.row * s f * Ring.inverse LG f.1.col e.col :=
  mul_supportedMatrix_mul_apply _ _ _ _ _

variable (z) in
/-- The positions `I_w`, as lower triangular positions. -/
def posW : AllowedPos z → LowerPos n := fun f => f.1

/-- `lex` is injective. -/
theorem lex_injective : Function.Injective (lex K 𝔄 (n := n)) := by
  intro g h hgh
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  rcases lt_or_ge i j with hij | hji
  · rw [g.2 i j hij, h.2 i j hij]
  · exact congrFun hgh (LowerPos.mk i j hji)

/-- `lex_{I_w}` of the matrix with free entries `s` is `s`. -/
theorem lexOn_supported (s : AllowedPos z → 𝔄) :
    lexOn K 𝔄 (posW z) (supported (K := K) s).1 = s :=
  funext fun f => supportedMatrix_apply_allowed s f

/-- Every matrix of `im(pr_w)` is the matrix with free entries `lex_{I_w}(S)`. -/
theorem supported_lexOn (S : LinearMap.range (prW K 𝔄 z)) :
    supported (lexOn K 𝔄 (posW z) S.1) = S := by
  refine Subtype.ext (Subtype.ext (Matrix.ext fun i j => ?_))
  change supportedMatrix (fun f : AllowedPos z => S.1.1 f.1.row f.1.col) i j = S.1.1 i j
  rcases lt_or_ge i j with hij | hji
  · rw [supportedMatrix_lower _ hij, S.1.2 i j hij]
  by_cases hz : z.symm i ≤ z.symm j
  · exact supportedMatrix_apply_allowed (fun f : AllowedPos z => S.1.1 f.1.row f.1.col)
      ⟨LowerPos.mk i j hji, hz⟩
  · have h := supportedMatrix_perm_upper (fun f : AllowedPos z => S.1.1 f.1.row f.1.col)
      (not_le.mp hz)
    simp only [Equiv.apply_symm_apply] at h
    rw [h, range_prW_apply S hz]

/-- `ι` induces `Inc^𝔄`: `Inc^𝔄(lex_{I_w}(S)) = lex(ι(S))` for `S ∈ im(pr_w)`. -/
theorem incA_lexOn (hF : IsLowerUni LF) (hG : IsLowerUni LG)
    (S : LinearMap.range (prW K 𝔄 z)) :
    incA K 𝔄 z LF LG (lexOn K 𝔄 (posW z) S.1) = lex K 𝔄 (incMap K 𝔄 z LF LG hF hG S) := by
  conv_rhs => rw [← supported_lexOn S]
  rfl

/-- **(2.14).** The entries of `ι(S) = L_F S L_G⁻¹` for lower unitriangular `L_F, L_G`:
`ι(S)_{ij} = ∑_{j ≤ b ≤ a ≤ i} (L_F)_{ia} S_{ab} (L_G⁻¹)_{bj}`. -/
theorem incMap_entry (hF : IsLowerUni LF) (hG : IsLowerUni LG)
    (S : LinearMap.range (prW K 𝔄 z)) (i j : Fin n) :
    (incMap K 𝔄 z LF LG hF hG S).1 i j = ∑ a : Fin n, ∑ b : Fin n,
      if j ≤ b ∧ b ≤ a ∧ a ≤ i then LF i a * S.1.1 a b * Ring.inverse LG b j else 0 := by
  change (LF * S.1.1 * Ring.inverse LG) i j = _
  have hY := lowerUni_ringInverse hG
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs with h
  · rfl
  · simp only [not_and_or, not_le] at h
    rcases h with h | h | h
    · rw [hY.1 b j h, mul_zero]
    · rw [S.1.2 a b h, mul_zero, zero_mul]
    · rw [hF.1 i a h, zero_mul, zero_mul]

/-- **Lemma 2.13 (i)**, first part: the incidence map is injective. -/
theorem incMap_injective (hF : IsLowerUni LF) (hG : IsLowerUni LG) :
    Function.Injective (incMap K 𝔄 z LF LG hF hG) := by
  intro S T h
  have h' : LF * S.1.1 * Ring.inverse LG = LF * T.1.1 * Ring.inverse LG :=
    congrArg Subtype.val h
  have hu := isUnit_lowerUni (lowerUni_ringInverse hG)
  exact Subtype.ext (Subtype.ext ((isUnit_lowerUni hF).mul_left_cancel
    (hu.mul_right_cancel h')))

/-- For lower unitriangular `L_F` and `Y`, the coefficient `(L_F)_{e,f} x Y_{f,e}` vanishes for
allowed positions `f ≠ e` with `f` at least as far from the diagonal as `e`. -/
theorem sandwich_eq_zero_of_depth (hF : IsLowerUni LF) {Y : Matrix (Fin n) (Fin n) 𝔄}
    (hY : IsLowerUni Y) {e f : AllowedPos z} (hef : f ≠ e) (h : depth e ≤ depth f) (x : 𝔄) :
    LF e.1.row f.1.row * x * Y f.1.col e.1.col = 0 := by
  by_cases hr : e.1.row < f.1.row
  · rw [hF.1 _ _ hr, zero_mul, zero_mul]
  by_cases hc : f.1.col < e.1.col
  · rw [hY.1 _ _ hc, mul_zero]
  exfalso
  apply hef
  have he := e.1.col_le_row
  have hf := f.1.col_le_row
  simp only [depth, Fin.lt_def, Fin.le_def] at h hr hc he hf
  exact Subtype.ext (LowerPos.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

/-- **Lemma 2.13 (i)**, second part: `Inc^𝔄_{I_w}` is an isomorphism. Every summand of
`(Inc^𝔄_{I_w} s)_{(i,j)}` other than `s_{(i,j)}` involves an entry closer to the diagonal, so
`Inc^𝔄_{I_w} - 1` is nilpotent. -/
theorem incAOn_allowed_bijective (hF : IsLowerUni LF) (hG : IsLowerUni LG) :
    Function.Bijective (incAOn K 𝔄 z LF LG (posW z)) := by
  let Y := Ring.inverse LG
  have hY : IsLowerUni Y := lowerUni_ringInverse hG
  let A : Module.End K (AllowedPos z → 𝔄) := incAOn K 𝔄 z LF LG (posW z)
  have hA (s : AllowedPos z → 𝔄) (e : AllowedPos z) :
      A s e = ∑ f : AllowedPos z, LF e.1.row f.1.row * s f * Y f.1.col e.1.col :=
    incA_apply (K := K) s e.1
  have hpow : ∀ (k : ℕ) (s : AllowedPos z → 𝔄) (e : AllowedPos z), depth e < k →
      ((A - 1) ^ k) s e = 0 := by
    intro k
    induction k with
    | zero => intro s e h; omega
    | succ k ih =>
      intro s e he
      rw [pow_succ', mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self,
        Pi.sub_apply, hA, sub_eq_zero, Finset.sum_eq_single e]
      · rw [hF.2, hY.2, one_mul, mul_one]
      · intro f _ hf
        by_cases hd : depth e ≤ depth f
        · exact sandwich_eq_zero_of_depth hF hY hf hd _
        · rw [ih s f (by omega), mul_zero, zero_mul]
      · simp
  have hnil : IsNilpotent (A - 1) := ⟨n, LinearMap.ext fun s => funext fun e =>
    hpow n s e (by have := e.1.row.isLt; simp only [depth]; omega)⟩
  have hu : IsUnit A := by simpa using hnil.isUnit_one_add
  exact (Module.End.isUnit_iff A).mp hu

/-- `lex_I(ι(S)) = Inc^𝔄_I(lex_{I_w}(S))`. -/
theorem lexOn_incMap (hF : IsLowerUni LF) (hG : IsLowerUni LG) {ι : Type*}
    (I : ι → LowerPos n) (S : LinearMap.range (prW K 𝔄 z)) :
    lexOn K 𝔄 I (incMap K 𝔄 z LF LG hF hG S) =
      incAOn K 𝔄 z LF LG I (lexOn K 𝔄 (posW z) S.1) := by
  rw [incAOn, LinearMap.comp_apply, incA_lexOn hF hG]
  rfl

/-- **Lemma 2.13 (ii).** If `Inc^𝔄_I` is an isomorphism, then for every `t ∈ 𝔄^M` there is a
unique `g ∈ im(ι)` with `lex_I(g) = t`. -/
theorem existsUnique_lexOn (hF : IsLowerUni LF) (hG : IsLowerUni LG)
    (I : AllowedPos z → LowerPos n)
    (hI : Function.Bijective (incAOn K 𝔄 z LF LG I)) (t : AllowedPos z → 𝔄) :
    ∃! g : lowerSpace K 𝔄 n, g ∈ LinearMap.range (incMap K 𝔄 z LF LG hF hG) ∧
      lexOn K 𝔄 I g = t := by
  obtain ⟨s, hs⟩ := hI.2 t
  refine ⟨incMap K 𝔄 z LF LG hF hG (supported s), ⟨⟨_, rfl⟩, ?_⟩, ?_⟩
  · rw [lexOn_incMap hF hG, lexOn_supported, hs]
  · rintro g ⟨⟨S, rfl⟩, hg⟩
    have h1 : lexOn K 𝔄 (posW z) S.1 = s := hI.1 (by rw [← lexOn_incMap hF hG, hg, hs])
    rw [← supported_lexOn S, h1]

end

end Counting.IncMap
