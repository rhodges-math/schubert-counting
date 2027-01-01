module

public import SchubertCounting.SkewFields.CanonicalRep
public import SchubertCounting.SkewFields.CanonicalSuffix

/-! # Testing a proposed full canonical representation

`SkewFields.canonTest` is the test for proposed data `(p, α, M, β)` of size `n`:
the words `pᵢ` are increasing, prefix closed and of lengths less than `n`; `α M_{pᵢ}` is the
`i`th unit row; the state order holds; the columns `M_s β` span the full space (the
suffix span, computed by `SkewFields.suffixEch`); and `M_ℓ M_{ℓ⁻¹} = 0` for every letter.

`SkewFields.canonTest_sound`: if the test passes, the data are the full canonical
representation of the function `w ↦ α M_w β` they define, and this function vanishes on every
word containing a letter followed by its inverse. By the state order and
induction on length, `α M_w` uses only states `i` with `pᵢ ≼ w`; the unit rows and the full
suffix span identify rows with derivatives; so the unit rows at the `pᵢ` are the first
independent derivatives.

Cost: with `|A|` letters the test uses `O(|A| n⁴ + Σᵢ |pᵢ| n³)` field operations and
`O(n² + |A| n²)` comparisons of words of length at most `n` in the order.
-/

@[expose] public section

namespace SkewFields

open Submodule Matrix Echelon

variable {A K : Type*} [Field K] {n : ℕ}

/-- If a function lies in the span of the members of an independent family satisfying `P`,
its coordinates in the family vanish outside `P`. -/
theorem coord_support_li {g : Fin n → List A → K} (hli : LinearIndependent K g)
    (P : Fin n → Prop) [DecidablePred P] {c : Fin n → K} {x : List A → K}
    (hx : ∀ s, x s = ∑ i, c i * g i s)
    (hspan : x ∈ span K (Set.range fun i : {i // P i} => g i.1)) (i : Fin n) (hi : c i ≠ 0) :
    P i := by
  obtain ⟨d, hd⟩ := (mem_span_range_iff_exists_fun K).1 hspan
  let d' : Fin n → K := fun i => if hP : P i then d ⟨i, hP⟩ else 0
  have hcd : c - d' = 0 := by
    refine Fintype.linearIndependent_iff.1 hli (c - d') ?_ |> funext
    funext s
    have h1 := congrFun hd s
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, sub_mul,
      Finset.sum_sub_distrib, Pi.zero_apply]
    rw [← hx s, ← h1, ← Fintype.sum_subtype_add_sum_subtype P (fun i => d' i * g i s)]
    have e1 : ∀ x : {i // P i}, d' x * g x s = d x * g x s := fun x => by simp [d', x.2]
    have e2 : ∀ x : {i // ¬ P i}, d' x * g x s = 0 := fun x => by simp [d', x.2]
    simp only [e1, e2, Finset.sum_const_zero, add_zero, sub_self]
  by_contra hP
  have := congrFun hcd i
  simp [d', hP, hi] at this

/-- `α M_{w s} β = (α M_w) · (M_s β)`. -/
theorem eval_append (α : Fin n → K) (M : A → Matrix (Fin n) (Fin n) K) (β : Fin n → K)
    (w s : List A) :
    (α ᵥ* ((w ++ s).map M).prod) ⬝ᵥ β = (α ᵥ* (w.map M).prod) ⬝ᵥ ((s.map M).prod *ᵥ β) := by
  rw [List.map_append, List.prod_append, ← vecMul_vecMul, dotProduct_mulVec]

/-- A row orthogonal to every column `M_s β` is orthogonal to the suffix span. -/
theorem dotProduct_eq_zero_of_suffix {M : A → Matrix (Fin n) (Fin n) K} {β : Fin n → K}
    {y : Fin n → K} (hy : ∀ s : List A, y ⬝ᵥ ((s.map M).prod *ᵥ β) = 0) {v : Fin n → K}
    (hv : v ∈ suffixSpace M β) : y ⬝ᵥ v = 0 := by
  let φ : (Fin n → K) →ₗ[K] K :=
    { toFun := fun v => y ⬝ᵥ v
      map_add' := fun u v => dotProduct_add y u v
      map_smul' := fun c v => by simp [dotProduct_smul] }
  have : suffixSpace M β ≤ LinearMap.ker φ := by
    rw [suffixSpace, span_le]
    rintro _ ⟨s, rfl⟩
    exact hy s
  exact this hv

variable [DecidableEq K] [DecidableEq A]

/-- The test for proposed data of a full canonical representation, for the
letters `letters`, the inverse letters `inv` and the order `r` on words. -/
def canonTest (letters : List A) (inv : A → A) (r : List A → List A → Prop) [DecidableRel r]
    (p : Fin n → List A) (α : Fin n → K) (M : A → Matrix (Fin n) (Fin n) K) (β : Fin n → K) :
    Bool :=
  decide (∀ i j : Fin n, i < j → r (p i) (p j)) &&
  decide (∀ i : Fin n, p i ≠ [] → ∃ j, p j = (p i).dropLast) &&
  decide (∀ i : Fin n, (p i).length < n) &&
  decide (∀ i : Fin n, α ᵥ* ((p i).map M).prod = Pi.single i 1) &&
  decide (∀ i : Fin n, α i ≠ 0 → p i = [] ∨ r (p i) []) &&
  letters.all (fun ℓ : A => decide (∀ x : Fin n × Fin n, M ℓ x.1 x.2 = 0 ∨
    p x.2 = p x.1 ++ [ℓ] ∨ r (p x.2) (p x.1 ++ [ℓ]))) &&
  decide (∀ i : Fin n, (reduce (suffixEch letters M β) (Pi.single i 1, ())).1 = 0) &&
  letters.all (fun ℓ : A => decide (∀ i j : Fin n, (M ℓ * M (inv ℓ)) i j = 0))

variable {letters : List A} {inv : A → A} {r : List A → List A → Prop} [DecidableRel r]
  {p : Fin n → List A} {α : Fin n → K} {M : A → Matrix (Fin n) (Fin n) K} {β : Fin n → K}

/-- The test succeeds exactly when its conditions hold: increasing, prefix-closed words of length
less than `n`, unit rows, the state order, a full suffix span and vanishing products `M_ℓ M_{ℓ⁻¹}`.
-/
theorem canonTest_eq_true :
    canonTest letters inv r p α M β = true ↔
      (∀ i j : Fin n, i < j → r (p i) (p j)) ∧
      (∀ i : Fin n, p i ≠ [] → ∃ j, p j = (p i).dropLast) ∧
      (∀ i : Fin n, (p i).length < n) ∧
      (∀ i : Fin n, α ᵥ* ((p i).map M).prod = Pi.single i 1) ∧
      (∀ i : Fin n, α i ≠ 0 → p i = [] ∨ r (p i) []) ∧
      (∀ ℓ ∈ letters, ∀ x : Fin n × Fin n, M ℓ x.1 x.2 = 0 ∨ p x.2 = p x.1 ++ [ℓ] ∨
        r (p x.2) (p x.1 ++ [ℓ])) ∧
      (∀ i : Fin n, (reduce (suffixEch letters M β) (Pi.single i 1, ())).1 = 0) ∧
      (∀ ℓ ∈ letters, ∀ i j : Fin n, (M ℓ * M (inv ℓ)) i j = 0) := by
  simp only [canonTest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc]

/-- Soundness of the test: passing data are the full canonical representation of
the function they define, which vanishes on words with a letter followed by its inverse. -/
theorem canonTest_sound [IsStrictTotalOrder (List A) r] (hl : ∀ ℓ, ℓ ∈ letters)
    (hR : ∀ u v w, r u v → r (u ++ w) (v ++ w))
    (h : canonTest letters inv r p α M β = true) :
    IsFullCanon (fun w => (α ᵥ* (w.map M).prod) ⬝ᵥ β) r p α M β ∧
      ∀ u ℓ v, (α ᵥ* ((u ++ ℓ :: inv ℓ :: v).map M).prod) ⬝ᵥ β = 0 := by
  obtain ⟨h1, -, -, h4, h5, h6, h7, h8⟩ := canonTest_eq_true.1 h
  set F : List A → K := fun w => (α ᵥ* (w.map M).prod) ⬝ᵥ β with hF
  have hcol : ∀ i s, F (p i ++ s) = ((s.map M).prod *ᵥ β) i := by
    intro i s
    simp only [hF, eval_append, h4, single_dotProduct, one_mul]
  have hderiv : ∀ w s, F (w ++ s) = ∑ i, (α ᵥ* (w.map M).prod) i * F (p i ++ s) := by
    intro w s
    calc F (w ++ s) = (α ᵥ* (w.map M).prod) ⬝ᵥ ((s.map M).prod *ᵥ β) := eval_append α M β w s
      _ = ∑ i, (α ᵥ* (w.map M).prod) i * F (p i ++ s) := by simp only [dotProduct, hcol]
  have hle : ∀ {a b c : List A}, (a = b ∨ r a b) → (b = c ∨ r b c) → (a = c ∨ r a c) := by
    rintro a b c (rfl | hab) (rfl | hbc)
    · exact Or.inl rfl
    · exact Or.inr hbc
    · exact Or.inr hab
    · exact Or.inr (_root_.trans hab hbc)
  have hsupp : ∀ w i, (α ᵥ* (w.map M).prod) i ≠ 0 → p i = w ∨ r (p i) w := by
    intro w
    induction w using List.reverseRecOn with
    | nil => intro i hi; simpa using h5 i (by simpa using hi)
    | append_singleton w ℓ ih =>
      intro j hj
      rw [List.map_append, List.prod_append, ← vecMul_vecMul] at hj
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, vecMul,
        dotProduct] at hj
      obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
      rw [mul_ne_zero_iff] at hi
      refine hle ((h6 ℓ (hl ℓ) (i, j)).resolve_left hi.2) ?_
      rcases ih i hi.1 with e | e
      · exact Or.inl (by rw [e])
      · exact Or.inr (hR _ _ _ e)
  have hsuff : suffixSpace M β = ⊤ := by
    rw [eq_top_iff]
    intro v _
    rw [pi_eq_sum_univ v]
    refine sum_mem fun i _ => smul_mem _ _ ?_
    have := (reduce_eq_zero_iff (isEch_suffixEch letters M β) (Pi.single i 1, ())).1 (h7 i)
    rw [spanE_suffixEch hl] at this
    convert this using 1
    funext j; simp [Pi.single_apply, eq_comm]
  have hperp : ∀ y : Fin n → K, (∀ s : List A, y ⬝ᵥ ((s.map M).prod *ᵥ β) = 0) → y = 0 := by
    intro y hy
    funext i
    have := dotProduct_eq_zero_of_suffix hy (v := Pi.single i 1) (hsuff ▸ mem_top)
    simpa using this
  have hli : LinearIndependent K (fun i (s : List A) => F (p i ++ s)) := by
    refine Fintype.linearIndependent_iff.2 fun g hg => ?_
    have := hperp g fun s => by
      have := congrFun hg s
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hcol, Pi.zero_apply] at this
      rw [dotProduct]; exact this
    exact fun i => congrFun this i
  have hfun : ∀ w, (fun s => F (w ++ s)) =
      ∑ i, (α ᵥ* (w.map M).prod) i • fun s => F (p i ++ s) := by
    intro w; funext s
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hderiv w s]
  have hlt_of : ∀ i j, r (p j) (p i) → j < i := by
    intro i j hji
    by_contra hc
    rcases lt_or_eq_of_le (not_lt.1 hc) with hc | rfl
    · exact asymm_of r hji (h1 i j hc)
    · exact irrefl_of r _ hji
  have hrange : Set.range p = canonSet F r := by
    ext q
    constructor
    · rintro ⟨i, rfl⟩
      rw [mem_canonSet]
      intro hmem
      have hsp : (fun s => F (p i ++ s)) ∈
          span K (Set.range fun j : {j // j < i} => fun s => F (p j.1 ++ s)) := by
        refine (span_le.2 ?_) hmem
        rintro _ ⟨q, hq, rfl⟩
        show (fun s => F (q ++ s)) ∈ _
        rw [hfun q]
        refine sum_mem fun j _ => ?_
        by_cases hz : (α ᵥ* (q.map M).prod) j = 0
        · rw [hz, zero_smul]; exact zero_mem _
        · refine smul_mem _ _ (subset_span ⟨⟨j, hlt_of i j ?_⟩, rfl⟩)
          rcases hsupp q j hz with e | e
          · exact e ▸ hq
          · exact _root_.trans e hq
      have := coord_support_li hli (fun j => j < i) (c := Pi.single i 1)
        (fun s => by simp [Pi.single_apply]) hsp i (by simp)
      exact lt_irrefl _ this
    · intro hq
      by_contra hnot
      apply hq
      rw [hfun q]
      refine sum_mem fun j _ => ?_
      by_cases hz : (α ᵥ* (q.map M).prod) j = 0
      · rw [hz, zero_smul]; exact zero_mem _
      · refine smul_mem _ _ (subset_span ⟨p j, ?_, rfl⟩)
        rcases hsupp q j hz with e | e
        · exact absurd ⟨j, e⟩ hnot
        · exact e
  refine ⟨⟨h1, hrange, ?_, ?_, ?_⟩, ?_⟩
  · intro s
    simpa using hderiv [] s
  · intro ℓ i s
    have := hderiv (p i ++ [ℓ]) s
    rw [List.append_assoc, List.singleton_append] at this
    rw [this, List.map_append, List.prod_append, ← vecMul_vecMul, h4]
    simp
  · intro j
    have := hcol j []
    simp only [List.append_nil, List.map_nil, List.prod_nil, one_mulVec] at this
    exact this.symm
  · intro u ℓ v
    rw [eval_append]
    simp only [List.map_cons, List.prod_cons, ← mul_assoc]
    have hz : M ℓ * M (inv ℓ) = 0 := by
      ext i j; exact h8 ℓ (hl ℓ) i j
    simp [hz]

end SkewFields
