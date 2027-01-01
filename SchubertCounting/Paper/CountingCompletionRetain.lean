module

public import SchubertCounting.SkewFields.Hankel

/-!
# The retention rule

Fix a primary value `ρ` on words, additive under concatenation, a cutoff `δ`, a function `f` on
words with values in a field `k`, a strict total order `≺` on words preserved by common right
extension and refining `ρ`, and a space `V` of functions on words closed under derivatives. At a
prefix `p` the prescribed row is `s ↦ f(p s)` on `D_p = {s | ρ(s) < δ - ρ(p)}`; here it is extended
by zero outside `D_p` (`Counting.cutBelow`).

* `Counting.IsRetained`: in increasing order `≺`, retain `p` if its prescribed row is independent
  of `V` and the earlier retained rows after restriction to `D_p`. The rule is defined by
  well-founded recursion on the prefixes with nonzero derivative, which are well ordered for a
  series with a full canonical representation; `Counting.isRetained_iff` is the defining
  equivalence (the rule is well defined).
* `Counting.cutBelow_deriv_mem`: every earlier row lies, on `D_x`, in the span of `V` and the
  earlier retained rows (discarded rows are replaced by their defining combinations).
* `Counting.isRetained_of_append`: the retained set is prefix closed.
-/

@[expose] public section

namespace Counting

open SkewFields

variable {A k : Type*} [Field k]

section Cut

variable (ρ : List A → ℤ)

/-- The restriction of a function on words to the words `s` with `ρ(s) < c`, extended by zero:
the restriction to the domain `D_p` when `c = δ - ρ(p)`. -/
def cutBelow (c : ℤ) : (List A → k) →ₗ[k] (List A → k) where
  toFun h s := if ρ s < c then h s else 0
  map_add' h h' := by
    funext s
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' x h := by
    funext s
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

/-- The value of the restriction to `ρ < c` at a word. -/
theorem cutBelow_apply (c : ℤ) (h : List A → k) (s : List A) :
    cutBelow ρ c h s = if ρ s < c then h s else 0 := rfl

/-- Restricting to a smaller domain after a larger one. -/
theorem cutBelow_cutBelow {c c' : ℤ} (hc : c ≤ c') (h : List A → k) :
    cutBelow ρ c (cutBelow ρ c' h) = cutBelow ρ c h := by
  funext s
  simp only [cutBelow_apply]
  split_ifs with h1 h2
  · rfl
  · exact absurd (lt_of_lt_of_le h1 hc) h2
  · rfl

/-- The derivative by a letter, `h ↦ (s ↦ h(ℓ s))`. -/
def letterDeriv (ℓ : A) : (List A → k) →ₗ[k] (List A → k) where
  toFun h s := h (ℓ :: s)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The value of the derivative by a letter at a word. -/
theorem letterDeriv_apply (ℓ : A) (h : List A → k) (s : List A) :
    letterDeriv ℓ h s = h (ℓ :: s) := rfl

/-- The derivative by `ℓ` of the derivative of `f` at `p` is the derivative of `f` at `p ℓ`. -/
theorem letterDeriv_wordDeriv (ℓ : A) (f : List A → k) (p : List A) :
    letterDeriv ℓ (wordDeriv f p) = wordDeriv f (p ++ [ℓ]) := by
  funext s
  simp [letterDeriv_apply, wordDeriv_apply]

/-- Reading `ℓ s` for `ρ(s) < c - ρ(ℓ)` only uses the values on `ρ < c`. -/
theorem cutBelow_letterDeriv_cutBelow (hρ : ∀ u v, ρ (u ++ v) = ρ u + ρ v) (ℓ : A) (c : ℤ)
    (h : List A → k) :
    cutBelow ρ (c - ρ [ℓ]) (letterDeriv ℓ (cutBelow ρ c h)) =
      cutBelow ρ (c - ρ [ℓ]) (letterDeriv ℓ h) := by
  funext s
  simp only [cutBelow_apply, letterDeriv_apply]
  have e : ρ (ℓ :: s) = ρ [ℓ] + ρ s := hρ [ℓ] s
  split_ifs with h1 h2
  · rfl
  · exact absurd (by omega) h2
  · rfl

end Cut

variable (ρ : List A → ℤ) (r : List A → List A → Prop) (δ : ℤ) (f : List A → k)
  (V : Submodule k (List A → k))

/-- The span of `V` and the derivatives of `f` at the words of `S`. -/
def priorSpan (S : Set (List A)) : Submodule k (List A → k) :=
  V ⊔ Submodule.span k (wordDeriv f '' S)

variable {f V} in
/-- The span of `V` and the derivatives at `S` is monotone in `S`. -/
theorem priorSpan_mono {S T : Set (List A)} (h : S ⊆ T) : priorSpan f V S ≤ priorSpan f V T :=
  sup_le_sup_left (Submodule.span_mono (Set.image_mono h)) _

/-- **The retention rule.** In increasing order `≺`, a prefix `p` is retained if
its prescribed row (restricted to `D_p`) is not in the span of `V` and of the earlier retained rows,
restricted to `D_p`. Defined by well-founded recursion on the prefixes with nonzero derivative. -/
noncomputable def IsRetained (hwf : WellFounded fun q p => (fun s => f (q ++ s)) ≠ 0 ∧ r q p) :
    List A → Prop :=
  hwf.fix fun p IH => cutBelow ρ (δ - ρ p) (wordDeriv f p) ∉
    (priorSpan f V {q | ∃ h : (fun s => f (q ++ s)) ≠ 0 ∧ r q p, IH q h}).map
      (cutBelow ρ (δ - ρ p))

variable {ρ r δ f V}
variable (hwf : WellFounded fun q p => (fun s => f (q ++ s)) ≠ 0 ∧ r q p)

/-- The unfolding of the retention rule at a prefix `p`. -/
theorem isRetained_eq (p : List A) : IsRetained ρ r δ f V hwf p =
    (cutBelow ρ (δ - ρ p) (wordDeriv f p) ∉
      (priorSpan f V {q | ∃ _h : (fun s => f (q ++ s)) ≠ 0 ∧ r q p,
        IsRetained ρ r δ f V hwf q}).map (cutBelow ρ (δ - ρ p))) :=
  WellFounded.fix_eq _ _ _

/-- A retained prefix has a nonzero derivative. -/
theorem wordDeriv_ne_zero_of_isRetained {p : List A} (hp : IsRetained ρ r δ f V hwf p) :
    (fun s => f (p ++ s)) ≠ 0 := by
  intro h0
  rw [isRetained_eq] at hp
  refine hp ?_
  have : wordDeriv f p = 0 := h0
  rw [this, map_zero]
  exact Submodule.zero_mem _

/-- **The rule is well defined**: `p` is retained exactly when its prescribed row
is independent of `V` and the earlier retained rows after restriction to `D_p`. -/
theorem isRetained_iff (p : List A) : IsRetained ρ r δ f V hwf p ↔
    cutBelow ρ (δ - ρ p) (wordDeriv f p) ∉
      (priorSpan f V {q | r q p ∧ IsRetained ρ r δ f V hwf q}).map (cutBelow ρ (δ - ρ p)) := by
  rw [isRetained_eq]
  have : {q | ∃ _h : (fun s => f (q ++ s)) ≠ 0 ∧ r q p, IsRetained ρ r δ f V hwf q} =
      {q | r q p ∧ IsRetained ρ r δ f V hwf q} := by
    ext q
    exact ⟨fun ⟨h, hq⟩ => ⟨h.2, hq⟩,
      fun ⟨h, hq⟩ => ⟨⟨wordDeriv_ne_zero_of_isRetained hwf hq, h⟩, hq⟩⟩
  rw [this]

variable [IsTrans (List A) r]

/-- Every earlier row lies, on `D_x`, in the span of `V` and of the retained rows earlier than
`x`: a discarded row is replaced by its defining combination, valid on `D_q ⊇ D_x`. -/
theorem cutBelow_deriv_mem (hmono : ∀ u v, r u v → ρ u ≤ ρ v) {q x : List A} (hqx : r q x) :
    cutBelow ρ (δ - ρ x) (wordDeriv f q) ∈
      (priorSpan f V {q' | r q' x ∧ IsRetained ρ r δ f V hwf q'}).map (cutBelow ρ (δ - ρ x)) := by
  by_cases hq : IsRetained ρ r δ f V hwf q
  · exact Submodule.mem_map_of_mem
      (Submodule.mem_sup_right (Submodule.subset_span ⟨q, ⟨hqx, hq⟩, rfl⟩))
  · rw [isRetained_iff, not_not] at hq
    obtain ⟨e, he, hee⟩ := Submodule.mem_map.1 hq
    have hc : δ - ρ x ≤ δ - ρ q := by have := hmono q x hqx; omega
    have hST : {q' | r q' q ∧ IsRetained ρ r δ f V hwf q'} ⊆
        {q' | r q' x ∧ IsRetained ρ r δ f V hwf q'} :=
      fun q' hq' => ⟨_root_.trans hq'.1 hqx, hq'.2⟩
    refine ⟨e, priorSpan_mono hST he, ?_⟩
    calc cutBelow ρ (δ - ρ x) e = cutBelow ρ (δ - ρ x) (cutBelow ρ (δ - ρ q) e) :=
          (cutBelow_cutBelow ρ hc e).symm
      _ = cutBelow ρ (δ - ρ x) (wordDeriv f q) := by
          rw [hee, cutBelow_cutBelow ρ hc]

/-- The span of `V` and all earlier rows agrees on `D_x` with the span of `V` and the earlier
retained rows. -/
theorem map_priorSpan_le (hmono : ∀ u v, r u v → ρ u ≤ ρ v) (x : List A) :
    (priorSpan f V {q | r q x}).map (cutBelow ρ (δ - ρ x)) ≤
      (priorSpan f V {q | r q x ∧ IsRetained ρ r δ f V hwf q}).map (cutBelow ρ (δ - ρ x)) := by
  rw [Submodule.map_le_iff_le_comap]
  refine sup_le (fun v hv => Submodule.mem_map_of_mem (Submodule.mem_sup_left hv)) ?_
  rw [Submodule.span_le]
  rintro _ ⟨q, hq, rfl⟩
  exact cutBelow_deriv_mem hwf hmono hq

/-- **A discarded prefix has no retained child**. -/
theorem isRetained_of_append_singleton (hR : ∀ u v w, r u v → r (u ++ w) (v ++ w))
    (hρ : ∀ u v, ρ (u ++ v) = ρ u + ρ v) (hmono : ∀ u v, r u v → ρ u ≤ ρ v)
    (hV : ∀ v ∈ V, ∀ ℓ, (fun s => v (ℓ :: s)) ∈ V) {p : List A} {ℓ : A}
    (h : IsRetained ρ r δ f V hwf (p ++ [ℓ])) : IsRetained ρ r δ f V hwf p := by
  by_contra hp
  rw [isRetained_iff, not_not] at hp
  rw [isRetained_iff] at h
  refine h (map_priorSpan_le hwf hmono _ ?_)
  obtain ⟨e, he, hee⟩ := Submodule.mem_map.1 hp
  have hc : δ - ρ (p ++ [ℓ]) = δ - ρ p - ρ [ℓ] := by rw [hρ]; ring
  refine ⟨letterDeriv ℓ e, ?_, ?_⟩
  · have hle : priorSpan f V {q | r q p ∧ IsRetained ρ r δ f V hwf q} ≤
        (priorSpan f V {q | r q (p ++ [ℓ])}).comap (letterDeriv ℓ) := by
      refine sup_le (fun v hv => Submodule.mem_sup_left (hV v hv ℓ)) ?_
      rw [Submodule.span_le]
      rintro _ ⟨q, hq, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, letterDeriv_wordDeriv]
      exact Submodule.mem_sup_right (Submodule.subset_span ⟨q ++ [ℓ], hR _ _ _ hq.1, rfl⟩)
    exact hle he
  · rw [hc, ← cutBelow_letterDeriv_cutBelow ρ hρ, hee, cutBelow_letterDeriv_cutBelow ρ hρ,
      letterDeriv_wordDeriv]

/-- **The retained set is prefix closed**. -/
theorem isRetained_of_append (hR : ∀ u v w, r u v → r (u ++ w) (v ++ w))
    (hρ : ∀ u v, ρ (u ++ v) = ρ u + ρ v) (hmono : ∀ u v, r u v → ρ u ≤ ρ v)
    (hV : ∀ v ∈ V, ∀ ℓ, (fun s => v (ℓ :: s)) ∈ V) (p q : List A)
    (h : IsRetained ρ r δ f V hwf (p ++ q)) : IsRetained ρ r δ f V hwf p := by
  induction q using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton q ℓ ih =>
    rw [← List.append_assoc] at h
    exact ih (isRetained_of_append_singleton hwf hR hρ hmono hV h)

end Counting
