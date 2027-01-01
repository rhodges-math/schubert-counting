module

public import SchubertCounting.Paper.CountingCompletionRetain
public import SchubertCounting.SkewFields.CanonicalGreedy

/-!
# The completion rule

Let `b₁, …, b_m` be an ordered basis of the old space `V` and let `R` be the set of retained
prefixes of the retention rule. To express the row of a prefix `q`, use its own state if `q` was
retained. Otherwise, on `D_q`, list the old basis first and then the retained rows strictly earlier
than `q`, in order (`Counting.itemList`), and use the first independent subsequence after
restriction to `D_q` (`SkewFields.firstIndep`), assigning zero coefficients to all discarded rows.

* `Counting.linearIndepOn_firstIndep`: the first independent subsequence is linearly
  independent, so **the expression is unique** (`Counting.coeff_firstIndep_unique`); it exists
  for every prefix that is not retained (`Counting.exists_expr`).
* `Counting.newVal`: the values `N_p(s)` of the new states, read along the suffix `s`: the state
  `p` has terminal output `f(p)` if specified and zero otherwise, and its transition on `ℓ` is the
  expression at `p ℓ`; entering an old function applies it to the remaining suffix.
* `Counting.completionVal`: the start uses the expression at `ε`.
* `Counting.newVal_eq`, `Counting.completionVal_eq`: by induction on suffix length, each new state
  agrees with its prescribed row throughout its domain, and the start agrees with `f` on all words
  of primary value below `δ`.
-/

@[expose] public section

namespace Counting

open SkewFields

section Select

variable {K W α : Type*} [Field K] [AddCommGroup W] [Module K W] (g : α → W)

/-- The first independent members are linearly independent, and their span meets `V` only in
zero. -/
theorem linearIndepOn_firstIndep (V : Submodule K W) (xs : List α) :
    LinearIndepOn K g {x | x ∈ firstIndep g V xs} ∧
      Disjoint V (Submodule.span K (g '' {x | x ∈ firstIndep g V xs})) := by
  induction xs generalizing V with
  | nil => simp [firstIndep]
  | cons x xs ih =>
    rw [firstIndep]
    split_ifs with h
    · exact ih V
    · obtain ⟨h1, h2⟩ := ih (V ⊔ K ∙ g x)
      have hx0 : g x ≠ 0 := fun h0 => h (h0 ▸ V.zero_mem)
      have hxS : g x ∉ Submodule.span K (g '' {y | y ∈ firstIndep g (V ⊔ K ∙ g x) xs}) :=
        fun hm => hx0 ((Submodule.disjoint_def.1 h2) _
          (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)) hm)
      have hxnot : x ∉ {y | y ∈ firstIndep g (V ⊔ K ∙ g x) xs} :=
        fun hm => hxS (Submodule.subset_span ⟨x, hm, rfl⟩)
      rw [setOf_mem_cons]
      refine ⟨(linearIndepOn_insert hxnot).2 ⟨h1, hxS⟩, ?_⟩
      rw [Set.image_insert_eq, Submodule.span_insert]
      exact Disjoint.disjoint_sup_right_of_disjoint_sup_left
        ((Submodule.disjoint_span_singleton' hx0).2 h) h2

/-- A vector in the span of a list has coefficients supported on the first independent members. -/
theorem exists_coeff_firstIndep (xs : List α) {v : W}
    (hv : v ∈ Submodule.span K (g '' {x | x ∈ xs})) :
    ∃ c : α →₀ K, c ∈ Finsupp.supported K K {x | x ∈ firstIndep g (⊥ : Submodule K W) xs} ∧
      Finsupp.linearCombination K g c = v := by
  have := sup_span_firstIndep g (⊥ : Submodule K W) xs
  rw [bot_sup_eq, bot_sup_eq] at this
  rw [← this] at hv
  obtain ⟨c, hc, e⟩ := (Finsupp.mem_span_image_iff_linearCombination K).1 hv
  exact ⟨c, hc, e⟩

/-- Coefficients supported on the first independent members are unique. -/
theorem coeff_firstIndep_unique (xs : List α) {c c' : α →₀ K}
    (hc : c ∈ Finsupp.supported K K {x | x ∈ firstIndep g (⊥ : Submodule K W) xs})
    (hc' : c' ∈ Finsupp.supported K K {x | x ∈ firstIndep g (⊥ : Submodule K W) xs})
    (h : Finsupp.linearCombination K g c = Finsupp.linearCombination K g c') : c = c' :=
  sub_eq_zero.1 (linearIndepOn_iff.1 (linearIndepOn_firstIndep g (⊥ : Submodule K W) xs).1 _
    (Submodule.sub_mem _ hc hc') (by rw [map_sub, h, sub_self]))

end Select

variable {A k : Type*} [Field k] (ρ : List A → ℤ) (r : List A → List A → Prop) (δ : ℤ)
  (f : List A → k) {m : ℕ} (b : Fin m → List A → k)

/-- The row of an item: an old basis function `bᵢ`, or the derivative of `f` at a prefix. -/
def itemRow : Fin m ⊕ List A → List A → k :=
  Sum.elim b fun p => wordDeriv f p

open Classical in
/-- The items available at `q`: the old basis first, then the retained prefixes of the list `ps`
(in order) strictly earlier than `q`. -/
noncomputable def itemList (m : ℕ) (ps : List (List A)) (q : List A) :
    List (Fin m ⊕ List A) :=
  (List.finRange m).map Sum.inl ++ (ps.filter fun p => decide (r p q)).map Sum.inr

/-- The selected items at `q`: the first independent subsequence after restriction to `D_q`. -/
noncomputable def selected (ps : List (List A)) (q : List A) : List (Fin m ⊕ List A) :=
  firstIndep (fun x => cutBelow ρ (δ - ρ q) (itemRow f b x))
    (⊥ : Submodule k (List A → k)) (itemList r m ps q)

/-- `c` is **the expression of the row at `q`**: supported on the selected items, with
`cut_q(∂_q f) = ∑ₓ cₓ cut_q(rowₓ)`. -/
def IsExpr (ps : List (List A)) (q : List A) (c : Fin m ⊕ List A →₀ k) : Prop :=
  c ∈ Finsupp.supported k k {x | x ∈ selected ρ r δ f b ps q} ∧
    Finsupp.linearCombination k (fun x => cutBelow ρ (δ - ρ q) (itemRow f b x)) c =
      cutBelow ρ (δ - ρ q) (wordDeriv f q)

variable {ρ r δ f b}

/-- The expression exists when the row at `q` lies, on `D_q`, in the span of the old basis and
the earlier listed rows. -/
theorem exists_expr {ps : List (List A)} {q : List A}
    (hq : cutBelow ρ (δ - ρ q) (wordDeriv f q) ∈
      (Submodule.span k (Set.range b) ⊔
        Submodule.span k (wordDeriv f '' {p | p ∈ ps ∧ r p q})).map (cutBelow ρ (δ - ρ q))) :
    ∃ c, IsExpr ρ r δ f b ps q c := by
  classical
  refine (exists_coeff_firstIndep _ _ ?_).imp fun c hc => hc
  rw [← Submodule.span_union, Submodule.map_span] at hq
  refine Submodule.span_mono ?_ hq
  rintro _ ⟨v, hv, rfl⟩
  rcases hv with ⟨i, rfl⟩ | ⟨p, ⟨hp, hpq⟩, rfl⟩
  · exact ⟨Sum.inl i, by simp [itemList], rfl⟩
  · exact ⟨Sum.inr p, by simp [itemList, hp, hpq], rfl⟩

variable (ρ δ f b)

open Classical in
/-- **The new states.** `newVal R coef p s` is the value of the new state `p` on the suffix `s`:
on `ε` the terminal output `f(p)` if `ρ(p) < δ` and zero otherwise; on `ℓ s` the expression at
`p ℓ` read at `s` (the state `p ℓ` itself if retained; otherwise old functions applied to `s` and
new states read at `s`). -/
noncomputable def newVal (R : List A → Prop) (coef : List A → Fin m ⊕ List A →₀ k) :
    List A → List A → k
  | p, [] => if ρ p < δ then f p else 0
  | p, ℓ :: s => if R (p ++ [ℓ]) then newVal R coef (p ++ [ℓ]) s else
      (coef (p ++ [ℓ])).sum fun x c =>
        c * Sum.elim (fun i => b i s) (fun p' => newVal R coef p' s) x

open Classical in
/-- The expression at `q` read at `s`, for given values `N` of the new states. -/
noncomputable def exprAt (R : List A → Prop) (coef : List A → Fin m ⊕ List A →₀ k)
    (N : List A → List A → k) (q s : List A) : k :=
  if R q then N q s else
    (coef q).sum fun x c => c * Sum.elim (fun i => b i s) (fun p' => N p' s) x

/-- **The completion** before the reduction filter: the start is the expression at `ε`. -/
noncomputable def completionVal (R : List A → Prop) (coef : List A → Fin m ⊕ List A →₀ k)
    (w : List A) : k :=
  exprAt b R coef (newVal ρ δ f b R coef) [] w

variable {ρ δ f b}

/-- The value of a new state on the empty suffix. -/
theorem newVal_nil (R : List A → Prop) (coef : List A → Fin m ⊕ List A →₀ k) (p : List A) :
    newVal ρ δ f b R coef p [] = if ρ p < δ then f p else 0 := by
  rw [newVal]

/-- The value of a new state `p` on `ℓ s` is the expression at `p ℓ` read at `s`. -/
theorem newVal_cons (R : List A → Prop) (coef : List A → Fin m ⊕ List A →₀ k) (p : List A)
    (ℓ : A) (s : List A) :
    newVal ρ δ f b R coef p (ℓ :: s) = exprAt b R coef (newVal ρ δ f b R coef) (p ++ [ℓ]) s := by
  rw [newVal, exprAt]

variable {R : List A → Prop} {coef : List A → Fin m ⊕ List A →₀ k} {ps : List (List A)}

/-- The expression at `x` reproduces the row at `x` on `D_x`, if the new states do on theirs. -/
theorem exprAt_eq (hmono : ∀ u v, r u v → ρ u ≤ ρ v)
    (hcoef : ∀ q, ¬ R q → IsExpr ρ r δ f b ps q (coef q)) (hps : ∀ p ∈ ps, R p)
    {N : List A → List A → k} {s : List A}
    (hN : ∀ q, R q → ρ s < δ - ρ q → N q s = f (q ++ s)) (x : List A) (hs : ρ s < δ - ρ x) :
    exprAt b R coef N x s = f (x ++ s) := by
  classical
  unfold exprAt
  split_ifs with hx
  · exact hN x hx hs
  · obtain ⟨hsupp, hlin⟩ := hcoef x hx
    have h1 := congrFun hlin s
    rw [cutBelow_apply, ite_eq_left hs, wordDeriv_apply] at h1
    rw [← h1, Finsupp.linearCombination_apply]
    simp only [Finsupp.sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hyl := (firstIndep_sublist _ _ _).subset
      ((Finsupp.mem_supported _ _).1 hsupp (Finset.mem_coe.2 hy))
    rcases y with i | p'
    · simp [cutBelow_apply, hs, itemRow]
    · have h2 : p' ∈ ps ∧ r p' x := by simpa [itemList] using hyl
      have hle := hmono _ _ h2.2
      simp [cutBelow_apply, hs, itemRow, hN p' (hps p' h2.1) (by omega), wordDeriv_apply]

/-- **Agreement of the new states**: each new state agrees with its prescribed row
throughout its domain, by induction on suffix length. -/
theorem newVal_eq (hρ : ∀ u v, ρ (u ++ v) = ρ u + ρ v) (hmono : ∀ u v, r u v → ρ u ≤ ρ v)
    (hcoef : ∀ q, ¬ R q → IsExpr ρ r δ f b ps q (coef q)) (hps : ∀ p ∈ ps, R p) :
    ∀ (s q : List A), R q → ρ s < δ - ρ q → newVal ρ δ f b R coef q s = f (q ++ s)
  | [], q, _, hs => by
    have h0 : ρ [] = 0 := by have := hρ [] []; simp at this; omega
    rw [newVal_nil, ite_eq_left (by omega), List.append_nil]
  | ℓ :: s, q, _, hs => by
    have e1 : ρ (ℓ :: s) = ρ [ℓ] + ρ s := hρ [ℓ] s
    have e2 := hρ q [ℓ]
    rw [newVal_cons, exprAt_eq hmono hcoef hps
      (fun q' hq' hs' => newVal_eq hρ hmono hcoef hps s q' hq' hs') (q ++ [ℓ]) (by omega)]
    simp

/-- **Agreement of the start**: the completion has the prescribed coefficients `f(w)`
for `ρ(w) < δ`. -/
theorem completionVal_eq (hρ : ∀ u v, ρ (u ++ v) = ρ u + ρ v)
    (hmono : ∀ u v, r u v → ρ u ≤ ρ v) (hcoef : ∀ q, ¬ R q → IsExpr ρ r δ f b ps q (coef q))
    (hps : ∀ p ∈ ps, R p) {w : List A} (hw : ρ w < δ) :
    completionVal ρ δ f b R coef w = f w := by
  have h0 : ρ [] = 0 := by have := hρ [] []; simp at this; omega
  rw [completionVal, exprAt_eq hmono hcoef hps
    (fun q hq hs => newVal_eq hρ hmono hcoef hps w q hq hs) [] (by omega), List.nil_append]

end Counting
