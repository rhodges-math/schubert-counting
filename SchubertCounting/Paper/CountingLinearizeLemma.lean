module

public import SchubertCounting.Paper.CountingLinearizeSol

/-! # Lemma 6.6: the linearized anchors

For ordered factorizations (6.1) of `L_F`, `L_G` and a family `I` of `M` anchor positions, the map
`Inc^𝔄_𝒜` is an isomorphism exactly when `Lin(Σ)` has a unique solution for every `T ∈ 𝔄^M`.
Then the original unknowns of the solution form the unique solution `g` of the system Σ (6.2),
and `lex(g) = (Inc^𝔄 ∘ (Inc^𝔄_𝒜)⁻¹)(T)`.

* `IsSigmaSol`: **the system Σ (6.2)**, `g_a = T_a` for `a ∈ 𝒜` and `(L_F⁻¹ g L_G)_p = 0` for
  lower triangular `p ∉ I_w`.
* `gOf`: the element `g ∈ 𝔟⁻(𝔄)` given by the original unknowns.
* `bijective_iff_existsUnique`: the equivalence (i) ⇔ (ii).
* `sigma_of_isSol`: the final assertion.
* `linearized_anchors`: **Lemma 6.6**.
-/

@[expose] public section

namespace Counting.Linearize

open Matrix Incidence IncMap

noncomputable section

variable {n mF mG : ℕ} {𝔄 : Type*} [Ring 𝔄] (K : Type*) [Field K] [Algebra K 𝔄]
  {z : Equiv.Perm (Fin n)}

/-- **The system Σ (6.2)** for `g ∈ 𝔟⁻(𝔄)`: `g_a = T_a` for the anchors `a` and
`(L_F⁻¹ g L_G)_p = 0` for the lower triangular positions `p ∉ I_w`. -/
def IsSigmaSol (LF LG : Matrix (Fin n) (Fin n) 𝔄) (I : AllowedPos z → LowerPos n)
    (T : AllowedPos z → 𝔄) (g : IncMap.lowerSpace K 𝔄 n) : Prop :=
  (∀ f, g.1 (I f).row (I f).col = T f) ∧
    ∀ p : ZeroPos z, (Ring.inverse LF * g.1 * LG) p.1.row p.1.col = 0

/-- The element `g ∈ 𝔟⁻(𝔄)` whose lower triangular entries are the original unknowns. -/
def gOf (U : List (Upd n mF mG)) (v : Unk U → 𝔄) : IncMap.lowerSpace K 𝔄 n :=
  ⟨lowerOf fun p => v (.inl p), lowerOf_lower _⟩

/-- The matrix of `gOf`. -/
theorem gOf_val (U : List (Upd n mF mG)) (v : Unk U → 𝔄) :
    (gOf K U v).1 = lowerOf fun p => v (.inl p) := rfl

variable {K} {F : Fin mF → Fin n × Fin n} {G : Fin mG → Fin n × Fin n}
  {x : Fin mF → 𝔄} {y : Fin mG → 𝔄}

/-- **Lemma 6.6, (i) ⇔ (ii).** `Inc^𝔄_𝒜 : 𝔄^M → 𝔄^M` is an isomorphism exactly when `Lin(Σ)`
has a unique solution for every `T ∈ 𝔄^M`. -/
theorem bijective_iff_existsUnique (hF : ∀ i, (F i).2 < (F i).1)
    (hG : ∀ j, (G j).2 < (G j).1) (I : AllowedPos z → LowerPos n) :
    Function.Bijective (incAOn K 𝔄 z (facProd F x) (facProd G y) I) ↔
      ∀ T : AllowedPos z → 𝔄, ∃! v, IsSol x y I (upds F G) T v := by
  have hF' := isLowerUni_facProd hF x
  have hG' := isLowerUni_facProd hG y
  constructor
  · intro hI T
    obtain ⟨s, hs⟩ := hI.2 T
    refine ⟨run x y (upds F G) (incA K 𝔄 z _ _ s), by rw [← hs]; exact isSol_run hF hG I s,
      fun v hv => ?_⟩
    obtain ⟨-, hA, hinc, hrun⟩ := free_of_isSol (K := K) hF hG I T v hv
    have he : freeOf (facProd F x) (facProd G y) _ v = s := hI.1 (hA.trans hs.symm)
    rw [hrun, ← hinc, he]
  · intro h
    refine ⟨fun s t hst => ?_, fun T => ?_⟩
    · obtain ⟨v, -, hu⟩ := h (incAOn K 𝔄 z (facProd F x) (facProd G y) I s)
      have h1 := hu _ (isSol_run (K := K) hF hG I s)
      have h2 := hu _ (by rw [hst]; exact isSol_run (K := K) hF hG I t)
      have h3 : incA K 𝔄 z (facProd F x) (facProd G y) s =
          incA K 𝔄 z (facProd F x) (facProd G y) t := by
        funext p
        exact (congrFun h1 (.inl p)).trans (congrFun h2 (.inl p)).symm
      exact incA_injective hF' hG' h3
    · obtain ⟨v, hv, -⟩ := h T
      exact ⟨_, (free_of_isSol (K := K) hF hG I T v hv).2.1⟩

/-- A solution of Σ lies in the image of the incidence map and has anchor entries `T`. -/
theorem mem_range_of_sigma (hF : IsLowerUni (facProd F x)) (hG : IsLowerUni (facProd G y))
    (I : AllowedPos z → LowerPos n) (T : AllowedPos z → 𝔄) (g : IncMap.lowerSpace K 𝔄 n)
    (hg : IsSigmaSol K (facProd F x) (facProd G y) I T g) :
    g ∈ LinearMap.range (incMap K 𝔄 z (facProd F x) (facProd G y) hF hG) ∧
      lexOn K 𝔄 I g = T := by
  refine ⟨?_, funext hg.1⟩
  set S := Ring.inverse (facProd F x) * g.1 * facProd G y with hSdef
  have hSl : ∀ r c, r < c → S r c = 0 :=
    lower_mul (lower_mul (lowerUni_ringInverse hF).1 g.2) hG.1
  let S₀ : IncMap.lowerSpace K 𝔄 n := ⟨S, hSl⟩
  have hS₀ : S₀ ∈ LinearMap.range (prW K 𝔄 z) := by
    refine ⟨S₀, Subtype.ext (Matrix.ext fun i j => ?_)⟩
    rw [prW_apply]
    split_ifs with hw
    · rfl
    · rcases lt_or_ge i j with hij | hji
      · exact (hSl i j hij).symm
      · exact (hg.2 ⟨LowerPos.mk i j hji, hw⟩).symm
  refine ⟨⟨S₀, hS₀⟩, Subtype.ext ?_⟩
  change facProd F x * S * Ring.inverse (facProd G y) = g.1
  rw [hSdef, show facProd F x * (Ring.inverse (facProd F x) * g.1 * facProd G y) *
      Ring.inverse (facProd G y) = (facProd F x * Ring.inverse (facProd F x)) * g.1 *
        (facProd G y * Ring.inverse (facProd G y)) by simp only [Matrix.mul_assoc],
    Ring.mul_inverse_cancel _ (isUnit_lowerUni hF),
    Ring.mul_inverse_cancel _ (isUnit_lowerUni hG), Matrix.one_mul, Matrix.mul_one]

/-- **Lemma 6.6, final assertion.** If `Inc^𝔄_𝒜` is an isomorphism and `v` solves `Lin(Σ)`,
then its original unknowns form the unique solution `g` of Σ (6.2), and
`lex(g) = (Inc^𝔄 ∘ (Inc^𝔄_𝒜)⁻¹)(T)`. -/
theorem sigma_of_isSol (hF : ∀ i, (F i).2 < (F i).1) (hG : ∀ j, (G j).2 < (G j).1)
    (I : AllowedPos z → LowerPos n)
    (hI : Function.Bijective (incAOn K 𝔄 z (facProd F x) (facProd G y) I))
    (T : AllowedPos z → 𝔄) (v : Unk (upds F G) → 𝔄) (hv : IsSol x y I (upds F G) T v) :
    IsSigmaSol K (facProd F x) (facProd G y) I T (gOf K _ v) ∧
      (∀ g', IsSigmaSol K (facProd F x) (facProd G y) I T g' → g' = gOf K _ v) ∧
      lex K 𝔄 (gOf K _ v) = incA K 𝔄 z (facProd F x) (facProd G y)
        ((LinearEquiv.ofBijective (incAOn K 𝔄 z (facProd F x) (facProd G y) I) hI).symm T) := by
  have hF' := isLowerUni_facProd hF x
  have hG' := isLowerUni_facProd hG y
  obtain ⟨hz, hA, hinc, -⟩ := free_of_isSol (K := K) hF hG I T v hv
  have hS : IsSigmaSol K (facProd F x) (facProd G y) I T (gOf K _ v) := by
    refine ⟨fun f => ?_, hz⟩
    rw [gOf_val, lowerOf_apply_pos]
    exact congrFun hv (.inl (.inl f))
  refine ⟨hS, fun g' hg' => ?_, ?_⟩
  · exact (existsUnique_lexOn hF' hG' I hI T).unique (mem_range_of_sigma hF' hG' I T g' hg')
      (mem_range_of_sigma hF' hG' I T _ hS)
  · have he : (LinearEquiv.ofBijective (incAOn K 𝔄 z (facProd F x) (facProd G y) I) hI).symm T =
        freeOf (facProd F x) (facProd G y) _ v :=
      (LinearEquiv.symm_apply_eq _).2 hA.symm
    rw [he, hinc]
    funext p
    change (gOf K _ v).1 p.row p.col = _
    rw [gOf_val, lowerOf_apply_pos]

/-- **Lemma 6.6.** Let `L_F = ∏ᵢ (Id + xᵢ E_{aᵢbᵢ})` and `L_G = ∏ⱼ (Id + yⱼ E_{cⱼdⱼ})` be ordered
factorizations (6.1) with `aᵢ > bᵢ`, `cⱼ > dⱼ`, and let `I` be a family of `M` anchor positions.
Then `Lin(Σ)` has `t = N + (number of updates)` unknowns and equally many `K`-linear equations,
with `t ≤ N + (n - 1)(m_F + m_G)`; for `𝔅 = End_K(𝔄)` and `Z_i(s) = xᵢ s`,
`Z_{m_F+j}(s) = s yⱼ`, the evaluation `A(Z)` is the matrix of the map of (6.5);
`Inc^𝔄_𝒜` is an isomorphism exactly when `Lin(Σ)` has a unique solution for every `T`; and then
the original unknowns of the solution form the unique solution `g` of Σ, with
`lex(g) = (Inc^𝔄 ∘ (Inc^𝔄_𝒜)⁻¹)(T)`. -/
theorem linearized_anchors (hF : ∀ i, (F i).2 < (F i).1) (hG : ∀ j, (G j).2 < (G j).1)
    (I : AllowedPos z → LowerPos n) :
    Fintype.card (Unk (upds F G)) = numLower n + (upds F G).length ∧
      Fintype.card (Eqn z (upds F G)) = numLower n + (upds F G).length ∧
      numLower n + (upds F G).length ≤ numLower n + (n - 1) * (mF + mG) ∧
      (∀ (v : Unk (upds F G) → 𝔄) (e : Eqn z (upds F G)), lhsLin K x y I (upds F G) v e =
        ∑ u, evalOverRing (algebraMap K (Module.End K 𝔄)) (coeffs K I (upds F G)) (endZ K x y)
          e u (v u)) ∧
      (Function.Bijective (incAOn K 𝔄 z (facProd F x) (facProd G y) I) ↔
        ∀ T : AllowedPos z → 𝔄, ∃! v, IsSol x y I (upds F G) T v) ∧
      ∀ hI : Function.Bijective (incAOn K 𝔄 z (facProd F x) (facProd G y) I),
        ∀ (T : AllowedPos z → 𝔄) (v : Unk (upds F G) → 𝔄), IsSol x y I (upds F G) T v →
          IsSigmaSol K (facProd F x) (facProd G y) I T (gOf K _ v) ∧
          (∀ g', IsSigmaSol K (facProd F x) (facProd G y) I T g' → g' = gOf K _ v) ∧
          lex K 𝔄 (gOf K _ v) = incA K 𝔄 z (facProd F x) (facProd G y)
            ((LinearEquiv.ofBijective (incAOn K 𝔄 z (facProd F x) (facProd G y) I) hI).symm T) :=
  ⟨card_unk _, card_eqn z _, Nat.add_le_add_left (length_upds_le F G) _,
    lhsLin_eq_eval x y I _, bijective_iff_existsUnique hF hG I,
    fun hI T v hv => sigma_of_isSol hF hG I hI T v hv⟩

end

end Counting.Linearize
