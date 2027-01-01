module

public import SchubertCounting.Paper.CountingRankEvalRank

/-!
# Families that shrink no subspace (for the common domain)

For a family `B_f` of square matrices over `k`, `NoShrink B` says that no subspace `L ⊆ kⁿ` has
dimension greater than the sum `∑_f B_f L` of its images. This is the hypothesis under which the
proof of the common domain applies the maximum normalized rank with no first letters.

* `noShrink_of_isUnit`: an affine pencil invertible over `𝔻` shrinks no subspace (rank formula for
  affine pencils);
* `noShrink_reindex`: the property is invariant under reindexing;
* `noShrink_extra`: it persists after adding the diagonal summand `U₀` of the homogenization
  (a projection and intersection argument);
* `defect_nonpos_of_noShrink`: for a division ring `E` whose constants `φ : k → E` are all of `E`
  (as for `𝔻` with no letters, `constD_zero_surjective`), the constant matrices `φ(B_f)` have
  `dim L - dim C(L) ≤ 0` for every right subspace `L ⊆ Eⁿ`.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix Module

variable {k : Type*} [Field k] {n : Type*} [Fintype n]

/-- `B` **shrinks no subspace**: `dim L ≤ dim ∑_f B_f L` for every subspace `L ⊆ kⁿ`. -/
def NoShrink {F : Type*} (B : F → Matrix n n k) : Prop :=
  ∀ L : Submodule k (n → k),
    finrank k L ≤ finrank k (⨆ f, L.map (B f).mulVecLin : Submodule k (n → k))

/-- **The rank formula for affine pencils**: an affine pencil invertible over `𝔻` shrinks no
subspace. -/
theorem noShrink_of_isUnit [DecidableEq n] {r : ℕ} (B : Option (Fin r) → Matrix n n k)
    (h : IsUnit (evalPencil B (letterD k r))) : NoShrink B := by
  intro L
  obtain ⟨L0, hrank, hmax⟩ := affineRank_formula B
  rw [closureU_eq_letterD] at hrank
  have h0 := (isUnit_iff_rightNullity_eq_zero _).mp h
  have hs := rightRank_add_rightNullity (evalPencil B (letterD k r))
  have h1 := hmax L
  have h2 : (rightRank (evalPencil B (letterD k r)) : ℤ) = Fintype.card n := by omega
  have h3 : (finrank k L : ℤ) - finrank k (pencilImage B L) ≤ 0 := by omega
  change finrank k L ≤ finrank k (pencilImage B L)
  omega

/-- `NoShrink` is transported along a linear equivalence intertwining the two families. -/
theorem noShrink_of_conj {F n' : Type*} [Fintype n'] (ψ : (n → k) ≃ₗ[k] (n' → k))
    {B : F → Matrix n n k} {B' : F → Matrix n' n' k} (hψ : ∀ f v, B' f *ᵥ ψ v = ψ (B f *ᵥ v))
    (hB : NoShrink B) : NoShrink B' := by
  intro L'
  set L := L'.map (ψ.symm : (n' → k) →ₗ[k] (n → k))
  have himg : (⨆ f, L'.map (B' f).mulVecLin : Submodule k (n' → k)) =
      (⨆ f, L.map (B f).mulVecLin : Submodule k (n → k)).map (ψ : (n → k) →ₗ[k] (n' → k)) := by
    rw [Submodule.map_iSup]
    refine iSup_congr fun f => ?_
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨B f *ᵥ ψ.symm y, ⟨ψ.symm y, ⟨y, hy, rfl⟩, rfl⟩, ?_⟩
      simp [← hψ]
    · rintro ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
      refine ⟨y, hy, ?_⟩
      simp only [Matrix.mulVecLin_apply, LinearEquiv.coe_toLinearMap]
      rw [← hψ, LinearEquiv.apply_symm_apply]
  have h1 : finrank k L = finrank k L' := LinearEquiv.finrank_map_eq ψ.symm L'
  rw [himg, LinearEquiv.finrank_map_eq, ← h1]
  exact hB L

/-- `NoShrink` is invariant under reindexing. -/
theorem noShrink_reindex {F n' : Type*} [Fintype n'] (e : n ≃ n') {B : F → Matrix n n k}
    (hB : NoShrink B) : NoShrink fun f => reindex e e (B f) := by
  refine noShrink_of_conj (LinearEquiv.funCongrLeft k k e.symm) (fun f v => ?_) hB
  ext i
  simp only [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, Matrix.mulVec, dotProduct,
    reindex_apply, submatrix_apply]
  exact Fintype.sum_equiv e.symm _ _ fun _ => rfl

/-- The homogenized family with the diagonal summand `U₀`: `C_j = diag(B_j, [j = 0])`. -/
def extraSummand {ι : Type*} (B : Option ι → Matrix n n k) (j : Option ι) :
    Matrix (n ⊕ Unit) (n ⊕ Unit) k :=
  fromBlocks (B j) 0 0 (if j = none then 1 else 0)

/-- **Homogenization.** Adding the summand `U₀` keeps the family from shrinking subspaces: project
a subspace to the first `n` coordinates and intersect it with the last coordinate space. -/
theorem noShrink_extra {ι : Type*} {B : Option ι → Matrix n n k} (hB : NoShrink B) :
    NoShrink (extraSummand B) := by
  intro L
  set W := ⨆ j, L.map (extraSummand B j).mulVecLin
  set P : (n ⊕ Unit → k) →ₗ[k] (n → k) := LinearMap.funLeft k k Sum.inl
  have hP : ∀ j v, P ((extraSummand B j) *ᵥ v) = B j *ᵥ P v := fun j v => by
    ext i
    simp [P, LinearMap.funLeft, extraSummand, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  -- first coordinates: `P W ⊇ ∑_j B_j (P L)`
  have h1 : (⨆ j, (L.map P).map (B j).mulVecLin) ≤ W.map P := by
    refine iSup_le fun j => ?_
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨extraSummand B j *ᵥ v, (le_iSup (fun j => L.map (extraSummand B j).mulVecLin) j)
      ⟨v, hv, rfl⟩, ?_⟩
    simp [hP]
  -- last coordinate: `L ∩ ker P ⊆ W`, by the summand `U₀`
  have h0 : ∀ v ∈ L, P v = 0 → v ∈ W := fun v hv hPv => by
    have hfix : extraSummand B none *ᵥ v = v := by
      have hinl : ∀ a, v (Sum.inl a) = 0 := fun a => congrFun hPv a
      ext (i | i)
      · simp [extraSummand, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hinl]
      · simp [extraSummand, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    rw [← hfix]
    exact (le_iSup (fun j => L.map (extraSummand B j).mulVecLin) none) ⟨v, hv, rfl⟩
  have hL := LinearMap.finrank_range_add_finrank_ker (P.domRestrict L)
  have hW := LinearMap.finrank_range_add_finrank_ker (P.domRestrict W)
  rw [LinearMap.range_domRestrict] at hL hW
  have hker : finrank k (LinearMap.ker (P.domRestrict L)) ≤
      finrank k (LinearMap.ker (P.domRestrict W)) := by
    let g : LinearMap.ker (P.domRestrict L) →ₗ[k] LinearMap.ker (P.domRestrict W) :=
      { toFun := fun x => ⟨⟨x.1.1, h0 x.1.1 x.1.2 (by
            have := LinearMap.mem_ker.mp x.2
            rwa [LinearMap.domRestrict_apply] at this)⟩, by
            have := LinearMap.mem_ker.mp x.2
            rw [LinearMap.domRestrict_apply] at this
            rw [LinearMap.mem_ker, LinearMap.domRestrict_apply]
            exact this⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    refine LinearMap.finrank_le_finrank_of_injective (f := g) fun x y hxy => ?_
    exact Subtype.ext (Subtype.ext (congrArg (fun z => z.1.1) hxy))
  have hB' := hB (L.map P)
  have hmono := Submodule.finrank_mono h1
  omega

/-- The constants of `𝔻` with no letters are all of `𝔻`. -/
theorem constD_zero_surjective : Function.Surjective (constD k 0) := by
  intro x
  refine ⟨x.1.coeff 1, Subtype.ext ?_⟩
  change MNSeries.single 1 (x.1.coeff 1) = x.1
  ext g
  have hg : g = 1 := Subsingleton.elim (α := FreeGroup (Fin 0)) g 1
  subst hg
  simp

end Counting

namespace Counting

open SkewFields Matrix Module

universe u

variable {k E : Type u} [Field k] [DivisionRing E] {n : Type*} [Fintype n]

/-- The `k`-points `{v ∈ kⁿ | φ ∘ v ∈ V}` of a right subspace `V ⊆ Eⁿ`. -/
def kPoints (φ : k →+* E) (V : Submodule Eᵐᵒᵖ (n → E)) : Submodule k (n → k) where
  carrier := {v | (fun i => φ (v i)) ∈ V}
  add_mem' {a b} ha hb := by
    show (fun i => φ (a i + b i)) ∈ V
    convert V.add_mem ha hb using 1
    ext i; simp
  zero_mem' := by
    show (fun i => φ ((0 : n → k) i)) ∈ V
    convert V.zero_mem using 1
    ext i; simp
  smul_mem' c v hv := by
    show (fun i => φ ((c • v) i)) ∈ V
    convert V.smul_mem (MulOpposite.op (φ c)) hv using 1
    ext i; simp only [Pi.smul_apply, smul_eq_mul, map_mul, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op]
    rw [← map_mul, ← map_mul, mul_comm]

omit [Fintype n] in
/-- The `k`-points of a right subspace have the same dimension, when `φ` is onto. -/
theorem finrank_kPoints (φ : k →+* E) (hφ : Function.Surjective φ)
    (V : Submodule Eᵐᵒᵖ (n → E)) : finrank k (kPoints φ V) = finrank Eᵐᵒᵖ V := by
  let j0 : kPoints φ V →+ V :=
    { toFun := fun v => ⟨fun i => φ ((v : n → k) i), v.2⟩
      map_zero' := by ext; simp
      map_add' := fun _ _ => by ext; simp }
  have hj : Function.Bijective j0 := by
    refine ⟨fun x y hxy => Subtype.ext (funext fun i => φ.injective ?_), fun w => ?_⟩
    · exact congrFun (congrArg Subtype.val hxy) i
    · refine ⟨⟨fun i => Function.surjInv hφ ((w : n → E) i), ?_⟩, Subtype.ext ?_⟩
      · show (fun i => φ (Function.surjInv hφ ((w : n → E) i))) ∈ V
        convert w.2 using 1
        funext i; exact Function.surjInv_eq hφ _
      · funext i; exact Function.surjInv_eq hφ _
  have hr : Module.rank k (kPoints φ V) = Module.rank Eᵐᵒᵖ V :=
    rank_eq_of_equiv_equiv (fun c : k => MulOpposite.op (φ c)) (AddEquiv.ofBijective j0 hj)
      ⟨fun a b h => φ.injective (MulOpposite.op_injective h), fun c => by
        obtain ⟨a, ha⟩ := hφ c.unop
        exact ⟨a, by simp [ha]⟩⟩
      fun c v => Subtype.ext (funext fun i => by
        simp only [j0]; simp; rw [← map_mul, ← map_mul, mul_comm])
  simp only [Module.finrank, hr]

/-- **No positive defect.** If `B` shrinks no subspace of `kⁿ` and the constants `φ : k → E` are
all of `E`, then every right subspace `L ⊆ Eⁿ` has `dim L - dim ∑_f φ(B_f) L ≤ 0`. -/
theorem defect_nonpos_of_noShrink {F : Type*} {N : ℕ} (φ : k →+* E) (hφ : Function.Surjective φ)
    {B : F → Matrix (Fin N) (Fin N) k} (hB : NoShrink B)
    (L : Submodule Eᵐᵒᵖ (Fin N → E)) : defect (fun f => (B f).map φ) L ≤ 0 := by
  set C := fun f => (B f).map φ
  have himg : (⨆ f, (kPoints φ L).map (B f).mulVecLin) ≤ kPoints φ (imgSum C L) := by
    refine iSup_le fun f => ?_
    rintro _ ⟨v, hv, rfl⟩
    show (fun i => φ ((B f *ᵥ v) i)) ∈ imgSum C L
    have := mulVec_mem_imgSum C f (x := fun i => φ (v i)) hv
    convert this using 1
    ext i
    simp [C, Matrix.mulVec, dotProduct]
  have h1 := hB (kPoints φ L)
  have h2 := Submodule.finrank_mono himg
  rw [finrank_kPoints φ hφ] at h1 h2
  unfold defect
  omega

end Counting
