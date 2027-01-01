module

public import SchubertCounting.FPFields.FieldEmbedding
public import SchubertCounting.FPFields.KummerMath
public import SchubertCounting.FPFields.ArtinSchreierStr

/-!
# A coded generator of a fixed subfield

The fixed space of an iterated Frobenius is computed as a kernel over the prime field. A
kernel vector with a nonzero coordinate above the base degree gives an element outside the
base field. For a prime-degree fixed subfield this element generates the subfield.
-/

@[expose] public section

namespace FPFields

open Complexity Finset FPLinearAlgebra LinearProgramming Polynomial

variable (P : List Bool → ℕ) (hP : UnaryFn P) [hF : ∀ z, Fact (P z).Prime]

/-- The code of a fixed element outside the base field is a selected kernel row. -/
noncomputable def fixedEltS (z : List Bool) (D M k : ℕ) (t : List Bool) : List Bool :=
  let ker := (zmodCode P hP fun q => (hF q).out).kerS z M M (fixMat (P z) M t k)
  blockOf (M * P z) ker (pickS (P z) M D ker)

/-- Selecting the fixed element on codes is polynomial-time. -/
theorem fixedEltS_FP {Z T : List Bool → List Bool} {D M K : List Bool → ℕ}
    (hZ : Z ∈ FP) (hT : T ∈ FP) (hD : UnaryFn D) (hM : UnaryFn M) (hK : UnaryFn K) :
    (fun q => fixedEltS P hP (Z q) (D q) (M q) (K q) (T q)) ∈ FP := by
  have hp := hP.comp hZ
  have hker := (zmodCode P hP fun q => (hF q).out).kerS_FP hZ
    (fixMat_FP hp hM hK hT fun q => (hF (Z q)).out.pos) hM hM fun _ =>
      length_flatMap_range_const _ _ _ fun _ => length_blockOf _ _ _
  exact blockOf_mem_FP (hM.mul hp) hker (pickS_unary hp hM hD hker)

variable {P hP} {z : List Bool} {K L : Type*} [Field K] [Field L]
  [Algebra (ZMod (P z)) K] [Algebra (ZMod (P z)) L]
  {D M : ℕ} {b : Module.Basis (Fin D) (ZMod (P z)) K}
  (c : Module.Basis (Fin M) (ZMod (P z)) L) (h1 : bv c 0 = 1) (e : CoordEmbedding b c)

include h1 in
/-- If the fixed space has an element outside the base field, the chosen row gives one. -/
theorem fixedEltS_spec (k : ℕ)
    (hex : ∃ a : L, a ^ (P z) ^ k = a ∧ a ∉ e.hom.range) :
    ∃ a : L, a ^ (P z) ^ k = a ∧ a ∉ e.hom.range ∧
      fixedEltS P hP z D M k (tabEnc (P z) M (tabOf c)) = eltEnc (P z) c a := by
  have : CharP L (P z) := charP_of_zmod
  obtain ⟨a, ha, hnot⟩ := hex
  let A : ℕ → ℕ → ZMod (P z) := fun i j => crd c (bv c j ^ (P z) ^ k - bv c j) i
  let F := zmodCode P hP fun q => (hF q).out
  have hA : fixMat (P z) M (tabEnc (P z) M (tabOf c)) k = F.matEnc z A M M :=
    fixMat_enc c (pos_of_bv h1) h1 k
  have hka : RowsKill A M M (crd c a) := by
    apply (rowsKill_iff_fixed c k _).mpr
    rwa [← eq_sum_crd c a]
  let r := pickRow (kerB A M) M D
  have hr : r < M := lt_of_le_of_ne firstIdx_le fun he => by
    apply hnot
    exact (e.mem_range_iff).mpr fun j hj hDj => pickRow_eq A M D he hka hj hDj
  let cr := kerB A M r
  obtain ⟨hk, j, hj, hDj, hne⟩ := pickRow_lt A M D hr
  let a' : L := ∑ i ∈ range M, cr i • bv c i
  have ha' : a' ^ (P z) ^ k = a' := (rowsKill_iff_fixed c k cr).mp hk
  have hn' : a' ∉ e.hom.range := fun h => hne <| by
    change cr j = 0
    rw [← crd_sum_smul c cr hj]
    exact (e.mem_range_iff.mp h) j hj hDj
  refine ⟨a', ha', hn', ?_⟩
  unfold fixedEltS
  dsimp only
  let g := F.kerS z M M (fixMat (P z) M (tabEnc (P z) M (tabOf c)) k)
  change blockOf (M * F.w z) g (pickS (P z) M D g) = _
  have hg : g = F.matEnc z (kerB A M) M M := by
    unfold g
    rw [hA]
    exact F.kerS_matEnc A M M
  have hpick : pickS (P z) M D (F.matEnc z (kerB A M) M M) = r :=
    pickS_matEnc P hP z (kerB A M) M D
  rw [hg, hpick, blockOf_matEnc_row F z _ hr]
  refine List.flatMap_congr fun i hi => ?_
  show ucode (P z) (cr i).val = _
  rw [crd_sum_smul c cr (List.mem_range.mp hi)]

include h1 in
/-- When the extension degree is divisible by a prime `l`, the code computes an element of
minimal polynomial degree `l` over the base field. -/
theorem fixedEltS_minpoly (hD : 0 < D) {l n : ℕ} (hl : l.Prime) (hM : M = (l * n) * D) :
    letI : Algebra K L := e.hom.toRingHom.toAlgebra
    ∃ a : L, IsIntegral K a ∧ (minpoly K a).natDegree = l ∧
      fixedEltS P hP z D M (D * l) (tabEnc (P z) M (tabOf c)) = eltEnc (P z) c a := by
  let : Algebra K L := e.hom.toRingHom.toAlgebra
  let := Fintype.ofEquiv _ b.equivFun.toEquiv.symm
  let := Fintype.ofEquiv _ c.equivFun.toEquiv.symm
  have hf := e.finrank hD hM
  have hdvd : l ∣ Module.finrank K L := by rw [hf]; exact dvd_mul_right l n
  obtain ⟨a, ha, hnot⟩ := exists_fix_not_mem (K := K) (L := L) hl hdvd
  have hcard := card_eq_pow_basis b
  have hex : ∃ a : L, a ^ (P z) ^ (D * l) = a ∧ a ∉ e.hom.range := by
    refine ⟨a, ?_, hnot⟩
    rwa [hcard, ← pow_mul] at ha
  obtain ⟨a', ha', hnot', hcode⟩ := fixedEltS_spec c h1 e (D * l) hex
  have : Module.Finite K L := Module.Finite.of_finite
  have hi : IsIntegral K a' := IsIntegral.of_finite K a'
  exact ⟨a', hi, natDegree_minpoly_of_fix hl hi (by rwa [hcard, ← pow_mul]) hnot', hcode⟩

end FPFields
