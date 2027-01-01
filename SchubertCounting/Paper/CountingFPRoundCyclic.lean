module

public import SchubertCounting.Paper.CountingFPRoundSolve
public import SchubertCounting.FPLinearAlgebra.ExtCodeArith

/-!
# Assembling a cyclic substitution from its coefficients

The coefficient vector gives the entries at the specialization `1`. The wrapped entries
acquire the extra scalar at any other specialization.
-/

@[expose] public section

namespace Counting.FPNormRank

open Complexity FPLinearAlgebra LinearProgramming Matrix SkewFP

/-- The row-major index of one entry of a family of square matrices. -/
def roundSlot (h f a b : ℕ) : ℕ := f * (h * h) + (a * h + b)

/-- The slot of an entry of a family of `e` square matrices of size `h` is below `e h²`. -/
theorem roundSlot_lt {e h f a b : ℕ} (hf : f < e) (ha : a < h) (hb : b < h) :
    roundSlot h f a b < e * (h * h) :=
  mk_lt_mul hf (mk_lt_mul ha hb)

/-- The entry from the conjugate matrix and the coefficients of a cyclic diagonal. -/
def roundCycEntS (F : FieldCode) (z gal x α : List Bool) (h f p q : ℕ) : List Bool :=
  let u := F.sumC z (fun l => F.mul z
    (blockOf (F.w z) x (roundSlot h f ((p + h - q) % h) l)) (F.ent z gal h q l)) h
  if p < q then F.mul z α u else u

/-- Evaluate the coded cyclic substitution at the scalar `α`. -/
def roundCycS (F : FieldCode) (z gal x α : List Bool) (e h : ℕ) : List Bool :=
  (List.range (e * (h * h))).flatMap fun v =>
    roundCycEntS F z gal x α h (v / (h * h)) (v % (h * h) / h) (v % (h * h) % h)

section Math

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {e m : ℕ}
  (σ : L ≃ₐ[K] L) (b : Module.Basis (Fin (m + 1)) K L)

/-- The cyclic substitution assembled from its coefficients, at the specialization `1`. -/
noncomputable def roundCyc (x : ℕ → L) (f : Fin e) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) L :=
  fun p q => ∑ l : Fin (m + 1), x (roundSlot (m + 1) f (p - q).val l) * (σ ^ q.val) (b l)

/-- In the specialized substitution, only wrapped entries are multiplied by the scalar. -/
noncomputable def roundCycAt (x : ℕ → L) (α : L) (f : Fin e) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) L :=
  fun p q => if p < q then α * roundCyc σ b x f p q else roundCyc σ b x f p q

/-- At the specialization `1` the wrapped entries are unchanged. -/
@[simp] theorem roundCycAt_one (x : ℕ → L) :
    roundCycAt (e := e) σ b x 1 = roundCyc σ b x := by
  funext f
  ext p q
  unfold roundCycAt
  split_ifs <;> simp

/-- With base-field coefficients, the specialized substitution is the lower cyclic part plus `α`
times the upper cyclic part. -/
theorem roundCycAt_base (β : ℕ → K) (α : L) (f : Fin e) :
    let c : Fin (m + 1) → L := fun j =>
      ∑ l : Fin (m + 1), algebraMap K L (β (roundSlot (m + 1) f j l)) * b l
    roundCycAt σ b (fun v => algebraMap K L (β v)) α f =
      cycVlow σ c + α • cycVup σ c := by
  intro c
  have hc (p q : Fin (m + 1)) :
      roundCyc σ b (fun v => algebraMap K L (β v)) f p q = (σ ^ q.val) (c (p - q)) := by
    simp only [roundCyc, c, map_sum, map_mul, AlgEquiv.commutes]
  ext p q
  simp only [roundCycAt, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, cycVlow, cycVup, hc]
  split_ifs <;> simp

end Math

/-- The evaluated code agrees with the cyclic substitution of the encoded coefficients. -/
theorem roundCycS_eq {K : Type*} [Field K] {F : FieldCode} {z : List Bool}
    [Algebra K (F.K z)] {e m : ℕ} (σ : F.K z ≃ₐ[K] F.K z)
    (b : Module.Basis (Fin (m + 1)) K (F.K z)) (x : ℕ → F.K z) (α : F.K z) :
    roundCycS F z (F.matEnc z (roundGalAt σ b) (m + 1) (m + 1))
        (F.vecEnc z x (e * ((m + 1) * (m + 1)))) (F.enc z α) e (m + 1) =
      subCode F z e (m + 1) (roundCycAt σ b x α) := by
  refine List.flatMap_congr fun v hv => ?_
  have hv' := List.mem_range.mp hv
  let h := m + 1
  let f : Fin e := ⟨v / (h * h), div_lt_of_lt_mul' hv'⟩
  let p : Fin h := ⟨v % (h * h) / h, div_lt_of_lt_mul' (mod_lt_of_lt_mul' hv')⟩
  let q : Fin h := ⟨v % (h * h) % h, mod_lt_of_lt_mul' (mod_lt_of_lt_mul' hv')⟩
  change roundCycEntS F z _ _ _ h f p q = F.enc z (yAt (roundCycAt σ b x α) f p q)
  have hd : (p.val + h - q.val) % h = (p - q).val := by
    simp only [Fin.sub_def]
    congr 1
    have := q.isLt
    omega
  have hu : F.sumC z (fun l => F.mul z
      (blockOf (F.w z) (F.vecEnc z x (e * (h * h))) (roundSlot h f ((p.val + h - q.val) % h) l))
      (F.ent z (F.matEnc z (roundGalAt σ b) h h) h q l)) h =
        F.enc z (roundCyc σ b x f p q) := by
    let g : ℕ → F.K z := fun l => x (roundSlot h f (p - q).val l) * roundGalAt σ b q l
    have hr : roundCyc σ b x f p q = ∑ l : Fin h, g l := by
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [g, roundGalAt, dite_eq_left l.isLt]
      rfl
    rw [hr, Fin.sum_univ_eq_sum_range g h]
    refine F.sumC_enc z fun l hl => ?_
    rw [hd, F.blockOf_vecEnc z x (roundSlot_lt f.isLt (p - q).isLt hl),
      FieldCode.ent_matEnc q.isLt hl, F.mul_enc]
  rw [roundCycEntS]
  dsimp only
  rw [hu, yAt, dite_eq_left ⟨f.isLt, p.isLt, q.isLt⟩, roundCycAt]
  by_cases hp : p < q
  · rw [ite_eq_left (show p.val < q.val from hp), ite_eq_left hp, F.mul_enc]
  · rw [ite_eq_right (show ¬ p.val < q.val from hp), ite_eq_right hp]

private theorem roundCycEntS_FP {F : FieldCode} {Z Gal X α : List Bool → List Bool}
    {H I P Q : List Bool → ℕ} (hZ : Z ∈ FP) (hG : Gal ∈ FP) (hX : X ∈ FP) (hα : α ∈ FP)
    (hH : UnaryFn H) (hI : UnaryFn I) (hP : UnaryFn P) (hQ : UnaryFn Q) :
    (fun q => roundCycEntS F (Z q) (Gal q) (X q) (α q) (H q) (I q) (P q) (Q q)) ∈ FP := by
  have hz := mem_FP_comp pairFst_mem_FP hZ
  have hh := hH.comp pairFst_mem_FP
  have hj := ((hP.add hH).sub hQ).mod hH
  have hl := ((hI.mul (hH.mul hH)).comp pairFst_mem_FP).add
    (((hj.mul hH).comp pairFst_mem_FP).add UnaryFn.idx)
  have hread := blockOf_mem_FP (F.w_unary.comp hz) (mem_FP_comp pairFst_mem_FP hX) hl
  have hconj := F.ent_FP hz (mem_FP_comp pairFst_mem_FP hG) hh
    (hQ.comp pairFst_mem_FP) UnaryFn.idx
  have hsum := F.sumC_FP hZ hH (g := fun q l => F.mul (Z q)
    (blockOf (F.w (Z q)) (X q) (roundSlot (H q) (I q) ((P q + H q - Q q) % H q) l))
    (F.ent (Z q) (Gal q) (H q) (Q q) l)) (F.mul_FP hz hread hconj)
  exact FPPred.ite_mem_FP (FPPred.lt hP hQ) (F.mul_FP hZ hα hsum) hsum

/-- Generating the cyclic substitution code is polynomial-time. -/
theorem roundCycS_FP {F : FieldCode} {Z Gal X α : List Bool → List Bool}
    {E H : List Bool → ℕ} (hZ : Z ∈ FP) (hG : Gal ∈ FP) (hX : X ∈ FP) (hα : α ∈ FP)
    (hE : UnaryFn E) (hH : UnaryFn H) :
    (fun q => roundCycS F (Z q) (Gal q) (X q) (α q) (E q) (H q)) ∈ FP := by
  have hh := hH.comp pairFst_mem_FP
  have hhh := hh.mul hh
  exact flatMap_range_mem_FP' (hE.mul (hH.mul hH))
    (roundCycEntS_FP (mem_FP_comp pairFst_mem_FP hZ) (mem_FP_comp pairFst_mem_FP hG)
      (mem_FP_comp pairFst_mem_FP hX) (mem_FP_comp pairFst_mem_FP hα) hh
      (UnaryFn.idx.div hhh) ((UnaryFn.idx.mod hhh).div hh) ((UnaryFn.idx.mod hhh).mod hh))

end Counting.FPNormRank
