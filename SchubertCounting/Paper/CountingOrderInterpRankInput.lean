module

public import SchubertCounting.Paper.CountingLetterRankTabTwoGroup

/-! # Converting packed positive-letter systems to two-group rank inputs -/

@[expose] public section

namespace Counting.FPNormRank

open Complexity FPLinearAlgebra LinearProgramming

variable (F : FieldCode)

/-- Read a padded bordered entry in the two-group numerical coefficient order.
The old packed code stores the positive slot of generator i at index 2i + 1. -/
def sampleRankAffEntS (z σ : List Bool) (g m p q f a i j : ℕ) : List Bool :=
  if i < m + p ∧ j < m + q ∧ (f = 0 ∨ a = 0) then
    let l := 2 * (if f = 0 then a else g + f) - 1
    blockOf (F.w z) σ (l * ((m + p) * (m + q)) + (i * (m + q) + j))
  else F.zero z

/-- Reading one split and padded bordered entry is polynomial-time. -/
theorem sampleRankAffEntS_FP
    {Z X : List Bool → List Bool} {G M P Q T A I J : List Bool → ℕ}
    (hZ : Z ∈ FP) (hX : X ∈ FP) (hG : UnaryFn G) (hM : UnaryFn M) (hP : UnaryFn P)
    (hQ : UnaryFn Q) (hT : UnaryFn T) (hA : UnaryFn A) (hI : UnaryFn I) (hJ : UnaryFn J) :
    (fun z => sampleRankAffEntS F (Z z) (X z) (G z) (M z) (P z) (Q z)
      (T z) (A z) (I z) (J z)) ∈ FP := by
  have hR := hM.add hP
  have hC := hM.add hQ
  have hT0 := FPPred.eq hT (UnaryFn.const 0)
  have hA0 := FPPred.eq hA (UnaryFn.const 0)
  have hL := ((UnaryFn.const 2).mul (UnaryFn.ite hT0 hA (hG.add hT))).sub (UnaryFn.const 1)
  have hI0 := ((hL.mul (hR.mul hC)).add ((hI.mul hC).add hJ))
  exact FPPred.ite_mem_FP ((FPPred.lt hI hR).and ((FPPred.lt hJ hC).and (hT0.or hA0)))
    (blockOf_mem_FP (F.w_unary.comp hZ) hX hI0) (F.zero_FP' hZ)

/-- Write the inner affine coefficients for one outer coefficient, padded to a square. -/
def sampleRankAffCode (z σ : List Bool) (g m p q f : ℕ) : List Bool :=
  let n := max (m + p) (m + q)
  (List.range ((g + 1) * (n * n))).flatMap fun t =>
    let u := t % (n * n)
    sampleRankAffEntS F z σ g m p q f (t / (n * n)) (u / n) (u % n)

/-- Writing the inner affine coefficients is polynomial-time. -/
theorem sampleRankAffCode_FP
    {Z X : List Bool → List Bool} {G M P Q T : List Bool → ℕ}
    (hZ : Z ∈ FP) (hX : X ∈ FP) (hG : UnaryFn G)
    (hM : UnaryFn M) (hP : UnaryFn P) (hQ : UnaryFn Q) (hT : UnaryFn T) :
    (fun z => sampleRankAffCode F (Z z) (X z) (G z) (M z) (P z) (Q z) (T z)) ∈ FP := by
  have hN := (hM.add hP).max (hM.add hQ)
  have hN₂ := hN.mul hN
  have hU := UnaryFn.idx.mod hN₂.lift
  exact flatMap_range_mem_FP' ((hG.add (UnaryFn.const 1)).mul hN₂)
    (sampleRankAffEntS_FP F (mem_FP_comp pairFst_mem_FP hZ) (mem_FP_comp pairFst_mem_FP hX)
      hG.lift hM.lift hP.lift hQ.lift hT.lift (UnaryFn.idx.div hN₂.lift) (hU.div hN.lift)
      (hU.mod hN.lift))

/-- Pack the rank input as affine realizations of each second-group coefficient. -/
def sampleRankSystemsS (z σ : List Bool) (g h m p q : ℕ) : List Bool :=
  lastGroupSystemsS F z (sampleRankAffCode F z σ g m p q) g (h + 1) (max (m + p) (m + q))

/-- Constructing the two-group rank input from a packed system is polynomial-time. -/
theorem sampleRankSystemsS_FP
    {Z X : List Bool → List Bool} {G H M P Q : List Bool → ℕ}
    (hZ : Z ∈ FP) (hX : X ∈ FP) (hG : UnaryFn G) (hH : UnaryFn H)
    (hM : UnaryFn M) (hP : UnaryFn P) (hQ : UnaryFn Q) :
    (fun z => sampleRankSystemsS F (Z z) (X z) (G z) (H z) (M z) (P z) (Q z)) ∈ FP := by
  have hN := (hM.add hP).max (hM.add hQ)
  have hZ' := mem_FP_comp pairFst_mem_FP hZ
  have hX' := mem_FP_comp pairFst_mem_FP hX
  have hAffine := sampleRankAffCode_FP F hZ' hX' hG.lift hM.lift hP.lift hQ.lift UnaryFn.idx
  exact flatMap_range_mem_FP' (hH.add (UnaryFn.const 1))
    (LeadingCode.domainRankCodeS_FP hZ' hAffine hG.lift hN.lift hN.lift)

open SkewFP Matrix

private theorem sampleRankBorderBlock {z : List Bool} {g m p q l i j : ℕ}
    (sys : LinSystem (F.K z) (Fin g) (Fin m) (Fin q) (Fin p))
    (hl : l < 2 * g + 1) (hi : i < m + p) (hj : j < m + q) :
    blockOf (F.w z) (sysCode F z sys) (l * ((m + p) * (m + q)) + (i * (m + q) + j)) =
      F.enc z (bordAt F z sys l i j) := by
  have ht : i * (m + q) + j < (m + p) * (m + q) :=
    (Nat.add_lt_add_left hj _).trans_le (by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hi))
  obtain ⟨hd, hm⟩ := FieldCode.div_mod_pos (a := i) hj
  rw [blockOf_sysCode sys hl ht, hd, hm]

private theorem sampleRankAffEntS_direct {z : List Bool} {g h m p q : ℕ}
    (sys : LinSystem (F.K z) (Fin (g + h)) (Fin m) (Fin q) (Fin p))
    {f a i j : ℕ} (hf : f ≤ h) (ha : a ≤ g) :
    sampleRankAffEntS F z (sysCode F z sys) g m p q f a i j =
      F.enc z (if f = 0 ∨ a = 0 then
        bordAt F z sys (2 * (if f = 0 then a else g + f) - 1) i j else 0) := by
  unfold sampleRankAffEntS
  by_cases hz : f = 0 ∨ a = 0
  · by_cases hij : i < m + p ∧ j < m + q
    · rw [ite_eq_left ⟨hij.1, hij.2, hz⟩, ite_eq_left hz]
      exact sampleRankBorderBlock F sys (by split_ifs <;> omega) hij.1 hij.2
    · have hNot : ¬(i < m + p ∧ j < m + q ∧ (f = 0 ∨ a = 0)) :=
        fun h => hij ⟨h.1, h.2.1⟩
      rw [ite_eq_right hNot, ite_eq_left hz, bordAt, dite_eq_right hij, F.zero_eq]
  · simp only [hz, and_false, ite_false, F.zero_eq]

/-- The padded positive-slot coefficient matrices represented by the packed rank input. -/
def sampleRankPositivePencil {z : List Bool} {g h m p q : ℕ}
    (sys : LinSystem (F.K z) (Fin (g + h)) (Fin m) (Fin q) (Fin p)) :
    Option (Fin g ⊕ Fin h) → Matrix (Fin (max (m + p) (m + q))) (Fin (max (m + p) (m + q))) (F.K z)
  | none => fun i j => bordAt F z sys 0 i.val j.val
  | some (.inl l) => fun i j => bordAt F z sys (2 * l.val + 1) i.val j.val
  | some (.inr l) => fun i j => bordAt F z sys (2 * (g + l.val) + 1) i.val j.val

private theorem sampleRankAffEntS_eq {z : List Bool} {g h m p q : ℕ}
    (sys : LinSystem (F.K z) (Fin (g + h)) (Fin m) (Fin q) (Fin p))
    (f : Fin (h + 1)) (a : Fin (g + 1))
    (i j : Fin (max (m + p) (m + q))) :
    sampleRankAffEntS F z (sysCode F z sys) g m p q f.val a.val i.val j.val =
      F.enc z (lastGroupCoeffAffine (sampleRankPositivePencil F sys)
        (finSuccEquiv h f) (finSuccEquiv g a) i j) := by
  rw [sampleRankAffEntS_direct F sys (Nat.le_of_lt_succ f.isLt) (Nat.le_of_lt_succ a.isLt)]
  congr 1
  refine Fin.cases ?_ (fun f' => ?_) f
  · refine Fin.cases ?_ (fun a' => ?_) a
    · simp [finSuccEquiv_zero, lastGroupCoeffAffine, sampleRankPositivePencil]
    · simp only [Fin.val_zero, Fin.val_succ, finSuccEquiv_zero, finSuccEquiv_succ,
        lastGroupCoeffAffine, Option.map_some, sampleRankPositivePencil, true_or, ite_true]
      rw [show 2 * (a'.val + 1) - 1 = 2 * a'.val + 1 by omega]
  · refine Fin.cases ?_ (fun a' => ?_) a
    · simp only [Fin.val_zero, Fin.val_succ, finSuccEquiv_zero, finSuccEquiv_succ,
        lastGroupCoeffAffine, sampleRankPositivePencil, or_true, Nat.succ_ne_zero,
        ite_true, ite_false]
      rw [show 2 * (g + (f'.val + 1)) - 1 = 2 * (g + f'.val) + 1 by omega]
    · simp [finSuccEquiv_succ, lastGroupCoeffAffine]

/-- The packed rank input realizes the split and padded positive-slot matrices exactly. -/
theorem sampleRankSystemsS_eq {z : List Bool} {g h m p q : ℕ}
    (sys : LinSystem (F.K z) (Fin (g + h)) (Fin m) (Fin q) (Fin p)) :
    let n := max (m + p) (m + q)
    sampleRankSystemsS F z (sysCode F z sys) g h m p q =
      sysListCode F z g (n + n) n (fun f : Fin (h + 1) =>
        LeadingCode.domainRankSys
          (lastGroupCoeffAffine (sampleRankPositivePencil F sys) (finSuccEquiv h f))) := by
  let n := max (m + p) (m + q)
  apply lastGroupSystemsS_eq
  intro f
  unfold sampleRankAffCode LeadingCode.domainAffineCode subCode
  refine List.flatMap_congr fun u hu => ?_
  have hu' : u < (g + 1) * (n * n) := List.mem_range.mp hu
  have hn : 0 < n := by
    by_contra h0
    have he : n = 0 := by omega
    simp [he] at hu'
  have hA : u / (n * n) < g + 1 := div_lt_of_lt_mul' hu'
  have hn₂ : 0 < n * n := Nat.mul_pos hn hn
  have hI : u % (n * n) / n < n := div_lt_of_lt_mul' (Nat.mod_lt u hn₂)
  have hJ : u % (n * n) % n < n := Nat.mod_lt _ hn
  rw [yAt, dite_eq_left ⟨hA, hI, hJ⟩]
  exact sampleRankAffEntS_eq F sys f ⟨_, hA⟩ ⟨_, hI⟩ ⟨_, hJ⟩

end Counting.FPNormRank
