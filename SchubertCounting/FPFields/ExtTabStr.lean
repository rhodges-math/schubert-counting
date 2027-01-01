module

public import SchubertCounting.FPFields.ExtTab
public import SchubertCounting.FPFields.TabCode

/-!
# The structure constants of `K[X]/(f)` on codes

For a field `K` with a basis `b` over `𝔽_p` (structure constants coded by `tK`) and a monic
`f` of degree `n` over `K`, `FPFields.extTab` computes the code of the structure constants of the
tower basis `bᵢ θ^j` of `K[X]/(f)` (`FPFields.towB`) from `tK` and the codes of the remainders
`X^m mod f`, `m < 2n - 1` (`FPFields.extTab_enc`), in polynomial time
(`FPFields.extTab_FP`). When `f` is irreducible these are the structure constants of a basis of
`GaloisField p (n D)` (`FPFields.validTab_towB`). The code of an element of `K[X]/(f)` in the
tower basis is the list of the codes of its coefficients (`FPFields.eltEnc_towB`).
-/

@[expose] public section

namespace FPFields

open Polynomial Complexity LinearProgramming FPLinearAlgebra Finset

/-- Splitting a range of length `m D` into `m` blocks of length `D`. -/
theorem flatMap_range_mul (m D : ℕ) (g : ℕ → List Bool) :
    (List.range (m * D)).flatMap g =
      (List.range m).flatMap fun a => (List.range D).flatMap fun k => g (a * D + k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, List.range_add, List.flatMap_append, ih, List.range_succ,
      List.flatMap_append, List.flatMap_map, List.flatMap_singleton]

/-- Reading a polynomial-time family at a polynomial-time index. -/
theorem comp_idx_FP {g : List Bool → ℕ → List Bool}
    (hg : (fun y => g (pairFst y) (pairSnd y).length) ∈ FP) {Q : List Bool → List Bool}
    {M : List Bool → ℕ} (hQ : Q ∈ FP) (hM : UnaryFn M) : (fun q => g (Q q) (M q)) ∈ FP :=
  mem_FP_of_eq (mem_FP_comp (mem_FP_pair hQ (hM.replicate_mem_FP true)) hg) fun q => by
    simp only [Function.comp_apply, pairFst_pair, pairSnd_pair, List.length_replicate]

variable {p : ℕ} [NeZero p]

/-- The block of the products `bᵢ bⱼ` in a table code. -/
theorem blockOf_tabEnc {D : ℕ} (T : ℕ → ℕ → ℕ → ZMod p) {i j : ℕ} (hi : i < D) (hj : j < D) :
    blockOf (D * p) (tabEnc p D T) (i * D + j) =
      (List.range D).flatMap fun k => ucode p (T i j k).val := by
  rw [tabEnc, flatMap_range_mul (D * D) D, blockOf_flatMap
    (fun _ => length_flatMap_range_const _ _ _ fun _ => length_ucode (ZMod.val_lt _).le) _ _
    (by nlinarith)]
  refine List.flatMap_congr fun k hk => ?_
  have hk' := List.mem_range.mp hk
  rw [(tpos_div_mod hj hk').1, (tpos_div_mod hj hk').2.1, (tpos_div_mod hj hk').2.2]

variable {K : Type*} [Field K] [Algebra (ZMod p) K] {D : ℕ} (bK : Module.Basis (Fin D) (ZMod p) K)
  {f : K[X]} (hf : f.Monic) {n : ℕ} (hn : f.natDegree = n)

omit [NeZero p] in
/-- **Codes in the tower basis** are the lists of the codes of the coefficients. -/
theorem eltEnc_towB (x : AdjoinRoot f) :
    eltEnc p (towB bK hf hn) x =
      (List.range n).flatMap fun j => eltEnc p bK (crd (powB hf hn) x j) := by
  rw [eltEnc, flatMap_range_mul]
  refine List.flatMap_congr fun j hj => List.flatMap_congr fun i hi => ?_
  have hj' := List.mem_range.mp hj
  have hi' := List.mem_range.mp hi
  rw [crd_towB bK hf hn x (by nlinarith), Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
    Nat.div_eq_of_lt hi', Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi']

/-- **The structure constants of `K[X]/(f)` on codes**, from the table `tK` of `K` and the codes
`pmf m` of the remainders `X^m mod f`. -/
def extTab (p D n : ℕ) (tK : List Bool) (pmf : ℕ → List Bool) : List Bool :=
  (List.range (n * D * (n * D) * (n * D))).flatMap fun t =>
    ucode p (cv p (tmul p D tK
      (blockOf (D * p) tK (t / (n * D) / (n * D) % D * D + t / (n * D) % (n * D) % D))
      (blockOf (D * p) (pmf (t / (n * D) / (n * D) / D + t / (n * D) % (n * D) / D))
        (t % (n * D) / D))) (t % (n * D) % D))

/-- **The structure constants of `K[X]/(f)` are computed on codes.** -/
theorem extTab_enc :
    extTab p D n (tabEnc p D (tabOf bK))
      (fun m => (List.range n).flatMap fun s => eltEnc p bK ((X ^ m %ₘ f).coeff s)) =
        tabEnc p (n * D) (tabOf (towB bK hf hn)) := by
  refine List.flatMap_congr fun t ht => ?_
  have ht' := List.mem_range.mp ht
  set M := n * D
  have hM : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · rw [h] at ht'; omega
    · exact h
  have hD : 0 < D := Nat.pos_of_mul_pos_left hM
  have hu : t / M / M < M := Nat.div_lt_of_lt_mul (Nat.div_lt_of_lt_mul (by
    rw [Nat.mul_comm M (M * M)]; exact ht'))
  have hv : t / M % M < M := Nat.mod_lt _ hM
  have hw : t % M < M := Nat.mod_lt _ hM
  have hlt : ∀ {u}, u < M → u / D < n := fun h => Nat.div_lt_of_lt_mul (by
    rw [Nat.mul_comm]; exact h)
  rw [blockOf_tabEnc _ (Nat.mod_lt _ hD) (Nat.mod_lt _ hD), blockOf_flatMap
    (fun _ => length_eltEnc bK _) _ _ (hlt hw)]
  have hprod : ((List.range D).flatMap fun k => ucode p (tabOf bK (t / M / M % D)
      (t / M % M % D) k).val) = eltEnc p bK (bv bK (t / M / M % D) * bv bK (t / M % M % D)) := rfl
  rw [hprod, tmul_enc, cv_eltEnc bK _ (Nat.mod_lt _ hD), tabOf_towB bK hf hn hu hv hw]

/-- Structure constants are preserved by an isomorphism. -/
theorem tabOf_map {F₀ R R' : Type*} [CommRing F₀] [CommRing R] [CommRing R'] [Algebra F₀ R]
    [Algebra F₀ R'] {N : ℕ} (b : Module.Basis (Fin N) F₀ R) (e : R ≃ₐ[F₀] R') (i j k : ℕ) :
    tabOf (b.map e.toLinearEquiv) i j k = tabOf b i j k := by
  have hbv : ∀ i, bv (b.map e.toLinearEquiv) i = e (bv b i) := fun i => by
    unfold bv; split_ifs <;> simp
  unfold tabOf
  rw [hbv, hbv, ← map_mul]
  unfold crd
  split_ifs <;> simp

variable [Fact p.Prime]

omit [NeZero p] in
/-- **For irreducible `f`, the tower table is a valid table** of `GaloisField p (n D)`. -/
theorem validTab_towB [Fact (Irreducible f)] (hpos : 0 < n) (h1 : bv bK 0 = 1) (hD : 0 < D) :
    ValidTab p (n * D) (tabEnc p (n * D) (tabOf (towB bK hf hn))) := by
  have hcard : Nat.card (AdjoinRoot f) = p ^ (n * D) := by
    rw [Nat.card_congr (towB bK hf hn).equivFun.toEquiv, Nat.card_fun, Nat.card_zmod,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  set e := GaloisField.algEquivGaloisField p (n * D) hcard
  refine ⟨(towB bK hf hn).map e.toLinearEquiv, ?_, ?_⟩
  · have : bv ((towB bK hf hn).map e.toLinearEquiv) 0 = e (bv (towB bK hf hn) 0) := by
      unfold bv; split_ifs <;> simp
    rw [this, bv_towB_zero bK hf hn hpos h1 hD, map_one]
  · unfold tabEnc
    refine List.flatMap_congr fun t _ => ?_
    rw [tabOf_map]

/-! ### Polynomial time -/

/-- **The structure constants of `K[X]/(f)` are computed in polynomial time.** -/
theorem extTab_FP {Pp Dd Nn : List Bool → ℕ} {TK : List Bool → List Bool}
    {pmf : List Bool → ℕ → List Bool} (hP : UnaryFn Pp) (hD : UnaryFn Dd) (hN : UnaryFn Nn)
    (hT : TK ∈ FP) (hpm : (fun y => pmf (pairFst y) (pairSnd y).length) ∈ FP) :
    (fun q => extTab (Pp q) (Dd q) (Nn q) (TK q) (pmf q)) ∈ FP := by
  have c1 : (fun y : List Bool => pairFst y) ∈ FP := pairFst_mem_FP
  have hp1 := hP.comp c1
  have hd1 := hD.comp c1
  have hM1 := (hN.comp c1).mul hd1
  have hT1 := mem_FP_comp c1 hT
  have ht := UnaryFn.idx
  have hu := (ht.div hM1).div hM1
  have hv := (ht.div hM1).mod hM1
  have hw := ht.mod hM1
  have hX := blockOf_mem_FP (hd1.mul hp1) hT1 (((hu.mod hd1).mul hd1).add (hv.mod hd1))
  have hpmf : (fun y => pmf (pairFst y) ((pairSnd y).length / (Nn (pairFst y) * Dd (pairFst y)) /
      (Nn (pairFst y) * Dd (pairFst y)) / Dd (pairFst y) + (pairSnd y).length /
        (Nn (pairFst y) * Dd (pairFst y)) % (Nn (pairFst y) * Dd (pairFst y)) / Dd (pairFst y)))
      ∈ FP := comp_idx_FP hpm c1 ((hu.div hd1).add (hv.div hd1))
  have hY := blockOf_mem_FP (hd1.mul hp1) hpmf (hw.div hd1)
  exact flatMap_range_mem_FP' (((hN.mul hD).mul (hN.mul hD)).mul (hN.mul hD))
    (ucode_FP hp1 (cv_unary hp1 (tmul_FP hp1 hd1 hT1 hX hY) (hw.mod hd1)))

end FPFields
