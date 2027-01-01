module

public import SchubertCounting.Paper.CountingPreserve2Corner

/-! # Proposition 7.48 (preservation of output orders)

For a tuple `T` satisfying the conclusion of Proposition 7.40 and a tuple `S` over `K` at which
every pencil over `𝔅` invertible at `T` is invertible, the outputs `f(𝖦)`, `f(T)`, `f(S)` of a
pencil `A` with `A(𝖦)` invertible have the same minimum entry order, with invertible initial
matrices when `f(𝖦) ≠ 0`.

The proof follows the text: basis changes of (7.49) exist (`exists_outBasis`); by (7.50) each
output is `π^{d_r+d_c}` times the bottom-left block of `N(·)⁻¹` (`corner_eval`); if the sums
`d_r + d_c` are unbounded above the outputs vanish, and otherwise a maximizing pair has `L(T)`
invertible (`outBasis_succ`), so the bottom-left blocks of `N̄(·)⁻¹` are invertible
(`cornerBlock_isUnit`).
-/

@[expose] public section

namespace Counting.Preserve

open Matrix Module SkewFields CentralMultivar FixedJoin

noncomputable section

variable {K R R₀ : Type*} [Field K] [DivisionRing R] [Algebra K R] [DivisionRing R₀]
  {m n a s H : ℕ}

private theorem mapL_id_comp {c : ℕ} (η : Fin c → Laur R) : mapL (RingHom.id R) ∘ η = η :=
  funext fun _ => laur_ext fun j => coeffL_mapL (φ := RingHom.id R) _ j

/-- A tuple passing the square test of Proposition 7.40 with `s ≥ 1` and `h > 0` has positive
size `h_*`. -/
theorem SquareTest.size_pos {e₀ : R →+* R₀} {T : Fin m → Matrix (Fin n) (Fin n) K}
    (hT : SquareTest e₀ T s H) (hs : 1 ≤ s) (hH : 0 < H) : 0 < n := by
  by_contra hn
  have hn0 : n = 0 := by omega
  subst hn0
  have hu : IsUnit (tensMat (fun _ => (0 : Matrix (Fin 1) (Fin 1) R)) (optLetter T)) :=
    isUnit_of_subsingleton _
  have hg := ((hT 1 hs _).1).mpr hu
  have h0 : sqGeneric (fun _ : Option (Fin m) => (0 : Matrix (Fin 1) (Fin 1) R)) H = 0 := by
    refine Matrix.ext fun x y => ?_
    simp [sqGeneric, divisionPencilTensor]
  have : NeZero H := ⟨by omega⟩
  rw [h0] at hg
  exact not_isUnit_zero hg

/-- **Proposition 7.48 (preservation of output orders).** Let `T` be a tuple of size `h_*` over
`K` satisfying the conclusion of Proposition 7.40 at size `h > 0`, with `𝔅_F` free over `𝔅` on
elements commuting with `𝔅`. Let `S` be a tuple of size `p ≥ 1` over `K` such that every pencil
over `𝔅` of size at most `s` invertible at `T` is invertible at `S`. Let `A` be a pencil of size
`1 ≤ a ≤ s` over `𝔅((π))` with `A(𝖦)` invertible, and `η_r`, `η_c` a row and a column. Then
`A(T)` and `A(S)` are invertible, the outputs `f(𝖦)`, `f(T)`, `f(S)` have the same minimum entry
order, and if `f(𝖦) ≠ 0` their initial matrices are invertible. -/
theorem preservation_outOrders_at {e₀ : R →+* R₀} (he : HasCentralBasis e₀)
    {T : Fin m → Matrix (Fin n) (Fin n) K} (hT : SquareTest e₀ T s H) (hH : 0 < H) {p : ℕ}
    (hp : 0 < p) (S : Fin m → Matrix (Fin p) (Fin p) K)
    (hS : ∀ c ≤ s, ∀ C : Option (Fin m) → Matrix (Fin c) (Fin c) R,
      IsUnit (tensMat C (optLetter T)) → IsUnit (tensMat C (optLetter S)))
    (A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur R)) (ha1 : 1 ≤ a) (ha : a ≤ s)
    (hA : IsUnit (genEval A H)) (ηr ηc : Fin a → Laur R) :
    let fG := outMat (genEval A H) (mapL foldedFractionConst ∘ ηr) (mapL foldedFractionConst ∘ ηc)
    let fT := outMat (tensMat A (optLetter T)) ηr ηc
    let fS := outMat (tensMat A (optLetter S)) ηr ηc
    IsUnit (tensMat A (optLetter T)) ∧ IsUnit (tensMat A (optLetter S)) ∧
      minOrd fG = minOrd fT ∧ minOrd fT = minOrd fS ∧
        (fG ≠ 0 → IsUnit (initMat fG) ∧ IsUnit (initMat fT) ∧ IsUnit (initMat fS)) := by
  intro fG fT fS
  classical
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  have hn := hT.size_pos (by omega) hH
  have hAT := isUnit_tuple_of_generic he hT hH A ha hA
  set φG := foldedFractionConst (D := R) (ι := FoldedPassiveVar m H)
  set YT : Option (Fin m) → Matrix (Fin n) (Fin n) R :=
    fun j => (optLetter T j).map (algebraMap K R)
  set YS : Option (Fin m) → Matrix (Fin p) (Fin p) R :=
    fun j => (optLetter S j).map (algebraMap K R)
  have eT : letterTensorLaur (RingHom.id R) A YT = tensMat A (optLetter T) :=
    (tensMat_eq_laur A T).symm
  have eS : letterTensorLaur (RingHom.id R) A YS = tensMat A (optLetter S) :=
    (tensMat_eq_laur A S).symm
  -- the three evaluations for one pair of basis changes of (7.49)
  have key : ∀ P Q dr dc, IsOutBasis T A ηr ηc P Q dr dc →
      IsUnit (tensMat A (optLetter S)) ∧
      (∃ Z, IsIntMat Z ∧ redMat Z = cornerBlock (Ring.inverse
          (sqGeneric (fun i => redMat (P * A i * Q)) H)) ∧
        fG = (piPow (dr + dc) : Laur (Frac R (FoldedPassiveVar m H))) • Z) ∧
      (∃ Z, IsIntMat Z ∧ redMat Z = cornerBlock (Ring.inverse
          (tensMat (fun i => redMat (P * A i * Q)) (optLetter T))) ∧
        fT = (piPow (dr + dc) : Laur R) • Z) ∧
      (∃ Z, IsIntMat Z ∧ redMat Z = cornerBlock (Ring.inverse
          (tensMat (fun i => redMat (P * A i * Q)) (optLetter S))) ∧
        fS = (piPow (dr + dc) : Laur R) • Z) := by
    intro P Q dr dc hB
    obtain ⟨hP, hQ, hN, hNr, hr, hc⟩ := hB
    have hNG : IsUnit (sqGeneric (fun i => redMat (P * A i * Q)) H) :=
      ((hT (b + 1) ha _).1).mpr hNr
    have hNS := hS (b + 1) ha _ hNr
    obtain ⟨-, ZG, hZG, hZGr, hfG⟩ :=
      corner_eval φG _ scalarCentralTuple_comm hP hQ hN hNG hr hc
    obtain ⟨-, ZT, hZT, hZTr, hfT⟩ :=
      corner_eval (RingHom.id R) YT (algebraMap_commute T) hP hQ hN hNr hr hc
    obtain ⟨hAS, ZS, hZS, hZSr, hfS⟩ :=
      corner_eval (RingHom.id R) YS (algebraMap_commute S) hP hQ hN hNS hr hc
    rw [eT, mapL_id_comp, mapL_id_comp] at hfT
    rw [eS, mapL_id_comp, mapL_id_comp] at hfS
    rw [eS] at hAS
    exact ⟨hAS, ⟨ZG, hZG, hZGr, hfG⟩, ⟨ZT, hZT, hZTr, hfT⟩, ⟨ZS, hZS, hZSr, hfS⟩⟩
  -- a zero row or column
  by_cases h0 : ηr = 0 ∨ ηc = 0
  · obtain ⟨P, Q, hP, hQ, hN, hNr⟩ := integral_normalization_at he hT.tuple A ha hAT
    have hAS : IsUnit (tensMat A (optLetter S)) := by
      rw [← eS]
      exact isUnit_eval_of_normalized (RingHom.id R) YS (algebraMap_commute S) hP hQ hN
        (hS (b + 1) ha _ hNr)
    have hz : fG = 0 ∧ fT = 0 ∧ fS = 0 := by
      rcases h0 with h | h <;> subst h
      · refine ⟨?_, outMat_zero_row _ _, outMat_zero_row _ _⟩
        have e : (mapL φG ∘ (0 : Fin (b + 1) → Laur R)) = 0 := funext fun _ => map_zero _
        change outMat (genEval A H) (mapL φG ∘ 0) _ = 0
        rw [e, outMat_zero_row]
      · refine ⟨?_, outMat_zero_col _ _, outMat_zero_col _ _⟩
        have e : (mapL φG ∘ (0 : Fin (b + 1) → Laur R)) = 0 := funext fun _ => map_zero _
        change outMat (genEval A H) _ (mapL φG ∘ 0) = 0
        rw [e, outMat_zero_col]
    rw [hz.1, hz.2.1, hz.2.2, minOrd_zero, minOrd_zero, minOrd_zero]
    exact ⟨hAT, hAS, rfl, rfl, fun h => absurd rfl h⟩
  push Not at h0
  obtain ⟨P₀, Q₀, dr₀, dc₀, hB₀⟩ := exists_outBasis he hT.tuple A ha hAT h0.1 h0.2
  have hAS := (key _ _ _ _ hB₀).1
  set Good : ℤ → Prop := fun d => ∃ P Q dr dc, IsOutBasis T A ηr ηc P Q dr dc ∧ d = dr + dc
  by_cases hbdd : ∃ M : ℤ, ∀ z, Good z → z ≤ M
  · obtain ⟨d, ⟨P, Q, dr, dc, hB, rfl⟩, hmax⟩ :=
      Int.exists_greatest_of_bdd hbdd ⟨_, P₀, Q₀, dr₀, dc₀, hB₀, rfl⟩
    obtain ⟨-, ⟨ZG, hZG, hZGr, hfG⟩, ⟨ZT, hZT, hZTr, hfT⟩, ⟨ZS, hZS, hZSr, hfS⟩⟩ :=
      key _ _ _ _ hB
    have hNr := hB.2.2.2.1
    have hLT : IsUnit (tensMat (delPencil fun i => redMat (P * A i * Q)) (optLetter T)) := by
      by_contra hL
      obtain ⟨P', Q', hB'⟩ := outBasis_succ he hT.tuple hn (by omega) hB hL
      have := hmax _ ⟨P', Q', dr, dc + 1, hB', rfl⟩
      omega
    have hLG : IsUnit (sqGeneric (delPencil fun i => redMat (P * A i * Q)) H) :=
      ((hT b (by omega) _).1).mpr hLT
    have hLS := hS b (by omega) _ hLT
    have hNG : IsUnit (sqGeneric (fun i => redMat (P * A i * Q)) H) :=
      ((hT (b + 1) ha _).1).mpr hNr
    have hNS := hS (b + 1) ha _ hNr
    have oG := orders_of_corner hH hfG hZG (by
      rw [hZGr]
      exact cornerBlock_isUnit hNG (by rw [sqGeneric, submatrix_tensor]; exact hLG))
    have oT := orders_of_corner hn hfT hZT (by
      rw [hZTr]
      exact cornerBlock_isUnit hNr (by rw [tensMat_eq_tensor, submatrix_tensor]; exact hLT))
    have oS := orders_of_corner hp hfS hZS (by
      rw [hZSr]
      exact cornerBlock_isUnit hNS (by rw [tensMat_eq_tensor, submatrix_tensor]; exact hLS))
    exact ⟨hAT, hAS, by rw [oG.1, oT.1], by rw [oT.1, oS.1], fun _ => ⟨oG.2, oT.2, oS.2⟩⟩
  · push Not at hbdd
    have hz : fG = 0 ∧ fT = 0 ∧ fS = 0 := by
      have hk : ∀ k : ℤ, ∃ P Q dr dc, IsOutBasis T A ηr ηc P Q dr dc ∧ k ≤ dr + dc := by
        intro k
        obtain ⟨z, ⟨P, Q, dr, dc, hB, rfl⟩, hz⟩ := hbdd k
        exact ⟨P, Q, dr, dc, hB, hz.le⟩
      refine ⟨eq_zero_of_corners fun k => ?_, eq_zero_of_corners fun k => ?_,
        eq_zero_of_corners fun k => ?_⟩
      · obtain ⟨P, Q, dr, dc, hB, hk⟩ := hk k
        obtain ⟨Z, hZ, -, hf⟩ := (key _ _ _ _ hB).2.1
        exact ⟨_, hk, Z, hZ, hf⟩
      · obtain ⟨P, Q, dr, dc, hB, hk⟩ := hk k
        obtain ⟨Z, hZ, -, hf⟩ := (key _ _ _ _ hB).2.2.1
        exact ⟨_, hk, Z, hZ, hf⟩
      · obtain ⟨P, Q, dr, dc, hB, hk⟩ := hk k
        obtain ⟨Z, hZ, -, hf⟩ := (key _ _ _ _ hB).2.2.2
        exact ⟨_, hk, Z, hZ, hf⟩
    rw [hz.1, hz.2.1, hz.2.2, minOrd_zero, minOrd_zero, minOrd_zero]
    exact ⟨hAT, hAS, rfl, rfl, fun h => absurd rfl h⟩

end

end Counting.Preserve
