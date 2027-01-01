module

public import SchubertCounting.Paper.CountingCompletionStrictTwist
public import SchubertCounting.Paper.CountingCompletionStrictImage
public import SchubertCounting.Paper.CountingOptimizer

/-!
# The substitution `π ↦ λ⁻¹π`, `U_i ↦ λ^{a_i} U_i`

For `λ ∈ K^×`, `σ_λ = substL a λ` acts on `𝔻_K((π))` by the weight twist `U_i ↦ λ^{a_i} U_i` on
the coefficients and `π^t ↦ λ^{-t} π^t`. It is a ring endomorphism with inverse `σ_{λ⁻¹}`
(`substL_inv`), it fixes the constants (`substL_constL`) and the letters `π^{a_i} U_i`
(`substL_letterL`), it preserves orders and integral series (`isIntL_substL`), determinant orders
(`IsOrdDet.substL`), and strictly normalized bases (`IsStrictBasis.substL`). Extension of the
constants also preserves strictly normalized bases (`IsStrictBasis.extendL`).
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

variable {K : Type} [Field K] {r : ℕ}

/-- `t ↦ λ^{-t}`, with values in the constants of `𝔻_K`. -/
noncomputable def piChar (lam : Kˣ) : Multiplicative ℤ →* SkewD K r :=
  (constD K r).toMonoidHom.comp ((Units.coeHom K).comp (zpowersHom Kˣ lam⁻¹))

/-- **The substitution `σ_λ`** of `𝔻_K((π))`: `π ↦ λ⁻¹ π` and `U_i ↦ λ^{a_i} U_i`. -/
noncomputable def substL (a : Fin r → ℤ) (lam : Kˣ) : Laur (SkewD K r) →+* Laur (SkewD K r) :=
  (twistHom (piChar lam) fun _ x => constD_comm _ x).comp (mapL (wtTwistD a lam))

variable (a : Fin r → ℤ) (lam : Kˣ)

/-- The coefficients of `σ_λ(x)`. -/
theorem coeffL_substL (x : Laur (SkewD K r)) (t : ℤ) :
    coeffL (substL a lam x) t = constD K r ((lam⁻¹ ^ t : Kˣ) : K) * wtTwistD a lam (coeffL x t) :=
  rfl

private theorem constD_zpow_zero : constD K r ((lam⁻¹ ^ (0 : ℤ) : Kˣ) : K) = 1 := by
  rw [zpow_zero, Units.val_one, map_one]

/-- `σ_λ` on constant series. -/
theorem substL_C (c : SkewD K r) : substL a lam (MNSeries.C c) = MNSeries.C (wtTwistD a lam c) := by
  refine laur_ext fun t => ?_
  rw [coeffL_substL, coeffL_C, coeffL_C]
  split_ifs with h
  · subst h; rw [constD_zpow_zero, one_mul]
  · rw [map_zero, mul_zero]

/-- `σ_λ` fixes the constants of `K`. -/
theorem substL_constL (c : K) : substL a lam (constL K r c) = constL K r c := by
  change substL a lam (MNSeries.C (constD K r c)) = MNSeries.C (constD K r c)
  rw [substL_C, wtTwistD_constD]

/-- `σ_λ(π^j) = λ^{-j} π^j`. -/
theorem substL_piPow (j : ℤ) :
    substL a lam (piPow j) = constL K r ((lam⁻¹ ^ j : Kˣ) : K) * piPow j := by
  refine laur_ext fun t => ?_
  rw [coeffL_substL, coeffL_piPow]
  change _ = coeffL (MNSeries.C (constD K r _) * piPow j) t
  rw [coeffL_C_mul, coeffL_piPow]
  split_ifs with h
  · rw [map_one, mul_one, mul_one, h]
  · rw [map_zero, mul_zero, mul_zero]

private theorem constL_inv_mul (j : ℤ) :
    constL K r ((lam⁻¹ ^ j : Kˣ) : K) * constL K r ((lam ^ j : Kˣ) : K) = 1 := by
  rw [← map_mul, ← Units.val_mul, ← mul_zpow, inv_mul_cancel, _root_.one_zpow, Units.val_one,
    map_one]

/-- `σ_λ` fixes the letters `π^{a_i} U_i`. -/
theorem substL_letterL (i : Fin r) : substL a lam (letterL K r a i) = letterL K r a i := by
  rw [letterL, map_mul, substL_piPow, substL_C, wtTwistD_letterD, map_mul]
  change constL K r _ * piPow (a i) * (constL K r ((lam ^ a i : Kˣ) : K) * _) = _
  rw [← mul_assoc, mul_assoc (constL K r _), ← constL_comm _ (piPow (a i)), ← mul_assoc,
    constL_inv_mul, one_mul]

/-- `σ_λ σ_{λ⁻¹} = 1`. -/
theorem substL_inv (x : Laur (SkewD K r)) : substL a lam (substL a lam⁻¹ x) = x := by
  refine laur_ext fun t => ?_
  rw [coeffL_substL, coeffL_substL, map_mul, wtTwistD_constD, ← mul_assoc, ← map_mul,
    ← Units.val_mul, inv_inv, ← mul_zpow, inv_mul_cancel, _root_.one_zpow, Units.val_one, map_one,
    one_mul]
  have := wtTwistD_inv a lam⁻¹ (coeffL x t)
  rwa [inv_inv] at this

/-- `σ_λ` preserves integral series. -/
theorem isIntL_substL {x : Laur (SkewD K r)} (hx : IsIntL x) : IsIntL (substL a lam x) :=
  fun t ht => by rw [coeffL_substL, hx t ht, map_zero, mul_zero]

/-- The coefficients of `σ_λ` vanish exactly where those of the argument vanish. -/
theorem coeffL_substL_eq_zero {x : Laur (SkewD K r)} {t : ℤ} (h : coeffL x t = 0) :
    coeffL (substL a lam x) t = 0 := by
  rw [coeffL_substL, h, map_zero, mul_zero]

/-- A diagonal of nonzero constants is a unit over `𝒪`. -/
theorem isIntUnit_constDiag {n : Type*} [Fintype n] [DecidableEq n] (c : n → Kˣ) :
    IsIntUnit (diagonal fun i => constL K r (c i : K)) := by
  refine ⟨fun i j => ?_, diagonal fun i => constL K r ((c i)⁻¹ : Kˣ), fun i j => ?_, ?_, ?_⟩
  · rw [diagonal_apply]; split_ifs; exacts [isIntL_C _, isIntL_zero]
  · rw [diagonal_apply]; split_ifs; exacts [isIntL_C _, isIntL_zero]
  · rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i; rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  · rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i; rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]

/-- `σ_λ(diag(π^{μ_i})) = diag(π^{μ_i}) diag(λ^{-μ_i})`. -/
theorem substL_diagonal_piPow {n : Type*} [Fintype n] [DecidableEq n] (μ : n → ℤ) :
    (diagonal fun i => (piPow (μ i) : Laur (SkewD K r))).map (substL a lam) =
      (diagonal fun i => piPow (μ i)) *
        diagonal fun i => constL K r ((lam⁻¹ ^ μ i : Kˣ) : K) := by
  rw [diagonal_map (map_zero _), diagonal_mul_diagonal]
  congr 1
  funext i
  rw [substL_piPow, constL_comm]

/-- `σ_λ` preserves determinant orders. -/
theorem IsOrdDet.substL {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n (Laur (SkewD K r))}
    {d : ℤ} (h : IsOrdDet M d) : IsOrdDet (M.map (Counting.substL a lam)) d := by
  obtain ⟨P, Q, μ, hP, hQ, rfl, hsum⟩ := h
  have hint := fun x (hx : IsIntL x) => isIntL_substL a lam hx
  refine ⟨P.map (Counting.substL a lam),
    (diagonal fun i => constL K r ((lam⁻¹ ^ μ i : Kˣ) : K)) * Q.map (Counting.substL a lam), μ,
    isIntUnit_map _ hint hP,
    IsIntUnit.mul (isIntUnit_constDiag fun i => lam⁻¹ ^ μ i) (isIntUnit_map _ hint hQ), ?_, hsum⟩
  rw [Matrix.map_mul, Matrix.map_mul, substL_diagonal_piPow, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.mul_assoc]

/-- `σ_λ` maps a strictly normalized basis of `W` to one of `σ_λ(W)`. -/
theorem IsStrictBasis.substL {s : ℕ} {W : Set (Fin s → Laur (SkewD K r))}
    {Lc : Matrix (Fin s) (Fin s) (Laur (SkewD K r))} {dd : Fin s → ℤ} (h : IsStrictBasis W Lc dd) :
    IsStrictBasis (vecMap (Counting.substL a lam) '' W) (Lc.map (Counting.substL a lam)) dd := by
  have hint := fun x (hx : IsIntL x) => isIntL_substL a lam hx
  refine ⟨?_, fun i j hij => ?_, fun i => ?_, fun i j hij t ht => ?_⟩
  · rw [← h.1, image_latOf _ (Counting.substL a lam⁻¹) hint (fun x hx => isIntL_substL a lam⁻¹ hx)
      (substL_inv a lam), Matrix.map_mul, substL_diagonal_piPow, ← Matrix.mul_assoc,
      latOf_mul_unit _ (isIntUnit_constDiag fun i => lam⁻¹ ^ dd i)]
  · rw [Matrix.map_apply, h.2.1 i j hij, map_zero]
  · rw [Matrix.map_apply, h.2.2.1 i, map_one]
  · rw [Matrix.map_apply, coeffL_substL_eq_zero a lam (h.2.2.2 i j hij t ht)]

section Extension

variable {k : Type} [Field k] [Algebra k K]

/-- Extension of the constants maps a strictly normalized basis of `W` to one of its extension. -/
theorem IsStrictBasis.extendL {s : ℕ} {W : Set (Fin s → Laur (SkewD k r))}
    {Lc : Matrix (Fin s) (Fin s) (Laur (SkewD k r))} {dd : Fin s → ℤ} (h : IsStrictBasis W Lc dd) :
    IsStrictBasis (extendSet K W) (Lc.map (extendL (k := k) K r)) dd := by
  refine ⟨?_, fun i j hij => ?_, fun i => ?_, fun i j hij t ht => ?_⟩
  · rw [← h.1, extendSet_latOf, Matrix.map_mul, diagonal_map (map_zero _)]
    congr 3
    funext i
    rw [extendL_eq_mapL, mapL_piPow]
  · rw [Matrix.map_apply, h.2.1 i j hij, map_zero]
  · rw [Matrix.map_apply, h.2.2.1 i, map_one]
  · rw [Matrix.map_apply, extendL_eq_mapL, coeffL_mapL, h.2.2.2 i j hij t ht, map_zero]

end Extension

end Counting
