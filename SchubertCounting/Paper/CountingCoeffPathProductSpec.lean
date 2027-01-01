module

public import SchubertCounting.Paper.CountingCoeffPathProductCode

/-!
# Semantics of coded path products

The loop keeps a padded code of the product system. Each round appends one full
affine factor, and the output is the ordered product of the matrix outputs.
-/

@[expose] public section

namespace Counting

open SkewFields FPLinearAlgebra LinearProgramming SkewFP LeadingCode Matrix

private theorem coeffPathStates_succ (base factor n i : ℕ) :
    coeffPathStates base factor n (i + 1) = coeffPathStates base factor n i + (n + factor) := rfl

private theorem coeffPathSystemWidth_mono (F : FieldCode) (z : List Bool) (g n : ℕ)
    {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    coeffPathSystemWidth F z g m₁ n ≤ coeffPathSystemWidth F z g m₂ n := by
  unfold coeffPathSystemWidth
  gcongr

private theorem coeffPathStates_mono (base factor n : ℕ) {i j : ℕ} (h : i ≤ j) :
    coeffPathStates base factor n i ≤ coeffPathStates base factor n j := by
  rw [coeffPathStates_eq, coeffPathStates_eq]
  gcongr

private theorem length_coeffPathSystemCode (F : FieldCode) (z : List Bool) {g m n : ℕ}
    (X : LinSystem (F.K z) (Fin g) (Fin m) (Fin n) (Fin n)) :
    (sysCode F z X).length = coeffPathSystemWidth F z g m n := by
  unfold sysCode coeffPathSystemWidth
  exact length_flatMap_range_const _ _ _ fun _ => F.length_enc z _

private theorem take_fitTo_code {s : List Bool} {cap width : ℕ} (h : s.length = width)
    (hcap : width ≤ cap) : (fitTo cap s).take width = s := by
  rw [fitTo, List.take_take, min_eq_left hcap,
    List.take_append_of_le_length (by rw [h]), List.take_of_length_le (by rw [h])]

private theorem coeffPathPrefix_spec (F : FieldCode) (z : List Bool) {g base m n : ℕ}
    (a : Fin g → ℤ)
    (X : LinSystem (F.K z) (Fin g) (Fin base) (Fin n) (Fin n))
    (Xi : Matrix (Fin base) (Fin base) (SeriesField (F.K z) (Fin g) a))
    (hX₁ : X.square a * Xi = 1) (hX₂ : Xi * X.square a = 1)
    (A : ℕ → LinSystem (F.K z) (Fin g) (Fin m) (Fin n) (Fin n))
    (Ai : ℕ → Matrix (Fin m) (Fin m) (SeriesField (F.K z) (Fin g) a))
    (l cap : ℕ) (hcap : coeffPathSystemWidth F z g (coeffPathStates base m n l) n ≤ cap)
    (hA : ∀ i < l, (A i).square a * Ai i = 1 ∧ Ai i * (A i).square a = 1) :
    ∃ (Y : LinSystem (F.K z) (Fin g) (Fin (coeffPathStates base m n l)) (Fin n) (Fin n))
      (Yi : Matrix (Fin (coeffPathStates base m n l)) (Fin (coeffPathStates base m n l))
        (SeriesField (F.K z) (Fin g) a)),
      loopN (fun i state => coeffPathJoinStep F z (sysCode F z (A i)) state g base m n cap i) l
          (fitTo cap (sysCode F z X)) = fitTo cap (sysCode F z Y) ∧
      Y.square a * Yi = 1 ∧ Yi * Y.square a = 1 ∧
      Y.outMat a * Yi * Y.inMat a = (X.outMat a * Xi * X.inMat a) *
        ((List.range l).map fun i => (A i).outMat a * Ai i * (A i).inMat a).prod := by
  induction l with
  | zero =>
    simp only [coeffPathStates, loopN_zero, List.range_zero,
      List.map_nil, List.prod_nil, Matrix.mul_one]
    exact ⟨X, Xi, rfl, hX₁, hX₂, rfl⟩
  | succ l ih =>
    have hwidth := (coeffPathSystemWidth_mono F z g n
      (coeffPathStates_mono base m n (Nat.le_succ l))).trans hcap
    obtain ⟨Y, Yi, hy, hY₁, hY₂, hVal⟩ := ih hwidth fun i hi => hA i (by omega)
    obtain ⟨hA₁, hA₂⟩ := hA l (Nat.lt_succ_self l)
    obtain ⟨hp₁, hp₂⟩ := joinFinInv_spec Y (A l) a hY₁ hY₂ hA₁ hA₂
    refine ⟨joinFin Y (A l), joinFinInv Y (A l) a Yi (Ai l), ?_, hp₁, hp₂, ?_⟩
    · rw [loopN_succ, hy]
      change fitTo cap (joinCode F z
        ((fitTo cap (sysCode F z Y)).take
          (coeffPathSystemWidth F z g (coeffPathStates base m n l) n))
        (sysCode F z (A l)) g (coeffPathStates base m n l) n m n n) =
        fitTo cap (sysCode F z (joinFin Y (A l)))
      rw [take_fitTo_code (length_coeffPathSystemCode F z Y) hwidth, joinCode_eq]
    · change (joinFin Y (A l)).outMat a * joinFinInv Y (A l) a Yi (Ai l) *
          (joinFin Y (A l)).inMat a = _
      rw [joinFin_value, hVal, List.range_succ, List.map_append, List.prod_append,
        List.map_singleton, List.prod_singleton, Matrix.mul_assoc]

/-- The polynomial-time chain code represents the ordered product, with linear growth in
the number of states. -/
theorem coeffPathProductS_spec (F : FieldCode) (z : List Bool) {g base m n : ℕ}
    (a : Fin g → ℤ)
    (X : LinSystem (F.K z) (Fin g) (Fin base) (Fin n) (Fin n))
    (Xi : Matrix (Fin base) (Fin base) (SeriesField (F.K z) (Fin g) a))
    (hX₁ : X.square a * Xi = 1) (hX₂ : Xi * X.square a = 1)
    (A : ℕ → LinSystem (F.K z) (Fin g) (Fin m) (Fin n) (Fin n))
    (Ai : ℕ → Matrix (Fin m) (Fin m) (SeriesField (F.K z) (Fin g) a))
    (l : ℕ) (hA : ∀ i < l, (A i).square a * Ai i = 1 ∧ Ai i * (A i).square a = 1) :
    ∃ (Y : LinSystem (F.K z) (Fin g) (Fin (coeffPathStates base m n l)) (Fin n) (Fin n))
      (Yi : Matrix (Fin (coeffPathStates base m n l)) (Fin (coeffPathStates base m n l))
        (SeriesField (F.K z) (Fin g) a)),
      coeffPathProductS F z (sysCode F z X) (fun i => sysCode F z (A i)) g base m n l =
        sysCode F z Y ∧
      Y.square a * Yi = 1 ∧ Yi * Y.square a = 1 ∧
      Y.outMat a * Yi * Y.inMat a = (X.outMat a * Xi * X.inMat a) *
        ((List.range l).map fun i => (A i).outMat a * Ai i * (A i).inMat a).prod := by
  obtain ⟨Y, Yi, hy, hY₁, hY₂, hVal⟩ :=
    coeffPathPrefix_spec F z a X Xi hX₁ hX₂ A Ai l _ le_rfl hA
  refine ⟨Y, Yi, ?_, hY₁, hY₂, hVal⟩
  unfold coeffPathProductS
  rwa [fitTo_of_length (length_coeffPathSystemCode F z Y)] at hy

end Counting
