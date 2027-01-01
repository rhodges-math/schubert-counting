module

public import SchubertCounting.Paper.CountingGenericThirdEntries
public import SchubertCounting.Paper.CountingFormulaBruhat
public import SchubertCounting.Paper.CountingThirdFlag

/-!
# The third chart at a general target (Theorem 4.5 (i))

At a general lower triangular `g = U P_{w₀} τ V` (4.3), every solution `(F, G)` of (2.7) has
`F = U H` with `H` in the chart (2.25) of `R_{a,v}`, `v = w₀ a'`, at nonzero parameters
(`thirdChart_of_generic`). The pair `(H, P_{w₀} G)` solves the problem (2.7) for
`(a, w₀ z; v)` at the target `P_{w₀} τ V P_{w₀}`, whose lower entries are again algebraically
independent (`algebraicIndependent_of_mem_adjoin`, `mem_adjoin_of_factor`), so the
transcendence-degree count `pairSolution_mem_charts` applies to it. Along the way, a nonempty
`R_{a,z}` forces `z ≤ a` (`bruhatLE_of_inRichardson`, by the subword property).
-/

@[expose] public section

namespace Counting

open Matrix Set BruhatIntervals.TypeA

variable {n : ℕ}

/-- The letters of `word` at the `up` and `down` steps. -/
def deodharSub : List (Fin (n - 1)) → List DeodharStep → List (Fin (n - 1))
  | [], _ => []
  | _ :: _, [] => []
  | i :: word, .up :: steps => i :: deodharSub word steps
  | _ :: word, .stay :: steps => deodharSub word steps
  | i :: word, .down :: steps => i :: deodharSub word steps

/-- `deodharSub` is a subword. -/
theorem deodharSub_sublist : ∀ (word : List (Fin (n - 1))) (steps : List DeodharStep),
    (deodharSub word steps).Sublist word
  | [], _ => List.Sublist.slnil
  | _ :: _, [] => List.nil_sublist _
  | i :: word, .up :: steps => (deodharSub_sublist word steps).cons_cons i
  | i :: word, .stay :: steps => (deodharSub_sublist word steps).cons i
  | i :: word, .down :: steps => (deodharSub_sublist word steps).cons_cons i

/-- The final permutation of a list of steps is the product of the subword `deodharSub`. -/
theorem deodharPerm_eq_wordPerm : ∀ (word : List (Fin (n - 1))) (steps : List DeodharStep),
    deodharPerm word steps = wordPerm (deodharSub word steps)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | i :: word, .up :: steps => by
      simp only [deodharPerm, deodharSub, wordPerm, List.map_cons, List.prod_cons]
      rw [deodharPerm_eq_wordPerm word steps, wordPerm]
  | i :: word, .stay :: steps => deodharPerm_eq_wordPerm word steps
  | i :: word, .down :: steps => by
      simp only [deodharPerm, deodharSub, wordPerm, List.map_cons, List.prod_cons]
      rw [deodharPerm_eq_wordPerm word steps, wordPerm]

section Field

variable {K : Type*} [Field K]

/-- **A nonempty open Richardson variety `R_{a,z}` has `z ≤ a`** (subword property): the
Deodhar cover writes a point as `L P_ρ b` with `ρ` the product of a subword of the insertion
word of `a`, and `ρ = z` by uniqueness of the lower orbit. -/
theorem bruhatLE_of_inRichardson {a z : Equiv.Perm (Fin n)} {F : Matrix (Fin n) (Fin n) K}
    (hF : InRichardson a z F) : (permutationCoxeterSystem n).BruhatLE z a := by
  obtain ⟨⟨b₁, b₂, hb₁, hb₂, hF1⟩, ⟨X, b₃, hX, hb₃, hF2⟩⟩ := hF
  obtain ⟨steps, q, b', hl, hv, hq, hb', he⟩ := exists_deodharProd (insertionWord a) 1 hb₁
  rw [wordPerm_insertionWord] at he
  have hlow := permBlock_mul_deodharProd (Q := K) 1 (insertionWord a) steps q
  rw [permBlock_one, Matrix.one_mul, one_mul] at hlow
  have hFL : F = deodharLower 1 (insertionWord a) steps q *
      permBlock (deodharPerm (insertionWord a) steps) * (b' * b₂) := by
    rw [hF1, he, Matrix.mul_assoc, hlow]
  have hperm : deodharPerm (insertionWord a) steps = z :=
    perm_eq_of_lowerUni (isLowerUni_deodharLower hv q) hX (hb'.mul hb₂) hb₃ (hFL.symm.trans hF2)
  rw [← hperm, deodharPerm_eq_wordPerm, ← wordProd_eq_wordPerm]
  have h := (permutationCoxeterSystem n).bruhatLE_wordProd_of_sublist (isReduced_insertionWord a)
    (deodharSub_sublist (insertionWord a) steps)
  rwa [wordProd_insertionWord] at h

/-- `w₀ (w₀ x) = x`. -/
theorem rev_mul_rev_mul (x : Equiv.Perm (Fin n)) : Fin.revPerm * (Fin.revPerm * x) = x := by
  rw [← mul_assoc]
  ext i
  simp [Equiv.Perm.mul_apply]

/-- **`P_{w₀} G` lies in `R_{w₀ z, w₀ a'}`** for `G ∈ R_{a',z}`. -/
theorem inRichardson_rev_mul {a' z : Equiv.Perm (Fin n)} {G : Matrix (Fin n) (Fin n) K}
    (hG : InRichardson a' z G) :
    InRichardson (Fin.revPerm * z) (Fin.revPerm * a') (permBlock Fin.revPerm * G) := by
  obtain ⟨⟨c₁, c₂, hc₁, hc₂, he⟩, ⟨X, b, hX, hb, hXe⟩⟩ := hG
  have hPP : (permBlock Fin.revPerm * permBlock Fin.revPerm : Matrix (Fin n) (Fin n) K) = 1 :=
    permBlock_rev_mul_self
  refine ⟨⟨permBlock Fin.revPerm * X * permBlock Fin.revPerm, b, ⟨?_, fun k => ?_⟩, hb, ?_⟩, ?_⟩
  · exact (isUpper_rev_conj hX.1).1
  · rw [(isUpper_rev_conj hX.1).2 k, hX.2]; exact isUnit_one
  · rw [hXe, ← permBlock_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (permBlock Fin.revPerm) (permBlock Fin.revPerm), hPP, Matrix.one_mul]
  · obtain ⟨Y, D, hY, hD, hYD⟩ := permBlock_rev_conj hc₁
    obtain ⟨D', hD', hDP⟩ := diag_mul_permBlock hD (Fin.revPerm * a')
    refine ⟨Y, D' * c₂, hY, hD'.inUpperBorel.mul hc₂, ?_⟩
    calc permBlock Fin.revPerm * G
        = (permBlock Fin.revPerm * c₁ * permBlock Fin.revPerm) *
            (permBlock Fin.revPerm * permBlock a') * c₂ := by
          rw [he]; simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (permBlock Fin.revPerm) (permBlock Fin.revPerm), hPP,
            Matrix.one_mul]
      _ = Y * permBlock (Fin.revPerm * a') * (D' * c₂) := by
          rw [hYD, permBlock_mul, Matrix.mul_assoc Y D, hDP]
          simp only [Matrix.mul_assoc]

end Field

end Counting

namespace Counting

open Matrix Set BruhatIntervals.TypeA

variable {n : ℕ}

/-- **The third chart at a general target (Theorem 4.5 (i)).** If the lower entries of
`g = U P_{w₀} τ V` (4.3) are algebraically independent over `k`, then for every solution
`(F, G)` of (2.7) we have `w₀ a' ≤ a`, and `F = U Z(ζ) P_v c` with `v = w₀ a'`, the chart
(2.25) of `R_{a,v}` at nonzero parameters `ζ` and `c ∈ B⁺`. The hypothesis `hdim` is the dimension
count of the problem (2.7) for `(a, w₀ z; v)`, needed only once `v ≤ a` is known. -/
theorem thirdChart_of_generic {k K : Type} [Field k] [Field K] [Algebra k K]
    {a a' z : Equiv.Perm (Fin n)} (hz' : (permutationCoxeterSystem n).BruhatLE z a')
    (hdim : (permutationCoxeterSystem n).BruhatLE (Fin.revPerm * a') a →
      Fintype.card (AllowedPos (Fin.revPerm * a')) +
        numParams a (Fin.revPerm * z) (Fin.revPerm * a') = numLower n)
    {T U τ V : Matrix (Fin n) (Fin n) K} (hTl : ∀ r c, r < c → T r c = 0)
    (hind : AlgebraicIndependent k fun e : LowerPos n => T e.row e.col)
    (hU : IsUpperUni U) (hτ : IsDiagUnit τ) (hV : IsUpperUni V)
    (hT : T = U * permBlock Fin.revPerm * τ * V)
    {F G : Matrix (Fin n) (Fin n) K} (hs : IsPairSolution a a' z T F G) :
    (permutationCoxeterSystem n).BruhatLE (Fin.revPerm * a') a ∧
      ∃ ζ : ℕ → K, (∀ j, ζ j ≠ 0) ∧ ∃ c : Matrix (Fin n) (Fin n) K, InUpperBorel c ∧
        F = U * chartMatrix a (Fin.revPerm * a') ζ * c := by
  obtain ⟨hF, hG, b, hb, hFG⟩ := hs
  obtain ⟨C, hC, hUC⟩ := inRichardson_thirdFlag hU hτ hV hT hF.1 hG.1 hb hFG
  have hva : (permutationCoxeterSystem n).BruhatLE (Fin.revPerm * a') a :=
    bruhatLE_of_inRichardson hC
  set P : Matrix (Fin n) (Fin n) K := permBlock Fin.revPerm with hPdef
  have hPP : P * P = 1 := permBlock_rev_mul_self
  set L := P * (τ * V) * P with hLdef
  have hτV : IsUpper (τ * V) := (hτ.inUpperBorel.mul hV.inUpperBorel).1
  have hLl : ∀ r c, r < c → L r c = 0 := (isLower_rev_conj hτV).1
  have hTL : T = U * L * P := by
    rw [hT, hLdef]; simp only [Matrix.mul_assoc]; rw [hPP, Matrix.mul_one]
  have hTd : ∀ j, T j j ≠ 0 := fun j =>
    (hind.transcendental ⟨(j, j), le_rfl⟩).ne_zero
  have hLind : AlgebraicIndependent k fun e : LowerPos n => L e.row e.col :=
    algebraicIndependent_of_mem_adjoin hind le_rfl fun e =>
      mem_adjoin_of_factor hTl hTd hU hLl hTL e.row e.col
  obtain ⟨Ui, -, hl, -⟩ := hU.exists_upperUni_inv
  have hCL : C = L * (P * G) * b := by
    calc C = Ui * (U * C) := by rw [← Matrix.mul_assoc, hl, Matrix.one_mul]
      _ = L * (P * G) * b := by
          rw [hUC, hFG, hTL]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Ui U, hl, Matrix.one_mul]
  have hs' : IsPairSolution a (Fin.revPerm * z) (Fin.revPerm * a') L C (P * G) :=
    ⟨hC, inRichardson_rev_mul hG, b, hb, hCL⟩
  have hvw : (permutationCoxeterSystem n).BruhatLE (Fin.revPerm * a') (Fin.revPerm * z) :=
    bruhatLE_rev_mul_iff.2 hz'
  obtain ⟨ζ, _, hζ, -, hsame⟩ := pairSolution_mem_charts hva hvw (hdim hva) hLl hLind hs'
  obtain ⟨⟨c, hc, he⟩, -⟩ := hsame
  refine ⟨hva, ζ, hζ, c, hc, ?_⟩
  change C = chartMatrix a (Fin.revPerm * a') ζ * c at he
  rw [← hUC, he, Matrix.mul_assoc]

/-- The dimension count of the problem (2.7) for `(a, w₀ z; w₀ a')` in the setting of
Theorem 1.5: `a = w₀ u`, `a' = w₀ v`, `z = w₀ w` with `ℓ(w) = ℓ(u) + ℓ(v)`, `v ≤ w`, and
`w₀ a' ≤ a`. -/
theorem card_allowedPos_add_numParams_third (u v w : Equiv.Perm (Fin n))
    (hbal : (permutationCoxeterSystem n).length w =
      (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
    (hv : (permutationCoxeterSystem n).BruhatLE v w)
    (hva : (permutationCoxeterSystem n).BruhatLE (Fin.revPerm * (Fin.revPerm * v))
      (Fin.revPerm * u)) :
    Fintype.card (AllowedPos (Fin.revPerm * (Fin.revPerm * v))) +
      numParams (Fin.revPerm * u) (Fin.revPerm * (Fin.revPerm * w))
        (Fin.revPerm * (Fin.revPerm * v)) = numLower n := by
  have h := card_allowedPos_add_numParams u (Fin.revPerm * w) (Fin.revPerm * v) ?_ hva ?_
  · exact h
  · have h1 := length_rev_mul_add v
    have h2 := length_rev_mul_add w
    omega
  · exact BruhatLE.rev_mul (BruhatLE.rev_mul hv)

/-- **The third chart in the setting of Theorem 1.5**: `thirdChart_of_generic` for
`a = w₀ u`, `a' = w₀ v`, `z = w₀ w` with `ℓ(w) = ℓ(u) + ℓ(v)` and `v ≤ w`. -/
theorem thirdChart_balanced {k K : Type} [Field k] [Field K] [Algebra k K]
    (u v w : Equiv.Perm (Fin n))
    (hbal : (permutationCoxeterSystem n).length w =
      (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
    (hv : (permutationCoxeterSystem n).BruhatLE v w)
    {T U τ V : Matrix (Fin n) (Fin n) K} (hTl : ∀ r c, r < c → T r c = 0)
    (hind : AlgebraicIndependent k fun e : LowerPos n => T e.row e.col)
    (hU : IsUpperUni U) (hτ : IsDiagUnit τ) (hV : IsUpperUni V)
    (hT : T = U * permBlock Fin.revPerm * τ * V) {F G : Matrix (Fin n) (Fin n) K}
    (hs : IsPairSolution (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w) T F G) :
    (permutationCoxeterSystem n).BruhatLE (Fin.revPerm * (Fin.revPerm * v)) (Fin.revPerm * u) ∧
      ∃ ζ : ℕ → K, (∀ j, ζ j ≠ 0) ∧ ∃ c : Matrix (Fin n) (Fin n) K, InUpperBorel c ∧
        F = U * chartMatrix (Fin.revPerm * u) (Fin.revPerm * (Fin.revPerm * v)) ζ * c :=
  thirdChart_of_generic (bruhatLE_rev_mul_iff.2 hv)
    (card_allowedPos_add_numParams_third u v w hbal hv) hTl hind hU hτ hV hT hs

end Counting
