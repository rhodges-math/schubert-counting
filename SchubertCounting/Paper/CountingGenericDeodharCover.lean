module

public import SchubertCounting.Paper.CountingGenericDeodhar
public import SchubertCounting.Paper.CountingThirdFlag

/-!
# The Deodhar cover of `𝓡_{z,a}` (matrix form)

Over a division ring `K`. Every flag `F• ∈ 𝓡_{z,a}` has a representative `L P_z b` with `L` the
conjugated shears of a Deodhar product along the insertion word of `a` (`richardson_deodhar`):
* `B⁺ P_{s_i} = (I + E_{i,i+1}(K)) P_{s_i} B⁺` (`exists_shear_perm_upper`), and
  `(I + E_{i,i+1}(t)) P_{s_i} = (I + E_{i+1,i}(t⁻¹)) D` with `D ∈ B⁺` for `t ≠ 0`
  (`shear_perm_eq_lower_upper`); reading the factorization `b P_a` letter by letter gives a
  Deodhar product with valid steps (`exists_deodharProd`): at a letter `s_i` with
  `σ(i) < σ(i + 1)` the step is `up` for `t = 0` and `stay` with parameter `t⁻¹` otherwise; at
  `σ(i) > σ(i + 1)` it is `down`.
* The lower orbit determines the final permutation (`perm_eq_of_lowerUni`).
* When there is no `down` step, the steps are those of the backwards scan of §2.4
  (`backwardScan_deodhar`) and the product is the chart (2.25) with nonzero parameters.
The parameters number `ℓ(a) - ℓ(z) - #down` (`deodharCount_add_length`): every flag outside the
chart has a representative with fewer than `ℓ(a) - ℓ(z)` parameters.
-/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals BruhatIntervals.TypeA

variable {n : ℕ}

section Field

variable {K : Type*} [DivisionRing K]

/-- Left multiplication by a shear adds a multiple of row `j` to row `i`. -/
theorem shear_mul_apply (i j : Fin n) (c : K) (M : Matrix (Fin n) (Fin n) K) (r k : Fin n) :
    (shear i j c * M) r k = M r k + if r = i then c * M j k else 0 := by
  rw [shear, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply]
  congr 1
  split_ifs with h
  · subst h
    exact single_mul_apply_same c r j k M
  · exact single_mul_apply_of_ne c i j r k h M

/-- **`B⁺ P_{s_i} = (I + E_{i,i+1}(K)) P_{s_i} B⁺`.** -/
theorem exists_shear_perm_upper (i : Fin (n - 1)) {b : Matrix (Fin n) (Fin n) K}
    (hb : InUpperBorel b) : ∃ (t : K) (b₁ : Matrix (Fin n) (Fin n) K), InUpperBorel b₁ ∧
      b * permBlock (adjSwap i) = shear (letterLeft i) (letterRight i) t *
        permBlock (adjSwap i) * b₁ := by
  have hLR : letterLeft i ≠ letterRight i := letterLeft_ne_letterRight i
  have hLRlt : letterLeft i < letterRight i := by simp [letterLeft, letterRight, Fin.lt_def]
  set L := letterLeft i
  set R := letterRight i
  have hR : b R R ≠ 0 := (hb.2 R).ne_zero
  set t := b L R * (b R R)⁻¹
  set b0 := shear L R (-t) * b
  have hb0 : InUpperBorel b0 := (inUpperBorel_shear hLRlt _).mul hb
  have hz : b0 L R = 0 := by
    simp only [b0, shear_mul_apply, t, ite_true]
    rw [neg_mul, mul_assoc, inv_mul_cancel₀ hR, mul_one, add_neg_cancel]
  refine ⟨t, permBlock (adjSwap i) * b0 * permBlock (adjSwap i),
    inUpperBorel_conj_adjSwap i hb0 hz, ?_⟩
  calc b * permBlock (adjSwap i) = shear L R (t + -t) * b * permBlock (adjSwap i) := by
        rw [add_neg_cancel, shear_zero, Matrix.one_mul]
    _ = shear L R t * (permBlock (adjSwap i) * permBlock (adjSwap i)) * b0 *
          permBlock (adjSwap i) := by
        rw [permBlock_adjSwap_mul_self, Matrix.mul_one, ← shear_mul_shear hLR]
        simp only [b0, Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- **The rank-one identity**: for `t ≠ 0`, `(I + E_{i,i+1}(t)) P_{s_i} = (I + E_{i+1,i}(t⁻¹)) D`
with `D ∈ B⁺`. -/
theorem shear_perm_eq_lower_upper (i : Fin (n - 1)) {t : K} (ht : t ≠ 0) :
    ∃ D : Matrix (Fin n) (Fin n) K, InUpperBorel D ∧
      shear (letterLeft i) (letterRight i) t * permBlock (adjSwap i) =
        shear (letterRight i) (letterLeft i) t⁻¹ * D := by
  have hLR : letterLeft i ≠ letterRight i := letterLeft_ne_letterRight i
  have hq : IsUnit t⁻¹ := isUnit_iff_ne_zero.2 (inv_ne_zero ht)
  have hval : (↑hq.unit⁻¹ : K) = t := by
    rw [Units.val_inv_eq_inv_val, IsUnit.unit_spec, inv_inv]
  have hD := inUpperBorel_swap_shears i hq
  rw [hval] at hD
  obtain ⟨D, hDB, -, hD1⟩ := hD.exists_inv
  refine ⟨D, hDB, ?_⟩
  set D' := permBlock (adjSwap i) * shear (letterLeft i) (letterRight i) (-t) *
    shear (letterRight i) (letterLeft i) t⁻¹
  have hkey : shear (letterLeft i) (letterRight i) t * permBlock (adjSwap i) * D' =
      shear (letterRight i) (letterLeft i) t⁻¹ := by
    simp only [D', ← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ (permBlock _) (permBlock _), permBlock_adjSwap_mul_self,
      Matrix.mul_one, shear_mul_shear hLR, add_neg_cancel, shear_zero, Matrix.one_mul]
  calc shear (letterLeft i) (letterRight i) t * permBlock (adjSwap i)
      = shear (letterLeft i) (letterRight i) t * permBlock (adjSwap i) * (D' * D) := by
        rw [hD1, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, hkey]

/-- The product of the letters of a word with one more letter in front. -/
theorem wordPerm_cons (i : Fin (n - 1)) (word : List (Fin (n - 1))) :
    wordPerm (i :: word) = adjSwap i * wordPerm word := by
  rw [← List.singleton_append, wordPerm_append, wordPerm_singleton]

/-- A parameter list with one more parameter in front. -/
def consParam (t : K) (q : ℕ → K) : ℕ → K := fun j => if j = 0 then t else q (j - 1)

/-- The coefficients at omissions are nonzero. A descending exchange allows any coefficient. -/
def DeodharStayNonzero : List DeodharStep → (ℕ → K) → Prop
  | [], _ => True
  | .up :: steps, q => DeodharStayNonzero steps q
  | .stay :: steps, q => q 0 ≠ 0 ∧ DeodharStayNonzero steps (fun j => q (j + 1))
  | .down :: steps, q => DeodharStayNonzero steps (fun j => q (j + 1))

/-- **Reading `b P_a` along a word** (Deodhar's lemma, matrix form): from any permutation `σ`,
`b P_{s_{i₁} ⋯ s_{i_r}} = (Deodhar product with valid steps) · b'`; when there is no `down`
step every parameter is nonzero. -/
theorem exists_deodharProd_stays (word : List (Fin (n - 1))) (σ : Equiv.Perm (Fin n))
    {b : Matrix (Fin n) (Fin n) K} (hb : InUpperBorel b) :
    ∃ (steps : List DeodharStep) (q : ℕ → K) (b' : Matrix (Fin n) (Fin n) K),
      steps.length = word.length ∧ DeodharValid σ word steps ∧
      DeodharStayNonzero steps q ∧
      (steps.count .down = 0 → ∀ j, q j ≠ 0) ∧ InUpperBorel b' ∧
      b * permBlock (wordPerm word) = deodharProd word steps q * b' := by
  induction word generalizing σ b with
  | nil =>
    refine ⟨[], fun _ => 1, b, rfl, trivial, trivial, fun _ _ => one_ne_zero, hb, ?_⟩
    simp [wordPerm, deodharProd, permBlock_one]
  | cons i word ih =>
    obtain ⟨t, b₁, hb₁, he⟩ := exists_shear_perm_upper i hb
    have hsplit : b * permBlock (wordPerm (i :: word)) =
        shear (letterLeft i) (letterRight i) t * permBlock (adjSwap i) *
          (b₁ * permBlock (wordPerm word)) := by
      rw [wordPerm_cons, ← permBlock_mul, ← Matrix.mul_assoc, he]
      simp only [Matrix.mul_assoc]
    have hne : σ (letterLeft i) ≠ σ (letterRight i) :=
      fun h => letterLeft_ne_letterRight i (σ.injective h)
    rcases lt_or_gt_of_ne hne with hasc | hdesc
    · by_cases ht : t = 0
      · obtain ⟨st, q, b', hl, hv, hs, hq, hb', he'⟩ := ih (σ * adjSwap i) hb₁
        refine ⟨.up :: st, q, b', by simp [hl], ⟨hasc, hv⟩, hs, fun h => hq (by simpa using h),
          hb', ?_⟩
        rw [hsplit, he', ht, shear_zero, Matrix.one_mul]
        simp only [deodharProd, Matrix.mul_assoc]
      · obtain ⟨D, hD, hDe⟩ := shear_perm_eq_lower_upper i ht
        obtain ⟨st, q, b', hl, hv, hs, hq, hb', he'⟩ := ih σ (hD.mul hb₁)
        refine ⟨.stay :: st, consParam t⁻¹ q, b', by simp [hl], ⟨hasc, hv⟩,
          ?_, fun h j => ?_, hb', ?_⟩
        · simpa [DeodharStayNonzero, consParam] using And.intro (inv_ne_zero ht) hs
        · unfold consParam
          split_ifs
          · exact inv_ne_zero ht
          · exact hq (by simpa using h) _
        · rw [hsplit, hDe, Matrix.mul_assoc, ← Matrix.mul_assoc D, he']
          simp [deodharProd, consParam, Matrix.mul_assoc]
    · obtain ⟨st, q, b', hl, hv, hs, hq, hb', he'⟩ := ih (σ * adjSwap i) hb₁
      refine ⟨.down :: st, consParam t q, b', by simp [hl], ⟨hdesc, hv⟩,
        ?_, fun h => ?_, hb', ?_⟩
      · simpa [DeodharStayNonzero, consParam] using hs
      · simp at h
      · rw [hsplit, he']
        simp only [deodharProd, consParam, Matrix.mul_assoc]
        simp

/-- A Deodhar product obtained from an upper representative has a fully nonzero parameter list
when there are no descending exchanges. -/
theorem exists_deodharProd (word : List (Fin (n - 1))) (σ : Equiv.Perm (Fin n))
    {b : Matrix (Fin n) (Fin n) K} (hb : InUpperBorel b) :
    ∃ (steps : List DeodharStep) (q : ℕ → K) (b' : Matrix (Fin n) (Fin n) K),
      steps.length = word.length ∧ DeodharValid σ word steps ∧
      (steps.count .down = 0 → ∀ j, q j ≠ 0) ∧ InUpperBorel b' ∧
      b * permBlock (wordPerm word) = deodharProd word steps q * b' := by
  obtain ⟨steps, q, b', hl, hv, -, hq, hb', he⟩ := exists_deodharProd_stays word σ hb
  exact ⟨steps, q, b', hl, hv, hq, hb', he⟩

/-- A lower unitriangular matrix has a lower triangular left inverse. -/
theorem IsLowerUni.exists_lower_inv {X : Matrix (Fin n) (Fin n) K} (hX : IsLowerUni X) :
    ∃ Y : Matrix (Fin n) (Fin n) K, (∀ r c, r < c → Y r c = 0) ∧ Y * X = 1 := by
  set P : Matrix (Fin n) (Fin n) K := permBlock Fin.revPerm
  have hPP : P * P = 1 := permBlock_rev_mul_self
  have hB : InUpperBorel (P * X * P) := by
    refine ⟨fun r c hcr => ?_, fun k => ?_⟩
    · rw [permBlock_mul_mul_permBlock_apply]
      exact hX.1 _ _ (by simpa [Fin.rev_lt_rev] using hcr)
    · rw [permBlock_mul_mul_permBlock_apply]; simp [hX.2]
  obtain ⟨Z, hZ, h1, -⟩ := hB.exists_inv
  refine ⟨P * Z * P, fun r c hrc => ?_, ?_⟩
  · rw [permBlock_mul_mul_permBlock_apply]
    exact hZ.1 _ _ (by simpa [Fin.rev_lt_rev] using hrc)
  · calc P * Z * P * X = P * (Z * (P * X * P)) * P := by
          simp only [Matrix.mul_assoc, hPP, Matrix.mul_one]
      _ = 1 := by rw [h1, Matrix.mul_one, hPP]

/-- Two permutations with `ρ(k) ≤ z(k)` for every `k` are equal. -/
theorem perm_eq_of_forall_le {ρ z : Equiv.Perm (Fin n)} (h : ∀ k, ρ k ≤ z k) : ρ = z := by
  have hs : ∑ k, ((ρ k : Fin n) : ℕ) = ∑ k, ((z k : Fin n) : ℕ) := by
    rw [Equiv.sum_comp ρ (fun k : Fin n => (k : ℕ)), Equiv.sum_comp z (fun k : Fin n => (k : ℕ))]
  have he := (Finset.sum_eq_sum_iff_of_le fun k _ => Fin.val_le_of_le (h k)).1 hs
  ext k
  exact he k (Finset.mem_univ _)

/-- **The lower orbit of a representative is unique**: `L P_ρ b = X P_z b'` with `L, X` lower
unitriangular and `b, b' ∈ B⁺` forces `ρ = z`. -/
theorem perm_eq_of_lowerUni {L X b b' : Matrix (Fin n) (Fin n) K} {ρ z : Equiv.Perm (Fin n)}
    (hL : IsLowerUni L) (hX : IsLowerUni X) (hb : InUpperBorel b) (hb' : InUpperBorel b')
    (h : L * permBlock ρ * b = X * permBlock z * b') : ρ = z := by
  obtain ⟨Y, hY, hYX⟩ := hX.exists_lower_inv
  obtain ⟨bi, hbi, -, hbbi⟩ := hb.exists_inv
  have h2 : Y * L * permBlock ρ = permBlock z * (b' * bi) := by
    calc Y * L * permBlock ρ = Y * (L * permBlock ρ * b) * bi := by
          simp only [Matrix.mul_assoc, hbbi, Matrix.mul_one]
      _ = Y * X * permBlock z * (b' * bi) := by rw [h]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hYX, Matrix.one_mul]
  refine perm_eq_of_forall_le fun k => ?_
  have he := congrFun (congrFun h2 (z k)) k
  rw [mul_permBlock_apply, permBlock_mul_apply, Equiv.symm_apply_apply] at he
  by_contra hlt
  have h0 : (Y * L) (z k) (ρ k) = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun m _ => ?_
    rcases lt_or_ge (z k) m with hm | hm
    · rw [hY _ _ hm, zero_mul]
    · rw [hL.1 _ _ (lt_of_le_of_lt hm (not_le.1 hlt)), mul_zero]
  rw [h0] at he
  exact ((hb'.mul hbi).2 k).ne_zero he.symm

/-- The choices of the chart: `true` at `up`, `false` at `stay`. -/
def stepChoices (steps : List DeodharStep) : List Bool := steps.map fun s => decide (s = .up)

/-- Without `down` steps a Deodhar product is the product (2.25) for the corresponding
choices. -/
theorem deodharProd_eq_factorProd {word : List (Fin (n - 1))} {steps : List DeodharStep}
    (h : steps.count .down = 0) (q : ℕ → K) :
    deodharProd word steps q = factorProd word (stepChoices steps) q := by
  induction word generalizing steps q with
  | nil => simp [deodharProd, factorProd]
  | cons i word ih =>
    cases steps with
    | nil => simp [deodharProd, factorProd, stepChoices]
    | cons s steps =>
      cases s with
      | up =>
        simp only [deodharProd, stepChoices, List.map_cons, decide_true, factorProd]
        rw [← stepChoices, ih (by simpa using h)]
      | stay =>
        simp only [deodharProd, stepChoices, List.map_cons, reduceCtorEq, decide_false]
        rw [← stepChoices, ih (by simpa using h)]
        rfl
      | down => simp at h

/-- **Without `down` steps the steps are those of the backwards scan** (§2.4) from the final
permutation. -/
theorem backwardScan_deodhar {σ : Equiv.Perm (Fin n)} {word : List (Fin (n - 1))}
    {steps : List DeodharStep} (hv : DeodharValid σ word steps)
    (hlen : steps.length = word.length) (h : steps.count .down = 0) :
    backwardScan word (σ * deodharPerm word steps) = (σ, stepChoices steps) := by
  induction word generalizing σ steps with
  | nil =>
    cases steps with
    | nil => simp [backwardScan, deodharPerm, stepChoices]
    | cons s steps => simp at hlen
  | cons i word ih =>
    cases steps with
    | nil => simp at hlen
    | cons s steps =>
      have hlen' : steps.length = word.length := by simpa using hlen
      cases s with
      | up =>
        have hR : (σ * adjSwap i) (letterRight i) = σ (letterLeft i) := by
          simp [adjSwap, Equiv.swap_apply_right]
        have hL : (σ * adjSwap i) (letterLeft i) = σ (letterRight i) := by
          simp [adjSwap, Equiv.swap_apply_left]
        simp only [deodharPerm]
        rw [← mul_assoc, backwardScan_cons, ih hv.2 hlen' (by simpa using h), scanStep,
          ite_eq_left_of_eq_true _ _ (eq_true (by rw [hR, hL]; exact hv.1)), mul_assoc, adjSwap,
          Equiv.swap_mul_self, mul_one]
        simp [stepChoices]
      | stay =>
        simp only [deodharPerm]
        rw [backwardScan_cons, ih hv.2 hlen' (by simpa using h), scanStep,
          ite_eq_right_of_eq_false _ _ (eq_false (not_lt.2 hv.1.le))]
        simp [stepChoices]
      | down => simp at h

/-- **The Deodhar cover of `𝓡_{z,a}`**: every flag of `𝓡_{z,a}` has a
representative `L P_z b` with `L` the conjugated shears of valid steps along the insertion word of
`a`, with `ℓ(a) - ℓ(z) - #down` parameters; without `down` steps it lies in the chart (2.25)
at nonzero parameters. -/
theorem richardson_deodhar {a z : Equiv.Perm (Fin n)}
    (hz : (permutationCoxeterSystem n).BruhatLE z a) {F : Matrix (Fin n) (Fin n) K}
    (hF : InRichardson a z F) :
    ∃ (steps : List DeodharStep) (q : ℕ → K) (b : Matrix (Fin n) (Fin n) K), InUpperBorel b ∧
      DeodharValid 1 (insertionWord a) steps ∧
      F = deodharLower 1 (insertionWord a) steps q * permBlock z * b ∧
      deodharCount steps + steps.count .down = paramCount a z ∧
      (steps.count .down = 0 → ∃ x : ℕ → K, (∀ j, x j ≠ 0) ∧ F = chartMatrix a z x * b) := by
  obtain ⟨⟨b₁, b₂, hb₁, hb₂, hF1⟩, ⟨X, b₃, hX, hb₃, hF2⟩⟩ := hF
  obtain ⟨steps, q, b', hl, hv, hq, hb', he⟩ := exists_deodharProd (insertionWord a) 1 hb₁
  rw [wordPerm_insertionWord] at he
  have hFe : F = deodharProd (insertionWord a) steps q * (b' * b₂) := by
    rw [hF1, he, Matrix.mul_assoc]
  have hlow := permBlock_mul_deodharProd (Q := K) 1 (insertionWord a) steps q
  rw [permBlock_one, Matrix.one_mul, one_mul] at hlow
  have hFL : F = deodharLower 1 (insertionWord a) steps q *
      permBlock (deodharPerm (insertionWord a) steps) * (b' * b₂) := by rw [hFe, hlow]
  have hperm : deodharPerm (insertionWord a) steps = z :=
    perm_eq_of_lowerUni (isLowerUni_deodharLower hv q) hX (hb'.mul hb₂) hb₃ (hFL.symm.trans hF2)
  refine ⟨steps, q, b' * b₂, hb'.mul hb₂, hv, by rw [← hperm]; exact hFL, ?_, fun h0 => ?_⟩
  · have hc := deodharCount_add_length hv hl
    rw [one_mul, hperm, length_insertionWord, CoxeterSystem.length_one] at hc
    rw [paramCount_eq hz]
    omega
  · refine ⟨q, hq h0, ?_⟩
    have hs := backwardScan_deodhar hv hl h0
    rw [one_mul, hperm] at hs
    rw [hFe, deodharProd_eq_factorProd h0, chartMatrix, scanChoices, hs]

end Field

end Counting
