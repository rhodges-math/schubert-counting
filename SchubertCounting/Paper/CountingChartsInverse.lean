module

public import SchubertCounting.Paper.CountingChartsInverseLevels

/-!
# The chart and the prefix solves are mutually inverse

**Recovery of the chart parameters.** For `z ≤ a` there are observation data `O j = (O₁, O₂)`, one
pair for each of the `ℓ(a) - ℓ(z)` parameters, depending only on `a, z, j`, such that over every
ring of blocks `Q` (`chartMatrix_coords`):

* every parameter of the chart is read at every representative `X(q) P_z b`, `b ∈ B⁺`:
  `q_j = O₁⁻¹ O₂` with `O₁` and the prefix squares invertible (first assertion, ψ∘φ = id);
* conversely, every flag of `R_{a,z}` that is readable with all the data (invertible prefix
  squares and first observations) is `X(q) P_z b` with `b ∈ B⁺` and `q_j = O₁⁻¹ O₂` (φ∘ψ = id).

So the chart is a bijection from invertible parameters onto the readable flags of `R_{a,z}`, with
inverse the prefix solves (`chartMatrix_param_eq` for injectivity). The readable flags are cut out
by the invertibility of finitely many blocks. For `Q = Mat_h(R)` these are formal coordinates in
blocks (`chartMatrix_coords_blocks`): the identity φ∘ψ = id holds over every ring of blocks, so no
formal inverse function theorem is needed.
-/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals BruhatIntervals.TypeA

variable {Q : Type*} [Ring Q] {n : ℕ}

/-- After all insertions the state is `z`. -/
theorem levelState_self (a z : Equiv.Perm (Fin n)) : levelState a z n = z := by
  simp [levelState, restWord_self, backwardScan]

/-- The upper orbit is stable under right multiplication by `B⁺`. -/
theorem InUpperOrbit.mul_upper {a : Equiv.Perm (Fin n)} {g b : Matrix (Fin n) (Fin n) Q}
    (hg : InUpperOrbit a g) (hb : InUpperBorel b) : InUpperOrbit a (g * b) := by
  obtain ⟨b₁, b₂, hb₁, hb₂, rfl⟩ := hg
  exact ⟨b₁, b₂ * b, hb₁, hb₂.mul hb, by simp only [Matrix.mul_assoc]⟩

/-- Readability does not depend on the representative: it is unchanged by `B⁺`, and so are the
observations. -/
theorem isReadable_mul_upper {O : ObsData n × ObsData n} {g b : Matrix (Fin n) (Fin n) Q}
    (hb : InUpperBorel b) (hO : IsReadable O g) :
    IsReadable O (g * b) ∧ observation O.1 (g * b) = observation O.1 g ∧
      observation O.2 (g * b) = observation O.2 g := by
  obtain ⟨s1, s2, u1⟩ := hO
  obtain ⟨t1, e1⟩ := prefixSolve_mul_upper hb s1
  obtain ⟨t2, e2⟩ := prefixSolve_mul_upper hb s2
  have o1 : observation O.1 (g * b) = observation O.1 g := by rw [observation, observation, e1]
  have o2 : observation O.2 (g * b) = observation O.2 g := by rw [observation, observation, e2]
  exact ⟨⟨t1, t2, o1 ▸ u1⟩, o1, o2⟩

/-- **The chart and the prefix solves are mutually inverse.** For `z ≤ a` there are data `O j`,
`j < ℓ(a) - ℓ(z)`, such that over every ring of blocks: (i) at every representative `X(q) P_z b`,
`b ∈ B⁺`, with invertible parameters, the data are readable and `q_j = O₁⁻¹ O₂`; (ii) every `g` in
`R_{a,z}` readable with all the data is `X(q) P_z b` with `b ∈ B⁺`, invertible parameters, and
`q_j = O₁⁻¹ O₂` read at `g`. -/
theorem chartMatrix_coords {a z : Equiv.Perm (Fin n)}
    (hz : (permutationCoxeterSystem n).BruhatLE z a) :
    ∃ O : Fin (paramCount a z) → ObsData n × ObsData n,
      (∀ q : ℕ → Q, (∀ i, IsUnit (q i)) → ∀ b : Matrix (Fin n) (Fin n) Q, InUpperBorel b →
        ∀ j, ReadsParam (O j) (chartMatrix a z q * b) (q j)) ∧
      ∀ g : Matrix (Fin n) (Fin n) Q, InRichardson a z g → (∀ j, IsReadable (O j) g) →
        ∃ (q : ℕ → Q) (b : Matrix (Fin n) (Fin n) Q), (∀ i, IsUnit (q i)) ∧ InUpperBorel b ∧
          g = chartMatrix a z q * b ∧ ∀ j, ReadsParam (O j) g (q j) := by
  obtain ⟨O, -, hA, hB⟩ := levelProduct_reads (Q := Q) hz n le_rfl
  have hc : (levelChoices a z n).count false = paramCount a z := by
    rw [levelChoices_self]; rfl
  have hφ : ∀ q : ℕ → Q, (∀ i, IsUnit (q i)) → ∀ b : Matrix (Fin n) (Fin n) Q,
      InUpperBorel b → ∀ j : Fin (paramCount a z),
        ReadsParam (O (Fin.cast hc.symm j)) (chartMatrix a z q * b) (q j) := by
    intro q hq b hb j
    obtain ⟨hr, e⟩ := hA q hq (Fin.cast hc.symm j)
    rw [levelProduct_self] at hr e
    obtain ⟨hr', o1, o2⟩ := isReadable_mul_upper hb hr
    exact ⟨hr', by rw [o1, o2]; exact e⟩
  refine ⟨fun j => O (Fin.cast hc.symm j), hφ, fun g ⟨hup, X, b₀, hX, hb₀, hg⟩ hread => ?_⟩
  obtain ⟨b₀', hb₀', -, hb₀b₀'⟩ := hb₀.exists_inv
  have hXP : X * permBlock z = g * b₀' := by
    rw [hg, Matrix.mul_assoc _ b₀, hb₀b₀', Matrix.mul_one]
  have hfix : FixesOutside (n - 1) X := fun r c h => by
    rcases h with h | h <;> [exact absurd r.isLt (by omega); exact absurd c.isLt (by omega)]
  have hup' : InUpperOrbit (wordPerm (insertionWordUpTo a n))
      (X * permBlock (levelState a z n)) := by
    rw [levelState_self, hXP]
    exact (wordPerm_insertionWord a).symm ▸ hup.mul_upper hb₀'
  have hread' : ∀ j, IsReadable (O j) (X * permBlock (levelState a z n)) := fun j => by
    rw [levelState_self, hXP]
    have := hread (Fin.cast hc j)
    simp only [Fin.cast_cast, Fin.cast_eq_self] at this
    exact (isReadable_mul_upper hb₀' this).1
  obtain ⟨q, b, hq, hb, hfac⟩ := hB X hX hfix hup' hread'
  rw [levelState_self, levelProduct_self] at hfac
  have hgq : g = chartMatrix a z q * (b * b₀) := by
    rw [hg, hfac, Matrix.mul_assoc]
  exact ⟨q, b * b₀, hq, hb.inUpperBorel.mul hb₀, hgq, fun j => hgq ▸
    hφ q hq _ (hb.inUpperBorel.mul hb₀) j⟩

/-- **The chart is injective**: representatives `X(q) P_z b` and `X(q') P_z b'` of one flag, with
invertible parameters, have the same parameters. -/
theorem chartMatrix_param_eq {a z : Equiv.Perm (Fin n)}
    (hz : (permutationCoxeterSystem n).BruhatLE z a) {q q' : ℕ → Q} (hq : ∀ i, IsUnit (q i))
    (hq' : ∀ i, IsUnit (q' i)) {b b' : Matrix (Fin n) (Fin n) Q} (hb : InUpperBorel b)
    (hb' : InUpperBorel b') (h : chartMatrix a z q * b = chartMatrix a z q' * b')
    (j : ℕ) (hj : j < paramCount a z) : q j = q' j := by
  obtain ⟨O, hφ, -⟩ := chartMatrix_coords (Q := Q) hz
  rw [(hφ q hq b hb ⟨j, hj⟩).2, (hφ q' hq' b' hb' ⟨j, hj⟩).2, h]

/-- **Formal coordinates in blocks.** For blocks `Q = Mat_h(R)` over a commutative
ring `R` (for instance a ring of formal power series), the chart is a bijection from invertible
block parameters onto the flags of `R_{a,z}` readable with the data `O`, with inverse the prefix
solves `q_j = O₁⁻¹ O₂` (decision D-L2). -/
theorem chartMatrix_coords_blocks {R : Type*} [CommRing R] (h : ℕ) {a z : Equiv.Perm (Fin n)}
    (hz : (permutationCoxeterSystem n).BruhatLE z a) :
    ∃ O : Fin (paramCount a z) → ObsData n × ObsData n,
      (∀ q : ℕ → Matrix (Fin h) (Fin h) R, (∀ i, IsUnit (q i)) →
        ∀ b : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R), InUpperBorel b →
          ∀ j, ReadsParam (O j) (chartMatrix a z q * b) (q j)) ∧
      ∀ g : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R), InRichardson a z g →
        (∀ j, IsReadable (O j) g) →
        ∃ (q : ℕ → Matrix (Fin h) (Fin h) R) (b : Matrix (Fin n) (Fin n)
          (Matrix (Fin h) (Fin h) R)), (∀ i, IsUnit (q i)) ∧ InUpperBorel b ∧
          g = chartMatrix a z q * b ∧ ∀ j, ReadsParam (O j) g (q j) :=
  chartMatrix_coords hz

end Counting
