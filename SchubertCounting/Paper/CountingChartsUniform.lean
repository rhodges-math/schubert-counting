module

public import SchubertCounting.Paper.CountingChartsInverse
public import SchubertCounting.Paper.CountingPerturbFactorMap
public import SchubertCounting.Paper.CountingIndependenceMap

/-!
# Recovery of the chart parameters with observations independent of the ring

The data `O j` of the parameter recovery (`chartMatrix_coords`) depend only on `a`, `z` and `j`: one
family of observations reads the parameters of the chart for `(a, z)` over every ring of blocks
(`chartMatrix_reads_uniform`). Ring homomorphisms carry readings to readings
(`readsParam_map`), and every list of invertible parameters in a ring `Q` is the image of the
universal list `q_i = [i]` in the group ring `ℤ[F_ℕ]` of the free group on `ℕ`
(`univHom_param`), so the data of the parameter recovery over `ℤ[F_ℕ]` serve over every ring.
-/

@[expose] public section

universe u

namespace Counting

open Matrix BruhatIntervals BruhatIntervals.TypeA

variable {n : ℕ}

section Map

variable {Q Q' : Type*} [Ring Q] [Ring Q']

/-- Ring homomorphisms commute with `Ring.inverse` at units. -/
theorem map_ringInverse (f : Q →+* Q') {x : Q} (hx : IsUnit x) :
    f (Ring.inverse x) = Ring.inverse (f x) := by
  obtain ⟨u, rfl⟩ := hx
  rw [Ring.inverse_unit, ring_inverse_eq (x := f u) (y := f ↑u⁻¹)
    (by rw [← map_mul, Units.mul_inv, map_one]) (by rw [← map_mul, Units.inv_mul, map_one])]

/-- **Readings are carried by ring homomorphisms.** -/
theorem readsParam_map (f : Q →+* Q') {O : ObsData n × ObsData n} {g : Matrix (Fin n) (Fin n) Q}
    {x : Q} (h : ReadsParam O g x) : ReadsParam O (g.map f) (f x) := by
  obtain ⟨⟨s1, s2, u1⟩, e⟩ := h
  have o1 := observation_map f O.1 s1
  have o2 := observation_map f O.2 s2
  refine ⟨⟨isUnit_prefixSquare_map f s1, isUnit_prefixSquare_map f s2, o1 ▸ u1.map f⟩, ?_⟩
  rw [e, map_mul, map_ringInverse f u1, o1, o2]

end Map

/-- The group ring `ℤ[F_ℕ]` of the free group on `ℕ`: the universal ring with a list of
invertible parameters. -/
abbrev UnivParams : Type := MonoidAlgebra ℤ (FreeGroup ℕ)

/-- The universal parameters `q_i = [i]` in `ℤ[F_ℕ]`. -/
noncomputable def univParam (i : ℕ) : UnivParams :=
  MonoidAlgebra.of ℤ (FreeGroup ℕ) (FreeGroup.of i)

/-- The universal parameters are invertible. -/
theorem isUnit_univParam (i : ℕ) : IsUnit (univParam i) :=
  (Group.isUnit (FreeGroup.of i)).map (MonoidAlgebra.of ℤ (FreeGroup ℕ))

/-- The ring homomorphism `ℤ[F_ℕ] → Q` sending `q_i` to a given invertible `x_i`. -/
noncomputable def univHom {Q : Type*} [Ring Q] (x : ℕ → Q) (hx : ∀ i, IsUnit (x i)) :
    UnivParams →+* Q :=
  (MonoidAlgebra.lift ℤ Q (FreeGroup ℕ)
    ((Units.coeHom Q).comp (FreeGroup.lift fun i => (hx i).unit))).toRingHom

/-- `univHom` sends the universal parameters to the given ones. -/
theorem univHom_param {Q : Type*} [Ring Q] (x : ℕ → Q) (hx : ∀ i, IsUnit (x i)) (i : ℕ) :
    univHom x hx (univParam i) = x i := by
  simp [univHom, univParam]

/-- **Readings with data independent of the ring.** For `z ≤ a` there are data `O j`,
`j < ℓ(a) - ℓ(z)`, depending only on `a, z, j`, such that over every ring of blocks `Q` every
parameter of the chart is read at every representative `X(q) P_z b`, `b ∈ B⁺`, with invertible
parameters: `q_j = O₁⁻¹ O₂`. -/
theorem chartMatrix_reads_uniform {a z : Equiv.Perm (Fin n)}
    (hz : (permutationCoxeterSystem n).BruhatLE z a) :
    ∃ O : Fin (paramCount a z) → ObsData n × ObsData n,
      ∀ (Q : Type u) [Ring Q] (q : ℕ → Q), (∀ i, IsUnit (q i)) →
        ∀ b : Matrix (Fin n) (Fin n) Q, InUpperBorel b →
          ∀ j, ReadsParam (O j) (chartMatrix a z q * b) (q j) := by
  obtain ⟨O, hO, -⟩ := chartMatrix_coords (Q := UnivParams) hz
  refine ⟨O, fun Q _ q hq b hb j => ?_⟩
  have h0 := hO univParam isUnit_univParam 1 inUpperBorel_one j
  rw [Matrix.mul_one] at h0
  have h1 := readsParam_map (univHom q hq) h0
  simp only [chartMatrix_map_hom, univHom_param] at h1
  obtain ⟨hr, o1, o2⟩ := isReadable_mul_upper hb h1.1
  exact ⟨hr, by rw [o1, o2]; exact h1.2⟩

end Counting
