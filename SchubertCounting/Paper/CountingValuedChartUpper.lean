module

public import SchubertCounting.Paper.CountingValuedChartPath

/-! # The upper orbit of a distinguished chart path

At each letter the elementary factor lies in the upper double coset of the corresponding
swap. Along a reduced word these double cosets multiply to the prescribed upper orbit.
-/

@[expose] public section

namespace Counting

open Matrix

variable {n : ℕ} {K : Type*} [DivisionRing K]

/-- Multiplying an upper-orbit representative by the double coset of a length-increasing
simple reflection advances its upper pivot permutation. -/
theorem upperOrbit_mul_simple (i : Fin (n - 1)) {τ : Equiv.Perm (Fin n)}
    (hτ : τ.symm (letterLeft i) < τ.symm (letterRight i))
    {X Y : Matrix (Fin n) (Fin n) K}
    (hX : InUpperOrbit (adjSwap i) X) (hY : InUpperOrbit τ Y) :
    InUpperOrbit (adjSwap i * τ) (X * Y) := by
  obtain ⟨u, v, hu, hv, hX⟩ := hX
  obtain ⟨b, c, hb, hc, hY⟩ := hY
  obtain ⟨b', b'', hb', hb'', he⟩ :=
    permBlock_mul_upper_mul_permBlock (Q := K) i τ hτ (hv.mul hb)
  refine ⟨u * b', b'' * c, hu.mul hb', hb''.mul hc, ?_⟩
  calc
    X * Y = u * (permBlock (adjSwap i) * (v * b) * permBlock τ) * c := by
      rw [hX, hY]
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [he]; simp only [Matrix.mul_assoc]

/-- A product of elementary chart factors for a reduced word lies in its upper double coset. -/
theorem inUpperOrbit_deodharProd {word : List (Fin (n - 1))} {steps : List DeodharStep}
    {q : ℕ → K} (hlen : steps.length = word.length) (hnz : DeodharStayNonzero steps q)
    (hasc : LeftAscents word) : InUpperOrbit (wordPerm word) (deodharProd word steps q) := by
  induction word generalizing steps q with
  | nil =>
    exact ⟨1, 1, inUpperBorel_one, inUpperBorel_one, by
      simp [deodharProd, wordPerm, permBlock_one]⟩
  | cons i word ih =>
    obtain ⟨hτ, htail⟩ := hasc
    cases steps with
    | nil => simp at hlen
    | cons step steps =>
      have hslen : steps.length = word.length := by simpa using hlen
      rw [wordPerm_cons]
      cases step with
      | up =>
        have hX : InUpperOrbit (adjSwap i) (permBlock (adjSwap i) : Matrix (Fin n) (Fin n) K) :=
          ⟨1, 1, inUpperBorel_one, inUpperBorel_one, by simp⟩
        exact upperOrbit_mul_simple i hτ hX (ih hslen hnz htail)
      | stay =>
        obtain ⟨u, v, hu, hv, he⟩ := shear_eq_upper_swap_upper i (isUnit_iff_ne_zero.mpr hnz.1)
        exact upperOrbit_mul_simple i hτ ⟨u, v, hu, hv, he⟩ (ih hslen hnz.2 htail)
      | down =>
        have hi : letterLeft i < letterRight i := by simp [letterLeft, letterRight, Fin.lt_def]
        have hX : InUpperOrbit (adjSwap i)
            (shear (letterLeft i) (letterRight i) (q 0) * permBlock (adjSwap i)) :=
          ⟨_, 1, inUpperBorel_shear hi _, inUpperBorel_one, by rw [Matrix.mul_one]⟩
        exact upperOrbit_mul_simple i hτ hX (ih hslen hnz htail)

/-- A chart path represents a flag in the open Richardson variety of its two pivot permutations. -/
theorem DeodharPath.inRichardson {a z : Equiv.Perm (Fin n)} (p : DeodharPath K a z) :
    InRichardson a z p.repr := by
  refine ⟨?_, p.inLowerOrbit⟩
  simpa only [DeodharPath.repr, wordPerm_insertionWord] using
    inUpperOrbit_deodharProd p.steps_length p.staysNe
    (leftAscents_of_isReduced (isReduced_insertionWord a))

end Counting
