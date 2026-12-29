import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Digits at distinct exponents

For digits `dᵢ < B` placed at distinct exponents `r i`, the reading `∑ᵢ dᵢ B^{r i}`
(`Counting.digitSum`) has two properties used to select a vertex by a perturbed objective:
* the digit at the largest exponent where two digit families differ decides the comparison of
  their readings (`Counting.digitSum_lt_of_first`);
* every digit is recovered by division with remainder (`Counting.digit_digitSum`), so the reading
  determines the digits (`Counting.digitSum_injective`).
-/

namespace Counting

open Finset

variable {ι : Type*} [Fintype ι] {B : ℕ} {r : ι → ℕ}

/-- The reading `∑ᵢ dᵢ B^{r i}` of the digits `dᵢ` placed at the exponents `r i`. -/
def digitSum (B : ℕ) (r : ι → ℕ) (d : ι → ℕ) : ℕ := ∑ i, d i * B ^ r i

/-- `∑_{s < t} (B - 1) B^s = B^t - 1`, in the form `∑_{s < t} (B - 1) B^s + 1 = B^t`. -/
theorem sum_range_digits (hB : 0 < B) (t : ℕ) :
    ∑ s ∈ range t, (B - 1) * B ^ s + 1 = B ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ, add_right_comm, ih, pow_succ]
    have : B - 1 + 1 = B := Nat.sub_add_cancel hB
    calc B ^ t + (B - 1) * B ^ t = B ^ t * (B - 1 + 1) := by ring
      _ = B ^ t * B := by rw [this]

variable (hr : Function.Injective r) {d d' : ι → ℕ}
include hr

/-- **Low digits.** Digits below `B` at distinct exponents below `t` read to less than `B^t`. -/
theorem sum_filter_lt_pow (hB : 0 < B) (hd : ∀ i, d i < B) (t : ℕ) :
    ∑ i ∈ univ.filter (fun i => r i < t), d i * B ^ r i < B ^ t := by
  classical
  have h1 : ∑ i ∈ univ.filter (fun i => r i < t), d i * B ^ r i ≤
      ∑ i ∈ univ.filter (fun i => r i < t), (B - 1) * B ^ r i :=
    sum_le_sum fun i _ => Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt (hd i))
  have h2 : ∑ i ∈ univ.filter (fun i => r i < t), (B - 1) * B ^ r i =
      ∑ s ∈ (univ.filter (fun i => r i < t)).image r, (B - 1) * B ^ s :=
    (sum_image (f := fun s => (B - 1) * B ^ s) fun i _ j _ h => hr h).symm
  have h3 : ∑ s ∈ (univ.filter (fun i => r i < t)).image r, (B - 1) * B ^ s ≤
      ∑ s ∈ range t, (B - 1) * B ^ s := by
    apply sum_le_sum_of_subset
    intro s hs
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hs
    exact mem_range.2 (mem_filter.1 hi).2
  have h4 := sum_range_digits hB t
  omega

/-- The reading splits at the exponent `r j`: the digits above, the digit `j`, the digits
below. -/
theorem digitSum_split (j : ι) : digitSum B r d =
    ∑ i ∈ univ.filter (fun i => r j < r i), d i * B ^ r i + d j * B ^ r j +
      ∑ i ∈ univ.filter (fun i => r i < r j), d i * B ^ r i := by
  classical
  have hle : ∑ i ∈ univ.filter (fun i => ¬ r j < r i), d i * B ^ r i =
      d j * B ^ r j + ∑ i ∈ univ.filter (fun i => r i < r j), d i * B ^ r i := by
    have hj : j ∈ univ.filter (fun i => ¬ r j < r i) := mem_filter.2 ⟨mem_univ _, lt_irrefl _⟩
    rw [← add_sum_erase _ _ hj]
    congr 1
    apply sum_congr _ fun _ _ => rfl
    ext i
    simp only [mem_erase, mem_filter, mem_univ, true_and, not_lt]
    constructor
    · rintro ⟨hij, hle⟩
      exact lt_of_le_of_ne hle fun h => hij (hr h)
    · intro h
      exact ⟨fun hij => by rw [hij] at h; exact lt_irrefl _ h, h.le⟩
  rw [digitSum, ← sum_filter_add_sum_filter_not univ (fun i => r j < r i), hle, add_assoc]

/-- **The first differing digit decides.** If the digits agree at every exponent above `r j` and
`d j < d' j`, the reading of `d` is smaller. -/
theorem digitSum_lt_of_first (hB : 0 < B) (hd : ∀ i, d i < B) {j : ι} (hlt : d j < d' j)
    (hhi : ∀ i, r j < r i → d i = d' i) : digitSum B r d < digitSum B r d' := by
  classical
  rw [digitSum_split hr j, digitSum_split hr j (d := d')]
  have hH : ∑ i ∈ univ.filter (fun i => r j < r i), d i * B ^ r i =
      ∑ i ∈ univ.filter (fun i => r j < r i), d' i * B ^ r i :=
    sum_congr rfl fun i hi => by rw [hhi i (mem_filter.1 hi).2]
  have hL := sum_filter_lt_pow hr hB hd (r j)
  have hP : d j * B ^ r j + B ^ r j ≤ d' j * B ^ r j := by
    have := Nat.mul_le_mul_right (B ^ r j) (Nat.succ_le_of_lt hlt)
    rw [Nat.succ_mul] at this
    exact this
  omega

/-- **Decoding.** The digit at the exponent `r j` is `⌊S / B^{r j}⌋ mod B`. -/
theorem digit_digitSum (hB : 0 < B) (hd : ∀ i, d i < B) (j : ι) :
    digitSum B r d / B ^ r j % B = d j := by
  classical
  rw [digitSum_split hr j]
  set H := ∑ i ∈ univ.filter (fun i => r j < r i), d i * B ^ r i
  set L := ∑ i ∈ univ.filter (fun i => r i < r j), d i * B ^ r i
  have hL : L < B ^ r j := sum_filter_lt_pow hr hB hd (r j)
  have hdvd : B ^ (r j + 1) ∣ H := dvd_sum fun i hi =>
    Dvd.dvd.mul_left (pow_dvd_pow B (mem_filter.1 hi).2) _
  obtain ⟨c, hc⟩ := hdvd
  have hpos : 0 < B ^ r j := pow_pos hB _
  have hsplit : H + d j * B ^ r j + L = L + B ^ r j * (B * c + d j) := by
    rw [hc, pow_succ]; ring
  rw [hsplit, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hL, zero_add,
    Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (hd j)]

/-- The reading determines the digits. -/
theorem digitSum_injective (hB : 0 < B) (hd : ∀ i, d i < B) (hd' : ∀ i, d' i < B)
    (h : digitSum B r d = digitSum B r d') : d = d' := by
  funext j
  rw [← digit_digitSum hr hB hd j, ← digit_digitSum hr hB hd' j, h]

/-- The reading of digits below `B` at exponents below `t` is below `B^t`. -/
theorem digitSum_lt_pow (hB : 0 < B) (hd : ∀ i, d i < B) {t : ℕ} (ht : ∀ i, r i < t) :
    digitSum B r d < B ^ t := by
  classical
  have := sum_filter_lt_pow hr hB hd t
  rwa [filter_true_of_mem fun i _ => ht i] at this

end Counting
