-- SPDX-License-Identifier: CC-BY-4.0
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PeriodicStrip

def height (left right t : ℝ) : ℝ := (1 - t) * left + t * right

def strand (period : ℝ) (left right : Fin n → ℝ)
    (i : Fin n) (shift : ℤ) (t : ℝ) : ℝ × ℝ :=
  (t, height (left i) (right i) t + (shift : ℝ) * period)

private theorem height_lt {a b c d t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (hleft : a < c) (hright : b < d) : height a b t < height c d t := by
  rcases eq_or_lt_of_le ht₀ with rfl | ht
  · simpa [height] using hleft
  · have hl := mul_le_mul_of_nonneg_left hleft.le (sub_nonneg.mpr ht₁)
    have hr := mul_lt_mul_of_pos_left hright ht
    exact add_lt_add_of_le_of_lt hl hr

private theorem height_add (a b t period : ℝ) :
    height (a + period) (b + period) t = height a b t + period := by
  unfold height
  ring

/-- Within one period the interpolated lifts have the same strict order as the endpoints. -/
theorem height_order {n : ℕ} {period : ℝ} {left right : Fin n → ℝ}
    (leftOrder : StrictMono left) (rightOrder : StrictMono right)
    (leftWidth : ∀ i j, i < j → left j < left i + period)
    (rightWidth : ∀ i j, i < j → right j < right i + period)
    {i j : Fin n} (order : i < j) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    height (left i) (right i) t < height (left j) (right j) t ∧
    height (left j) (right j) t < height (left i) (right i) t + period := by
  refine ⟨height_lt ht₀ ht₁ (leftOrder order) (rightOrder order), ?_⟩
  rw [← height_add]
  exact height_lt ht₀ ht₁ (leftWidth i j order) (rightWidth i j order)

/-- Two translated strands can meet only when both the strand and the translate agree. -/
theorem strand_meeting {n : ℕ} {period : ℝ} (periodPositive : 0 < period)
    {left right : Fin n → ℝ}
    (leftOrder : StrictMono left) (rightOrder : StrictMono right)
    (leftWidth : ∀ i j, i < j → left j < left i + period)
    (rightWidth : ∀ i j, i < j → right j < right i + period)
    {i j : Fin n} {k l : ℤ} {t u : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (meeting : strand period left right i k t = strand period left right j l u) :
    i = j ∧ k = l ∧ t = u := by
  have time : t = u := congrArg Prod.fst meeting
  subst u
  have ordinate :
      height (left i) (right i) t + (k : ℝ) * period =
        height (left j) (right j) t + (l : ℝ) * period :=
    congrArg Prod.snd meeting
  have distinct (a b : Fin n) (m p : ℤ) (order : a < b) :
      height (left a) (right a) t + (m : ℝ) * period ≠
        height (left b) (right b) t + (p : ℝ) * period := by
    intro equal
    obtain ⟨lower, upper⟩ := height_order leftOrder rightOrder leftWidth rightWidth order ht₀ ht₁
    rcases le_or_gt m p with translateOrder | translateOrder
    · have castOrder : (m : ℝ) ≤ p := by exact_mod_cast translateOrder
      have translateBound := mul_le_mul_of_nonneg_right castOrder periodPositive.le
      exact (add_lt_add_of_lt_of_le lower translateBound).ne equal
    · have nextInt : p + 1 ≤ m := by omega
      have castOrder : (p : ℝ) + 1 ≤ m := by exact_mod_cast nextInt
      have translateBound := mul_le_mul_of_nonneg_right castOrder periodPositive.le
      linarith
  rcases lt_trichotomy i j with order | same | order
  · exact (distinct i j k l order ordinate).elim
  · subst j
    refine ⟨rfl, ?_, rfl⟩
    have products : (k : ℝ) * period = (l : ℝ) * period := add_left_cancel ordinate
    have casts := (mul_left_inj' periodPositive.ne').mp products
    exact_mod_cast casts
  · exact (distinct j i l k order ordinate.symm).elim

end PeriodicStrip

#print axioms PeriodicStrip.height_order
#print axioms PeriodicStrip.strand_meeting
