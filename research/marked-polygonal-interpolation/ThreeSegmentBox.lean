import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Order.Real

/-!
The three-segment construction, endpoint formulas, crossing criterion and
triple exclusion are by AlyciaBHZ and contributors using Codex, CC BY 4.0.
https://github.com/lean4human/L4H-20261217-082230-1777-BipartitePlaneThrackleFiveQuartersBound/issues/3#issuecomment-7929060302
https://creativecommons.org/licenses/by/4.0/

The clearance and common-radius derivative arguments below are additions.
-/

namespace ThreeSegmentBox
variable {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

def middle (i x : R) : R := i * (x - i)
def mix (a b t : R) := (1 - t) * a + t * b

def wire (d i l r x : R) : R :=
  if x < 0 then mix l (middle i 0) (x + 1)
  else if 2 * d < x then mix (middle i (2 * d)) r (x - 2 * d)
  else middle i x

theorem ends (d i l r : R) (hd : 0 < d) :
    wire d i l r (-1) = l ∧ wire d i l r (2 * d + 1) = r := by
  have h : ¬ 2 * d + 1 < 0 := by linarith
  have h' : 2 * d < 2 * d + 1 := by linarith
  simp [wire, h, h', mix]

private theorem ordered {a b c e t : R} (ha : a < c) (hb : b < e)
    (ht : 0 ≤ t) (hu : t ≤ 1) : mix a b t < mix c e t := by
  unfold mix
  rcases ht.eq_or_lt with hz | h
  · subst t
    simpa using ha
  exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left ha.le (sub_nonneg.mpr hu))
    (mul_lt_mul_of_pos_left hb h)

theorem window {d i j l r L U x : R} (hi : 0 ≤ i) (hij : i < j) (hj : j < d)
    (hl : L < l) (hr : r < U) (hx : -1 ≤ x) (hy : x ≤ 2 * d + 1) :
    (wire d i l r x = wire d j L U x ↔ x = i + j) ∧
    (x < i + j → wire d j L U x < wire d i l r x) ∧
    (i + j < x → wire d i l r x < wire d j L U x) := by
  have factor (z : R) : middle j z - middle i z = (j - i) * (z - (i + j)) := by
    unfold middle
    ring
  have neg (z : R) (hz : z < i + j) : middle j z < middle i z := by
    apply sub_neg.mp
    rw [factor]
    exact mul_neg_of_pos_of_neg (sub_pos.mpr hij) (sub_neg.mpr hz)
  have pos (z : R) (hz : i + j < z) : middle i z < middle j z := by
    apply sub_pos.mp
    rw [factor]
    exact mul_pos (sub_pos.mpr hij) (sub_pos.mpr hz)
  unfold wire
  by_cases h : x < 0
  · rw [ite_eq_left h, ite_eq_left h]
    have a := ordered (t := x + 1) hl (neg 0 (by linarith)) (by linarith) (by linarith)
    exact ⟨iff_of_false (ne_of_gt a) (by linarith), fun _ => a, fun z => by linarith⟩
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h' : 2 * d < x
  · rw [ite_eq_left h', ite_eq_left h']
    have a := ordered (t := x - 2 * d) (pos (2 * d) (by linarith)) hr (by linarith) (by linarith)
    exact ⟨iff_of_false (ne_of_lt a) (by linarith), fun z => by linarith, fun _ => a⟩
  rw [ite_eq_right h', ite_eq_right h']
  refine ⟨⟨fun he => ?_, fun he => ?_⟩, neg x, pos x⟩
  · rcases lt_trichotomy x (i + j) with a | a | a
    · exact False.elim ((ne_of_gt (neg x a)) he)
    · exact a
    · exact False.elim ((ne_of_lt (pos x a)) he)
  · rw [he]
    unfold middle
    ring

theorem noTriple {d i j k l r L U a b x : R} (hi : 0 ≤ i) (hij : i < j) (hjk : j < k)
    (hk : k < d) (hl : L < l) (ha : a < L) (hr : r < U) (hb : U < b)
    (hx : -1 ≤ x) (hy : x ≤ 2 * d + 1)
    (p : wire d i l r x = wire d j L U x) (q : wire d j L U x = wire d k a b x) :
    False := by
  have e := (window hi hij (hjk.trans hk) hl hr hx hy).1.mp p
  have f := (window (hi.trans hij.le) hjk hk ha hb hx hy).1.mp q
  linarith

#print axioms ends
#print axioms window
#print axioms noTriple
end ThreeSegmentBox

namespace ThreeSegmentBox

open Filter Set
open scoped Topology

private theorem mix_abs_lt {a b t H : ℝ} (ha : |a| < H) (hb : |b| < H)
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) : |mix a b t| < H := by
  have hmem := convex_Ioo (-H) H (abs_lt.mp ha) (abs_lt.mp hb)
    (sub_nonneg.mpr ht₁) ht₀ (by ring : 1 - t + t = 1)
  exact abs_lt.mpr (by simpa only [mix, smul_eq_mul, Set.mem_Ioo] using hmem)

private theorem middle_abs_le {d i x : ℝ} (hi : 0 ≤ i) (hid : i ≤ d)
    (hx : 0 ≤ x) (hxd : x ≤ 2 * d) : |middle i x| ≤ d^2 := by
  have hd : 0 ≤ d := hi.trans hid
  have hiSq : i^2 ≤ d^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hid) (add_nonneg hd hi)]
  apply abs_le.mpr
  unfold middle
  constructor
  · nlinarith [mul_nonneg hi hx]
  · nlinarith [mul_nonneg hi (sub_nonneg.mpr hxd), sq_nonneg (d - i)]

/-- The complete graph of each replacement stays in the open vertical range. -/
theorem wire_abs_lt {d i l r x H : ℝ} (hi : 0 ≤ i) (hid : i ≤ d)
    (hH : d^2 < H) (hl : |l| < H) (hr : |r| < H)
    (hx : -1 ≤ x) (hy : x ≤ 2 * d + 1) : |wire d i l r x| < H := by
  have hd : 0 ≤ d := hi.trans hid
  unfold wire
  split_ifs with h₀ h₁
  · exact mix_abs_lt hl ((middle_abs_le hi hid le_rfl (by linarith)).trans_lt hH)
      (by linarith) (by linarith)
  · exact mix_abs_lt ((middle_abs_le hi hid (by linarith) le_rfl).trans_lt hH) hr
      (by linarith) (by linarith)
  · exact (middle_abs_le hi hid (le_of_not_gt h₀) (le_of_not_gt h₁)).trans_lt hH

/-- Both joins match, so the replacement height is continuous. -/
theorem wire_continuous {d : ℝ} (hd : 0 ≤ d) (i l r : ℝ) :
    Continuous (wire d i l r) := by
  have left : Continuous fun x : ℝ => mix l (middle i 0) (x + 1) := by
    unfold mix
    fun_prop
  have right : Continuous fun x : ℝ => mix (middle i (2 * d)) r (x - 2 * d) := by
    unfold mix
    fun_prop
  have center : Continuous (middle i) := by
    unfold middle
    fun_prop
  unfold wire
  refine left.if ?_ (right.if ?_ center)
  · intro x h
    have hx : x = 0 := frontier_lt_subset_eq continuous_id continuous_const h
    subst x
    have nonnegative : ¬ 2 * d < 0 := by linarith
    simp [mix, nonnegative]
  · intro x h
    have hx : 2 * d = x := frontier_lt_subset_eq continuous_const continuous_id h
    subst x
    simp [mix]

/-- On the open middle interval the wire has its prescribed slope. -/
theorem wire_middle_derivative {d i l r x : ℝ} (hx : 0 < x) (hy : x < 2 * d) :
    HasDerivAt (wire d i l r) i x := by
  have middleDerivative : HasDerivAt (middle i) i x := by
    change HasDerivAt (fun y : ℝ => i * (y - i)) i x
    simpa only [mul_one, id_eq] using ((hasDerivAt_id x).sub_const i).const_mul i
  apply middleDerivative.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hx hy] with y hy
  simp [wire, not_lt_of_ge hy.1.le, not_lt_of_ge hy.2.le]

/-- A single neighborhood works for all pairwise orders on either side of a
common meeting of a finite family of real graphs with distinct slopes. -/
theorem exists_common_side_order {ι : Type*} [Finite ι] [Preorder ι]
    (f : ι → ℝ → ℝ) (slopeAtZero : ι → ℝ) (height : ℝ)
    (atZero : ∀ i, f i 0 = height) (smooth : ∀ i, HasDerivAt (f i) (slopeAtZero i) 0)
    (orderedSlopes : StrictMono slopeAtZero) :
    ∃ ε > 0, ∀ t : ℝ, |t| < ε → ∀ i j : ι, i < j →
      (t < 0 → f j t < f i t) ∧ (0 < t → f i t < f j t) := by
  have pairs : ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ i j : ι, i < j →
      (t < 0 → f j t < f i t) ∧ (0 < t → f i t < f j t) := by
    refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => ?_
    by_cases hij : i < j
    · have hd := ((smooth j).sub (smooth i)).tendsto_slope
      have nonzero : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < slope (fun t => f j t - f i t) 0 t :=
        (tendsto_order.mp hd).1 0 (sub_pos.mpr (orderedSlopes hij))
      filter_upwards [nonzero] with t ht _
      simp only [slope_fun_def_field, sub_zero, atZero, sub_self] at ht
      constructor
      · intro hneg
        rcases div_pos_iff.mp ht with h | h
        · linarith [h.2]
        · linarith [h.1]
      · intro hpos
        rcases div_pos_iff.mp ht with h | h
        · linarith [h.1]
        · linarith [h.2]
    · exact Filter.Eventually.of_forall fun _ h => (hij h).elim
  obtain ⟨ε, hε, included⟩ := Metric.mem_nhdsWithin_iff.mp pairs
  refine ⟨ε, hε, fun t ht i j hij => ?_⟩
  by_cases hz : t = 0
  · subst t
    simp
  · have ball : t ∈ Metric.ball (0 : ℝ) ε := by simpa [Metric.mem_ball, Real.dist_eq]
    exact included ⟨ball, by simpa using hz⟩ i j hij

end ThreeSegmentBox

#print axioms ThreeSegmentBox.wire_abs_lt
#print axioms ThreeSegmentBox.wire_continuous
#print axioms ThreeSegmentBox.wire_middle_derivative
#print axioms ThreeSegmentBox.exists_common_side_order
