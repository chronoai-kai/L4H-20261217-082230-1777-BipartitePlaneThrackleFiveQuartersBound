import Target
import Mathlib.Topology.Order.Compact

namespace CrossingLocalization

/-- Small uniform changes to two curves preserve their separation on a compact
set of parameter pairs where the original curves have no common points. -/
theorem avoid_compact {f g : ℝ → P30} (hf : Continuous f) (hg : Continuous g)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hdisjoint : ∀ z ∈ K, f z.1 ≠ g z.2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (f' g' : ℝ → P30) (z : ℝ × ℝ), z ∈ K →
      dist (f z.1) (f' z.1) < δ → dist (g z.2) (g' z.2) < δ →
      f' z.1 ≠ g' z.2 := by
  have hc : Continuous (fun z : ℝ × ℝ => dist (f z.1) (g z.2)) :=
    (hf.comp continuous_fst).dist (hg.comp continuous_snd)
  obtain ⟨ε, hε, hbound⟩ := hK.exists_forall_le' hc.continuousOn
    (a := (0 : ℝ)) fun z hz => dist_pos.mpr (hdisjoint z hz)
  refine ⟨ε / 2, by linarith, ?_⟩
  intro f' g' z hz hcloseF hcloseG heq
  have htriangle := dist_triangle (f z.1) (f' z.1) (g z.2)
  rw [heq, dist_comm (g' z.2) (g z.2)] at htriangle
  rw [heq] at hcloseF
  have hlo := hbound z hz
  linarith

/-- For an admitted drawing, each pair's crossings remain inside any open set
containing its original parameter pair, provided both curves are close on
the closed unit interval. -/
theorem meetings_mem_open {n m : ℕ} {p : Fin n → P30}
    {a b : Fin m → Fin n} {c : Fin m → ℝ → P30}
    (h : drawing30 p a b c) {i j : Fin m}
    {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hcontains : ∀ t u : ℝ, t ∈ Set.Icc (0 : ℝ) 1 → u ∈ Set.Icc (0 : ℝ) 1 →
      c i t = c j u → (t, u) ∈ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (f g : ℝ → P30),
      (∀ t ∈ Set.Icc (0 : ℝ) 1, dist (c i t) (f t) < δ) →
      (∀ u ∈ Set.Icc (0 : ℝ) 1, dist (c j u) (g u) < δ) →
      ∀ (t u : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → u ∈ Set.Icc (0 : ℝ) 1 →
        f t = g u → (t, u) ∈ U := by
  let I := Set.Icc (0 : ℝ) 1
  have hK : IsCompact ((I ×ˢ I) \ U) :=
    (isCompact_Icc.prod isCompact_Icc).diff hU
  have hc (k : Fin m) : Continuous (c k) := (h.2.2.2.1 k).2.2.1.continuous
  obtain ⟨δ, hδ, hsep⟩ := avoid_compact (hc i) (hc j) hK (by
    intro z hz heq
    exact hz.2 (hcontains z.1 z.2 hz.1.1 hz.1.2 heq))
  refine ⟨δ, hδ, ?_⟩
  intro f g hf hg t u ht hu heq
  by_contra hn
  exact hsep f g (t, u) ⟨⟨ht, hu⟩, hn⟩ (hf t ht) (hg u hu) heq

/-- A sufficiently close approximation can only have self-intersections at
parameters less than η apart. -/
theorem self_meetings_close {n m : ℕ} {p : Fin n → P30}
    {a b : Fin m → Fin n} {c : Fin m → ℝ → P30}
    (h : drawing30 p a b c) (i : Fin m) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (f : ℝ → P30),
      (∀ t ∈ Set.Icc (0 : ℝ) 1, dist (c i t) (f t) < δ) →
      ∀ (t u : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → u ∈ Set.Icc (0 : ℝ) 1 →
        f t = f u → dist t u < η := by
  have hU : IsOpen {z : ℝ × ℝ | dist z.1 z.2 < η} :=
    isOpen_lt (continuous_fst.dist continuous_snd) continuous_const
  obtain ⟨δ, hδ, hnear⟩ := meetings_mem_open h (i := i) (j := i) hU (by
    intro t u ht hu heq
    have htu := (h.2.2.2.1 i).2.2.2.1 ht hu heq
    simpa [htu] using hη)
  exact ⟨δ, hδ, fun f hf t u ht hu heq => hnear f f hf hf t u ht hu heq⟩

/-- A lower distance bound for the main term and a smaller upper bound
for the remainder give uniqueness of a crossing within its parameter set. -/
theorem injOn_add_of_dist_bounds {X Y : Type*} [MetricSpace X] [NormedAddCommGroup Y]
    {D : Set X} {L R : X → Y} {lower upper : ℝ} (h : upper < lower)
    (hL : ∀ x ∈ D, ∀ y ∈ D, lower * dist x y ≤ dist (L x) (L y))
    (hR : ∀ x ∈ D, ∀ y ∈ D, dist (R x) (R y) ≤ upper * dist x y) :
    Set.InjOn (fun x => L x + R x) D := by
  intro x hx y hy heq
  by_contra hxy
  have hd : 0 < dist x y := dist_pos.mpr hxy
  have heq' : L x - L y = R y - R x := by
    have hsum : L x + R x = L y + R y := heq
    calc
      L x - L y = (L x + R x) - (L y + R x) := by abel
      _ = (L y + R y) - (L y + R x) := by rw [hsum]
      _ = R y - R x := by abel
  have hdist : dist (L x) (L y) = dist (R x) (R y) := by
    rw [dist_eq_norm, heq', ← dist_eq_norm, dist_comm]
  exact (not_lt_of_ge ((hL x hx y hy).trans (hdist ▸ hR x hx y hy)))
    (mul_lt_mul_of_pos_right h hd)

end CrossingLocalization
