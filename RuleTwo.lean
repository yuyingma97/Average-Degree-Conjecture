import Ex

/-!
# The second round of discharging, Section 3.2

An edge is an element of E, so parallel copies contribute separately.
Every edge of Eₓ pays. The extra inequalities of Lemma 2.3(b) will be
used only to lower-bound the amount received.
-/
noncomputable section
open Finset
open scoped Classical
namespace CD.Graph
variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)

/-- Extend the family by the empty set at all other vertices. -/
def ruleEdges (H : ℚ) (x : V) : Finset E :=
  if G.d x < H then G.Ex H x else ∅

/-- The share of v on e. On an assigned edge only its two ends pay. -/
def edgePayment (H : ℚ) (v : V) (e : E) : ℚ :=
  (if G.a e = v then G.share H v else 0) * G.flag H (G.b e) +
  (if G.b e = v then G.share H v else 0) * G.flag H (G.a e)

/-- Total payment from v to x by Rule 2. -/
def pay₂ (H : ℚ) (v x : V) : ℚ :=
  ∑ e ∈ G.ruleEdges H x, G.edgePayment H v e

/-- Actual charge after the second round. -/
def M2 (H : ℚ) (v : V) : ℚ :=
  G.M H v + (∑ u, G.pay₂ H u v) - ∑ x, G.pay₂ H v x

variable {H : ℚ}

theorem mem_ruleEdges {x : V} {e : E} :
    e ∈ G.ruleEdges H x ↔ G.d x < H ∧ e ∈ G.Ex H x := by
  by_cases hx : G.d x < H <;> simp [ruleEdges, hx]

theorem ruleEdges_unique (h : G.FirstData H) (x y : V) (e : E)
    (hx : e ∈ G.ruleEdges H x) (hy : e ∈ G.ruleEdges H y) : x = y := by
  obtain ⟨xs,ex⟩ := G.mem_ruleEdges.mp hx
  obtain ⟨ys,ey⟩ := G.mem_ruleEdges.mp hy
  exact G.unique h.upper xs ys (mem_filter.mp ex).2.2.2 (mem_filter.mp ey).2.2.2

theorem capacity_ell (H : ℚ) (v : V) :
    G.capacity H v = 3*H - 1 - G.ell H v := by
  unfold capacity ell
  ring

private theorem positive_capacity {v u : V} (hu : 2*H ≤ G.d u) (hvu : 0 < G.mu v u) :
    0 < G.capacity H v := by
  rw [← G.capacity_sum H]
  apply lt_of_lt_of_le _ (single_le_sum (fun w _ => mul_nonneg (G.mu_nonneg v w)
    (show 0 ≤ G.flag H w by unfold flag; split <;> norm_num)) (mem_univ u))
  simpa [flag, not_lt_of_ge hu] using hvu

/-- Rule 2 in the notation on page 6. At either end the denominator is
positive and the amount sent is exactly (M₁(v) − 2H)/(Δ − ℓᵥ). -/
theorem rule_two_endpoint {Δ : ℕ} {x v : V} {e : E}
    (he : e ∈ G.Ex (threshold Δ) x) (hv : e ∈ G.inc v) :
    0 < (Δ : ℚ) - G.ell (threshold Δ) v ∧
    G.edgePayment (threshold Δ) v e =
      (G.M (threshold Δ) v - 2*threshold Δ) / ((Δ : ℚ) - G.ell (threshold Δ) v) := by
  obtain ⟨ha,hb,_⟩ := (mem_filter.mp he).2
  have cap (u : V) : (Δ : ℚ) - G.ell (threshold Δ) u = G.capacity (threshold Δ) u := by
    rw [G.capacity_ell, ← threshold_eq]
  rw [cap]
  rcases G.mem_inc.mp hv with h | h <;> subst v
  · refine ⟨G.positive_capacity hb (G.pos_a e), ?_⟩
    simp [edgePayment, flag, share, not_lt_of_ge ha, not_lt_of_ge hb, (G.loopless e).symm]
  · have hp := G.pos_a e
    rw [G.mu_symm] at hp
    refine ⟨G.positive_capacity ha hp, ?_⟩
    simp [edgePayment, flag, share, not_lt_of_ge ha, not_lt_of_ge hb, G.loopless e]

theorem payment_nonneg (h : G.FirstData H) (v : V) (e : E) :
    0 ≤ G.edgePayment H v e := by
  have flag0 (u : V) : 0 ≤ G.flag H u := by unfold flag; split <;> norm_num
  have ind (u : V) : 0 ≤ (if u = v then G.share H v else 0) := by
    split
    · exact G.share_nonneg h v
    · exact le_rfl
  exact add_nonneg (mul_nonneg (ind _) (flag0 _)) (mul_nonneg (ind _) (flag0 _))

theorem payment_total (H : ℚ) (e : E) :
    ∑ v, G.edgePayment H v e = G.weight H e := by
  simp [edgePayment, sum_add_distrib, ← sum_mul, weight]

theorem pay₂_in (H : ℚ) (x : V) :
    ∑ v, G.pay₂ H v x = ∑ e ∈ G.ruleEdges H x, G.weight H e := by
  unfold pay₂
  rw [sum_comm]
  exact sum_congr rfl fun e _ => G.payment_total H e

/-- The disjointness of the Eₓ bounds the amount sent by each vertex. -/
theorem pay₂_out (h : G.FirstData H) (v : V) :
    ∑ x, G.pay₂ H v x ≤ G.share H v * G.capacity H v := by
  apply (conserve (G.ruleEdges H) (G.edgePayment H v) (G.payment_nonneg h v)
    (G.ruleEdges_unique h)).trans
  let f : V → ℚ := fun u => if u = v then G.share H v else 0
  unfold edgePayment
  apply le_of_eq
  exact (G.edge_sum f (G.flag H)).trans (by simp [f, G.capacity_sum])

/-- Exact conservation. The unused shares stay with the sender. -/
theorem M2_sum (H : ℚ) :
    (∑ v, G.M2 H v) = 2 * (Fintype.card E : ℚ) := by
  unfold M2
  rw [sum_sub_distrib, sum_add_distrib, G.M_sum, sum_comm (f := fun v u => G.pay₂ H u v)]
  ring

theorem pay₂_out_low {v : V} (hv : G.d v < 2*H) :
    (∑ x, G.pay₂ H v x) = 0 := by
  simp [pay₂, edgePayment, share, hv]

theorem pay₂_out_high (h : G.FirstData H) {v : V} (hv : 2*H ≤ G.d v) :
    (∑ x, G.pay₂ H v x) ≤ G.M H v - 2*H := by
  apply (G.pay₂_out h v).trans
  unfold share
  rw [if_neg (not_lt_of_ge hv)]
  by_cases hz : G.capacity H v = 0
  · rw [hz, mul_zero]
    exact sub_nonneg.mpr (G.M_high h hv)
  · exact (div_mul_cancel₀ _ hz).le

/-- Small vertices receive the sum of the payments from both ends
of every edge in Eₓ. -/
theorem M2_small (h : G.FirstData H) {x : V} (hx : G.d x < H) :
    G.M2 H x = 2*G.d x +
      ∑ e ∈ G.Ex H x, (G.share H (G.a e) + G.share H (G.b e)) := by
  have low : G.d x < 2*H := by linarith [h.H1]
  rw [M2, G.M_small h hx, G.pay₂_out_low low, sub_zero, G.pay₂_in, ruleEdges, if_pos hx]
  refine congrArg (fun t : ℚ => 2*G.d x + t) (sum_congr rfl fun e he => ?_)
  obtain ⟨ha,hb,_⟩ := (mem_filter.mp he).2
  simp [weight,flag,not_lt_of_ge ha,not_lt_of_ge hb]

theorem M2_medium (h : G.FirstData H) {v : V}
    (hv : H ≤ G.d v) (hl : G.d v < 2*H) : G.M2 H v = 2*H := by
  rw [M2, G.M_low hl, G.incoming_medium h hv hl, G.pay₂_out_low hl, G.pay₂_in]
  simp [ruleEdges,not_lt_of_ge hv]

theorem M2_high (h : G.FirstData H) {v : V} (hv : 2*H ≤ G.d v) :
    2*H ≤ G.M2 H v := by
  have hh : H ≤ G.d v := by linarith [h.H1]
  rw [M2, G.pay₂_in, ruleEdges, if_neg (not_lt_of_ge hh), sum_empty, add_zero]
  linarith only [G.pay₂_out_high h hv]

theorem selected_subset_ruleEdges (H : ℚ) (x : V) :
    G.selected H x ⊆ G.ruleEdges H x := by
  intro e he
  obtain ⟨hx, ⟨ha,hb,_⟩,hel⟩ := (mem_filter.mp he).2
  exact G.mem_ruleEdges.mpr ⟨hx,mem_filter.mpr ⟨mem_univ _,ha,hb,hel⟩⟩

theorem lower_le_M2 (h : G.FirstData H) (x : V) :
    G.finalLower H (G.selected H) x ≤ G.M2 H x := by
  have hi := sum_le_sum_of_subset_of_nonneg (G.selected_subset_ruleEdges H x)
    (fun e _ _ => G.weight_nonneg h e)
  rw [M2, G.pay₂_in, finalLower, keep]
  linarith only [hi, G.pay₂_out h x]

theorem M2_small_gain (h : G.FirstData H) (hp : ∀ v, 0 < G.d v)
    (hs : G.Enough H) {x : V} (hx : G.d x < H) :
    2*H + 2*G.r x*(2*G.d x-G.r x)/(3*(3*H-G.d x)) ≤ G.M2 H x :=
  (G.small_gain h hp hs hx).trans (G.lower_le_M2 h x)

theorem M2_ge (h : G.FirstData H) (hp : ∀ v, 0 < G.d v)
    (hs : G.Enough H) (x : V) : 2*H ≤ G.M2 H x := by
  rcases lt_or_ge (G.d x) H with hx | hx
  · exact le_trans (le_add_of_nonneg_right (extra_nonneg h.H1 hx
      (G.r_nonneg h.upper h.pair x (hp x)) (G.r_bound x))) (G.M2_small_gain h hp hs hx)
  rcases lt_or_ge (G.d x) (2*H) with hl | hv
  · exact (G.M2_medium h hx hl).ge
  · exact G.M2_high h hv

theorem M2_critical {Δ : ℕ} (hΔ : 2 ≤ Δ) (hc : G.PaperCritical Δ) (x : V) :
    2*threshold Δ ≤ G.M2 (threshold Δ) x := by
  have h := G.paper_iff.mp hc
  exact G.M2_ge (G.first_round hΔ h) h.pos (G.structural h) x

/-- Theorem 1.1, summing the actual charges of the two rounds. -/
theorem main_bound_rule_two {Δ : ℕ} (hΔ : 2 ≤ Δ) (hc : G.PaperCritical Δ) :
    (Δ + 1) * Fintype.card V ≤ 3 * Fintype.card E := by
  have h := sum_le_sum (s := univ) fun x _ => G.M2_critical hΔ hc x
  rw [sum_const, card_univ, nsmul_eq_mul, G.M2_sum] at h
  unfold threshold at h
  have t : ((Δ : ℚ) + 1) * Fintype.card V ≤ 3 * (Fintype.card E : ℚ) := by
    linarith only [h]
  exact_mod_cast t

theorem average_bound_rule_two {Δ : ℕ} (hΔ : 2 ≤ Δ) (hc : G.PaperCritical Δ) :
    (2 * (Δ : ℚ) + 2) / 3 ≤ 2 * (Fintype.card E : ℚ) / (Fintype.card V : ℚ) :=
  G.average_of_count hc (G.main_bound_rule_two hΔ hc)

/-- The first step in the concluding remarks. Every vertex is tight
when equality holds in Theorem 1.1. -/
theorem M2_eq_of_equality {Δ : ℕ} (hΔ : 2 ≤ Δ) (hc : G.PaperCritical Δ)
    (heq : (Δ + 1) * Fintype.card V = 3 * Fintype.card E) (x : V) :
    G.M2 (threshold Δ) x = 2*threshold Δ := by
  have low : ∀ v ∈ (univ : Finset V), 2*threshold Δ ≤ G.M2 (threshold Δ) v :=
    fun v _ => G.M2_critical hΔ hc v
  have rat : ((Δ : ℚ) + 1) * Fintype.card V = 3 * (Fintype.card E : ℚ) := by
    exact_mod_cast heq
  have eq : (∑ _ : V, 2*threshold Δ) = ∑ v, G.M2 (threshold Δ) v := by
    rw [sum_const, card_univ, nsmul_eq_mul, G.M2_sum]
    unfold threshold
    linarith only [rat]
  exact ((sum_eq_sum_iff_of_le low).mp eq x (mem_univ _)).symm

end CD.Graph
end
