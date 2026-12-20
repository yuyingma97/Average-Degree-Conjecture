import PaperResults

/-! Exact formula in Rule 1, including the two normalizations. -/
noncomputable section
open Finset
open scoped Classical
namespace CD.Graph
variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
variable {Δ : ℕ} {H : ℚ} {x v : V}

/-- For small x the rate on every incident edge is one. -/
theorem pool_small (hd : G.FirstData H) (hx : G.d x < H) : G.pool H x = G.d x := by
  have hf : G.factor H x = 1 := if_neg (fun h => not_le_of_gt hx h.1)
  unfold pool R d
  refine sum_congr rfl fun w _ => ?_
  have p := G.pay_small hd hx w
  rw [pay, hf, mul_one, G.mu_symm w x] at p
  exact p

theorem factor_max (hd : G.FirstData H) (hx : G.d x < 2*H) :
    G.factor H x = q H (G.d x) / max (q H (G.d x)) (G.pool H x) := by
  rcases lt_or_ge (G.d x) H with hs|hm
  · rw [factor,if_neg (fun h => not_le_of_gt hs h.1),G.pool_small hd hs,
        show q H (G.d x) = H from min_eq_left (by linarith),
        max_eq_left hs.le,div_self (by linarith [hd.H1])]
  · rw [factor,if_pos ⟨hm,hx⟩,max_eq_right (G.pool_bound hd x hm hx)]

/-- The displayed denominator is positive, and the equality condition
on the rate holds even when H is not an integer. -/
theorem edge_rate (hc : G.PaperCritical Δ) (hv : 2*threshold Δ ≤ G.d v)
    (hx : G.d x < 2*threshold Δ) (adj : 0 < G.mu v x) :
    let H := threshold Δ
    let cv := G.d v - 2*H
    let qx := q H (G.d x)
    G.mu v x ≤ H + cv - qx ∧ 0 < H + cv - qx ∧
    rate H (G.d v) (G.d x) ≤ 1 ∧ (rate H (G.d v) (G.d x) = 1 ↔ qx = H) := by
  have h := G.first_round (G.delta_ge_two hc) (G.paper_iff.mp hc)
  have b : G.mu v x ≤ threshold Δ + (G.d v - 2*threshold Δ) - q (threshold Δ) (G.d x) :=
    by linarith only [h.pair v x adj,
      show q (threshold Δ) (G.d x) ≤ 2*threshold Δ - G.d x from min_le_right _ _]
  have pos := adj.trans_le b
  refine ⟨b,pos,rate_bounds.2,?_⟩
  dsimp only
  rw [rate,if_pos ⟨hv,hx⟩,div_eq_iff pos.ne',one_mul]
  constructor <;> intro eq <;> linarith only [eq]

/-- Total payment along all copies of vx equals multiplicity times the
per-edge payment in Rule 1. -/
theorem rule_one (hc : G.PaperCritical Δ) (hx : G.d x < 2*threshold Δ) (v : V) :
    let H := threshold Δ
    let qx := q H (G.d x)
    G.pay H v x = G.mu v x * (qx * rate H (G.d v) (G.d x) / max qx (G.pool H x)) := by
  have hd := G.first_round (G.delta_ge_two hc) (G.paper_iff.mp hc)
  dsimp only
  rw [pay,G.factor_max hd hx]
  ring

theorem rule_one_received (hc : G.PaperCritical Δ) (hx : G.d x < 2*threshold Δ) :
    let H := threshold Δ
    (∑ v, G.pay H v x) = min (q H (G.d x)) (G.pool H x) := by
  have h := G.first_round (G.delta_ge_two hc) (G.paper_iff.mp hc)
  dsimp only
  rcases lt_or_ge (G.d x) (threshold Δ) with hs|hm
  · rw [G.incoming_small h hs, G.pool_small h hs]
    exact (min_eq_right (le_min hs.le (by linarith))).symm
  · rw [G.incoming_medium h hm hx,min_eq_left (G.pool_bound h x hm hx)]
    exact (min_eq_right (by linarith)).symm

end CD.Graph
end
