import MinimumAverageDegree

/-! The sets E_x of Section 2.2. Only their definition is needed for Rule 2. -/
open Finset
open scoped Classical
noncomputable section
namespace CD.Graph
variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)

/-- The high-high edges satisfying the strict inequality defining E_x. -/
def Ex (H : ℚ) (x : V) : Finset E :=
  univ.filter fun e => 2*H ≤ G.d (G.a e) ∧ 2*H ≤ G.d (G.b e) ∧ G.Eligible H x e

/-- The sets E_x indexed by distinct small vertices are disjoint. -/
theorem Ex_disjoint {Δ : ℕ} (hc : G.PaperCritical Δ) {x y : V}
    (hx : G.d x < threshold Δ) (hy : G.d y < threshold Δ) (hxy : x ≠ y) :
    Disjoint (G.Ex (threshold Δ) x) (G.Ex (threshold Δ) y) := by
  refine disjoint_left.mpr fun e he hf => hxy (G.unique ?_ hx hy
    (mem_filter.mp he).2.2.2 (mem_filter.mp hf).2.2.2)
  intro v
  rw [← threshold_eq]
  exact hc.max v
end CD.Graph
end
