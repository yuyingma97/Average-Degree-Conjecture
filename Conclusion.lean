import FirstRule
import RuleTwo

/-!
# Theorem 1.1 and the concluding remarks

This route sums the exact charges on all edges in each E_x.
The average is the sum of the degrees divided by the order.
-/
open Finset
open scoped Classical
noncomputable section
namespace CD.Graph
variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) {Δ : ℕ}

/-- Theorem 1.1, in terms of the incident edges at each vertex. -/
theorem theorem1_1 (hΔ : 2 ≤ Δ) (hc : G.PaperCritical Δ) :
    (2*(Δ : ℚ)+2)/3 ≤ (∑ v, ((G.inc v).card : ℚ)) / (Fintype.card V : ℚ) := by
  simp_rw [← G.d_eq]
  rw [G.degree_sum]
  exact G.average_bound_rule_two hΔ hc

/-- Express equality with no division. -/
theorem mean_eq_iff_count (hc : G.PaperCritical Δ) :
    (∑ v, G.d v) / (Fintype.card V : ℚ) = (2*(Δ : ℚ)+2)/3 ↔
      (Δ+1) * Fintype.card V = 3 * Fintype.card E := by
  obtain ⟨x,_⟩ := hc.attained
  have hp : 0 < (Fintype.card V : ℚ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x⟩)
  rw [G.degree_sum,div_eq_div_iff hp.ne' (by norm_num : (3:ℚ) ≠ 0)]
  have h : ((Δ:ℚ)+1) * (Fintype.card V : ℚ) = 3 * (Fintype.card E : ℚ) ↔
      (Δ+1) * Fintype.card V = 3 * Fintype.card E := by norm_cast
  rw [← h]
  constructor <;> intro eq <;> linarith only [eq]

/-- The last two paragraphs of the manuscript, with the edge count included. -/
theorem equality_with_small (hc : G.PaperCritical Δ)
    (heq : (∑ v, G.d v) / (Fintype.card V : ℚ) = (2*(Δ : ℚ)+2)/3)
    (hs : ∃ x, G.d x < threshold Δ) :
    Fintype.card V = 3 ∧ Fintype.card E = Δ + 1 ∧
    ∃ u v w, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ G.mu u v = 1 ∧
      0 < G.mu u w ∧ 0 < G.mu v w ∧ G.mu u w + G.mu v w = (Δ : ℚ) := by
  obtain ⟨x,hx⟩ := hs
  have he := (G.mean_eq_iff_count hc).mp heq
  have h := G.paper_iff.mp hc
  obtain ⟨hv,ht⟩ := G.equality_of_count (G.delta_ge_two hc) hc (G.structural h) he hx
  rw [hv] at he
  exact ⟨hv, by omega,ht⟩

/-- On three vertices all edge copies are pairwise incident. -/
theorem triangle_size (hc : G.PaperCritical Δ) (hv : Fintype.card V = 3) :
    Fintype.card E = Δ+1 := by
  let ends (e : E) : Finset V := {G.a e,G.b e}
  obtain ⟨c,hc'⟩ := hc.colorable
  have inj : Function.Injective c := by
    intro e f he
    have overlap : ¬ Disjoint (ends e) (ends f) := by
      intro dis
      have hb := card_le_card (subset_univ (ends e ∪ ends f))
      rw [card_union_of_disjoint dis,card_univ,hv] at hb
      unfold ends at hb
      rw [card_pair (G.loopless e),card_pair (G.loopless f)] at hb
      omega
    obtain ⟨v,he',hf'⟩ := not_disjoint_iff.mp overlap
    apply hc' v e _ f _ he
    · simpa [ends,G.mem_inc,eq_comm] using he'
    · simpa [ends,G.mem_inc,eq_comm] using hf'
  have h := Fintype.card_le_of_injective c inj
  rw [Fintype.card_fin] at h
  have hl := G.main_bound_rule_two (G.delta_ge_two hc) hc
  rw [hv] at hl
  omega

/-- The converse also holds. The small-vertex hypothesis in the forward
direction is retained throughout. -/
theorem equality_iff_three (hc : G.PaperCritical Δ) (hs : ∃ x, G.d x < threshold Δ) :
    (∑ v, G.d v) / (Fintype.card V : ℚ) = (2*(Δ : ℚ)+2)/3 ↔
      Fintype.card V = 3 := by
  refine ⟨fun he => (G.equality_with_small hc he hs).1,fun hv => ?_⟩
  rw [G.mean_eq_iff_count hc,hv,G.triangle_size hc hv,Nat.mul_comm]

#print axioms theorem1_1
#print axioms equality_with_small
#print axioms equality_iff_three
end CD.Graph
end
