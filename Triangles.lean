import MinimumAverageDegree

/-!
# Sharp examples in the introduction

We split the Δ edges at vertex 0 into two parallel classes and add one
edge between vertices 1 and 2. For every choice of the class sizes, the
colorings are the same as for the triangle of multiplicities Δ - 1, 1, 1.
-/

noncomputable section
open Finset
open scoped Classical
namespace CD

/-- All loopless multigraphs on three vertices with a common edge index
set have exactly the same proper colorings on each subset of edges.
Indeed, every two edges meet. -/
theorem triangle_transfer {E : Type} [Fintype E] {k : ℕ}
    (G G' : Graph (Fin 3) E) {F : Finset E} {c : E → Fin k}
    (hc : G.Coloring F c) : G'.Coloring F c := by
  have meet : ∀ a b d e : Fin 3, a ≠ b → d ≠ e →
      ∃ x, (a = x ∨ b = x) ∧ (d = x ∨ e = x) := by decide
  intro _ e he f hf h
  obtain ⟨x, he', hf'⟩ :=
    meet (G.a e) (G.b e) (G.a f) (G.b f) (G.loopless e) (G.loopless f)
  exact hc x e (mem_inter.mpr ⟨G.mem_inc.mpr he', (mem_inter.mp he).2⟩)
    f (mem_inter.mpr ⟨G.mem_inc.mpr hf', (mem_inter.mp hf).2⟩) h

/-- Edges in A join 0 to 1, the last edge joins 1 to 2, and all
remaining edges join 0 to 2. -/
def splitTriangle (Δ : ℕ) (A : Finset (Fin (Δ+1))) : Graph (Fin 3) (Fin (Δ+1)) where
  a e := if e = Fin.last Δ then 1 else 0
  b e := if e = Fin.last Δ then 2 else if e ∈ A then 1 else 2
  loopless e := by
    by_cases h : e = Fin.last Δ
    · simp [h]
    · simp only [if_neg h]
      split <;> decide

private theorem split_inc (Δ : ℕ) (A : Finset (Fin (Δ+1)))
    (hs : A ⊆ univ.erase (Fin.last Δ)) :
    (splitTriangle Δ A).inc 0 = univ.erase (Fin.last Δ) ∧
    (splitTriangle Δ A).inc 1 = insert (Fin.last Δ) A ∧
    (splitTriangle Δ A).inc 2 = univ \ A := by
  have hn : Fin.last Δ ∉ A := fun h => (mem_erase.mp (hs h)).1 rfl
  refine ⟨?_, ?_, ?_⟩ <;> ext e <;> rw [Graph.mem_inc]
  all_goals
    by_cases h : e = Fin.last Δ
    · simp [splitTriangle, h, hn]
    · by_cases hm : e ∈ A <;> simp [splitTriangle, h, hm]

private theorem inter_eq {E : Type} [Fintype E] [DecidableEq E]
    (G : Graph (Fin 3) E) {x y : Fin 3} (hne : x ≠ y) :
    G.mu x y = ((G.inc x ∩ G.inc y).card : ℚ) := by
  rw [G.mu_eq hne]
  congr 2
  ext e
  simp

/-- The example on page 1 for every integer 1 ≤ a ≤ Δ - 1, with its
three multiplicities, criticality for all proper subgraphs and average degree. -/
theorem sharp_family (Δ a : ℕ) (ha : 1 ≤ a) (hb : a ≤ Δ - 1) :
    ∃ G : Graph (Fin 3) (Fin (Δ+1)), G.mu 0 1 = (a : ℚ) ∧
      G.mu 0 2 = (Δ : ℚ) - a ∧ G.mu 1 2 = 1 ∧ G.PaperCritical Δ ∧
      (∑ x, G.d x) / (Fintype.card (Fin 3) : ℚ) = (2 * (Δ : ℚ) + 2) / 3 := by
  have hΔ : 2 ≤ Δ := by omega
  have ht : (univ.erase (Fin.last Δ)).card = Δ := by simp
  obtain ⟨A, hs, hsize⟩ := exists_subset_card_eq
    (show a ≤ (univ.erase (Fin.last Δ)).card by omega)
  have hn : Fin.last Δ ∉ A := fun h => (mem_erase.mp (hs h)).1 rfl
  let G := splitTriangle Δ A
  obtain ⟨h0, h1, h2⟩ := split_inc Δ A hs
  have h01 : G.inc 0 ∩ G.inc 1 = A := by
    rw [show G.inc 0 = _ from h0, show G.inc 1 = _ from h1]
    ext e
    by_cases he : e = Fin.last Δ
    · simp [he, hn]
    · simp [he]
  have h02 : G.inc 0 ∩ G.inc 2 = univ.erase (Fin.last Δ) \ A := by
    rw [show G.inc 0 = _ from h0, show G.inc 2 = _ from h2]
    ext e
    simp
  have h12 : G.inc 1 ∩ G.inc 2 = {Fin.last Δ} := by
    rw [show G.inc 1 = _ from h1, show G.inc 2 = _ from h2]
    ext e
    by_cases he : e = Fin.last Δ
    · simp [he, hn]
    · simp [he]
  refine ⟨G, ?_, ?_, ?_, G.paper_iff.mpr ?_, ?_⟩
  · rw [inter_eq G (by decide : (0 : Fin 3) ≠ 1), h01, hsize]
  · rw [inter_eq G (by decide : (0 : Fin 3) ≠ 2), h02, card_sdiff hs, ht, hsize,
        Nat.cast_sub (by omega : a ≤ Δ)]
  · rw [inter_eq G (by decide : (1 : Fin 3) ≠ 2), h12, card_singleton, Nat.cast_one]
  · have d0 : G.d 0 = (Δ : ℚ) := by rw [G.d_eq, show G.inc 0 = _ from h0, ht]
    have n1 : (G.inc 1).card = a + 1 := by
      rw [show G.inc 1 = _ from h1, card_insert_of_not_mem hn, hsize]
    have n2 : (G.inc 2).card = Δ + 1 - a := by
      rw [show G.inc 2 = _ from h2, card_sdiff (subset_univ A), card_univ,
        Fintype.card_fin, hsize]
    have cases3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
    have hc := triangle_critical Δ hΔ
    refine ⟨?_, ?_, ⟨0, d0⟩, fun c h => hc.uncolorable c (triangle_transfer G _ h), ?_⟩
    · intro x
      rw [G.d_eq, Nat.cast_pos]
      rcases cases3 x with rfl | rfl | rfl
      · rw [show G.inc 0 = _ from h0, ht]; omega
      · omega
      · omega
    · intro x
      rw [G.d_eq, Nat.cast_le]
      rcases cases3 x with rfl | rfl | rfl
      · rw [show G.inc 0 = _ from h0, ht]
      · omega
      · omega
    · intro e
      obtain ⟨c,hc'⟩ := hc.deleted e
      exact ⟨c, triangle_transfer _ G hc'⟩
  · rw [G.degree_sum, Fintype.card_fin, Fintype.card_fin]
    push_cast
    ring

#print axioms CD.sharp_family
end CD
end
