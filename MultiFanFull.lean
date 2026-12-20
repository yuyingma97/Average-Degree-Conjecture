import MinimumAverageDegree

/-!
Lemma 2.1. The entries of a multi-fan are ordered pairs of an edge
and its end opposite the centre. Edges must be new. Leaves may recur.
Maximality means that no further pair can be appended.
-/
noncomputable section
open Finset
open scoped Classical

namespace CD.Graph

variable {V E : Type} [Fintype E] (G : Graph V E)
variable {Δ : ℕ} {x y : V} {e : E} {c : E → Fin Δ} {L : List (E × V)}

/-- The set of distinct leaves V(F). -/
def fanLeaves (L : List (E × V)) : Finset V := (L.map Prod.snd).toFinset

/-- The full edge set E(y,I), including parallel copies outside the fan. -/
def edgesTo (y : V) (I : Finset V) : Finset E :=
  (G.inc y).filter (fun f => ∃ v ∈ I, f ∈ G.inc v)

/-- The fan starts at the blank yx. Any earlier leaf can supply a missing
colour, and there is no freshness restriction on the new leaf. -/
inductive FanSequence {Δ : ℕ} (y x : V) (e : E) (c : E → Fin Δ) :
    List (E × V) → Prop
  | start (ne : y ≠ x) (hy : e ∈ G.inc y) (hx : e ∈ G.inc x) :
      FanSequence y x e c [(e,x)]
  | snoc {L : List (E × V)} (prev : FanSequence y x e c L) {f : E} {v w : V}
      (fresh : f ∉ L.map Prod.fst) (ne : y ≠ v) (hy : f ∈ G.inc y) (hv : f ∈ G.inc v)
      (hw : w ∈ fanLeaves L) (missing : c f ∈ G.miss e c w) :
      FanSequence y x e c (L ++ [(f,v)])

def FanMaximal (y x : V) (e : E) (c : E → Fin Δ) (L : List (E × V)) : Prop :=
  ∀ f v, ¬ G.FanSequence y x e c (L ++ [(f,v)])

omit [Fintype E] in
private theorem leaves_snoc (f : E) (v : V) :
    fanLeaves (L ++ [(f,v)]) = insert v (fanLeaves L) := by
  ext w
  simp [fanLeaves, or_comm]

theorem FanSequence.initial (F : G.FanSequence y x e c L) :
    e ∈ L.map Prod.fst ∧ e ∈ G.inc y ∧ e ∈ G.inc x := by
  induction F with
  | start _ hy hx => exact ⟨by simp,hy,hx⟩
  | snoc _ _ _ _ _ _ _ ih =>
    exact ⟨by rw [List.map_append]; exact List.mem_append_left _ ih.1, ih.2⟩

/-- Ignore entries that introduce no new leaf. All earlier witnesses
remain available in the resulting leaf set. -/
theorem FanSequence.compress (F : G.FanSequence y x e c L) :
    G.MultiFan y x e c (fanLeaves L) := by
  induction F with
  | start ne hy hx =>
    simpa [fanLeaves] using (MultiFan.start ne hy hx : G.MultiFan y x e c {x})
  | @snoc L prev f v w fresh ne hy hv hw hm ih =>
    rw [leaves_snoc]
    by_cases h : v ∈ fanLeaves L
    · rwa [insert_eq_of_mem h]
    · have hfe : f ≠ e := fun eq => fresh (eq.symm ▸ (prev.initial G).1)
      exact ih.step hw h ne hy hv hfe hm

theorem FanSequence.used (F : G.FanSequence y x e c L) :
    ∀ f ∈ L.map Prod.fst, f ∈ G.edgesTo y (fanLeaves L) := by
  induction F with
  | start ne hy hx =>
    intro f hf
    obtain rfl : f = e := by simpa using hf
    exact mem_filter.mpr ⟨hy, x, by simp [fanLeaves], hx⟩
  | @snoc L prev f v w fresh ne hy hv hw hm ih =>
    intro k hk
    rw [leaves_snoc]
    rw [List.map_append, List.mem_append] at hk
    rcases hk with old | last
    · obtain ⟨hky,t,ht,hkt⟩ := mem_filter.mp (ih k old)
      exact mem_filter.mpr ⟨hky,t,mem_insert_of_mem ht,hkt⟩
    · obtain rfl : k = f := by simpa using last
      exact mem_filter.mpr ⟨hy,v,mem_insert_self _ _,hv⟩

variable [Fintype V]

/-- Lemma 2.1(a), including repeated leaves. -/
theorem lemma21a (hc : G.PaperCritical Δ) (hp : G.Coloring (univ.erase e) c)
    (F : G.FanSequence y x e c L) :
    (↑(insert y (fanLeaves L)) : Set V).PairwiseDisjoint (G.miss e c) :=
  G.fanElementary (G.paper_iff.mp hc) hp (F.compress G)

/-- Every missing colour at a leaf occurs on a coloured edge of the fan. -/
theorem FanSequence.cover (hc : G.PaperCritical Δ) (hp : G.Coloring (univ.erase e) c)
    (F : G.FanSequence y x e c L) (hmax : G.FanMaximal y x e c L) :
    (fanLeaves L).biUnion (G.miss e c) ⊆
      ((G.edgesTo y (fanLeaves L)).erase e).image c := by
  intro a ha
  obtain ⟨w,hw,hm⟩ := mem_biUnion.mp ha
  have hd := G.center_disjoint (G.paper_iff.mp hc) hp (F.compress G) hw
  have hs : a ∈ ((G.inc y).erase e).image c := by
    by_contra h
    exact disjoint_left.mp hd (mem_sdiff.mpr ⟨mem_univ _,h⟩) hm
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hs
  obtain ⟨hfe,hfy⟩ := mem_erase.mp hf
  obtain ⟨v,ne,hfv⟩ := G.other_endpoint hfy
  have old : f ∈ L.map Prod.fst := by
    by_contra fresh
    exact hmax f v (F.snoc fresh ne hfy hfv hw hm)
  exact mem_image.mpr ⟨f,mem_erase.mpr ⟨hfe,F.used G f old⟩,rfl⟩

/-- Lemma 2.1(b). The edge count is the cardinality of E(y,V(F)),
with one entry for every parallel copy. -/
theorem lemma21b (hc : G.PaperCritical Δ) (hp : G.Coloring (univ.erase e) c)
    (F : G.FanSequence y x e c L) (hmax : G.FanMaximal y x e c L) :
    2 ≤ (fanLeaves L).card ∧
      2 + (∑ v ∈ fanLeaves L, ((Δ : ℚ) - G.d v)) ≤
        ((G.edgesTo y (fanLeaves L)).card : ℚ) := by
  have hcover := F.cover G hc hp hmax
  have hx := (MultiFan.base G (F.compress G)).1
  obtain ⟨he,_,hex⟩ := F.initial G
  constructor
  · have hm : 0 < ((G.miss e c x).card : ℚ) := by
      rw [G.miss_card hp, if_pos hex]
      linarith only [hc.max x]
    obtain ⟨a,ha⟩ := card_pos.mp (Nat.cast_pos.mp hm)
    obtain ⟨f,hf,rfl⟩ := mem_image.mp (hcover (mem_biUnion.mpr ⟨x,hx,ha⟩))
    obtain ⟨hfe,hf'⟩ := mem_erase.mp hf
    obtain ⟨_,v,hv,hfv⟩ := mem_filter.mp hf'
    have hne : v ≠ x := by
      intro eq
      subst v
      exact G.mem_miss.mp ha f hfv hfe rfl
    have hsub : ({v,x} : Finset V) ⊆ fanLeaves L :=
      insert_subset hv (singleton_subset_iff.mpr hx)
    simpa [hne] using card_le_card hsub
  · have hel := G.lemma21a hc hp F
    have hd : (↑(fanLeaves L) : Set V).PairwiseDisjoint (G.miss e c) :=
      fun _ hu _ hv ne => hel (mem_insert_of_mem hu) (mem_insert_of_mem hv) ne
    have h := (card_le_card hcover).trans card_image_le
    rw [card_biUnion hd] at h
    have hq := (Nat.cast_le (α := ℚ)).mpr h
    rw [Nat.cast_sum] at hq
    have lower (v : V) (_ : v ∈ fanLeaves L) :
        (Δ : ℚ) - G.d v + (if x = v then 1 else 0) ≤ ((G.miss e c v).card : ℚ) := by
      rw [G.miss_card hp]
      by_cases h : x = v
      · subst v
        simp [hex]
      · rw [if_neg h]
        split <;> linarith
    have hl := sum_le_sum lower
    rw [sum_add_distrib, sum_ite_eq_of_mem _ _ _ hx] at hl
    have count := congrArg Nat.cast (α := ℕ) (β := ℚ) (card_erase_add_one (F.used G e he))
    rw [Nat.cast_add, Nat.cast_one] at count
    linarith only [hl,hq,count]

#print axioms lemma21a
#print axioms lemma21b
end CD.Graph
end
