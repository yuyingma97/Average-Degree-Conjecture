import Ex

/-!
# Statements for AvgDeg_2, Sections 1 through 3 and the concluding remarks

All results below take the criticality condition from the introduction.
The finite edge type distinguishes parallel copies. For i = xy, the value c i
is ignored. All rational comparisons are exact.
-/
open Finset
open scoped Classical
noncomputable section

namespace CD.Graph
variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
variable {Δ : ℕ} {x y z v : V} {i f : E} {c : E → Fin Δ}

/-- The inequality on adjacent degrees, with the full multiplicity term. -/
theorem adjacent_degree (hc : G.PaperCritical Δ) (e : i ∈ G.seedBundle x y) :
    (Δ : ℚ) + 1 + G.mu x y ≤ G.d x + G.d y :=
  G.critical_pair (G.paper_iff.mp hc) x y
    (mem_filter.mp (G.seedNeighbor_of_bundle e)).2

/-- Criticality itself implies Δ ≥ 2, even without a lower bound in a lemma. -/
theorem delta_ge_two (hc : G.PaperCritical Δ) : 2 ≤ Δ := by
  obtain ⟨x, _⟩ := hc.attained
  obtain ⟨i, hi⟩ := card_pos.mp (Nat.cast_pos.mp (by
    rw [← G.d_eq]; exact (G.paper_iff.mp hc).pos x : 0 < ((G.inc x).card : ℚ)))
  have h := G.critical_pair (G.paper_iff.mp hc) _ _ (G.pos_a i)
  have hq : (2 : ℚ) ≤ Δ := by
    linarith [G.mu_one (G.pos_a i), hc.max (G.a i), hc.max (G.b i)]
  exact_mod_cast hq

theorem neighbors_small_high (hc : G.PaperCritical Δ) (hx : G.d x < threshold Δ)
    (hy : y ∈ G.seedNeighbors x) : 2 * threshold Δ < G.d y := by
  have h := (mem_filter.mp hy).2
  have k := G.critical_pair (G.paper_iff.mp hc) x y h
  linarith [threshold_eq Δ]

/-- B_v at the cutoff t. Removing v as well as x implements looplessness
when v itself lies below the cutoff. -/
def Bset (i : E) (c : E → Fin Δ) (x v : V) (t : ℚ) : Finset (Fin Δ) :=
  G.colorPool i c v (((univ.filter fun u => G.d u < t).erase x).erase v)

theorem Bset_high {t : ℚ} (hv : t ≤ G.d v) :
    G.Bset i c x v t =
    G.colorPool i c v ((univ.filter fun u => G.d u < t).erase x) := by
  unfold Bset
  have h : v ∉ (univ.filter fun u => G.d u < t).erase x :=
    fun a => hv.not_gt (mem_filter.mp (mem_erase.mp a).2).2
  rw [erase_eq_of_not_mem h]

/-- One identity gives both pool sizes on page 3, for every v ≠ x. -/
theorem Bset_card {t : ℚ} (hxy : i ∈ G.seedBundle x y)
    (hp : G.Coloring (univ.erase i) c) (hv : v ≠ x) (hx : G.d x < t) :
    ((G.Bset i c x v t).card : ℚ) =
      (Δ : ℚ) - G.d v + G.mass t v - G.mu x v + if v = y then 1 else 0 := by
  obtain ⟨hne,hix,hiy⟩ := G.seedBundle_mem.mp hxy
  let S := univ.filter (fun u => G.d u < t)
  have hs : x ∈ S := mem_filter.mpr ⟨mem_univ _,hx⟩
  have hi : i ∈ G.inc v ↔ v = y :=
    ⟨fun h => (G.two_ends hne hix hiy h).resolve_left hv, fun h => h.symm ▸ hiy⟩
  have hz : i ∉ G.toSet v ((S.erase x).erase v) := by
    intro h
    obtain ⟨u,hu,hiv,hiu⟩ := G.mem_toSet.mp h
    exact (G.two_ends hv.symm hix hiv hiu).elim
      (mem_erase.mp (mem_erase.mp hu).2).1 (mem_erase.mp hu).1
  have ht : ∑ u ∈ (S.erase x).erase v, G.mu v u = ∑ u ∈ S.erase x, G.mu v u := by
    by_cases h : v ∈ S.erase x
    · simpa only [G.mu_self, add_zero] using sum_erase_add _ (G.mu v) h
    · rw [erase_eq_of_not_mem h]
  have hs' : (∑ u ∈ S.erase x, G.mu v u) + G.mu v x = G.mass t v := sum_erase_add _ _ hs
  change ((G.colorPool i c v ((S.erase x).erase v)).card : ℚ) = _
  rw [G.pool_card hp (not_mem_erase v (S.erase x)), if_neg hz, if_congr hi rfl rfl, ht, G.mu_symm x v]
  linarith

theorem both_pool_sizes (hxy : i ∈ G.seedBundle x y)
    (hp : G.Coloring (univ.erase i) c) (hv : v ≠ x) (hx : G.d x < threshold Δ) :
    let H := threshold Δ
    ((G.Bset i c x v H).card : ℚ) = G.p H v - G.mu x v + (if v = y then 1 else 0) ∧
    ((G.Bset i c x v (2*H)).card : ℚ) = G.ell H v - G.mu x v + (if v = y then 1 else 0) := by
  dsimp only
  have hx' : G.d x < 2 * threshold Δ := by linarith [G.d_nonneg x]
  rw [G.Bset_card hxy hp hv hx, G.Bset_card hxy hp hv hx', p, ell, ← threshold_eq]
  exact ⟨rfl,rfl⟩

/-- Lemma 2.3(a,b). The edge f must be colored, hence distinct from i. -/
theorem lemma2_3 (hc : G.PaperCritical Δ) (hx : G.d x < threshold Δ)
    (hxy : i ∈ G.seedBundle x y) (hp : G.Coloring (univ.erase i) c)
    (hyz : f ∈ G.seedBundle y z) (hfi : f ≠ i) (ha : c f ∈ G.miss i c x) :
    let H := threshold Δ
    2*H ≤ G.d y ∧ 2*H ≤ G.d z ∧
    Disjoint (G.Bset i c x y (2*H)) (G.Bset i c x z (2*H)) ∧
    Disjoint (G.miss i c x) (G.Bset i c x y (2*H)) ∧
    Disjoint (G.miss i c x) (G.Bset i c x z (2*H)) ∧
    G.ell H y ≤ G.d x - 1 ∧ G.ell H z ≤ G.d x - 1 ∧
    G.ell H y + G.ell H z ≤ G.d x - 2 + G.mu x y + G.mu x z := by
  obtain ⟨hxy,hix,hiy⟩ := G.seedBundle_mem.mp hxy
  obtain ⟨hyz,hfy,hfz⟩ := G.seedBundle_mem.mp hyz
  have hxz : x ≠ z := fun eq => G.mem_miss.mp ha f (eq.symm ▸ hfz) hfi rfl
  have crit := G.paper_iff.mp hc
  have d2 : (2:ℚ) ≤ Δ := by exact_mod_cast G.delta_ge_two hc
  have hH : 1 ≤ threshold Δ := by linarith [threshold_eq Δ]
  obtain ⟨hy,hz,ly,lz,sum,ay,az,yz⟩ := G.local_good_aux (G.colorFacts crit hxy hix hiy)
    hH (fun u => (hc.max u).trans_eq (threshold_eq Δ)) hx (threshold_eq Δ)
    hxy hxz hyz hix hiy hp hfi hfy hfz ha
  dsimp only
  rw [G.Bset_high hy,G.Bset_high hz]
  have sub : (G.lows (threshold Δ)).erase x ⊆ G.lows (threshold Δ) := erase_subset _ _
  exact ⟨hy,hz,yz,ay.mono_right (G.pool_mono sub y),
    az.mono_right (G.pool_mono sub z),ly,lz,sum⟩

/-- Lemma 2.4 with the edge set and both endpoint constraints expanded. -/
theorem lemma2_4 (hc : G.PaperCritical Δ) (hx : G.d x < threshold Δ) :
    let H := threshold Δ
    (Δ : ℚ) + 3 - G.d x - (G.seedNeighbors x).card ≤
      (((G.Ex H x).filter fun e =>
        G.ell H (G.a e) ≤ G.d x - 1 ∧ G.ell H (G.b e) ≤ G.d x - 1 ∧
        G.ell H (G.a e) + G.ell H (G.b e) ≤ G.d x - 2 + G.mu x (G.a e) + G.mu x (G.b e)
        ).card : ℚ) := by
  let H := threshold Δ
  have h := G.structural (G.paper_iff.mp hc) x hx
  have h' : (Δ : ℚ) + 3 - G.d x - (G.seedNeighbors x).card ≤
      ((G.selected H x).card : ℚ) := by
    unfold r at h
    unfold seedNeighbors
    dsimp only [H]
    linarith only [threshold_eq Δ,h]
  refine h'.trans (Nat.cast_le.mpr (card_le_card ?_))
  intro e he
  obtain ⟨_, ⟨ha,hb,hs⟩,hv⟩ := (mem_filter.mp he).2
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ha,hb,hv⟩,hs⟩

/-- Claim 3.1, including equality in the first round. -/
theorem claim3_1 (hc : G.PaperCritical Δ)
    (hm : threshold Δ ≤ G.d x) (hl : G.d x < 2 * threshold Δ) :
    let H := threshold Δ
    q H (G.d x) ≤ G.pool H x ∧ G.M H x = 2*H := by
  have hd := G.first_round (G.delta_ge_two hc) (G.paper_iff.mp hc)
  refine ⟨G.pool_bound hd x hm hl,?_⟩
  rw [G.M_low hl,G.incoming_medium hd hm hl]
  ring

/-- Claim 3.2 for each high vertex, with no fan data assumed. -/
theorem claim3_2 (hc : G.PaperCritical Δ) (hv : 2*threshold Δ ≤ G.d v) :
    2*threshold Δ ≤ G.M (threshold Δ) v :=
  G.M_high (G.first_round (G.delta_ge_two hc) (G.paper_iff.mp hc)) hv

end CD.Graph
end
