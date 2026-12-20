import MinimumAverageDegree

/-!
# Lemma 2.2 for a four-vertex Kierstead path

Let X, Y, Z, T be the missing sets at x, y, z, t respectively, and put
B = X ∪ Y. Write a = c e and b = c f for the colours of yz and zt.
The proof uses only the critical graph and the specified colouring.

If the sum of the four degrees is too small, at least two colours in T
belong to B ∪ Z. We may arrange that two belong to B itself. To do this,
exchange a colour of T ∩ Z with a spare colour of B outside T and {a,b}.
The three-vertex fan forces the corresponding two-colour component to
link z to the end missing the spare colour. The exchange away from this
component changes T but fixes the missing sets at x and y.

Swaps between X and Y off the component of x subsequently allow us to
obtain a ∈ T and b ∈ Y. Two pivots then complete the colouring.
-/

noncomputable section
open Finset
open scoped Classical
namespace CD.Graph
variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)

namespace Kier
structure Path {Δ : ℕ} (x y z t : V) (i e f : E) (c : E → Fin Δ) : Prop where
  hc : G.Critical Δ
  hp : G.Coloring (univ.erase i) c
  hxy : x ≠ y
  hxz : x ≠ z
  hyz : y ≠ z
  hxt : x ≠ t
  hyt : y ≠ t
  hzt : z ≠ t
  hix : i ∈ G.inc x
  hiy : i ∈ G.inc y
  hei : e ≠ i
  hey : e ∈ G.inc y
  hez : e ∈ G.inc z
  hfi : f ≠ i
  hfz : f ∈ G.inc z
  hft : f ∈ G.inc t
  ha : c e ∈ G.miss i c x

def pool {Δ : ℕ} (x y : V) (i : E) (c : E → Fin Δ) :=
  G.miss i c x ∪ G.miss i c y
def common {Δ : ℕ} (x y t : V) (i : E) (c : E → Fin Δ) :=
  pool G x y i c ∩ G.miss i c t

namespace Path
variable {G} {Δ : ℕ} {x y z t : V} {i e f : E} {c : E → Fin Δ}
    (p : Path G x y z t i e f c)
include p

theorem distinct : c f ≠ c e := by
  intro h
  have hfe := p.hp z f (mem_inter.mpr ⟨p.hfz, mem_erase.mpr ⟨p.hfi, mem_univ _⟩⟩)
    e (mem_inter.mpr ⟨p.hez, mem_erase.mpr ⟨p.hei, mem_univ _⟩⟩) h
  have het : e ∈ G.inc t := hfe ▸ p.hft
  exact (G.incident_choice p.hyz p.hey p.hez het).elim p.hyt.symm p.hzt.symm

theorem separated : Disjoint (pool G x y i c) (G.miss i c z) := by
  have F : G.MultiFan y x i c (insert z {x}) :=
    (MultiFan.start p.hxy.symm p.hiy p.hix).step (mem_singleton_self x)
      (by simp [p.hxz.symm]) p.hyz p.hey p.hez p.hei p.ha
  have h := G.fanElementary p.hc p.hp F
  exact disjoint_union_left.mpr ⟨h (show x ∈ insert y (insert z ({x} : Finset V)) by simp)
    (by simp) p.hxz, h (by simp) (by simp) p.hyz⟩

theorem counts (hd : G.d x + G.d y + G.d z + G.d t < 3 * (Δ : ℚ) + 1) :
    4 ≤ (pool G x y i c).card ∧
    2 ≤ ((pool G x y i c ∪ G.miss i c z) ∩ G.miss i c t).card := by
  have hxy := G.ends_disjoint p.hc p.hxy p.hix p.hiy p.hp
  have size : ((pool G x y i c).card : ℚ) = 2 * Δ + 2 - G.d x - G.d y := by
    rw [pool, card_union_of_disjoint hxy, Nat.cast_add, G.miss_card p.hp, G.miss_card p.hp,
      if_pos p.hix, if_pos p.hiy]
    ring
  have hpair : (Δ : ℚ) + 2 ≤ G.d z + G.d t := by
    have h1 : (1 : ℚ) ≤ G.mu z t := by
      rw [G.mu_eq p.hzt]
      exact_mod_cast (card_pos.mpr ⟨f, mem_inter.mpr ⟨p.hfz,p.hft⟩⟩ :
        0 < (G.inc z ∩ G.inc t).card)
    linarith only [G.critical_pair p.hc z t (by linarith),h1]
  constructor
  · have : (3 : ℚ) < (pool G x y i c).card := by linarith
    exact_mod_cast (show (3 : ℚ) < (pool G x y i c).card from this)
  have hiz : i ∉ G.inc z := fun h =>
    (G.incident_choice p.hxy p.hix p.hiy h).elim p.hxz.symm p.hyz.symm
  have hit : i ∉ G.inc t := fun h =>
    (G.incident_choice p.hxy p.hix p.hiy h).elim p.hxt.symm p.hyt.symm
  have hsum : Δ + 1 < (pool G x y i c ∪ G.miss i c z).card + (G.miss i c t).card := by
    have h : (Δ : ℚ) + 1 < ((pool G x y i c ∪ G.miss i c z).card : ℚ) +
        (G.miss i c t).card := by
      rw [card_union_of_disjoint p.separated, Nat.cast_add, G.miss_card p.hp, G.miss_card p.hp,
        if_neg hiz, if_neg hit]
      linarith
    exact_mod_cast h
  have h1 := card_union_add_card_inter (pool G x y i c ∪ G.miss i c z) (G.miss i c t)
  have h2 := card_le_card (subset_univ ((pool G x y i c ∪ G.miss i c z) ∪ G.miss i c t))
  rw [card_univ, Fintype.card_fin] at h2
  omega


/-- Move one overlap from Z into B, leaving the two path colours fixed. -/
theorem gain (hb : c f ∈ pool G x y i c)
    (hd : G.d x + G.d y + G.d z + G.d t < 3 * (Δ : ℚ) + 1)
    (hsmall : (common G x y t i c).card < 2) :
    ∃ d : E → Fin Δ, Path G x y z t i e f d ∧ d f ∈ pool G x y i d ∧
        (common G x y t i c).card < (common G x y t i d).card := by
  obtain ⟨hsize, hcount⟩ := p.counts hd
  obtain ⟨γ, hz, ht⟩ : ∃ γ ∈ G.miss i c z, γ ∈ G.miss i c t := by
    by_contra hn
    have sub : (pool G x y i c ∪ G.miss i c z) ∩ G.miss i c t ⊆ common G x y t i c := by
      intro k hk
      obtain ⟨h1,h2⟩ := mem_inter.mp hk
      exact mem_inter.mpr ⟨(mem_union.mp h1).resolve_right (fun h => hn ⟨k,h,h2⟩), h2⟩
    exact (not_le.mpr hsmall) (hcount.trans (card_le_card sub))
  obtain ⟨δ, hδ, hδt, hδa, hδb⟩ :
      ∃ δ ∈ pool G x y i c, δ ∉ G.miss i c t ∧ δ ≠ c e ∧ δ ≠ c f := by
    by_contra hn
    have sub : pool G x y i c ⊆ insert (c e) (insert (c f) (common G x y t i c)) := by
      intro k hk
      by_cases ha : k = c e
      · exact mem_insert.mpr (Or.inl ha)
      by_cases hb' : k = c f
      · exact mem_insert_of_mem (mem_insert.mpr (Or.inl hb'))
      exact mem_insert_of_mem (mem_insert_of_mem (mem_inter.mpr ⟨hk,
        Classical.byContradiction fun h => hn ⟨k,hk,h,ha,hb'⟩⟩))
    have h1 := card_le_card sub
    have h2 := card_insert_le (c e) (insert (c f) (common G x y t i c))
    have h3 := card_insert_le (c f) (common G x y t i c)
    omega
  obtain ⟨u, hu, hdu⟩ : ∃ u, (u = x ∨ u = y) ∧ δ ∈ G.miss i c u := by
    rcases mem_union.mp hδ with h|h
    · exact ⟨x, Or.inl rfl, h⟩
    · exact ⟨y, Or.inr rfl, h⟩
  let d := G.flipOutside i c δ γ u
  have keep (k : E) (hk : c k ≠ δ) (hg : c k ≠ γ) : d k = c k := by
    rcases G.flip_cases i c δ γ u k with h|h|h
    · exact h
    · exact (hk h.1).elim
    · exact (hg h.1).elim
  have haγ := G.mem_miss.mp hz e p.hez p.hei
  have he := keep e hδa.symm haγ
  have hf := keep f hδb.symm (G.mem_miss.mp hz f p.hfz p.hfi)
  have ham : d e ∈ G.miss i d x := by
    rw [he]
    exact G.flip_other u p.ha hδa.symm haγ
  have hpd : Path G x y z t i e f d :=
    { p with hp := G.flip_coloring p.hp δ γ u, ha := ham }
  have hdU := G.flip_keep_miss (G.connected_refl i c δ γ u) hdu
  have hdB : pool G x y i c ⊆ pool G x y i d := by
    intro k hk
    by_cases h : k = δ
    · subst k
      rcases hu with rfl | rfl
      · exact mem_union.mpr (Or.inl hdU)
      · exact mem_union.mpr (Or.inr hdU)
    have hkγ : k ≠ γ := fun heq => disjoint_left.mp p.separated (heq ▸ hk) hz
    exact mem_union.mpr ((mem_union.mp hk).imp (fun h0 => G.flip_other u h0 h hkγ)
      (fun h0 => G.flip_other u h0 h hkγ))
  have link : G.Connected i c δ γ u z := by
    by_contra h
    have h' := G.flip_miss h hz
    rw [Equiv.swap_apply_right] at h'
    exact disjoint_left.mp hpd.separated (hdB hδ) h'
  have off : ¬ G.Connected i c δ γ u t := by
    have huz : u ≠ z := hu.elim (fun h => h.symm ▸ p.hxz) (fun h => h.symm ▸ p.hyz)
    have hut : u ≠ t := hu.elim (fun h => h.symm ▸ p.hxt) (fun h => h.symm ▸ p.hyt)
    intro h
    exact (G.connected_unique p.hp link h huz (Or.inl hdu) (Or.inr hz) (Or.inr ht)).elim
      hut.symm p.hzt.symm
  refine ⟨d,hpd,hf.symm ▸ hdB hb,card_lt_card ⟨?_,?_⟩⟩
  · intro k hk
    obtain ⟨hkB,hkT⟩ := mem_inter.mp hk
    have hkδ : k ≠ δ := fun h => hδt (h ▸ hkT)
    have hkγ : k ≠ γ := fun h => disjoint_left.mp p.separated (h ▸ hkB) hz
    exact mem_inter.mpr ⟨hdB hkB,G.flip_other u hkT hkδ hkγ⟩
  · intro sub
    have hdt := G.flip_miss off ht
    rw [Equiv.swap_apply_right] at hdt
    exact hδt (mem_inter.mp (sub (mem_inter.mpr ⟨hdB hδ,hdt⟩))).2

theorem two (hb : c f ∈ pool G x y i c)
    (hd : G.d x + G.d y + G.d z + G.d t < 3 * (Δ : ℚ) + 1) :
    ∃ d : E → Fin Δ, Path G x y z t i e f d ∧ d f ∈ pool G x y i d ∧
        2 ≤ (common G x y t i d).card := by
  by_cases h : 2 ≤ (common G x y t i c).card
  · exact ⟨c,p,hb,h⟩
  obtain ⟨d,p',hb',inc⟩ := p.gain hb hd (by omega)
  by_cases h' : 2 ≤ (common G x y t i d).card
  · exact ⟨d,p',hb',h'⟩
  obtain ⟨d',p'',hb'',inc'⟩ := p'.gain hb' hd (by omega)
  exact ⟨d',p'',hb'',by omega⟩


/-- Transpose two colours, one in X and one in Y, off the component
of x. The component contains y and avoids t. The two overlaps persist. -/
theorem change {a b : Fin Δ} (ha : a ∈ G.miss i c x) (hb : b ∈ G.miss i c y)
    (ht : a ∈ G.miss i c t ∨ b ∈ G.miss i c t)
    (h2 : 2 ≤ (common G x y t i c).card) :
    ∃ d : E → Fin Δ, Path G x y z t i e f d ∧ d e = c e ∧
      d f = Equiv.swap a b (c f) ∧ G.miss i d x = G.miss i c x ∧
      G.miss i d y = G.miss i c y ∧
      (∀ γ ∈ G.miss i c t, Equiv.swap a b γ ∈ G.miss i d t) ∧
      2 ≤ (common G x y t i d).card := by
  obtain ⟨d,hp,hkeep,ht',_⟩ :=
    G.exchange_exact p.hc p.hxy p.hix p.hiy p.hp p.hxt p.hyt ha hb ht
  have preserve (v : V) (hv : G.inc v ⊆ G.inc x ∪ G.inc y) :
      G.miss i d v = G.miss i c v := by
    ext k
    rw [G.mem_miss,G.mem_miss]
    exact ⟨fun h g hg hgi => (hkeep g (hv hg)) ▸ h g hg hgi,
      fun h g hg hgi => (hkeep g (hv hg)).symm ▸ h g hg hgi⟩
  have hx := preserve x subset_union_left
  have hy := preserve y subset_union_right
  have he := hkeep e (mem_union.mpr (Or.inr p.hey))
  have hα : d e ∈ G.miss i d x := by rw [he,hx]; exact p.ha
  have move (γ : Fin Δ) (hγ : γ ∈ G.miss i c t) : Equiv.swap a b γ ∈ G.miss i d t := by
    apply G.mem_miss.mpr
    intro g hg hgi h
    rw [ht' g hg hgi] at h
    exact G.mem_miss.mp hγ g hg hgi ((Equiv.swap a b).injective h)
  refine ⟨d, { p with hp := hp, ha := hα }, he, ht' f p.hft p.hfi, hx, hy, move, ?_⟩
  have sub : (common G x y t i c).image (Equiv.swap a b) ⊆ common G x y t i d := by
    intro k hk
    obtain ⟨γ,hγ,rfl⟩ := mem_image.mp hk
    obtain ⟨hγB,hγT⟩ := mem_inter.mp hγ
    refine mem_inter.mpr ⟨?_,move _ hγT⟩
    rw [pool,hx,hy]
    by_cases h : γ = a
    · rw [h,Equiv.swap_apply_left]
      exact mem_union.mpr (Or.inr hb)
    by_cases h' : γ = b
    · rw [h',Equiv.swap_apply_right]
      exact mem_union.mpr (Or.inl ha)
    rw [Equiv.swap_apply_of_ne_of_ne h h']
    exact hγB
  have h := card_le_card sub
  rw [card_image_of_injective _ (Equiv.swap a b).injective] at h
  exact h2.trans h

omit p [Fintype V] in
theorem spare (h2 : 2 ≤ (common G x y t i c).card) (a : Fin Δ) :
    ∃ γ ∈ pool G x y i c, γ ∈ G.miss i c t ∧ γ ≠ a := by
  by_contra h
  have sub : common G x y t i c ⊆ ({a} : Finset (Fin Δ)) := by
    intro γ hγ
    obtain ⟨h1,h2'⟩ := mem_inter.mp hγ
    exact mem_singleton.mpr (Classical.byContradiction fun hne => h ⟨γ,h1,h2',hne⟩)
  have hb := card_le_card sub
  rw [card_singleton] at hb
  omega

/-- When b lies in X, arrange a common missing colour at y and t,
preserving b and keeping a absent at t if it is already absent. -/
theorem prepare (hb : c f ∈ G.miss i c x) (h2 : 2 ≤ (common G x y t i c).card) :
    ∃ (d : E → Fin Δ) (δ : Fin Δ), Path G x y z t i e f d ∧
      d f ∈ G.miss i d x ∧ δ ∈ G.miss i d y ∧ δ ∈ G.miss i d t ∧
      (c e ∈ G.miss i c t → d e ∈ G.miss i d t) ∧
      2 ≤ (common G x y t i d).card := by
  by_cases ex : ∃ δ ∈ G.miss i c y, δ ∈ G.miss i c t
  · obtain ⟨δ,hδ,hδt⟩ := ex
    exact ⟨c,δ,p,hb,hδ,hδt,id,h2⟩
  obtain ⟨δ,hδ⟩ := G.miss_nonempty p.hc p.hiy p.hp
  obtain ⟨γ,hγ,hγt,hγa⟩ := spare h2 (c e)
  have hg := (mem_union.mp hγ).resolve_right (fun h => ex ⟨γ,h,hγt⟩)
  obtain ⟨d,q,he,hf,hx,hy,ht,h2'⟩ := p.change hg hδ (Or.inl hγt) h2
  have hbg := G.mem_miss.mp hγt f p.hft p.hfi
  have hbd : c f ≠ δ := fun h =>
    disjoint_left.mp (G.ends_disjoint p.hc p.hxy p.hix p.hiy p.hp) (h ▸ hb) hδ
  have had := G.mem_miss.mp hδ e p.hey p.hei
  refine ⟨d,δ,q,?_,?_,?_,?_,h2'⟩
  · rw [hf, Equiv.swap_apply_of_ne_of_ne hbg hbd, hx]
    exact hb
  · rw [hy]
    exact hδ
  · simpa only [Equiv.swap_apply_left] using ht γ hγt
  · intro hat
    rw [he]
    simpa only [Equiv.swap_apply_of_ne_of_ne hγa.symm had] using ht (c e) hat

theorem finish (hb : c f ∈ G.miss i c x) (hat : c e ∈ G.miss i c t)
    (h2 : 2 ≤ (common G x y t i c).card) : False := by
  obtain ⟨d,δ,p',hb',hδ,hδt,ha,h2'⟩ := p.prepare hb h2
  obtain ⟨d',q,he,hf,_,hy,ht,_⟩ := p'.change hb' hδ (Or.inr hδt) h2'
  have hb'' : d' f ∈ G.miss i d' y := by
    rw [hf, Equiv.swap_apply_left, hy]
    exact hδ
  have hat' : d' e ∈ G.miss i d' t := by
    rw [he]
    have had := G.mem_miss.mp hδ e p'.hey p'.hei
    simpa only [Equiv.swap_apply_of_ne_of_ne p'.distinct.symm had] using ht (d e) (ha hat)
  exact G.kier_final q.hc q.hp q.hxy q.hxz q.hyz q.hxt q.hyt q.hzt q.hix q.hiy
    q.hei q.hey q.hez q.hfi q.hfz q.hft q.ha hb'' hat'

theorem fromX (hb : c f ∈ G.miss i c x) (h2 : 2 ≤ (common G x y t i c).card) : False := by
  obtain ⟨d,δ,p',hb',hδ,hδt,_,h2'⟩ := p.prepare hb h2
  obtain ⟨d',q,he,hf,hx,_,ht,h2''⟩ := p'.change p'.ha hδ (Or.inr hδt) h2'
  apply q.finish _ _ h2''
  · have hbd := G.mem_miss.mp hδt f p'.hft p'.hfi
    rw [hf, Equiv.swap_apply_of_ne_of_ne p'.distinct hbd, hx]
    exact hb'
  · rw [he]
    simpa only [Equiv.swap_apply_right] using ht δ hδt

theorem fromY (hb : c f ∈ G.miss i c y) (h2 : 2 ≤ (common G x y t i c).card) : False := by
  obtain ⟨γ,hγ,hγt,_⟩ := spare h2 (c e)
  rcases mem_union.mp hγ with hg|hg
  · obtain ⟨d,q,_,hf,hx,_,_,h2'⟩ := p.change hg hb (Or.inl hγt) h2
    apply q.fromX _ h2'
    rw [hf, Equiv.swap_apply_right, hx]
    exact hg
  · obtain ⟨d,q,he,hf,_,hy,ht,_⟩ := p.change p.ha hg (Or.inr hγt) h2
    have hb' : d f ∈ G.miss i d y := by
      rw [hf,Equiv.swap_apply_of_ne_of_ne p.distinct (G.mem_miss.mp hγt f p.hft p.hfi),hy]
      exact hb
    have hat' : d e ∈ G.miss i d t := by
      rw [he]
      simpa only [Equiv.swap_apply_right] using ht γ hγt
    exact G.kier_final q.hc q.hp q.hxy q.hxz q.hyz q.hxt q.hyt q.hzt q.hix q.hiy
      q.hei q.hey q.hez q.hfi q.hfz q.hft q.ha hb' hat'

end Path
end Kier

/-- Lemma 2.2. Full degree sum for every four-vertex Kierstead path. -/
theorem kierstead_sum {Δ : ℕ} (hc : G.Critical Δ) {x y : V} {i : E}
    (hne : x ≠ y) (hx : i ∈ G.inc x) (hy : i ∈ G.inc y) :
    ∀ (c : E → Fin Δ), G.Coloring (univ.erase i) c →
    ∀ (z t : V) (e f : E), x ≠ z → y ≠ z → x ≠ t → y ≠ t → z ≠ t →
    e ≠ i → e ∈ G.inc y → e ∈ G.inc z → f ≠ i → f ∈ G.inc z → f ∈ G.inc t →
    c e ∈ G.miss i c x → c f ∈ G.miss i c x ∪ G.miss i c y →
    3 * (Δ : ℚ) + 1 ≤ G.d x + G.d y + G.d z + G.d t := by
  intro c hp z t e f hxz hyz hxt hyt hzt hei hey hez hfi hfz hft ha hb
  by_contra! hd
  have p : Kier.Path G x y z t i e f c :=
    ⟨hc,hp,hne,hxz,hyz,hxt,hyt,hzt,hx,hy,hei,hey,hez,hfi,hfz,hft,ha⟩
  obtain ⟨d,q,hb',h2⟩ := p.two hb hd
  exact (mem_union.mp hb').elim (fun h => q.fromX h h2) (fun h => q.fromY h h2)

#print axioms kierstead_sum
end CD.Graph
end
