import MinimumAverageDegree

/-!
The 2-connectivity observation on page 6. A separation at z would give
two proper subgraphs. On each side, permute the colours to agree with
one common injection of the edges at z into the palette.
-/

noncomputable section
open Finset
open scoped Classical
namespace CD.Graph
variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) {Δ : ℕ}

omit [Fintype V] in
/-- Prescribe colours on a subset of a star by successive transpositions. -/
private theorem prescribe_star (z : V) {F : Finset E} {c g : E → Fin Δ}
    (hp : G.Coloring F c) (hg : Set.InjOn g ↑(G.inc z))
    (J : Finset E) (hJ : J ⊆ G.inc z ∩ F) :
    ∃ d : E → Fin Δ, G.Coloring F d ∧ ∀ f ∈ J, d f = g f := by
  induction J using Finset.induction_on with
  | empty => exact ⟨c,hp,by simp⟩
  | @insert e J he ih =>
    have hmem := hJ (mem_insert_self e J)
    have hsub := (insert_subset_iff.mp hJ).2
    obtain ⟨d,hd,hfix⟩ := ih hsub
    refine ⟨fun f => Equiv.swap (d e) (g e) (d f),?_,?_⟩
    · intro w f hf k hk eq
      exact hd w f hf k hk ((Equiv.swap _ _).injective eq)
    intro f hf
    rcases mem_insert.mp hf with rfl|hf
    · exact Equiv.swap_apply_left _ _
    have hn : f ≠ e := fun eq => he (eq ▸ hf)
    have hd' : d f ≠ d e := fun eq => hn (hd z f (hsub hf) e hmem eq)
    have hg' : d f ≠ g e := by
      rw [hfix f hf]
      exact fun eq => hn (hg (mem_inter.mp (hsub hf)).1 (mem_inter.mp hmem).1 eq)
    exact (Equiv.swap_apply_of_ne_of_ne hd' hg').trans (hfix f hf)

/-- Opposite sides of a proper edge partition must meet in at least two
vertices. In particular their common vertices cannot be confined to z. -/
private theorem no_single_join (hc : G.PaperCritical Δ) (z : V) (F : Finset E)
    (hp : ∃ c : E → Fin Δ, G.Coloring F c)
    (hq : ∃ c : E → Fin Δ, G.Coloring (univ \ F) c)
    (join : ∀ w e f, e ∈ G.inc w → f ∈ G.inc w → e ∈ F → f ∉ F → w = z) :
    False := by
  have hz : Fintype.card ↥(G.inc z) ≤ Δ := by
    rw [Fintype.card_coe]
    have hd := hc.max z
    rw [G.d_eq] at hd
    exact_mod_cast hd
  obtain ⟨c,hc'⟩ := hp
  obtain ⟨d,hd'⟩ := hq
  let g (e : E) : Fin Δ := if h : e ∈ G.inc z then
    Fin.castLE hz (Fintype.equivFin ↥(G.inc z) ⟨e,h⟩) else c e
  have hg : Set.InjOn g ↑(G.inc z) := by
    intro e he f hf heq
    change e ∈ G.inc z at he
    change f ∈ G.inc z at hf
    simp only [g, dif_pos he, dif_pos hf] at heq
    have hval := congrArg Fin.val heq
    have heq' : (⟨e,he⟩ : ↥(G.inc z)) = ⟨f,hf⟩ :=
      (Fintype.equivFin ↥(G.inc z)).injective (Fin.ext hval)
    exact congrArg Subtype.val heq'
  obtain ⟨p,hp,hfixp⟩ := G.prescribe_star z hc' hg _ Subset.rfl
  obtain ⟨q,hq,hfixq⟩ := G.prescribe_star z hd' hg _ Subset.rfl
  have mixed (w : V) (e f : E) (he : e ∈ G.inc w) (hf : f ∈ G.inc w)
      (h₁ : e ∈ F) (h₂ : f ∉ F) (eq : p e = q f) : e = f := by
    obtain rfl := join w e f he hf h₁ h₂
    rw [hfixp e (mem_inter.mpr ⟨he,h₁⟩),
      hfixq f (mem_inter.mpr ⟨hf,mem_sdiff.mpr ⟨mem_univ _,h₂⟩⟩)] at eq
    exact hg he hf eq
  apply hc.uncolorable (fun e => if e ∈ F then p e else q e)
  intro w e he f hf eq
  replace he := (mem_inter.mp he).1
  replace hf := (mem_inter.mp hf).1
  by_cases h₁ : e ∈ F <;> by_cases h₂ : f ∈ F
  · exact hp w e (mem_inter.mpr ⟨he,h₁⟩) f (mem_inter.mpr ⟨hf,h₂⟩) (by simpa [h₁,h₂] using eq)
  · exact mixed w e f he hf h₁ h₂ (by simpa [h₁,h₂] using eq)
  · exact (mixed w f e hf he h₂ h₁ (by simpa [h₁,h₂] using eq.symm)).symm
  · exact hq w e (mem_inter.mpr ⟨he,mem_sdiff.mpr ⟨mem_univ _,h₁⟩⟩)
      f (mem_inter.mpr ⟨hf,mem_sdiff.mpr ⟨mem_univ _,h₂⟩⟩) (by simpa [h₁,h₂] using eq)

/-- Partition form of 2-connectivity. For every deleted vertex z and every
nonempty proper part S of the remaining vertices, an edge crosses the cut
in G − z. Multiplicity is unrestricted. -/
theorem two_connected (hc : G.PaperCritical Δ) :
    3 ≤ Fintype.card V ∧
      ∀ (z : V) (S : Finset V), z ∉ S → S.Nonempty → (∃ y, y ≠ z ∧ y ∉ S) →
        ∃ x ∈ S, ∃ y, y ≠ z ∧ y ∉ S ∧ ∃ e, e ∈ G.inc x ∧ e ∈ G.inc y := by
  constructor
  · obtain ⟨x,_⟩ := hc.attained
    obtain ⟨y,z,_,_,_,hxy,hxz,hyz,_⟩ := G.first_move (G.paper_iff.mp hc) x
    simpa [hxy,hxz,hyz] using (card_le_univ ({x,y,z} : Finset V))
  intro z S hz hS hT
  obtain ⟨x,hx⟩ := hS
  obtain ⟨y,hyz,hy⟩ := hT
  by_contra no
  let F := univ.filter (fun e => ∃ v ∈ S, e ∈ G.inc v)
  have left (e : E) (he : e ∈ F) (w : V) (hw : e ∈ G.inc w) : w = z ∨ w ∈ S := by
    obtain ⟨_,v,hv,hev⟩ := mem_filter.mp he
    exact or_iff_not_imp_left.mpr fun hn => by_contra fun hs =>
      no ⟨v,hv,w,hn,hs,e,hev,hw⟩
  have right (e : E) (he : e ∉ F) (w : V) (hw : e ∈ G.inc w) : w ∉ S :=
    fun hs => he (mem_filter.mpr ⟨mem_univ _,w,hs,hw⟩)
  have ea (e : E) : e ∈ G.inc (G.a e) := G.mem_inc.mpr (.inl rfl)
  have eb (e : E) : e ∈ G.inc (G.b e) := G.mem_inc.mpr (.inr rfl)
  apply G.no_single_join hc z F
  · apply hc.proper (insert z S) F
    · exact fun e he => ⟨mem_insert.mpr (left e he _ (ea e)),mem_insert.mpr (left e he _ (eb e))⟩
    · exact .inl fun eq => ((mem_insert.mp (eq.symm ▸ mem_univ y : y ∈ insert z S)).elim hyz hy)
  · apply hc.proper (univ \ S) (univ \ F)
    · intro e he
      have hn := (mem_sdiff.mp he).2
      exact ⟨mem_sdiff.mpr ⟨mem_univ _,right e hn _ (ea e)⟩,
        mem_sdiff.mpr ⟨mem_univ _,right e hn _ (eb e)⟩⟩
    · exact .inl fun eq => (mem_sdiff.mp (eq.symm ▸ mem_univ x : x ∈ univ \ S)).2 hx
  · intro w e f he hf h₁ h₂
    exact (left e h₁ w he).resolve_right (right f h₂ w hf)

#print axioms two_connected
end CD.Graph
end
