import MinimumAverageDegree

/-!
# Admissible sequences and the specified final edge (Lemma 4.1)

The graph and the given colouring determine every set in the hypotheses.
In particular the edge witnessing an (A2) step need not be assumed to
satisfy the inequalities of Lemma 2.3. We deduce them from the prefix.
-/
noncomputable section
open Finset
open scoped Classical
namespace CD.Graph
variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
variable {Δ : ℕ} {H : ℚ} {x y t : V} {i j : E} {c : E → Fin Δ}
  {Y : Finset V} {P : Finset (Fin Δ)} {ρ : Fin Δ}

/-- The set Bᵥ(Xₛ, φ), using colours in Fin Δ. -/
def smallPool (H : ℚ) (x : V) (i : E) (c : E → Fin Δ) (v : V) :=
  G.colorPool i c v ((univ.filter fun z => G.d z < H).erase x)

/-- The indices record the visited neighbours of x, the final neighbour,
the *specified edge* to that neighbour, and the set of labels.
The two extension rules are precisely (A1) and (A2). -/
inductive Admissible (H : ℚ) (x y : V) (i : E) (c : E → Fin Δ) :
    Finset V → V → E → Finset (Fin Δ) → Prop
  | start : Admissible H x y i c {y} y i ∅
  | A1 {Y u j P z e}
      (prev : Admissible H x y i c Y u j P) (new : z ∉ Y)
      (edge : e ∈ G.seedBundle x z) (colored : e ≠ i)
      (member : c e ∈ G.smallPool H x i c u) :
      Admissible H x y i c (insert z Y) z e P
  | A2 {Y u j P z e f w}
      (prev : Admissible H x y i c Y u j P) (new : z ∉ Y)
      (edge : e ∈ G.seedBundle x z) (colored : e ≠ i)
      (link : f ∈ G.seedBundle u w) (painted : f ≠ i)
      (high : 2*H ≤ G.d w) (label : c f ∈ G.miss i c x \ P)
      (member : c e ∈ G.smallPool H x i c w) :
      Admissible H x y i c (insert z Y) z e (insert (c f) P)

omit [Fintype V] in
private theorem missing_val (hr : ρ ∈ G.miss i c x \ P) :
    ρ.val ∈ (G.miss i c x).image Fin.val \ P.image Fin.val := by
  simpa only [mem_sdiff, mem_image, Fin.val_inj, exists_eq_right] using hr

/-- To use the internal path induction, establish its additional (A2)
invariant for the actual labelled edge by uniqueness at the current vertex. -/
theorem admissible_trace (hΔ : (Δ : ℚ) = 3*H-1) (hc : G.Critical Δ)
    (hx : G.d x < H) (hxy : x ≠ y) (hix : i ∈ G.inc x) (hiy : i ∈ G.inc y)
    (hp : G.Coloring (univ.erase i) c) (seq : G.Admissible H x y i c Y t j P) :
    j ∈ G.seedBundle x t ∧
    (G.makeSeed hΔ hc hx hxy hix hiy hp).Trace Y t (P.image Fin.val) := by
  induction seq with
  | start =>
    rw [image_empty]
    exact ⟨G.seedBundle_mem.mpr ⟨hxy,hix,hiy⟩, .root⟩
  | A1 _ fresh edge ne member ih =>
    exact ⟨edge, .direct ih.2 fresh (G.seedNeighbor_of_bundle edge) edge ne
      (mem_image_of_mem Fin.val member)⟩
  | @A2 Y u j P z e f w _ fresh edge ne link painted _ label member ih =>
    obtain ⟨huw,hfu,hfw⟩ := G.seedBundle_mem.mp link
    have orient : G.a f = u ∧ G.b f = w ∨ G.b f = u ∧ G.a f = w := by
      rcases G.mem_inc.mp hfu with a|a <;> rcases G.mem_inc.mp hfw with b|b
      · exact (huw (a.symm.trans b)).elim
      · exact .inl ⟨a,b⟩
      · exact .inr ⟨a,b⟩
      · exact (huw (a.symm.trans b)).elim
    have hcol := G.missing_val label
    obtain ⟨g,hg,he,ht,good,_⟩ :=
      (G.routes hΔ hc hx hxy hix hiy hp _ _ _ ih.2).finish hcol
    have eq : g = f := hp u g
      (mem_inter.mpr ⟨G.mem_inc.mpr ht,mem_erase.mpr ⟨hg,mem_univ _⟩⟩)
      f (mem_inter.mpr ⟨hfu,mem_erase.mpr ⟨painted,mem_univ _⟩⟩) (Fin.ext he)
    subst g
    rw [image_insert]
    exact ⟨edge, .via ih.2 fresh (G.seedNeighbor_of_bundle edge) edge ne painted
      orient good hcol (mem_image_of_mem Fin.val member)⟩

omit [Fintype V] in
/-- A parallel copy of the terminal edge may currently be blank.
Interchanging the two copies preserves a colour missing at x. -/
private theorem specify_blank {k : E} {d : E → Fin Δ}
    (hxt : x ≠ t) (hkx : k ∈ G.inc x) (hkt : k ∈ G.inc t)
    (hjx : j ∈ G.inc x) (hjt : j ∈ G.inc t)
    (hd : G.Coloring (univ.erase k) d) (hm : ρ ∈ G.miss k d x) :
    ∃ ψ : E → Fin Δ, G.Coloring (univ.erase j) ψ ∧
      ∀ e, (e ≠ j ∧ ψ e = ρ) ↔ (e ≠ k ∧ d e = ρ) := by
  by_cases eq : j = k
  · subst j
    exact ⟨d,hd,fun _ => Iff.rfl⟩
  have no : d j ≠ ρ := G.mem_miss.mp hm j hjx eq
  let ψ := fun e => if e = k then d j else d e
  have proper : G.Coloring (univ.erase j) ψ := by
    have inj (v : V) (hv : k ∈ G.inc v) (e : E) (he : e ∈ G.inc v)
        (hek : e ≠ k) (heq : d j = d e) : j = e := by
      have hj : j ∈ G.inc v := (G.two_ends hxt hkx hkt hv).elim
        (fun h => h.symm ▸ hjx) (fun h => h.symm ▸ hjt)
      exact hd v j (mem_inter.mpr ⟨hj,mem_erase.mpr ⟨eq,mem_univ _⟩⟩)
        e (mem_inter.mpr ⟨he,mem_erase.mpr ⟨hek,mem_univ _⟩⟩) heq
    intro v e he f hf heq
    simp only [mem_inter,mem_erase,mem_univ,and_true] at he hf
    by_cases ek : e = k
    · subst e
      by_cases fk : f = k
      · exact fk.symm
      exact (hf.2 (inj v he.1 f hf.1 fk (by simpa [ψ,fk] using heq)).symm).elim
    by_cases fk : f = k
    · subst f
      exact (he.2 (inj v hf.1 e he.1 ek (by simpa [ψ,ek] using heq.symm)).symm).elim
    exact hd v e (mem_inter.mpr ⟨he.1,mem_erase.mpr ⟨ek,mem_univ _⟩⟩)
      f (mem_inter.mpr ⟨hf.1,mem_erase.mpr ⟨fk,mem_univ _⟩⟩)
      (by simpa [ψ,ek,fk] using heq)
  refine ⟨ψ,proper,?_⟩
  intro e
  by_cases ek : e = k
  · simp [ψ,ek,no]
  by_cases ej : e = j
  · simp [ψ,ej,no]
  simp [ψ,ek,ej]

/-- Lemma 4.1(a). Equality of colour classes is taken on the coloured
edges, excluding each colouring's own blank. -/
theorem lemma4_1a (hΔ : (Δ : ℚ) = 3*H-1) (hc : G.Critical Δ)
    (hx : G.d x < H) (hi : i ∈ G.seedBundle x y)
    (hp : G.Coloring (univ.erase i) c) (seq : G.Admissible H x y i c Y t j P)
    (hr : ρ ∈ G.miss i c x \ P) :
    ∃ ψ : E → Fin Δ, G.Coloring (univ.erase j) ψ ∧
      ∀ e, (e ≠ j ∧ ψ e = ρ) ↔ (e ≠ i ∧ c e = ρ) := by
  obtain ⟨hxy,hix,hiy⟩ := G.seedBundle_mem.mp hi
  obtain ⟨hj,tr⟩ := G.admissible_trace hΔ hc hx hxy hix hiy hp seq
  obtain ⟨_,hjx,hjt⟩ := G.seedBundle_mem.mp hj
  obtain ⟨n,B,w⟩ := G.trace_route hΔ hc hx hxy hix hiy hp tr
  let S := G.routeSystem hΔ hc hx t
  have ok : S.ok n (G.record H x i c) (P.image Fin.val) :=
    ⟨y,i,c,B,rfl,hxy,hix,hiy,hp,w⟩
  obtain ⟨s,Q,hs,hf⟩ := S.terminal ok (G.missing_val hr)
  change G.routeOK Δ H x t 0 s Q at hs
  obtain ⟨z,k,d,C,rfl,hxz,hkx,hkz,hd,zero⟩ := hs
  cases zero
  have hm : ρ ∈ G.miss k d x := by
    have ha := hf.missing (mem_image_of_mem Fin.val (mem_sdiff.mp hr).1)
    simpa only [record,mem_image,Fin.val_inj,exists_eq_right] using ha
  obtain ⟨ψ,hψ,keep⟩ := G.specify_blank hxz hkx hkz hjx hjt hd hm
  refine ⟨ψ,hψ,fun e => (keep e).trans ?_⟩
  simpa only [Record.uses,record,Fin.val_inj] using hf.edges e

/-- Lemma 4.1(b). Both disjointness assertions hold in the original
colouring, including for steps whose own labels were changed. -/
theorem lemma4_1b (hΔ : (Δ : ℚ) = 3*H-1) (hc : G.Critical Δ)
    (hx : G.d x < H) (hi : i ∈ G.seedBundle x y)
    (hp : G.Coloring (univ.erase i) c) (seq : G.Admissible H x y i c Y t j P)
    (hr : ρ ∈ G.miss i c x \ P) :
    ∃ (w : V) (f : E), 2*H ≤ G.d w ∧ f ∈ G.seedBundle t w ∧ f ≠ i ∧ c f = ρ ∧
      G.ell H t ≤ G.d x - 1 ∧ G.ell H w ≤ G.d x - 1 ∧
      G.ell H t + G.ell H w ≤ G.d x - 2 + G.mu x t + G.mu x w ∧
      Disjoint (G.smallPool H x i c t) (G.miss i c x) ∧
      Disjoint (G.smallPool H x i c w) (G.miss i c x) := by
  obtain ⟨hxy,hix,hiy⟩ := G.seedBundle_mem.mp hi
  obtain ⟨_,tr⟩ := G.admissible_trace hΔ hc hx hxy hix hiy hp seq
  obtain ⟨f,hf,he,ht,good,ha,hb⟩ :=
    (G.routes hΔ hc hx hxy hix hiy hp _ _ _ tr).finish (G.missing_val hr)
  have dis (v : V) (h : Disjoint (G.seedB H x i c v) ((G.miss i c x).image Fin.val)) :
      Disjoint (G.smallPool H x i c v) (G.miss i c x) :=
    disjoint_left.mpr fun _ a b => disjoint_left.mp h
      (mem_image_of_mem Fin.val a) (mem_image_of_mem Fin.val b)
  obtain ⟨a,b,l,r,s⟩ := good
  have fab : f ∈ G.seedBundle (G.a f) (G.b f) :=
    G.seedBundle_mem.mpr ⟨G.loopless f,G.mem_inc.mpr (.inl rfl),G.mem_inc.mpr (.inr rfl)⟩
  have fba : f ∈ G.seedBundle (G.b f) (G.a f) :=
    G.seedBundle_mem.mpr ⟨(G.loopless f).symm,G.mem_inc.mpr (.inr rfl),G.mem_inc.mpr (.inl rfl)⟩
  rcases ht with ht|ht
  · subst t
    exact ⟨_,f,b,fab,hf,Fin.ext he,l,r,s,dis _ ha,dis _ hb⟩
  · subst t
    exact ⟨_,f,a,fba,hf,Fin.ext he,r,l,by linarith only [s],dis _ hb,dis _ ha⟩

/-- Lemma 4.1, both conclusions for the same sequence and colour. -/
theorem lemma4_1 (hΔ : (Δ : ℚ) = 3*H-1) (hc : G.Critical Δ)
    (hx : G.d x < H) (hi : i ∈ G.seedBundle x y)
    (hp : G.Coloring (univ.erase i) c) (seq : G.Admissible H x y i c Y t j P)
    (hr : ρ ∈ G.miss i c x \ P) :
    (∃ ψ : E → Fin Δ, G.Coloring (univ.erase j) ψ ∧
      ∀ e, (e ≠ j ∧ ψ e = ρ) ↔ (e ≠ i ∧ c e = ρ)) ∧
    ∃ (w : V) (f : E), 2*H ≤ G.d w ∧ f ∈ G.seedBundle t w ∧ f ≠ i ∧ c f = ρ ∧
      G.ell H t ≤ G.d x - 1 ∧ G.ell H w ≤ G.d x - 1 ∧
      G.ell H t + G.ell H w ≤ G.d x - 2 + G.mu x t + G.mu x w ∧
      Disjoint (G.smallPool H x i c t) (G.miss i c x) ∧
      Disjoint (G.smallPool H x i c w) (G.miss i c x) :=
  ⟨G.lemma4_1a hΔ hc hx hi hp seq hr, G.lemma4_1b hΔ hc hx hi hp seq hr⟩

end CD.Graph
end
