import MinimumAverageDegree

/-!
# Section 4.2. The sets of colors at all vertices of W

We keep the set of vertices in the switching argument, so the statement
applies also to the specified vertices of (A2) that are not endpoints of
the matching. We prove the assertion simultaneously for *every* eligible
opposite endpoint of a tree label. See Graph.claim4_1_any for arbitrary
initial A1 choices and Graph.claim4_1_final for the chosen tree.
-/

noncomputable section
open Finset
open scoped Classical

namespace CD.Seed
variable {V E : Type} {a b : E → V} {p μ : V → ℚ} {good : E → Prop} {r K : ℚ}
variable {d d' : Seed a b p μ good r K}

/-- One *specified* A1 first child and its edge. The condition uses
the entire pool at the root, as permitted by A1. -/
structure FirstStep (d : Seed a b p μ good r K) where
  z : V
  j : E
  distinct : z ≠ d.root
  edge : j ∈ d.bundle z
  colored : j ≠ d.e₀
  pool : d.φ j ∈ d.B d.root
  nbr : z ∈ d.N

def originalStep (d : Seed a b p μ good r K) : FirstStep d :=
  ⟨d.first,d.first_step.choose,d.distinct,d.first_step.choose_spec.1,
    d.first_step.choose_spec.2.1,d.first_step.choose_spec.2.2.1,
    d.first_step.choose_spec.2.2.2⟩

namespace FirstStep
variable (u : FirstStep d)

def seed : Seed a b p μ good r K :=
  { d with
    first := u.z
    distinct := u.distinct
    first_step := ⟨u.j,u.edge,u.colored,u.pool,u.nbr⟩ }

theorem routes (hd : d.Routes) : u.seed.Routes := by
  intro Y y P path
  have tr : d.Trace Y y P := by
    induction path with
    | root => exact .root
    | direct _ fr hz he hn hb ih => exact .direct ih fr hz he hn hb
    | via _ fr hz he hn hf ha hg hc hb ih => exact .via ih fr hz he hn hf ha hg hc hb
  exact hd _ _ _ tr

theorem simple (hs : SimpleStar d) : SimpleStar u.seed :=
  ⟨hs.absent,hs.unique⟩

theorem align {L : Finset ℕ} (h : Aligned d d' L) : Aligned u.seed d' L :=
  ⟨h.root,h.A,h.N,h.edge,h.bundle,h.fix,h.protect⟩

theorem unalign {L : Finset ℕ} (h : Aligned u.seed d' L) : Aligned d d' L :=
  ⟨h.root,h.A,h.N,h.edge,h.bundle,h.fix,h.protect⟩

end FirstStep
end CD.Seed

namespace CD.Seed.Stage
variable {V E : Type} {a b : E → V} {p μ : V → ℚ} {good : E → Prop} {r K : ℚ}
variable {d d' : Seed a b p μ good r K} (s : d.Stage)

/-- All possible specified vertices zᵢ in (A2). The edge to the parent
has a tree label that is not already used on the path to the parent.
The definition includes candidates even if the step was not taken. -/
def LabelTip (v : V) : Prop :=
  ∃ y ∈ s.T, ∃ f : E, f ≠ d.e₀ ∧
    (a f = y ∧ b f = v ∨ b f = y ∧ a f = v) ∧ d.φ f ∈ s.L \ s.P y

/-- A built stage stopped when neither step can add a fresh neighbor. -/
def Finished : Prop :=
  d.Built s ∧ ∀ z ∈ d.N, ∀ e ∈ d.bundle z, e ≠ d.e₀ →
    ∀ y ∈ s.T, (d.φ e ∈ d.B y ∨
      ∃ (v : V) (f : E), f ≠ d.e₀ ∧
        (a f = y ∧ b f = v ∨ b f = y ∧ a f = v) ∧ good f ∧
        d.φ f ∈ d.A \ s.P y ∧ d.φ e ∈ d.B v) → z ∈ s.T

theorem finished_of_maximal (hm : d.Maximal s) : s.Finished := by
  refine ⟨hm.1,?_⟩
  intro z hz e he he₀ y hy step
  by_contra fresh
  have bad (t : d.Stage) (built : d.Built t) (eq : t.T = insert z s.T) : False := by
    have le := hm.2 t built
    rw [eq,card_insert_of_not_mem fresh] at le
    omega
  rcases step with hb|⟨v,f,hf,ht,hg,hc,hb⟩
  · exact bad _ (.direct hm.1 hy hz fresh he he₀ hb) rfl
  · exact bad _ (.via hm.1 hy hz fresh he he₀ hf ht hg hc hb) rfl

/-- Lemma 4.1(b) at the parent's path, identifying the edge by properness. -/
theorem info_at_parent (hd : d.Routes) {y v : V} {f : E}
    (hy : y ∈ s.T) (hf : f ≠ d.e₀) (ht : a f = y ∧ b f = v ∨ b f = y ∧ a f = v)
    (hφ : d.φ f ∈ d.A \ s.P y) :
    good f ∧ Disjoint (d.B v) d.A := by
  obtain ⟨g,hg,hc,hgy,goodg,ha,hb⟩ := (hd _ _ _ (s.trace _ hy)).finish hφ
  have eq : g = f := by
    apply d.proper _ hg _ hf hc
    rcases ht with ⟨rfl,_⟩|⟨rfl,_⟩ <;> rcases hgy with h|h <;> tauto
  subst g
  exact ⟨goodg,ht.elim (fun h => h.2 ▸ hb) (fun h => h.2 ▸ ha)⟩

/-- Record exactly the vertices zᵢ specified by the A2 steps in a
particular construction. The first step and each A1 step leave Z
unchanged. An A2 step from y to z through w inserts w, even when a
previous step already used w. The data do not choose a new first child. -/
inductive History : d.Stage → Finset V → Prop
  | start : History d.initial ∅
  | direct {s : d.Stage} {Z : Finset V} (prev : History s Z) {y z : V} {e : E}
      (hy : y ∈ s.T) (hz : z ∈ d.N) (fresh : z ∉ s.T)
      (he : e ∈ d.bundle z) (hne : e ≠ d.e₀) (hb : d.φ e ∈ d.B y) :
      History (s.addDirect hy hz fresh he hne hb) Z
  | via {s : d.Stage} {Z : Finset V} (prev : History s Z) {y z w : V} {e f : E}
      (hy : y ∈ s.T) (hz : z ∈ d.N) (fresh : z ∉ s.T)
      (he : e ∈ d.bundle z) (hne : e ≠ d.e₀) (hf : f ≠ d.e₀)
      (hyf : a f = y ∧ b f = w ∨ b f = y ∧ a f = w)
      (hgood : good f) (hc : d.φ f ∈ d.A \ s.P y) (hb : d.φ e ∈ d.B w) :
      History (s.addVia hy hz fresh he hne hf hyf hgood hc hb) (insert w Z)

/-- The extra edge inequalities stored by Built.via follow from the
admissible label alone. Thus using History.via does not narrow (A2). -/
theorem record_A2 (hd : d.Routes) {Z : Finset V} (prev : s.History Z)
    {y z w : V} {e f : E} (hy : y ∈ s.T) (hz : z ∈ d.N) (fresh : z ∉ s.T)
    (he : e ∈ d.bundle z) (hne : e ≠ d.e₀) (hf : f ≠ d.e₀)
    (hyf : a f = y ∧ b f = w ∨ b f = y ∧ a f = w)
    (hc : d.φ f ∈ d.A \ s.P y) (hb : d.φ e ∈ d.B w) :
    ∃ hg : good f, (s.addVia hy hz fresh he hne hf hyf hg hc hb).History (insert w Z) := by
  have hg := (s.info_at_parent hd hy hf hyf hc).1
  exact ⟨hg, .via prev hy hz fresh he hne hf hyf hg hc hb⟩

theorem built_iff_history : d.Built s ↔ ∃ Z, s.History Z := by
  constructor
  · intro built
    induction built with
    | start => exact ⟨∅,.start⟩
    | direct _ hy hz fr he hn hb ih =>
      obtain ⟨Z,h⟩ := ih
      exact ⟨Z,.direct h hy hz fr he hn hb⟩
    | via _ hy hz fr he hn hf ha hg hc hb ih =>
      obtain ⟨Z,h⟩ := ih
      exact ⟨_,.via h hy hz fr he hn hf ha hg hc hb⟩
  · rintro ⟨Z,h⟩
    induction h with
    | start => exact .start
    | direct _ hy hz fr he hn hb ih => exact .direct ih hy hz fr he hn hb
    | via _ hy hz fr he hn hf ha hg hc hb ih => exact .via ih hy hz fr he hn hf ha hg hc hb

/-- A leaf addition preserves all previously recorded witnesses. -/
private theorem tip_mono {t : d.Stage} {v : V} (hv : s.LabelTip v)
    (T : s.T ⊆ t.T) (L : s.L ⊆ t.L) (P : ∀ w ∈ s.T, t.P w = s.P w) : t.LabelTip v := by
  obtain ⟨y,hy,f,hf,ht,hφ⟩ := hv
  refine ⟨y,T hy,f,hf,ht,?_⟩
  rw [P y hy]
  exact mem_sdiff.mpr ⟨L (mem_sdiff.mp hφ).1,(mem_sdiff.mp hφ).2⟩

theorem history_tips {Z : Finset V} (h : s.History Z) : ∀ v ∈ Z, s.LabelTip v := by
  induction h with
  | start => simp
  | @direct t Z _ y z e hy hz fr he hn hb ih =>
    intro v hv
    apply t.tip_mono (t := t.addDirect hy hz fr he hn hb) (ih v hv) (subset_insert _ _) Subset.rfl
    intro w hw
    exact Function.update_of_ne (show w ≠ z from fun eq => fr (eq ▸ hw)) _ _
  | @via t Z _ y z w e f hy hz fr he hn hf ha hg hc hb ih =>
    let u := t.addVia hy hz fr he hn hf ha hg hc hb
    have P : ∀ v ∈ t.T, u.P v = t.P v := by
      intro v hv
      exact Function.update_of_ne (show v ≠ z from fun eq => fr (eq ▸ hv)) _ _
    have L : u.L = insert (d.φ f) t.L := t.via_labels hy hz fr he hn hf ha hg hc hb
    intro v hv
    rcases mem_insert.mp hv with eq|hv
    · subst v
      refine ⟨y,mem_insert_of_mem hy,f,hf,ha,?_⟩
      change d.φ f ∈ u.L \ u.P y
      rw [P y hy,L]
      exact mem_sdiff.mpr ⟨mem_insert_self _ _,(mem_sdiff.mp hc).2⟩
    · exact t.tip_mono (ih v hv) (subset_insert _ _) (by rw [L]; exact subset_insert _ _) P

variable [Fintype E] {ρ : ℕ}

/-- For any collection Z of specified vertices, the paper's W is
the union of Z and the endpoints of the ρ-matching. -/
def poolVertices (ρ : ℕ) (Z : Finset V) : Finset V := endsOf a b (s.J ρ) ∪ Z

theorem contains_W (hd : d.Routes) (hm : s.Finished) (hρ : ρ ∈ d.A \ s.L)
    {Z : Finset V} (hz : ∀ v ∈ Z, s.LabelTip v) :
    (s.poolVertices ρ Z).biUnion d.B ⊆ (((s.T.biUnion d.bundle).erase d.e₀).image d.φ) := by
  intro c hc
  obtain ⟨v,hv,hb⟩ := mem_biUnion.mp hc
  have place : v ∈ s.T ∨ ∃ y ∈ s.T, ∃ f : E, f ≠ d.e₀ ∧
      (a f = y ∧ b f = v ∨ b f = y ∧ a f = v) ∧ d.φ f ∈ d.A \ s.P y := by
    by_cases inT : v ∈ s.T
    · exact .inl inT
    right
    rcases mem_union.mp hv with endv | tip
    · obtain ⟨f,hf,hfv⟩ := s.ends_mem endv
      obtain ⟨hf₀,hfρ,hit⟩ := s.mem_J.mp hf
      rcases hfv with ha|hb'
      · have hy := hit.resolve_left (fun h => inT (ha ▸ h))
        exact ⟨_,hy,f,hf₀,.inr ⟨rfl,ha⟩,hfρ.symm ▸ s.spare_at hρ hy⟩
      · have hy := hit.resolve_right (fun h => inT (hb' ▸ h))
        exact ⟨_,hy,f,hf₀,.inl ⟨rfl,hb'⟩,hfρ.symm ▸ s.spare_at hρ hy⟩
    · obtain ⟨y,hy,f,hf,ht,hφ⟩ := hz _ tip
      exact ⟨_,hy,f,hf,ht,mem_sdiff.mpr ⟨s.tag_color (mem_sdiff.mp hφ).1,(mem_sdiff.mp hφ).2⟩⟩
  have sep : Disjoint (d.B v) d.A := by
    rcases place with hin|⟨_,hy,_,hf,ht,hφ⟩
    · exact s.avoid_at s.trace hd hρ rfl hin
    · exact (s.info_at_parent hd hy hf ht hφ).2
  obtain ⟨z,hz',e,he,he₀,hce⟩ := d.present v c hb (disjoint_left.mp sep hb)
  have hin : z ∈ s.T := by
    have heB : d.φ e ∈ d.B v := hce.symm ▸ hb
    rcases place with hit | ⟨y,hy,f,hf,ht,hφ⟩
    · exact hm.2 z hz' e he he₀ v hit (.inl heB)
    · exact hm.2 z hz' e he he₀ y hy
        (.inr ⟨v,f,hf,ht,(s.info_at_parent hd hy hf ht hφ).1,hφ,heB⟩)
  exact mem_image.mpr ⟨e,mem_erase.mpr ⟨he₀,mem_biUnion.mpr ⟨z,hin,he⟩⟩,hce⟩

/-- The counting tree needs only local maximality. -/
def stoppedTree (hd : d.Routes) (hm : s.Finished) : CountTree a b p μ good r K where
  T := s.T
  root := d.root
  first := d.first
  root_mem := s.root_mem
  first_mem := s.first_mem
  distinct := d.distinct
  size_le := by
    have h : (s.T.card : ℚ) ≤ d.N.card := Nat.cast_le.mpr (card_le_card s.inside)
    linarith only [d.r_eq, h]
  tagged := s.tagged
  tags := s.tag_mem
  label := s.label
  A := d.A
  missing := d.missing
  labels_missing := s.tag_color
  φ := d.φ
  e₀ := d.e₀
  bundle := d.bundle
  root_edge := d.root_edge
  bundle_size := d.bundle_size
  B := d.B
  J := s.J
  cover := fun _ hρ => s.cover hd hρ
  matching := fun ρ _ => s.matching ρ
  colored := fun _ _ _ he => ⟨(s.mem_J.mp he).1, (s.mem_J.mp he).2.1⟩
  local_bound := fun _ hρ _ he => (s.local_info hd hρ he).1
  B_size := by
    intro ρ hρ v hv
    obtain ⟨e, he, hv'⟩ := s.ends_mem hv
    exact d.sizes e (s.local_info hd hρ he).1 v hv'
  contains := fun _ hρ => by
    simpa [poolVertices] using s.contains_W hd hm hρ (Z:=∅) (by simp)

end CD.Seed.Stage

namespace CD.Graph
variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E}
variable {Δ : ℕ} {H : ℚ} {x y : V} {i : E} {c : E → Fin Δ}

namespace Backing
variable {t : CountTree G.a G.b (G.p H) (G.mu x) (G.Good H x) (G.r x) (3*H - G.d x)}
variable {ρ : ℕ} (q : G.Backing H Δ x i t ρ)
variable {s : ColorState V} {b g : ℕ}

private theorem retain_step (hs : q.Valid s) (hg : g ∈ t.spare ρ)
    (j : ℕ) (hj : j ∈ q.steps) (hne : j ≠ b) :
    j ∈ (s.flip (q.component s b g) b g).B (q.owner j) := by
  have hjg : j ≠ g := by
    intro heq
    subst j
    exact disjoint_left.mp q.apart hj (mem_sdiff.mp (mem_erase.mp hg).2).1
  exact (ColorState.flip_other _ (hs.2 j hj) hne hjg).1

include q in
/-- Keep track of the chart's vertex set, including all specified vertices. -/
theorem chart_on_W : ∃ a : SwitchChart t ρ, a.W = q.W := by
  refine ⟨⟨q.available,Δ / 3,q.large,q.tree_small,x,fun z => G.d z < H,q.W,q.covers,
    q.steps,q.cardinal,q.apart,q.owner,q.owner_mem,G.colorState H x i q.start,q.initial,
    q.Valid,?_,q.Cert,?_,fun _ _ h => q.keepSafe h,fun _ h => h.2,?_,?_,?_,
    q.component,?_,?_,?_,?_⟩,rfl⟩
  · refine ⟨⟨q.start,q.base,rfl⟩,?_⟩
    change ∀ j ∈ q.steps, j ∈ G.seedB H x i q.start (q.owner j)
    rw [q.initial]
    exact q.specified
  · exact fun _ hs _ hv => ⟨hs.1,hv,fun j hj _ => hs.2 j hj⟩
  · intro s hs z hz
    rw [← (q.represents hs.1).2]
    exact card_image_le.trans ((card_le_card (erase_subset _ _)).trans (G.small_inc_count q.delta hz))
  · intro s hs v hv b hb
    have h := G.nat_tips q.hh q.hx (q.high v hv) (q.pool hs.1 hb)
    rwa [(q.represents hs.1).2] at h
  · intro s hs v hv w hw hne b hb hb'
    have h := G.nat_injective q.hh (q.proper _ (q.represents hs.1).1) (q.high v hv)
      (q.high w hw) hne (q.pool hs.1 hb) (q.pool hs.1 hb')
    rwa [(q.represents hs.1).2] at h
  · intro s hs v _ b hb g hg
    have h := G.nat_together (q.missing hs.1 hg) (q.pool hs.1 hb)
    rw [(q.represents hs.1).2] at h
    exact h
  · intro s hs v _ b hb g hg u hu hux hmu z hz hzx hmz
    apply G.nat_unique_tip (q.proper _ (q.represents hs.1).1)
      (q.pool hs.1 hb) (q.missing hs.1 hg) hu hux _ hz hzx _
    · rwa [(q.represents hs.1).2]
    · rwa [(q.represents hs.1).2]
  · intro s hs v hv b hb g hg ho
    refine ⟨q.flip_fits hs hv hb hg,hv,?_⟩
    intro j hj hne
    apply q.retain_step hs hg j hj
    intro heq
    subst j
    exact hne (ho hj)
  · intro s hs v hv b hb g hg ho
    refine ⟨q.flip_fits hs hv hb hg,?_⟩
    intro j hj
    by_cases heq : j = b
    · subst j
      simp only [ColorState.flip,if_pos (ho hj)]
      exact hs.2 _ hj
    · exact q.retain_step hs hg j hj heq

theorem separated_W : (↑q.W : Set V).PairwiseDisjoint t.B := by
  obtain ⟨a,hw⟩ := q.chart_on_W
  rw [← hw,← a.initial]
  exact a.pairwise a.base

end Backing

variable (G) (hΔ : (Δ : ℚ) = 3*H-1) (hc : G.Critical Δ) (hx : G.d x < H)
    (hne : x ≠ y) (hix : i ∈ G.inc x) (hiy : i ∈ G.inc y)
    (hp : G.Coloring (univ.erase i) c)

/-- Extend the actual switching argument to all specified vertices.
We protect every tree label and ρ. If a vertex is not a step owner,
all steps survive, so the path to its parent remains available. -/
theorem label_pools
    (u : (G.makeSeed hΔ hc hx hne hix hiy hp).FirstStep)
    (s : u.seed.Stage) (hm : s.Finished)
    {ρ : ℕ} (hρ : ρ ∈ (G.makeSeed hΔ hc hx hne hix hiy hp).A \ s.L)
    {Z : Finset V} (hz : ∀ v ∈ Z, s.LabelTip v) :
    (↑(s.poolVertices ρ Z) : Set V).PairwiseDisjoint (G.seedB H x i c) := by
  have routes : ∀ c' : E → Fin Δ, ∀ hp' : G.Coloring (univ.erase i) c',
      (G.makeSeed hΔ hc hx hne hix hiy hp').Routes :=
    fun _ hp' => G.routes hΔ hc hx hne hix hiy hp'
  let d := u.seed
  have hd : d.Routes := u.routes (routes c hp)
  have h1 : 1 ≤ G.d x := by
    rw [G.d_eq]
    exact Nat.one_le_cast.mpr (card_pos.mpr ⟨i,hix⟩)
  have star := u.simple (G.makeSeed_simple hΔ hc hx hne hix hiy hp)
  obtain ⟨l⟩ := Seed.Built.roster star hm.1
  let allowed := fun c' : E → Fin Δ => ∃ hp' : G.Coloring (univ.erase i) c',
    Seed.Aligned d (G.makeSeed hΔ hc hx hne hix hiy hp') (insert ρ s.L)
  let t := s.stoppedTree hd hm
  have realizes : ∃ q : G.Backing H Δ x i t ρ, q.W = l.W ρ ∪ Z := by
    refine ⟨⟨hΔ,h1.trans hx.le,hx,hρ,G.seed_large hΔ hx d,G.seed_stage_small hΔ hx s,
      l.W ρ ∪ Z,?_,(subset_union_right.trans subset_union_left),l.steps,l.count,l.apart star,l.owner,
      fun b hb => mem_union.mpr (.inl (mem_union.mpr (.inl (mem_image_of_mem _ hb)))),l.specified,
      allowed,c,⟨hp,u.align (Seed.Aligned.refl _ _)⟩,rfl,fun _ h => h.choose,
      ?_,?_,?_⟩,rfl⟩
    · intro v hv
      rcases mem_union.mp hv with hv|hv
      · rcases l.locate hd hρ hv with hv'|⟨e,he,hev⟩
        · exact G.seed_high hΔ hc hx hne hix hiy hp hv'
        · exact hev.elim (fun h => h ▸ he.1) (fun h => h ▸ he.2.1)
      · obtain ⟨w,hw,f,hf,ht,hφ⟩ := hz _ hv
        have good := (s.info_at_parent hd hw hf ht
          (mem_sdiff.mpr ⟨s.tag_color (mem_sdiff.mp hφ).1,(mem_sdiff.mp hφ).2⟩)).1
        exact ht.elim (fun h => h.2 ▸ good.2.1) (fun h => h.2 ▸ good.1)
    · intro c' h
      obtain ⟨hp',hal⟩ := h
      exact hal.A
    · intro c' h β γ hb hg
      obtain ⟨hp',hal⟩ := h
      have hβ : β.val ∉ insert ρ s.L := by
        intro hi
        rcases mem_insert.mp hi with hi|hi
        · exact hb (hi.symm ▸ (mem_sdiff.mp hρ).1)
        · exact hb (s.tag_color hi)
      have hγ : γ.val ∉ insert ρ s.L := by
        intro hi
        obtain ⟨hneq,hg'⟩ := mem_erase.mp hg
        exact (mem_insert.mp hi).elim hneq (mem_sdiff.mp hg').2
      exact ⟨G.flip_coloring hp' β γ x,
        u.align (G.aligned_flip hΔ hc hx hne hix hiy hp hp' (u.unalign hal) hβ hγ)⟩
    · intro c' h v hv hkeep
      obtain ⟨hp',hal⟩ := h
      by_cases hW : v ∈ l.W ρ
      · have hav := l.avoid (routes c' hp') hρ hal hW hkeep
        rw [hal.A] at hav
        exact hav
      obtain ⟨w,hw,f,hf,ht,hφ⟩ := hz _ ((mem_union.mp hv).resolve_left hW)
      have tr := l.transfer _ (hal.mono (subset_insert _ _)) (fun b hb =>
        hkeep b hb (fun h => hW (mem_union.mpr (.inl (mem_image.mpr ⟨b,hb,h⟩)))))
      have hfix := hal.protect f hf (mem_insert_of_mem (mem_sdiff.mp hφ).1)
      have hav := s.avoid_opposite tr (routes c' hp') hal.A hw
        (f:=f) (by rw [hal.edge]; exact hf) ht
        (by rw [hfix]; exact mem_sdiff.mpr ⟨s.tag_color (mem_sdiff.mp hφ).1,(mem_sdiff.mp hφ).2⟩)
      rw [hal.A] at hav
      exact hav
  obtain ⟨q,eq⟩ := realizes
  have sep := q.separated_W
  rw [eq] at sep
  exact Set.Pairwise.mono (coe_subset.mpr (union_subset_union subset_union_right Subset.rfl)) sep

/-- Claim 4.1. Take Z to be the collection of specified vertices zᵢ of
all the steps of type (A2), allowing repetitions. The result is valid for
any collection of opposite endpoints satisfying the label condition. -/
theorem claim4_1 (crit : G.PaperCritical Δ) (small : G.d x < threshold Δ)
    (s : (G.makeSeed (threshold_eq Δ) (G.paper_iff.mp crit) small hne hix hiy hp).Stage)
    (stopped : s.Finished)
    {ρ : Fin Δ} (hρ : ρ ∈ G.miss i c x) (unused : ρ.val ∉ s.L)
    {Z : Finset V} (hz : ∀ v ∈ Z, s.LabelTip v) :
    (↑(s.poolVertices ρ.val Z) : Set V).PairwiseDisjoint
      (fun v => G.colorPool i c v ((univ.filter fun z => G.d z < threshold Δ).erase x)) := by
  have sep := G.label_pools (threshold_eq Δ) (G.paper_iff.mp crit) small hne hix hiy hp
    (Seed.originalStep _) s stopped
    (ρ:=ρ.val) (mem_sdiff.mpr ⟨mem_image.mpr ⟨ρ,hρ,rfl⟩,unused⟩) hz
  intro u hu v hv hne'
  apply disjoint_left.mpr
  intro β h₁ h₂
  exact disjoint_left.mp (sep hu hv hne') (mem_image.mpr ⟨β,h₁,rfl⟩)
    (mem_image.mpr ⟨β,h₂,rfl⟩)

/-- The chosen maximal tree and the whole set of eligible A2 endpoints
give a concrete instance with no extra tree or chart assumptions. -/
theorem claim4_1_final (crit : G.PaperCritical Δ) (small : G.d x < threshold Δ)
    {ρ : Fin Δ} (hρ : ρ ∈ G.miss i c x) :
    let d := G.makeSeed (threshold_eq Δ) (G.paper_iff.mp crit) small hne hix hiy hp
    let s := Classical.choose d.exists_maximal
    let t := d.finalTree (G.routes (threshold_eq Δ) (G.paper_iff.mp crit) small hne hix hiy hp)
    ρ.val ∉ s.L →
      (↑(endsOf G.a G.b (t.J ρ.val) ∪ univ.filter s.LabelTip) : Set V).PairwiseDisjoint
        (fun v => G.colorPool i c v ((univ.filter fun z => G.d z < threshold Δ).erase x)) := by
  intro d s t unused
  exact G.claim4_1 hne hix hiy hp crit small s
    (s.finished_of_maximal (Classical.choose_spec d.exists_maximal)) hρ unused
    (Z:=univ.filter s.LabelTip) (fun _ hv => (mem_filter.mp hv).2)

/-- Claim 4.1 on the exact W of the paper. In any recorded construction
from the initial A1 step, take a locally maximal stage, a color missing
at x and unused as a label, and the set Z recorded by its A2 steps.
The sets of colors Bᵥ(Xₛ, φ) are pairwise disjoint on V(Eρ) ∪ Z. -/
theorem claim4_1_tree (crit : G.PaperCritical Δ) (small : G.d x < threshold Δ)
    (s : (G.makeSeed (threshold_eq Δ) (G.paper_iff.mp crit) small hne hix hiy hp).Stage)
    (stopped : s.Finished) {Z : Finset V} (steps : s.History Z)
    {ρ : Fin Δ} (hρ : ρ ∈ G.miss i c x) (unused : ρ.val ∉ s.L) :
    (↑(endsOf G.a G.b (s.J ρ.val) ∪ Z) : Set V).PairwiseDisjoint
      (fun v => G.colorPool i c v ((univ.filter fun z => G.d z < threshold Δ).erase x)) :=
  G.claim4_1 hne hix hiy hp crit small s stopped hρ unused (s.history_tips steps)

/-- Any distinct first neighbor z and any colored edge j in E(x,z)
satisfying A1 determine a valid initial step. The particular case in
the paper has c j missing at y, which implies the pool hypothesis by
Finset.mem_union_left. -/
def firstA1 (crit : G.PaperCritical Δ) (small : G.d x < threshold Δ)
    {z : V} {j : E} (hzy : z ≠ y) (hj : j ∈ G.seedBundle x z) (hji : j ≠ i)
    (hcol : c j ∈ G.colorPool i c y ((univ.filter fun v => G.d v < threshold Δ).erase x)) :
    (G.makeSeed (threshold_eq Δ) (G.paper_iff.mp crit) small hne hix hiy hp).FirstStep :=
  ⟨z,j,hzy,hj,hji,mem_image.mpr ⟨c j,hcol,rfl⟩,G.seedNeighbor_of_bundle hj⟩

/-- Claim 4.1 for every admissible first A1 choice, all subsequent recorded
A1/A2 steps, every locally maximal termination, and every unused ρ.
The union in the conclusion is the exact W of the paper. -/
theorem claim4_1_any (crit : G.PaperCritical Δ) (small : G.d x < threshold Δ)
    {z : V} {j : E} (hzy : z ≠ y) (hj : j ∈ G.seedBundle x z) (hji : j ≠ i)
    (hcol : c j ∈ G.colorPool i c y ((univ.filter fun v => G.d v < threshold Δ).erase x))
    (s : (G.firstA1 hne hix hiy hp crit small hzy hj hji hcol).seed.Stage)
    (stopped : s.Finished) {Z : Finset V} (steps : s.History Z)
    {ρ : Fin Δ} (hρ : ρ ∈ G.miss i c x) (unused : ρ.val ∉ s.L) :
    (↑(endsOf G.a G.b (s.J ρ.val) ∪ Z) : Set V).PairwiseDisjoint
      (fun v => G.colorPool i c v ((univ.filter fun t => G.d t < threshold Δ).erase x)) := by
  have sep := G.label_pools (threshold_eq Δ) (G.paper_iff.mp crit) small hne hix hiy hp
    (G.firstA1 hne hix hiy hp crit small hzy hj hji hcol) s stopped
    (ρ:=ρ.val) (mem_sdiff.mpr ⟨mem_image.mpr ⟨ρ,hρ,rfl⟩,unused⟩) (s.history_tips steps)
  intro v hv w hw ne
  apply disjoint_left.mpr
  intro β h₁ h₂
  exact disjoint_left.mp (sep hv hw ne) (mem_image.mpr ⟨β,h₁,rfl⟩)
    (mem_image.mpr ⟨β,h₂,rfl⟩)

#print axioms claim4_1_any
#print axioms claim4_1_tree
#print axioms claim4_1
#print axioms claim4_1_final
end CD.Graph
end
