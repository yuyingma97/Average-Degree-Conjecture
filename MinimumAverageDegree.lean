import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A proof of the Average Degree Conjecture for edge-Δ-critical multigraphs

Core proof for Lean 4.19.0 and Mathlib v4.19.0.
See AvgDeg.lean for the results in the order of the 12-page paper.
Each edge is an element of a finite type with two distinct endpoints.
No simplicity assumption is made. The order of endpoints is immaterial.
The final section states and audits the main results.
-/

/-! ## Basic -/

/-! The finite edge type distinguishes parallel copies. Charges are rational. -/
noncomputable section
open Finset
open scoped Classical
namespace CD

structure Graph (V E : Type) where
  a : E → V
  b : E → V
  loopless : ∀ e, a e ≠ b e

def q (H d : ℚ) : ℚ := min H (2*H - d)

def rate (H d D : ℚ) : ℚ :=
  if 2*H ≤ d ∧ D < 2*H then (d - 2*H) / (H + (d - 2*H) - q H D) else 0

def R {V : Type} [Fintype V] (H : ℚ) (w d : V → ℚ) (D : ℚ) : ℚ :=
  ∑ v, w v * rate H (d v) D

end CD

end

/-! ## Counting -/

/-!
# Counting edges in the auxiliary tree (Section 4.2)

This part is independent of how the tree is constructed. The local input is the
record of the chosen vertices, their labels and the matchings in one fixed
coloring. In particular no edge with a positive contribution is assumed to exist.
All colors are encoded by natural numbers, and distinct parallel edges retain
distinct indices in E.
-/
noncomputable section
open Finset
open scoped Classical

namespace CD

variable {V E : Type}

/-- Endvertices of a set of edges, with duplicates removed. -/
def endsOf (a b : E → V) (J : Finset E) : Finset V :=
  J.image a ∪ J.image b

/-- The finite combinatorial information from the tree used in the last
count. Its 'tagged' vertices correspond to the steps of type (A2).
The edge e₀ is not colored. The value of φ on it is irrelevant. -/
structure CountTree (a b : E → V) (p μ : V → ℚ) (good : E → Prop) (r K : ℚ) where
  T : Finset V
  root : V
  first : V
  root_mem : root ∈ T
  first_mem : first ∈ T
  distinct : first ≠ root
  size_le : (T.card : ℚ) ≤ r + 2
  tagged : Finset V
  tags : tagged ⊆ (T.erase root).erase first
  label : V → ℕ
  A : Finset ℕ
  missing : (A.card : ℚ) = K
  labels_missing : tagged.image label ⊆ A
  φ : E → ℕ
  e₀ : E
  bundle : V → Finset E
  root_edge : e₀ ∈ bundle root
  bundle_size : ∀ v, ((bundle v).card : ℚ) = μ v
  B : V → Finset ℕ
  J : ℕ → Finset E
  cover : ∀ ρ ∈ A \ tagged.image label, T ⊆ endsOf a b (J ρ)
  matching : ∀ ρ ∈ A \ tagged.image label,
    Set.InjOn a ↑(J ρ) ∧ Set.InjOn b ↑(J ρ) ∧ Disjoint ((J ρ).image a) ((J ρ).image b)
  colored : ∀ ρ ∈ A \ tagged.image label, ∀ e ∈ J ρ, e ≠ e₀ ∧ φ e = ρ
  local_bound : ∀ ρ ∈ A \ tagged.image label, ∀ e ∈ J ρ, good e
  -- Pool sizes on page 3 on the relevant endvertices.
  B_size : ∀ ρ ∈ A \ tagged.image label, ∀ v ∈ endsOf a b (J ρ),
    ((B v).card : ℚ) = p v - μ v + if v = root then 1 else 0
  -- Containment on page 10, restricted to the endvertices of the matching.
  contains : ∀ ρ ∈ A \ tagged.image label,
    (endsOf a b (J ρ)).biUnion B ⊆ (((T.biUnion bundle).erase e₀).image φ)

namespace CountTree

variable {a b : E → V} {p μ : V → ℚ} {good : E → Prop} {r K : ℚ}
variable (t : CountTree a b p μ good r K)

/-- The part of Claim 4.1 used in the counting argument. -/
def Separated : Prop :=
  ∀ ρ ∈ t.A \ t.tagged.image t.label,
    (↑(endsOf a b (t.J ρ)) : Set V).PairwiseDisjoint t.B

/-- The count of the colors which are still available.
A label may be repeated on different branches. -/
theorem available :
    K - r ≤ ((t.A \ t.tagged.image t.label).card : ℚ) := by
  have h₀ := card_erase_add_one t.root_mem
  have h₁ := card_erase_add_one (mem_erase.mpr ⟨t.distinct, t.first_mem⟩)
  have h₂ : (t.tagged.image t.label).card ≤ ((t.T.erase t.root).erase t.first).card :=
    card_image_le.trans (card_le_card t.tags)
  have h₃ := card_sdiff_add_card_eq_card t.labels_missing
  have hn : t.A.card + 2 ≤ (t.A \ t.tagged.image t.label).card + t.T.card := by omega
  have hq := (Nat.cast_le (α := ℚ)).mpr hn
  push_cast at hq
  linarith only [t.size_le, t.missing, hq]

/-- The uncolored edge simultaneously increases the missing count at
the root by one and decreases the number of available colored edges by
one. This is the two-unit margin on page 11. -/
theorem two_units (sep : t.Separated) {ρ : ℕ}
    (hρ : ρ ∈ t.A \ t.tagged.image t.label) :
    1 + ∑ v ∈ endsOf a b (t.J ρ), (p v - μ v) ≤ (∑ v ∈ t.T, μ v) - 1 := by
  let S := endsOf a b (t.J ρ)
  have hr : t.root ∈ S := t.cover ρ hρ t.root_mem
  have he : t.e₀ ∈ t.T.biUnion t.bundle :=
    mem_biUnion.mpr ⟨t.root, t.root_mem, t.root_edge⟩
  have hcard : (∑ v ∈ S, (t.B v).card) + 1 ≤ ∑ v ∈ t.T, (t.bundle v).card := by
    rw [← card_biUnion (sep ρ hρ)]
    have hcol : (S.biUnion t.B).card ≤ ((t.T.biUnion t.bundle).erase t.e₀).card :=
      (card_le_card (t.contains ρ hρ)).trans card_image_le
    exact (Nat.add_le_add_right hcol 1).trans ((card_erase_add_one he).le.trans card_biUnion_le)
  have hq := (Nat.cast_le (α := ℚ)).mpr hcard
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_sum, Nat.cast_sum] at hq
  have hB : (∑ v ∈ S, ((t.B v).card : ℚ)) = (∑ v ∈ S, (p v - μ v)) + 1 := by
    calc
      _ = ∑ v ∈ S, (p v - μ v + if v = t.root then 1 else 0) :=
        sum_congr rfl (t.B_size ρ hρ)
      _ = _ := by
        rw [sum_add_distrib, sum_ite_eq' S t.root (fun _ => (1 : ℚ)), if_pos hr]
  rw [hB] at hq
  simp only [t.bundle_size] at hq
  change 1 + ∑ v ∈ S, (p v - μ v) ≤ _
  linarith only [hq]

/-- Convert the endvertex sum to an edge sum. The disjointness and
injectivity statements are exactly the matching property. -/
theorem matching_sum {ρ : ℕ} (hρ : ρ ∈ t.A \ t.tagged.image t.label)
    (f : V → ℚ) :
    ∑ v ∈ endsOf a b (t.J ρ), f v =
    ∑ e ∈ t.J ρ, (f (a e) + f (b e)) := by
  obtain ⟨ha, hb, hd⟩ := t.matching ρ hρ
  unfold endsOf
  rw [sum_union hd, sum_image ha, sum_image hb, sum_add_distrib]

/-- For each available color, at least one actual edge in the matching
satisfies the strict inequality defining E_x. -/
theorem strict_edge (sep : t.Separated) {ρ : ℕ}
    (hρ : ρ ∈ t.A \ t.tagged.image t.label) :
    ∃ e ∈ t.J ρ, p (a e) + p (b e) < 2 * (μ (a e) + μ (b e)) := by
  have h₁ := t.two_units sep hρ
  have h₂ : ∑ v ∈ t.T, μ v ≤ ∑ v ∈ endsOf a b (t.J ρ), μ v := by
    apply sum_le_sum_of_subset_of_nonneg (t.cover ρ hρ)
    intro v _ _
    rw [← t.bundle_size v]
    exact Nat.cast_nonneg _
  have h₃ : 2 ≤ ∑ v ∈ endsOf a b (t.J ρ), (2 * μ v - p v) := by
    rw [sum_sub_distrib, ← mul_sum]
    rw [sum_sub_distrib] at h₁
    linarith only [h₁, h₂]
  rw [t.matching_sum hρ] at h₃
  by_contra h
  have hn : ∑ e ∈ t.J ρ, (2 * μ (a e) - p (a e) + (2 * μ (b e) - p (b e))) ≤ 0 := by
    apply sum_nonpos
    intro e he
    have hbad : ¬ p (a e) + p (b e) < 2 * (μ (a e) + μ (b e)) := fun hlt => h ⟨e, he, hlt⟩
    linarith only [hbad]
  linarith only [h₃, hn]

end CountTree

/-- Input to the counting part of Lemma 2.4. -/
def CountData (a b : E → V) (p μ : V → ℚ) (good : E → Prop) (r K : ℚ) : Prop :=
  ∃ t : CountTree a b p μ good r K, t.Separated

/-- The last inference of Lemma 2.4. Since the coloring is fixed, different
available colors give different edges, even when the edges are parallel. -/
theorem count_edges [Fintype E] {a b : E → V} {p μ : V → ℚ} {good : E → Prop}
    {r K : ℚ} (h : CountData a b p μ good r K) :
    K - r ≤ ((univ.filter fun e => good e ∧
      p (a e) + p (b e) < 2 * (μ (a e) + μ (b e))).card : ℚ) := by
  obtain ⟨t, sep⟩ := h
  apply t.available.trans
  apply Nat.cast_le.mpr
  apply card_le_card_of_surjOn t.φ
  intro ρ hρ
  obtain ⟨e, he, hlt⟩ := t.strict_edge sep hρ
  exact ⟨e, mem_filter.mpr ⟨mem_univ _, t.local_bound ρ hρ e he, hlt⟩,
    (t.colored ρ hρ e he).2⟩

end CD

end

/-! ## Switching -/

/-!
# Two-color switches and the separation of the sets Bᵥ

Section 4.2, the chain argument and Claim 4.1. The hypotheses concerning a coloring are
spelled out in SwitchChart below. The construction from a critical graph
is given in makeSeed_charts. We interchange the two colors on all components other
than the one through x. This keeps every incidence in the component of x
unchanged and avoids any choices about overlapping paths.
-/
noncomputable section
open Finset
open scoped Classical

namespace CD

variable {V E : Type} {a b : E → V} {p μ : V → ℚ} {good : E → Prop} {r K : ℚ}

/-- Vertex data of a coloring. The associated endpoint is used only
for colors in the corresponding set B. -/
structure ColorState (V : Type) where
  seen : V → Finset ℕ
  B : V → Finset ℕ
  tip : V → ℕ → V

namespace ColorState

/-- Relabel every vertex outside C by the same transposition. -/
def flip (s : ColorState V) (C : Set V) (c γ : ℕ) : ColorState V where
  seen v := if v ∈ C then s.seen v else (s.seen v).image (Equiv.swap c γ)
  B v := if v ∈ C then s.B v else (s.B v).image (Equiv.swap c γ)
  tip v i := if v ∈ C then s.tip v i else s.tip v (Equiv.swap c γ i)

variable {s : ColorState V} {C : Set V} {v : V} {c β γ : ℕ}

theorem flip_B (hout : v ∉ C) (hc : c ∈ s.B v) : γ ∈ (s.flip C c γ).B v := by
  simp only [flip, if_neg hout]
  exact mem_image.mpr ⟨c, hc, Equiv.swap_apply_left _ _⟩

theorem flip_missing (hout : v ∉ C) (hc : c ∉ s.seen v) :
    γ ∉ (s.flip C c γ).seen v := by
  simp only [flip, if_neg hout]
  intro h
  obtain ⟨i, hi, hi'⟩ := mem_image.mp h
  have he : i = c := (Equiv.swap_apply_eq_iff.mp hi').trans (Equiv.swap_apply_right _ _)
  exact hc (he ▸ hi)

theorem flip_other (C : Set V) (hc : c ∈ s.B v) (hb : c ≠ β) (hg : c ≠ γ) :
    c ∈ (s.flip C β γ).B v ∧ (s.flip C β γ).tip v c = s.tip v c := by
  have he := Equiv.swap_apply_of_ne_of_ne hb hg
  by_cases hv : v ∈ C
  · simp [flip, hv, hc]
  · simp only [flip, if_neg hv, he]
    exact ⟨mem_image.mpr ⟨c, hc, he⟩, trivial⟩

end ColorState

/-- U on page 10. -/
def CountTree.spare (t : CountTree a b p μ good r K) (ρ : ℕ) : Finset ℕ :=
  (t.A \ t.tagged.image t.label).erase ρ

/-- The input concerning admissible paths and elementary Kempe operations.
Here 'valid' records the entire fixed tree, and 'cert' only the existence of
a suitable path with a possible last edge at one vertex. Thus a switch can
preserve 'cert' without preserving the entire tree. The field 'avoid'
is the missing-color conclusion of Lemma 4.1(b) for such a path. -/
structure SwitchChart (t : CountTree a b p μ good r K) (ρ : ℕ) where
  available : ρ ∈ t.A \ t.tagged.image t.label
  m : ℕ
  large : 2 * m + 1 ≤ t.A.card
  tree_small : t.T.card ≤ m
  x : V
  small : V → Prop
  W : Finset V
  covers : endsOf a b (t.J ρ) ⊆ W
  steps : Finset ℕ
  cardinal : steps.card + 1 = t.T.card
  apart : Disjoint steps t.A
  owner : ℕ → V
  owner_mem : ∀ c ∈ steps, owner c ∈ W
  start : ColorState V
  initial : start.B = t.B
  valid : ColorState V → Prop
  base : valid start
  cert : ColorState V → V → Prop
  path : ∀ s, valid s → ∀ v ∈ W, cert s v
  avoid : ∀ s v, cert s v → Disjoint (s.B v) t.A
  specified : ∀ s, valid s → ∀ c ∈ steps, c ∈ s.B (owner c)
  degree : ∀ s, valid s → ∀ z, small z → (s.seen z).card ≤ m
  -- Endpoint properties of a color class which is a matching.
  tips : ∀ s, valid s → ∀ v ∈ W, ∀ c ∈ s.B v,
    s.tip v c ≠ x ∧ (small (s.tip v c) ↔ c ∈ s.seen (s.tip v c))
  injective : ∀ s, valid s → ∀ v ∈ W, ∀ w ∈ W, v ≠ w →
    ∀ c ∈ s.B v, c ∈ s.B w → s.tip v c ≠ s.tip w c
  -- The component through x in the two-color subgraph.
  chain : ColorState V → ℕ → ℕ → Set V
  together : ∀ s, valid s → ∀ v ∈ W, ∀ c ∈ s.B v, ∀ γ ∈ t.spare ρ,
    v ∈ chain s c γ ↔ s.tip v c ∈ chain s c γ
  -- As x is an endpoint, at most one other vertex is missing either color.
  unique_tip : ∀ s, valid s → ∀ v ∈ W, ∀ c ∈ s.B v, ∀ γ ∈ t.spare ρ,
    ∀ u ∈ chain s c γ, u ≠ x → (c ∉ s.seen u ∨ γ ∉ s.seen u) →
    ∀ z ∈ chain s c γ, z ≠ x → (c ∉ s.seen z ∨ γ ∉ s.seen z) → u = z
  -- If c is a step color, stop the witnessing path before that step.
  keep_path : ∀ s, valid s → ∀ v ∈ W, ∀ c ∈ s.B v, ∀ γ ∈ t.spare ρ,
    (c ∈ steps → owner c = v) → cert (s.flip (chain s c γ) c γ) v
  -- Changing no specified color at its owner preserves every fixed step.
  keep_tree : ∀ s, valid s → ∀ v ∈ W, ∀ c ∈ s.B v, ∀ γ ∈ t.spare ρ,
    (c ∈ steps → owner c ∈ chain s c γ) → valid (s.flip (chain s c γ) c γ)

namespace SwitchChart

variable {t : CountTree a b p μ good r K} {ρ : ℕ} (q : SwitchChart t ρ)
variable {s : ColorState V} {u v w : V} {c γ : ℕ}

private theorem spare_in : t.spare ρ ⊆ t.A :=
  (erase_subset _ _).trans sdiff_subset

/-- There are more than m available colors, and more than 2m when
we include the specified step colors. -/
theorem reserves : q.m < (t.spare ρ).card ∧
    2 * q.m < (t.spare ρ ∪ q.steps).card := by
  have hd : Disjoint (t.spare ρ) q.steps :=
    Disjoint.mono_left (spare_in (t := t) (ρ := ρ)) q.apart.symm
  rw [card_union_of_disjoint hd]
  have e₀ := card_erase_add_one t.root_mem
  have e₁ := card_erase_add_one (mem_erase.mpr ⟨t.distinct, t.first_mem⟩)
  have h₂ : (t.tagged.image t.label).card ≤ ((t.T.erase t.root).erase t.first).card :=
    card_image_le.trans (card_le_card t.tags)
  have h₃ := card_sdiff_add_card_eq_card t.labels_missing
  have h₄ : (t.spare ρ).card + 1 = (t.A \ t.tagged.image t.label).card :=
    card_erase_add_one q.available
  have ha := q.large
  have hb := q.tree_small
  have hc := q.cardinal
  omega

private theorem outside (hs : q.valid s) (hv : v ∈ q.W) (hc : c ∈ s.B v) :
    c ∉ t.A := disjoint_left.mp (q.avoid s v (q.path s hs v hv)) hc

/-- Chain assertion before Claim 4.1. Swapping off the component through x would violate the
certificate at v if its associated endpoint were off this component. -/
theorem link (hs : q.valid s) (hv : v ∈ q.W) (hc : c ∈ s.B v)
    (hown : c ∈ q.steps → q.owner c = v) (hg : γ ∈ t.spare ρ) :
    s.tip v c ∈ q.chain s c γ := by
  by_contra hout
  have hvout := mt (q.together s hs v hv c hc γ hg).mp hout
  have hcert := q.keep_path s hs v hv c hc γ hg hown
  exact disjoint_left.mp (q.avoid _ _ hcert) (ColorState.flip_B hvout hc) (spare_in hg)

/-- If the associated endpoint is small, the chosen color must be
missing there. At a high endpoint c itself is missing. -/
private theorem terminal (hs : q.valid s) (hv : v ∈ q.W) (hc : c ∈ s.B v)
    (hmiss : q.small (s.tip v c) → γ ∉ s.seen (s.tip v c)) :
    c ∉ s.seen (s.tip v c) ∨ γ ∉ s.seen (s.tip v c) :=
  or_iff_not_imp_left.mpr fun h => hmiss ((q.tips s hs v hv c hc).2.mpr (not_not.mp h))

/-- Once a common spare color is available, the second endpoint
must be off the component through x. The switch there gives a contradiction. -/
theorem no_common (hs : q.valid s) (hv : v ∈ q.W) (hw : w ∈ q.W) (hne : v ≠ w)
    (hc : c ∈ s.B v) (hc' : c ∈ s.B w) (hown : c ∈ q.steps → q.owner c = v)
    (hg : γ ∈ t.spare ρ)
    (hvγ : q.small (s.tip v c) → γ ∉ s.seen (s.tip v c))
    (hwγ : q.small (s.tip w c) → γ ∉ s.seen (s.tip w c)) : False := by
  have hvc := q.link hs hv hc hown hg
  have hwc : s.tip w c ∉ q.chain s c γ := by
    intro hwc
    exact q.injective s hs v hv w hw hne c hc hc'
      (q.unique_tip s hs v hv c hc γ hg _ hvc (q.tips s hs v hv c hc).1
        (q.terminal hs hv hc hvγ) _ hwc (q.tips s hs w hw c hc').1
        (q.terminal hs hw hc' hwγ))
  have hvalid := q.keep_tree s hs v hv c hc γ hg (fun hi =>
    (hown hi).symm ▸ (q.together s hs v hv c hc γ hg).mpr hvc)
  have hwo := mt (q.together s hs w hw c hc' γ hg).mp hwc
  exact q.outside hvalid hw (ColorState.flip_B hwo hc') (spare_in hg)

/-- A spare color at a single potential endpoint. -/
private theorem one_spare (hs : q.valid s) (z : V) :
    ∃ γ ∈ t.spare ρ, q.small z → γ ∉ s.seen z := by
  by_cases hz : q.small z
  · obtain ⟨i, hi, h⟩ := exists_mem_not_mem_of_card_lt_card
      (lt_of_le_of_lt (q.degree s hs z hz) q.reserves.1)
    exact ⟨i, hi, fun _ => h⟩
  · obtain ⟨i, hi⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) q.reserves.1)
    exact ⟨i, hi, fun h => (hz h).elim⟩

/-- For a specified step color missing at a small vertex, that vertex
cannot lie on the path from x to the step's associated endpoint. -/
private theorem avoids (hs : q.valid s)
    (hb : c ∈ q.steps) (hg : γ ∈ t.spare ρ)
    (htip : q.small (s.tip (q.owner c) c) → γ ∉ s.seen (s.tip (q.owner c) c))
    (hu : q.small u) (hux : u ≠ q.x) (hmiss : c ∉ s.seen u) :
    u ∉ q.chain s c γ := by
  intro huC
  have hv := q.owner_mem c hb
  have hc := q.specified s hs c hb
  have hi := q.link hs hv hc (fun _ => rfl) hg
  have ht := q.tips s hs _ hv c hc
  have heq := q.unique_tip s hs _ hv c hc γ hg u huC hux (Or.inl hmiss)
    _ hi ht.1 (q.terminal hs hv hc htip)
  subst u
  exact hmiss (ht.2.mp hu)

/-- If the two small endpoints both miss the same step color, a single
Kempe switch supplies a common spare color without changing either
occurrence of c. -/
private theorem use_step (hs : q.valid s) (hv : v ∈ q.W) (hw : w ∈ q.W) (hne : v ≠ w)
    (hc : c ∈ s.B v) (hc' : c ∈ s.B w) (hown : c ∈ q.steps → q.owner c = v)
    (h₁ : q.small (s.tip v c)) (h₂ : q.small (s.tip w c))
    {β : ℕ} (hb : β ∈ q.steps) (hβ : β ∉ s.seen (s.tip v c))
    (hβ' : β ∉ s.seen (s.tip w c)) : False := by
  have hx := q.tips s hs v hv c hc
  have hy := q.tips s hs w hw c hc'
  have hcb : c ≠ β := fun heq => hβ (heq ▸ hx.2.mp h₁)
  obtain ⟨i, hi, hmiss⟩ := q.one_spare hs (s.tip (q.owner β) β)
  have hci : c ≠ i := fun heq => q.outside hs hv hc (heq.symm ▸ spare_in hi)
  have ht := q.owner_mem β hb
  have ht' := q.specified s hs β hb
  have howner := (q.together s hs _ ht β ht' i hi).mpr (q.link hs ht ht' (fun _ => rfl) hi)
  have hvalid := q.keep_tree s hs _ ht β ht' i hi (fun _ => howner)
  have h₃ := q.avoids hs hb hi hmiss h₁ hx.1 hβ
  have h₄ := q.avoids hs hb hi hmiss h₂ hy.1 hβ'
  obtain ⟨hc₁, hu₁⟩ := ColorState.flip_other (q.chain s β i) hc hcb hci
  obtain ⟨hc₂, hu₂⟩ := ColorState.flip_other (q.chain s β i) hc' hcb hci
  refine q.no_common hvalid hv hw hne hc₁ hc₂ hown hi (fun _ => ?_) (fun _ => ?_)
  · rw [hu₁]
    exact ColorState.flip_missing h₃ hβ
  · rw [hu₂]
    exact ColorState.flip_missing h₄ hβ'

/-- A direct pigeonhole argument. The union of U and the step colors
has size at least K, whereas two small vertices see at most 2m colors.
Any color they both miss is necessarily different from c. -/
private theorem no_duplicate (hs : q.valid s) (hv : v ∈ q.W) (hw : w ∈ q.W) (hne : v ≠ w)
    (hc : c ∈ s.B v) (hc' : c ∈ s.B w) (hown : c ∈ q.steps → q.owner c = v) : False := by
  by_cases h₁ : q.small (s.tip v c)
  · by_cases h₂ : q.small (s.tip w c)
    · have hsize := (card_union_le (s.seen (s.tip v c)) (s.seen (s.tip w c))).trans
        (Nat.add_le_add (q.degree s hs _ h₁) (q.degree s hs _ h₂))
      rw [← two_mul] at hsize
      obtain ⟨i, hi, hout⟩ := exists_mem_not_mem_of_card_lt_card (lt_of_le_of_lt hsize q.reserves.2)
      have hi₁ : i ∉ s.seen (s.tip v c) := fun h => hout (mem_union.mpr (Or.inl h))
      have hi₂ : i ∉ s.seen (s.tip w c) := fun h => hout (mem_union.mpr (Or.inr h))
      rcases mem_union.mp hi with hi | hi
      · exact q.no_common hs hv hw hne hc hc' hown hi (fun _ => hi₁) (fun _ => hi₂)
      · exact q.use_step hs hv hw hne hc hc' hown h₁ h₂ hi hi₁ hi₂
    · obtain ⟨i, hi, hi'⟩ := q.one_spare hs (s.tip v c)
      exact q.no_common hs hv hw hne hc hc' hown hi hi' (fun h => (h₂ h).elim)
  · obtain ⟨i, hi, hi'⟩ := q.one_spare hs (s.tip w c)
    exact q.no_common hs hv hw hne hc hc' hown hi (fun h => (h₁ h).elim) hi'

/-- Claim 4.1 for the whole set W. A repeated step color may be
witnessed at vertices neither of which is its specified owner. -/
theorem pairwise (hs : q.valid s) : (↑q.W : Set V).PairwiseDisjoint s.B := by
  intro v hv w hw hne
  apply disjoint_left.mpr
  intro c hc hc'
  by_cases hi : c ∈ q.steps
  · by_cases ho : q.owner c = v
    · exact q.no_duplicate hs hv hw hne hc hc' (fun _ => ho)
    · exact q.no_duplicate hs (q.owner_mem c hi) hv ho (q.specified s hs c hi) hc
        (fun _ => rfl)
  · exact q.no_duplicate hs hv hw hne hc hc' (fun h => (hi h).elim)

include q in
/-- Restrict Claim 4.1 to the matching used for color ρ. -/
theorem separated :
    (↑(endsOf a b (t.J ρ)) : Set V).PairwiseDisjoint t.B := by
  rw [← q.initial]
  exact Set.Pairwise.mono (coe_subset.mpr q.covers) (q.pairwise q.base)

end SwitchChart

/-- As in CountData, but replacing pairwise disjointness by local
switching and certificate hypotheses. -/
def SwitchData (a b : E → V) (p μ : V → ℚ) (good : E → Prop) (r K : ℚ) : Prop :=
  ∃ t : CountTree a b p μ good r K,
    ∀ ρ ∈ t.A \ t.tagged.image t.label, Nonempty (SwitchChart t ρ)

theorem SwitchData.toCountData (h : SwitchData a b p μ good r K) :
    CountData a b p μ good r K := by
  obtain ⟨t, charts⟩ := h
  refine ⟨t, fun ρ hρ => ?_⟩
  obtain ⟨q⟩ := charts ρ hρ
  exact q.separated

end CD

end

/-! ## Reduction -/

/-!
# The induction for Lemma 4.1

A state records the edge left uncolored, the coloring, the colors missing
at x, and B. A reduction system specifies individual recolorings and
is constructed in routeSystem. Its step clause captures Cases 1,
2.1 and 2.2, including the exceptional first label. We prove the induction
on the length, including the protected-color argument in part (c).
-/
noncomputable section
open Finset
open scoped Classical
namespace CD

variable {V E : Type}

/-- The value of φ at the blank edge is immaterial. -/
structure Record (V E : Type) where
  φ : E → ℕ
  blank : E
  A : Finset ℕ
  B : V → Finset ℕ

def Record.uses (s : Record V E) (e : E) (c : ℕ) : Prop :=
  e ≠ s.blank ∧ s.φ e = c

/-- No recoloring changes this color class. The two membership
consequences are included since A and B are abstract records here. -/
structure Fixed (s t : Record V E) (c : ℕ) : Prop where
  missing : c ∈ s.A → c ∈ t.A
  edges : ∀ e, t.uses e c ↔ s.uses e c
  marks : ∀ v, c ∈ s.B v → c ∈ t.B v

def touches (a b : E → V) (e : E) (z : V) : Prop := a e = z ∨ b e = z

/-- A local contract for one reduction. In the no-loss case L is empty.
In type (A2) the possible loss is the first label. The preliminary
exchange moves an offending label to a fresh color while keeping ρ.
It need not decrease the length. -/
structure ReductionSystem (a b : E → V) (good : E → Prop) (y : V) where
  D : ℕ
  ok : ℕ → Record V E → Finset ℕ → Prop
  size : ∀ n s P, ok n s P → P.card + 1 ≤ D
  labels : ∀ n s P, ok n s P → P ⊆ s.A
  -- At length zero the blank is already incident with y.
  start : ∀ s P, ok 0 s P → ∀ c ∈ s.A, ∃ e, s.uses e c ∧ touches a b e y
  base : ∀ s P, ok 0 s P → ∀ c ∈ s.A, ∀ e, s.uses e c → touches a b e y →
    good e ∧ ∀ v, touches a b e v → Disjoint (s.B v) s.A
  step : ∀ n s P, ok (n+1) s P → ∃ L : Finset ℕ, L ⊆ P ∧ L.card ≤ 1 ∧
    (∀ Q : Finset ℕ, P ⊆ Q → Q ⊆ s.A → Q.card ≤ D + 1 →
      ∃ k t P', k ≤ n ∧ ok k t P' ∧ P' ⊆ P ∧ ∀ c ∈ Q, c ∉ L → Fixed s t c) ∧
    (∀ ρ ∈ s.A \ P, ∀ e, s.uses e ρ → touches a b e y →
      ∀ v, touches a b e v → ∀ α ∈ L, α ∈ s.B v →
        ∃ t fresh, ok (n+1) t P ∧ Fixed s t ρ ∧ fresh ∈ t.A \ P ∧ fresh ∈ t.B v)

namespace ReductionSystem
variable {a b : E → V} {good : E → Prop} {y : V}
  (S : ReductionSystem a b good y)
  {n : ℕ} {s : Record V E} {P : Finset ℕ} {ρ : ℕ}

/-- Parts (a) and (b). There is a terminal state preserving the entire
specified color class, not just its color at the last vertex. -/
theorem terminal (h : S.ok n s P) (hr : ρ ∈ s.A \ P) :
    ∃ t Q, S.ok 0 t Q ∧ Fixed s t ρ := by
  induction n using Nat.strong_induction_on generalizing s P with
  | h n ih =>
    cases n with
    | zero => exact ⟨s, P, h, id, fun _ => Iff.rfl, fun _ => id⟩
    | succ n =>
      obtain ⟨L,hL,_,red,_⟩ := S.step n s P h
      obtain ⟨ha,hp⟩ := mem_sdiff.mp hr
      have hsize := S.size _ _ _ h
      have hcard := card_insert_le ρ P
      obtain ⟨k,t,Q,hk,ht,hQ,hf⟩ := red (insert ρ P) (subset_insert _ _)
        (insert_subset ha (S.labels _ _ _ h)) (by omega)
      have f := hf ρ (mem_insert_self _ _) (fun hl => hp (hL hl))
      obtain ⟨u,U,hu,g⟩ := ih k (Nat.lt_succ_of_le hk) ht
        (mem_sdiff.mpr ⟨f.missing ha, fun hq => hp (hQ hq)⟩)
      exact ⟨u,U,hu,fun hx => g.missing (f.missing hx),
        fun e => (g.edges e).trans (f.edges e), fun v hx => g.marks v (f.marks v hx)⟩

/-- Part (c). A conflict can be protected at the same time as ρ.
The second induction call is made only after a strict decrease. -/
theorem avoid (h : S.ok n s P) (hr : ρ ∈ s.A \ P)
    (e : E) (he : s.uses e ρ) (hy : touches a b e y)
    (v : V) (hv : touches a b e v) : Disjoint (s.B v) s.A := by
  induction n using Nat.strong_induction_on generalizing s P with
  | h n ih =>
    cases n with
    | zero => exact (S.base s P h ρ (mem_sdiff.mp hr).1 e he hy).2 v hv
    | succ n =>
      -- Protect a conflict not in the loss set using at most D+1 colors.
      have push (t : Record V E) (ht : S.ok (n+1) t P) (hrt : ρ ∈ t.A \ P)
          (het : t.uses e ρ) (c : ℕ) (hc : c ∈ t.A) (hb : c ∈ t.B v)
          (L : Finset ℕ) (hL : L ⊆ P) (hn : c ∉ L)
          (red : ∀ Q : Finset ℕ, P ⊆ Q → Q ⊆ t.A → Q.card ≤ S.D + 1 →
            ∃ k u P', k ≤ n ∧ S.ok k u P' ∧ P' ⊆ P ∧
              ∀ i ∈ Q, i ∉ L → Fixed t u i) : False := by
        obtain ⟨ha,hp⟩ := mem_sdiff.mp hrt
        have hsize := S.size _ _ _ ht
        have h₁ := card_insert_le ρ P
        have h₂ := card_insert_le c (insert ρ P)
        obtain ⟨k,u,Q,hk,hu,hQ,hf⟩ := red (insert c (insert ρ P))
          ((subset_insert _ _).trans (subset_insert _ _))
          (insert_subset hc (insert_subset ha (S.labels _ _ _ ht))) (by omega)
        have f := hf ρ (mem_insert_of_mem (mem_insert_self _ _)) (fun hl => hp (hL hl))
        have g := hf c (mem_insert_self _ _) hn
        have hi := ih k (Nat.lt_succ_of_le hk) hu
          (mem_sdiff.mpr ⟨f.missing ha, fun hq => hp (hQ hq)⟩) ((f.edges e).mpr het)
        exact disjoint_left.mp hi (g.marks v hb) (g.missing hc)
      apply disjoint_left.mpr
      intro c hb hc
      obtain ⟨L,hL,_,red,prep⟩ := S.step n s P h
      by_cases hl : c ∈ L
      · -- The exceptional first label: expose a fresh conflict, then
        -- use a new reduction. No possible new loss contains this color.
        obtain ⟨t,i,ht,f,hi,hbi⟩ := prep ρ hr e he hy v hv c hl hb
        obtain ⟨L',hL',_,red',_⟩ := S.step n t P ht
        obtain ⟨ha,hp⟩ := mem_sdiff.mp hr
        obtain ⟨hai,hpi⟩ := mem_sdiff.mp hi
        exact push t ht (mem_sdiff.mpr ⟨f.missing ha,hp⟩) ((f.edges e).mpr he)
          i hai hbi L' hL' (fun hl' => hpi (hL' hl')) red'
      · exact push s h hr he c hc hb L hL hl red

end ReductionSystem

/-- Existence of individual reductions for the specified admissible path. -/
def PathInput (a b : E → V) (good : E → Prop) (φ : E → ℕ) (e₀ : E)
    (A : Finset ℕ) (B : V → Finset ℕ) (y : V) (P : Finset ℕ) : Prop :=
  ∃ (S : ReductionSystem a b good y) (n : ℕ), S.ok n ⟨φ,e₀,A,B⟩ P

theorem PathInput.finish {a b : E → V} {good : E → Prop} {φ : E → ℕ}
    {e₀ : E} {A : Finset ℕ} {B : V → Finset ℕ} {y : V} {P : Finset ℕ}
    (h : PathInput a b good φ e₀ A B y P) {ρ : ℕ} (hr : ρ ∈ A \ P) :
    ∃ e, e ≠ e₀ ∧ φ e = ρ ∧ (a e = y ∨ b e = y) ∧ good e ∧
      Disjoint (B (a e)) A ∧ Disjoint (B (b e)) A := by
  obtain ⟨S,n,ho⟩ := h
  obtain ⟨t,Q,ht,hf⟩ := S.terminal ho hr
  have hm := hf.missing (mem_sdiff.mp hr).1
  obtain ⟨e,he,hy⟩ := S.start _ _ ht ρ hm
  have h₁ := (hf.edges e).mp he
  have h₂ := S.avoid ho hr e h₁ hy
  exact ⟨e, h₁.1, h₁.2, hy, (S.base _ _ ht ρ hm e he hy).1,
    h₂ (a e) (Or.inl rfl), h₂ (b e) (Or.inr rfl)⟩

end CD

end

/-! ## Grow -/

/-!
# Growing the auxiliary tree (Section 4.2)

We start with the root and one unlabeled child. A stage records one actual
admissible path per vertex. A fresh vertex can be appended by either rule
(A1) or (A2), retaining all the previous paths. Maximality is obtained by
a finite search over possible vertex sets. A color of B at an endpoint
outside the tree can be used via (A2), which is the key to the containment on page 10.
-/
noncomputable section
open Finset
open scoped Classical

namespace CD

variable {V E : Type} {a b : E → V} {p μ : V → ℚ} {good : E → Prop} {r K : ℚ}

/-- Fixed coloring data at x. The edge set 'bundle v' is E(x,v).
The color of the first edge is missing at the root. -/
structure Seed (a b : E → V) (p μ : V → ℚ) (good : E → Prop) (r K : ℚ) where
  N : Finset V
  r_eq : r = (N.card : ℚ) - 2
  root : V
  first : V
  root_mem : root ∈ N
  distinct : first ≠ root
  φ : E → ℕ
  e₀ : E
  bundle : V → Finset E
  root_edge : e₀ ∈ bundle root
  bundle_size : ∀ v, ((bundle v).card : ℚ) = μ v
  A : Finset ℕ
  B : V → Finset ℕ
  missing : (A.card : ℚ) = K
  first_step : ∃ e ∈ bundle first, e ≠ e₀ ∧ φ e ∈ B root ∧ first ∈ N
  -- Every relevant color not missing at x appears on a colored edge at x.
  present : ∀ v, ∀ c ∈ B v, c ∉ A → ∃ z ∈ N, ∃ e ∈ bundle z, e ≠ e₀ ∧ φ e = c
  -- Properness of the coloring away from the uncolored edge.
  proper : ∀ e, e ≠ e₀ → ∀ f, f ≠ e₀ → φ e = φ f →
    (a e = a f ∨ a e = b f ∨ b e = a f ∨ b e = b f) → e = f
  loopless : ∀ e, a e ≠ b e
  sizes : ∀ e, good e → ∀ v, (a e = v ∨ b e = v) →
    ((B v).card : ℚ) = p v - μ v + if v = root then 1 else 0

namespace Seed

variable (d : Seed a b p μ good r K)

/-- The path visits Y, ends at y and has used the set of labels P. -/
inductive Trace : Finset V → V → Finset ℕ → Prop
  | root : Trace {d.root} d.root ∅
  | direct {Y y P z e} (prev : Trace Y y P) (fresh : z ∉ Y) (hz : z ∈ d.N)
      (he : e ∈ d.bundle z) (hne : e ≠ d.e₀) (hb : d.φ e ∈ d.B y) :
      Trace (insert z Y) z P
  | via {Y y P z e f w} (prev : Trace Y y P) (fresh : z ∉ Y) (hz : z ∈ d.N)
      (he : e ∈ d.bundle z) (hne : e ≠ d.e₀)
      (hf : f ≠ d.e₀) (hy : a f = y ∧ b f = w ∨ b f = y ∧ a f = w)
      (hgood : good f) (hcolor : d.φ f ∈ d.A \ P) (hb : d.φ e ∈ d.B w) :
      Trace (insert z Y) z (insert (d.φ f) P)

/-- Reduction certificates are needed on admissible paths only. -/
def Routes : Prop := ∀ Y y P, d.Trace Y y P →
  PathInput a b good d.φ d.e₀ d.A d.B y P

/-- A snapshot of the tree, retaining the path data at each vertex.
The two initially present vertices never carry labels. -/
structure Stage where
  T : Finset V
  inside : T ⊆ d.N
  root_mem : d.root ∈ T
  first_mem : d.first ∈ T
  tagged : Finset V
  tag_mem : tagged ⊆ (T.erase d.root).erase d.first
  label : V → ℕ
  tag_color : tagged.image label ⊆ d.A
  Y : V → Finset V
  P : V → Finset ℕ
  visited : ∀ y ∈ T, Y y ⊆ T
  used : ∀ y ∈ T, P y ⊆ tagged.image label
  trace : ∀ y ∈ T, d.Trace (Y y) y (P y)

def initial : d.Stage := by
  let T : Finset V := {d.first, d.root}
  refine ⟨T, ?_, by simp [T], by simp [T], ∅, by simp, fun _ => 0, by simp,
    fun y => if y = d.first then T else {d.root}, fun _ => ∅, ?_, by simp, ?_⟩
  · obtain ⟨_, _, _, _, hf⟩ := d.first_step
    exact insert_subset hf (singleton_subset_iff.mpr d.root_mem)
  · intro y _
    dsimp only
    split
    · exact Subset.rfl
    · simp [T]
  · intro y hy
    obtain ⟨e, he, hne, hb, hf⟩ := d.first_step
    dsimp only
    rcases mem_insert.mp hy with hy | hy
    · subst y
      rw [if_pos rfl]
      exact Trace.direct (Trace.root (d := d)) (by simpa using d.distinct) hf he hne hb
    · have eq := mem_singleton.mp hy
      subst y
      rw [if_neg d.distinct.symm]
      exact Trace.root (d := d)

namespace Stage

variable {d} (s : d.Stage)

/-- Add one leaf, keeping the chosen paths at all old vertices. -/
def grow {y z : V} (hy : y ∈ s.T) (hz : z ∈ d.N) (_fresh : z ∉ s.T)
    (Q : Finset ℕ) (trace : d.Trace (insert z (s.Y y)) z Q)
    (U : Finset V) (l : V → ℕ)
    (hU : U ⊆ ((insert z s.T).erase d.root).erase d.first)
    (hl : U.image l ⊆ d.A) (old : s.tagged.image s.label ⊆ U.image l)
    (new : Q ⊆ U.image l) : d.Stage := by
  refine ⟨insert z s.T, insert_subset hz s.inside, mem_insert_of_mem s.root_mem,
    mem_insert_of_mem s.first_mem, U, hU, l, hl,
    Function.update s.Y z (insert z (s.Y y)), Function.update s.P z Q, ?_, ?_, ?_⟩
  · intro v hv
    by_cases h : v = z
    · subst v
      rw [Function.update_self]
      exact insert_subset_insert _ (s.visited y hy)
    · rw [Function.update_of_ne h]
      exact (s.visited v ((mem_insert.mp hv).resolve_left h)).trans (subset_insert _ _)
  · intro v hv
    by_cases h : v = z
    · subst v
      rw [Function.update_self]
      exact new
    · rw [Function.update_of_ne h]
      exact (s.used v ((mem_insert.mp hv).resolve_left h)).trans old
  · intro v hv
    by_cases h : v = z
    · subst v
      simpa using trace
    · rw [Function.update_of_ne h, Function.update_of_ne h]
      exact s.trace v ((mem_insert.mp hv).resolve_left h)

private theorem old_tags (z : V) :
    s.tagged ⊆ ((insert z s.T).erase d.root).erase d.first := by
  intro v hv
  obtain ⟨hf, hv'⟩ := mem_erase.mp (s.tag_mem hv)
  obtain ⟨hr, hin⟩ := mem_erase.mp hv'
  exact mem_erase.mpr ⟨hf, mem_erase.mpr ⟨hr, mem_insert_of_mem hin⟩⟩

def addDirect {y z : V} {e : E} (hy : y ∈ s.T) (hz : z ∈ d.N) (fresh : z ∉ s.T)
    (he : e ∈ d.bundle z) (hne : e ≠ d.e₀) (hb : d.φ e ∈ d.B y) : d.Stage :=
  s.grow hy hz fresh (s.P y)
    (.direct (s.trace y hy) (fun h => fresh (s.visited y hy h)) hz he hne hb)
    s.tagged s.label (s.old_tags z) s.tag_color Subset.rfl (s.used y hy)

def addVia {y z w : V} {e f : E} (hy : y ∈ s.T) (hz : z ∈ d.N) (fresh : z ∉ s.T)
    (he : e ∈ d.bundle z) (hne : e ≠ d.e₀) (hf : f ≠ d.e₀)
    (hyf : a f = y ∧ b f = w ∨ b f = y ∧ a f = w)
    (hgood : good f) (hc : d.φ f ∈ d.A \ s.P y) (hb : d.φ e ∈ d.B w) : d.Stage := by
  let l := Function.update s.label z (d.φ f)
  have ht : z ∉ s.tagged := by
    intro h
    exact fresh (mem_erase.mp (mem_erase.mp (s.tag_mem h)).2).2
  have hi : (insert z s.tagged).image l = insert (d.φ f) (s.tagged.image s.label) := by
    rw [image_insert]
    have eq : s.tagged.image l = s.tagged.image s.label := by
      apply image_congr
      intro v hv
      exact Function.update_of_ne (show v ≠ z from fun h => ht (h ▸ hv)) _ _
    rw [eq]
    simp [l]
  refine s.grow hy hz fresh (insert (d.φ f) (s.P y))
    (.via (s.trace y hy) (fun h => fresh (s.visited y hy h)) hz he hne hf hyf hgood hc hb)
    (insert z s.tagged) l ?_ ?_ ?_ ?_
  · refine insert_subset ?_ (s.old_tags z)
    exact mem_erase.mpr ⟨fun h => fresh (h.symm ▸ s.first_mem),
      mem_erase.mpr ⟨fun h => fresh (h.symm ▸ s.root_mem), mem_insert_self _ _⟩⟩
  · rw [hi]
    exact insert_subset (mem_sdiff.mp hc).1 s.tag_color
  · rw [hi]
    exact subset_insert _ _
  · rw [hi]
    exact insert_subset_insert _ (s.used y hy)

end Stage

/-- Only stages obtained by a sequence of actual leaf additions are used. -/
inductive Built : d.Stage → Prop
  | start : Built d.initial
  | direct {s : d.Stage} (prev : Built s) {y z : V} {e : E}
      (hy : y ∈ s.T) (hz : z ∈ d.N) (fresh : z ∉ s.T)
      (he : e ∈ d.bundle z) (hne : e ≠ d.e₀) (hb : d.φ e ∈ d.B y) :
      Built (s.addDirect hy hz fresh he hne hb)
  | via {s : d.Stage} (prev : Built s) {y z w : V} {e f : E}
      (hy : y ∈ s.T) (hz : z ∈ d.N) (fresh : z ∉ s.T)
      (he : e ∈ d.bundle z) (hne : e ≠ d.e₀) (hf : f ≠ d.e₀)
      (hyf : a f = y ∧ b f = w ∨ b f = y ∧ a f = w)
      (hgood : good f) (hc : d.φ f ∈ d.A \ s.P y) (hb : d.φ e ∈ d.B w) :
      Built (s.addVia hy hz fresh he hne hf hyf hgood hc hb)

def Maximal (s : d.Stage) : Prop :=
  d.Built s ∧ ∀ u : d.Stage, d.Built u → u.T.card ≤ s.T.card

theorem exists_maximal [Fintype V] : ∃ s, d.Maximal s := by
  let F := (univ : Finset (Finset V)).filter (fun T => ∃ s : d.Stage, d.Built s ∧ s.T = T)
  have hF : F.Nonempty :=
    ⟨d.initial.T, mem_filter.mpr ⟨mem_univ _, d.initial, .start, rfl⟩⟩
  obtain ⟨T, hT, hm⟩ := exists_max_image F card hF
  obtain ⟨s, hs, rfl⟩ := (mem_filter.mp hT).2
  exact ⟨s, hs, fun u hu => hm _ (mem_filter.mpr ⟨mem_univ _, u, hu, rfl⟩)⟩

namespace Stage

variable {d} [Fintype E] (s : d.Stage)

/-- Matching of edges of the specified color hitting the tree. -/
def J (ρ : ℕ) : Finset E :=
  univ.filter (fun e => e ≠ d.e₀ ∧ d.φ e = ρ ∧ (a e ∈ s.T ∨ b e ∈ s.T))

variable {ρ : ℕ} {e f : E} {v y : V}

theorem mem_J :
    e ∈ s.J ρ ↔ e ≠ d.e₀ ∧ d.φ e = ρ ∧ (a e ∈ s.T ∨ b e ∈ s.T) := by
  simp [J]

theorem matching (ρ : ℕ) :
    Set.InjOn a ↑(s.J ρ) ∧ Set.InjOn b ↑(s.J ρ) ∧
    Disjoint ((s.J ρ).image a) ((s.J ρ).image b) := by
  have aux : ∀ e ∈ s.J ρ, ∀ f ∈ s.J ρ,
      (a e = a f ∨ a e = b f ∨ b e = a f ∨ b e = b f) → e = f := by
    intro e he f hf
    obtain ⟨he₀, heρ, _⟩ := s.mem_J.mp he
    obtain ⟨hf₀, hfρ, _⟩ := s.mem_J.mp hf
    exact d.proper e he₀ f hf₀ (heρ.trans hfρ.symm)
  refine ⟨fun e he f hf h => aux e he f hf (.inl h),
    fun e he f hf h => aux e he f hf (.inr (.inr (.inr h))), ?_⟩
  apply disjoint_left.mpr
  intro u hu hv
  obtain ⟨e, he, rfl⟩ := mem_image.mp hu
  obtain ⟨f, hf, heq⟩ := mem_image.mp hv
  have hef := aux e he f hf (.inr (.inl heq.symm))
  subst f
  exact d.loopless e heq.symm

omit [Fintype E] in
theorem spare_at (hρ : ρ ∈ d.A \ s.tagged.image s.label) (hy : y ∈ s.T) :
    ρ ∈ d.A \ s.P y := by
  obtain ⟨ha, hn⟩ := mem_sdiff.mp hρ
  exact mem_sdiff.mpr ⟨ha, fun h => hn (s.used y hy h)⟩

theorem cover (hd : d.Routes) (hρ : ρ ∈ d.A \ s.tagged.image s.label) :
    s.T ⊆ endsOf a b (s.J ρ) := by
  intro y hy
  obtain ⟨f, hf, hc, hfy, _⟩ :=
    (hd _ _ _ (s.trace y hy)).finish (s.spare_at hρ hy)
  rcases hfy with hyf | hyf
  · have hj := s.mem_J.mpr ⟨hf, hc, Or.inl (hyf.symm ▸ hy)⟩
    exact mem_union.mpr (.inl (mem_image.mpr ⟨f, hj, hyf⟩))
  · have hj := s.mem_J.mpr ⟨hf, hc, Or.inr (hyf.symm ▸ hy)⟩
    exact mem_union.mpr (.inr (mem_image.mpr ⟨f, hj, hyf⟩))

/-- The edge supplied by the reduction argument equals the original edge
of that color at y by properness of the fixed coloring. -/
theorem local_info (hd : d.Routes) (hρ : ρ ∈ d.A \ s.tagged.image s.label)
    (he : e ∈ s.J ρ) :
    good e ∧ Disjoint (d.B (a e)) d.A ∧ Disjoint (d.B (b e)) d.A := by
  obtain ⟨he₀, heρ, hit⟩ := s.mem_J.mp he
  rcases hit with h | h
  · obtain ⟨f, hf, hfρ, hfy, hinfo⟩ :=
      (hd _ _ _ (s.trace _ h)).finish (s.spare_at hρ h)
    have eq := d.proper f hf e he₀ (hfρ.trans heρ.symm) (by
      rcases hfy with h₁ | h₁
      · exact .inl h₁
      · exact .inr (.inr (.inl h₁)))
    exact eq ▸ hinfo
  · obtain ⟨f, hf, hfρ, hfy, hinfo⟩ :=
      (hd _ _ _ (s.trace _ h)).finish (s.spare_at hρ h)
    have eq := d.proper f hf e he₀ (hfρ.trans heρ.symm) (by
      rcases hfy with h₁ | h₁
      · exact .inr (.inl h₁)
      · exact .inr (.inr (.inr h₁)))
    exact eq ▸ hinfo

theorem ends_mem (hv : v ∈ endsOf a b (s.J ρ)) :
    ∃ e ∈ s.J ρ, a e = v ∨ b e = v := by
  rcases mem_union.mp hv with h | h
  · obtain ⟨e, he, hv'⟩ := mem_image.mp h
    exact ⟨e, he, .inl hv'⟩
  · obtain ⟨e, he, hv'⟩ := mem_image.mp h
    exact ⟨e, he, .inr hv'⟩

/-- A color from B at a matched endpoint cannot occur at a fresh vertex.
If that endpoint is already in the tree, use (A1). Otherwise take the
opposite endpoint as parent and use (A2) with the matching color. -/
theorem contains (hd : d.Routes) (hm : d.Maximal s)
    (hρ : ρ ∈ d.A \ s.tagged.image s.label) :
    (endsOf a b (s.J ρ)).biUnion d.B ⊆ (((s.T.biUnion d.bundle).erase d.e₀).image d.φ) := by
  intro c hc
  obtain ⟨v, hv, hb⟩ := mem_biUnion.mp hc
  obtain ⟨f, hf, hfv⟩ := s.ends_mem hv
  obtain ⟨hg, ha, hᵦ⟩ := s.local_info hd hρ hf
  have hsep : Disjoint (d.B v) d.A := hfv.elim (fun h => h ▸ ha) (fun h => h ▸ hᵦ)
  obtain ⟨z, hz, e, he, he₀, hce⟩ := d.present v c hb (disjoint_left.mp hsep hb)
  have hin : z ∈ s.T := by
    by_contra fresh
    have impossible : ∀ u : d.Stage, d.Built u → u.T = insert z s.T → False := by
      intro u hu heq
      have hle := hm.2 u hu
      rw [heq, card_insert_of_not_mem fresh] at hle
      omega
    have heb : d.φ e ∈ d.B v := hce.symm ▸ hb
    by_cases hvT : v ∈ s.T
    · exact impossible _ (.direct hm.1 hvT hz fresh he he₀ heb) rfl
    obtain ⟨hf₀, hfρ, hit⟩ := s.mem_J.mp hf
    have hparent : ∃ y ∈ s.T, a f = y ∧ b f = v ∨ b f = y ∧ a f = v := by
      rcases hfv with h | h
      · exact ⟨b f, hit.resolve_left (fun hm' => hvT (h ▸ hm')), .inr ⟨rfl, h⟩⟩
      · exact ⟨a f, hit.resolve_right (fun hm' => hvT (h ▸ hm')), .inl ⟨rfl, h⟩⟩
    obtain ⟨y, hy, hyf⟩ := hparent
    have hlabel : d.φ f ∈ d.A \ s.P y := hfρ.symm ▸ s.spare_at hρ hy
    exact impossible _ (.via hm.1 hy hz fresh he he₀ hf₀ hyf hg hlabel heb) rfl
  exact mem_image.mpr ⟨e, mem_erase.mpr ⟨he₀, mem_biUnion.mpr ⟨z, hin, he⟩⟩, hce⟩

/-- Bundle the conclusions for the independent counting argument. -/
def toTree (hd : d.Routes) (hm : d.Maximal s) : CountTree a b p μ good r K where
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
  contains := fun _ hρ => s.contains hd hm hρ

end Stage

variable [Fintype V] [Fintype E]

/-- Select one maximum stage. The chart input is needed only here. -/
def finalTree (hd : d.Routes) : CountTree a b p μ good r K :=
  (Classical.choose d.exists_maximal).toTree hd (Classical.choose_spec d.exists_maximal)

def Charts (hd : d.Routes) : Prop :=
  ∀ ρ ∈ d.A \ (d.finalTree hd).tagged.image (d.finalTree hd).label,
    Nonempty (SwitchChart (d.finalTree hd) ρ)

end Seed

variable [Fintype V] [Fintype E]

/-- Inputs before growing the tree. Neither the containment on page 10
nor the separation of the B sets is assumed. -/
def GrowData (a b : E → V) (p μ : V → ℚ) (good : E → Prop) (r K : ℚ) : Prop :=
  ∃ d : Seed a b p μ good r K, ∃ hd : d.Routes, d.Charts hd

theorem GrowData.toSwitchData (h : GrowData a b p μ good r K) :
    SwitchData a b p μ good r K := by
  obtain ⟨d, hd, hchart⟩ := h
  exact ⟨d.finalTree hd, hchart⟩

end CD

end

/-! ## Graph -/

/-! Incidence identities for finite loopless multigraphs.
The edge type retains the identities of parallel edges. The order of an
edge's two ends only serves to write the two incidence sums. -/

noncomputable section
open Finset
open scoped Classical

namespace CD
namespace Graph

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)

/-- Number of edges in one of the two possible orientations. -/
def dir (A B : E → V) (u v : V) : ℚ :=
  ((univ.filter fun e => A e = u ∧ B e = v).card : ℚ)

/-- Multiplicity, with both orientations counted. -/
def mu (u v : V) : ℚ := dir G.a G.b u v + dir G.b G.a u v

def d (x : V) : ℚ := ∑ y, G.mu x y

def r (x : V) : ℚ := ((univ.filter fun v => 0 < G.mu x v).card : ℚ) - 2

omit [Fintype V] in
theorem mu_symm (u v : V) : G.mu u v = G.mu v u := by
  unfold mu dir
  rw [add_comm]
  congr 3 <;> ext e <;> simp [and_comm]

omit [Fintype V] in
theorem mu_self (u : V) : G.mu u u = 0 := by
  have h : ∀ e, ¬ (G.a e = u ∧ G.b e = u) :=
    fun e he => G.loopless e (he.1.trans he.2.symm)
  have h' : ∀ e, ¬ (G.b e = u ∧ G.a e = u) := fun e he => h e he.symm
  simp [mu, dir, h, h']

omit [Fintype V] in
theorem mu_nonneg (u v : V) : 0 ≤ G.mu u v := by
  unfold mu dir
  positivity

omit [Fintype V] in
theorem mu_one {u v : V} (h : 0 < G.mu u v) : 1 ≤ G.mu u v := by
  unfold mu dir at *
  rw [← Nat.cast_add] at *
  exact Nat.one_le_cast.mpr (Nat.cast_pos.mp h)

omit [Fintype V] in
theorem pos_a (e : E) : 0 < G.mu (G.a e) (G.b e) := by
  unfold mu dir
  exact add_pos_of_pos_of_nonneg
    (Nat.cast_pos.mpr (card_pos.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, rfl, rfl⟩⟩))
    (Nat.cast_nonneg _)

theorem d_nonneg (x : V) : 0 ≤ G.d x :=
  sum_nonneg fun y _ => G.mu_nonneg x y

private theorem dir_sum (A B : E → V) (f g : V → ℚ) :
    (∑ e, f (A e) * g (B e)) = ∑ u, f u * ∑ v, dir A B u v * g v := by
  have aux (u : V) : (∑ v, dir A B u v * g v) =
      ∑ e, if A e = u then g (B e) else 0 := by
    calc
      _ = ∑ v, ∑ e, if A e = u ∧ B e = v then g v else 0 := by
        refine sum_congr rfl fun v _ => ?_
        rw [← sum_filter]
        simp [dir, nsmul_eq_mul]
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun e _ => ?_
        by_cases h : A e = u <;> simp [h]
  simp_rw [aux, mul_sum, mul_ite, mul_zero]
  rw [sum_comm (s := (univ : Finset V))]
  simp

/-- Double-count weighted sums over the two ends of each edge. -/
theorem edge_sum (f g : V → ℚ) :
    (∑ e, (f (G.a e) * g (G.b e) + f (G.b e) * g (G.a e))) =
      ∑ u, f u * ∑ v, G.mu u v * g v := by
  rw [sum_add_distrib, dir_sum, dir_sum]
  simp only [mu, add_mul, sum_add_distrib, mul_add]

theorem degree_sum : (∑ v, G.d v) = 2 * (Fintype.card E : ℚ) := by
  have h := G.edge_sum (fun _ => 1) (fun _ => 1)
  simpa [d, nsmul_eq_mul, mul_comm, one_add_one_eq_two] using h.symm

omit [Fintype V] in
private theorem mu_indicator (x y : V) :
    (if 0 < G.mu x y then (1 : ℚ) else 0) ≤ G.mu x y := by
  split
  · exact G.mu_one (by assumption)
  · exact G.mu_nonneg x y

private theorem r_eq (x : V) :
    G.r x = (∑ y, if 0 < G.mu x y then (1 : ℚ) else 0) - 2 := by
  simp [r, ← sum_filter]

theorem r_bound (x : V) : G.r x ≤ G.d x - 2 := by
  rw [G.r_eq]
  exact sub_le_sub (sum_le_sum fun y _ => G.mu_indicator x y) le_rfl

/-- The neighbor inequality on page 6, also valid when one or both ends do not neighbor x. -/
theorem pair_bound (x : V) {u v : V} (hne : u ≠ v) :
    G.r x ≤ G.d x - G.mu x u - G.mu x v := by
  have h (y : V) : (if 0 < G.mu x y then (1 : ℚ) else 0) ≤
      G.mu x y - (if u = y then G.mu x u - 1 else 0) -
        (if v = y then G.mu x v - 1 else 0) := by
    by_cases hu : u = y
    · subst y
      simp only [if_pos rfl, if_true, if_neg hne.symm]
      split <;> linarith
    by_cases hv : v = y
    · subst y
      simp only [if_pos rfl, if_true, if_neg hne]
      split <;> linarith
    simpa [hu, hv] using G.mu_indicator x y
  have hall := sum_le_sum (s := univ) fun y _ => h y
  simp only [sum_sub_distrib, Fintype.sum_ite_eq] at hall
  rw [G.r_eq]
  unfold d
  linarith

end Graph
end CD

end

/-! ## Critical -/

/-! Edge deletion, missing colors and the adjacent degree bound on page 2.
A function coloring a deleted graph is given on the entire edge type.
The value on the deleted edge is ignored throughout. -/
noncomputable section
open Finset
open scoped Classical

namespace CD.Graph

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)

def inc (x : V) : Finset E := univ.filter fun e => G.a e = x ∨ G.b e = x

def Coloring {Δ : ℕ} (s : Finset E) (c : E → Fin Δ) : Prop :=
  ∀ x, ∀ e ∈ G.inc x ∩ s, ∀ f ∈ G.inc x ∩ s, c e = c f → e = f

/-- A positive degree at every vertex rules out isolated vertices.
Uncolorability and colorability after deleting any one edge give the
usual criticality condition, with maximum degree exactly Δ. -/
structure Critical (Δ : ℕ) : Prop where
  pos : ∀ x, 0 < G.d x
  max : ∀ x, G.d x ≤ (Δ : ℚ)
  attained : ∃ x, G.d x = (Δ : ℚ)
  uncolorable : ∀ c : E → Fin Δ, ¬ G.Coloring univ c
  deleted : ∀ e : E, ∃ c : E → Fin Δ, G.Coloring (univ.erase e) c

def miss {Δ : ℕ} (e : E) (c : E → Fin Δ) (x : V) : Finset (Fin Δ) :=
  univ \ ((G.inc x).erase e).image c

omit [Fintype V] in
theorem mem_inc {e : E} {x : V} : e ∈ G.inc x ↔ G.a e = x ∨ G.b e = x := by
  simp [inc]

omit [Fintype V] in
theorem mem_miss {Δ : ℕ} {e : E} {c : E → Fin Δ} {x : V} {α : Fin Δ} :
    α ∈ G.miss e c x ↔ ∀ f ∈ G.inc x, f ≠ e → c f ≠ α := by
  simp [miss, and_imp]
  exact ⟨fun h f hf hn => h f hn hf, fun h f hn hf => h f hf hn⟩

theorem d_eq (x : V) : G.d x = ((G.inc x).card : ℚ) := by
  have h := G.edge_sum (fun u => if u = x then 1 else 0) (fun _ => 1)
  simp only [mul_one, ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq'] at h
  unfold d
  rw [← h, inc, ← sum_boole]
  refine sum_congr rfl fun e _ => ?_
  have ne := G.loopless e
  by_cases ha : G.a e = x
  · have hb : G.b e ≠ x := fun hb => ne (ha.trans hb.symm)
    simp [ha, hb]
  · simp [ha]

theorem mu_eq {x y : V} (hne : x ≠ y) :
    G.mu x y = ((G.inc x ∩ G.inc y).card : ℚ) := by
  have h := G.edge_sum (fun u => if u = x then 1 else 0) (fun v => if v = y then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq', ite_mul, one_mul, zero_mul] at h
  have he : G.inc x ∩ G.inc y = univ.filter fun e =>
      (G.a e = x ∨ G.b e = x) ∧ (G.a e = y ∨ G.b e = y) := by
    ext e
    simp [G.mem_inc]
  rw [← h, he, ← sum_boole]
  refine sum_congr rfl fun e _ => ?_
  by_cases ha : G.a e = x
  · have hb : G.b e ≠ x := fun hb => G.loopless e (ha.trans hb.symm)
    simp [ha, hb, hne]
  by_cases hb : G.b e = x
  · simp [ha, hb, hne]
  simp [ha, hb]

theorem miss_card {Δ : ℕ} {e : E} {c : E → Fin Δ} (hc : G.Coloring (univ.erase e) c)
    (x : V) : ((G.miss e c x).card : ℚ) = (Δ : ℚ) - G.d x + (if e ∈ G.inc x then 1 else 0) := by
  have hsub (f : E) (hf : f ∈ (G.inc x).erase e) : f ∈ G.inc x ∩ univ.erase e := by
    simp only [mem_inter, mem_erase, mem_univ, and_true]
    exact (mem_erase.mp hf).symm
  have hinj : Set.InjOn c ↑((G.inc x).erase e) :=
    fun f hf g hg heq => hc x f (hsub f hf) g (hsub g hg) heq
  have hs := card_sdiff_add_card_eq_card (subset_univ (((G.inc x).erase e).image c))
  rw [card_image_of_injOn hinj, card_univ, Fintype.card_fin] at hs
  change (G.miss e c x).card + ((G.inc x).erase e).card = Δ at hs
  rw [G.d_eq]
  by_cases he : e ∈ G.inc x
  · rw [if_pos he]
    have h1 : (G.miss e c x).card + (G.inc x).card = Δ + 1 := by
      have h2 := card_erase_add_one he
      omega
    have hq := congrArg (fun n : ℕ => (n : ℚ)) h1
    push_cast at hq
    linarith
  · rw [if_neg he]
    have heq : (G.inc x).erase e = G.inc x := by
      ext f
      by_cases hf : f = e <;> simp [hf, he]
    rw [heq] at hs
    have hq := congrArg (fun n : ℕ => (n : ℚ)) hs
    push_cast at hq
    linarith

/-- The two ends of the uncolored edge have disjoint sets of missing colors.
Otherwise a color missing at both ends extends the partial coloring. -/
theorem ends_disjoint {Δ : ℕ} (hc : G.Critical Δ) {x y : V} (hne : x ≠ y)
    {e : E} (hx : e ∈ G.inc x) (hy : e ∈ G.inc y)
    {c : E → Fin Δ} (hp : G.Coloring (univ.erase e) c) :
    Disjoint (G.miss e c x) (G.miss e c y) := by
  rw [Finset.disjoint_left]
  intro α hα hβ
  have hz (z : V) (he : e ∈ G.inc z) : α ∈ G.miss e c z := by
    have h : z = x ∨ z = y := by
      rw [G.mem_inc] at hx hy he
      rcases hx with hx|hx <;> rcases hy with hy|hy <;> rcases he with he|he
        <;> first | exact Or.inl (he.symm.trans hx) | exact Or.inr (he.symm.trans hy)
                  | exact (hne (hx.symm.trans hy)).elim
    rcases h with rfl|rfl
    · exact hα
    · exact hβ
  apply hc.uncolorable (fun f => if f = e then α else c f)
  intro z f hf g hg heq
  simp only [mem_inter, mem_univ, and_true] at hf hg
  by_cases hfe : f = e
  · subst f
    by_cases hge : g = e
    · exact hge.symm
    simp only [if_pos rfl, if_neg hge] at heq
    exact (G.mem_miss.mp (hz z hf) g hg hge heq.symm).elim
  by_cases hge : g = e
  · subst g
    simp only [if_pos rfl, if_neg hfe] at heq
    exact (G.mem_miss.mp (hz z hg) f hf hfe heq).elim
  simp only [if_neg hfe, if_neg hge] at heq
  exact hp z f (mem_inter.mpr ⟨hf, mem_erase.mpr ⟨hfe, mem_univ _⟩⟩)
    g (mem_inter.mpr ⟨hg, mem_erase.mpr ⟨hge, mem_univ _⟩⟩) heq

/-- Every color is used by an edge at x or y distinct from e.
The number of such edges is d(x) + d(y) - μ(xy) - 1. -/
theorem critical_pair {Δ : ℕ} (hc : G.Critical Δ) (x y : V) (h : 0 < G.mu x y) :
    (Δ : ℚ) + 1 + G.mu x y ≤ G.d x + G.d y := by
  have hne : x ≠ y := by
    intro hxy
    rw [hxy, G.mu_self] at h
    exact lt_irrefl _ h
  rw [G.mu_eq hne] at h
  obtain ⟨e, he⟩ := card_pos.mp (Nat.cast_pos.mp h)
  obtain ⟨hx, hy⟩ := mem_inter.mp he
  obtain ⟨c, hp⟩ := hc.deleted e
  have hd := G.ends_disjoint hc hne hx hy hp
  have hs : univ ⊆ (((G.inc x ∪ G.inc y).erase e).image c) := by
    intro α _
    by_contra hα
    have hmiss (z : V) (hz : G.inc z ⊆ G.inc x ∪ G.inc y) : α ∈ G.miss e c z := by
      apply G.mem_miss.mpr
      intro f hf hfe hcol
      exact hα (mem_image.mpr ⟨f, mem_erase.mpr ⟨hfe, hz hf⟩, hcol⟩)
    exact Finset.disjoint_left.mp hd (hmiss x subset_union_left) (hmiss y subset_union_right)
  have hc' := (card_le_card hs).trans card_image_le
  rw [card_univ, Fintype.card_fin] at hc'
  have hb := card_erase_add_one (mem_union.mpr (Or.inl hx) : e ∈ G.inc x ∪ G.inc y)
  have ht := card_union_add_card_inter (G.inc x) (G.inc y)
  have hh : Δ + 1 + (G.inc x ∩ G.inc y).card ≤ (G.inc x).card + (G.inc y).card := by
    omega
  rw [G.d_eq, G.d_eq, G.mu_eq hne]
  exact_mod_cast hh

end CD.Graph

end

/-! ## Assignment -/

/-! Neighbor counts and the strict inequality defining E_x. The degree conditions for
the high ends are imposed separately when choosing edges. -/

noncomputable section
open Finset
open scoped Classical

namespace CD.Graph

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)

/-- Number of incident edges, counting multiplicities, to vertices of degree below t. -/
def mass (t : ℚ) (v : V) : ℚ :=
  ∑ x ∈ univ.filter (fun x => G.d x < t), G.mu v x

def p (H : ℚ) (v : V) : ℚ := 3*H-1-G.d v + G.mass H v

def ell (H : ℚ) (v : V) : ℚ := 3*H-1-G.d v + G.mass (2*H) v

def Eligible (H : ℚ) (x : V) (e : E) : Prop :=
  G.p H (G.a e) + G.p H (G.b e) < 2*(G.mu x (G.a e) + G.mu x (G.b e))

theorem mass_le (t : ℚ) (v : V) : G.mass t v ≤ G.d v :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => G.mu_nonneg v x

theorem mass_nonneg (t : ℚ) (v : V) : 0 ≤ G.mass t v :=
  sum_nonneg fun x _ => G.mu_nonneg v x

theorem two_le_mass {t : ℚ} {x y : V} (hx : G.d x < t) (hy : G.d y < t)
    (hxy : x ≠ y) (v : V) : G.mu x v + G.mu y v ≤ G.mass t v := by
  have hs : ({x,y} : Finset V) ⊆ univ.filter (fun z => G.d z < t) := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact mem_filter.mpr ⟨mem_univ _, hx⟩
    · exact mem_filter.mpr ⟨mem_univ _, hy⟩
  have h := sum_le_sum_of_subset_of_nonneg (f := G.mu v) hs
    (fun z _ _ => G.mu_nonneg v z)
  rw [G.mu_symm x v, G.mu_symm y v]
  simpa [mass, hxy] using h

/-- No one edge can transfer its shares to two different small vertices. -/
theorem unique {H : ℚ} (hd : ∀ v, G.d v ≤ 3*H-1) {x y : V} {e : E}
    (hx : G.d x < H) (hy : G.d y < H)
    (ex : G.Eligible H x e) (ey : G.Eligible H y e) : x = y := by
  by_contra hxy
  unfold Eligible p at ex ey
  linarith only [ex, ey, hd (G.a e), hd (G.b e),
    G.two_le_mass hx hy hxy (G.a e), G.two_le_mass hx hy hxy (G.b e)]

/-- A positive degree and the critical pair inequality on page 2 force
two distinct neighbors, even in the presence of parallel edges. -/
theorem r_nonneg {H : ℚ} (hd : ∀ v, G.d v ≤ 3*H-1)
    (hp : ∀ x y, 0 < G.mu x y → 3*H + G.mu x y ≤ G.d x + G.d y)
    (x : V) (hx : 0 < G.d x) : 0 ≤ G.r x := by
  have he : ∃ y, 0 < G.mu x y := by
    by_contra h
    apply (not_le_of_gt hx)
    exact sum_nonpos fun y _ => le_of_not_gt (fun hy => h ⟨y,hy⟩)
  obtain ⟨y,hy⟩ := he
  have he' : ∃ z, z ≠ y ∧ 0 < G.mu x z := by
    by_contra h
    have hsum : G.d x = G.mu x y := by
      unfold d
      exact sum_eq_single_of_mem y (mem_univ y)
        (fun z _ hzy => le_antisymm (le_of_not_gt (fun hz => h ⟨z,hzy,hz⟩))
          (G.mu_nonneg x z))
    linarith only [hsum, hp x y hy, hd y]
  obtain ⟨z,hzy,hz⟩ := he'
  unfold r
  apply sub_nonneg.mpr
  have hcard : 2 ≤ (univ.filter fun v => 0 < G.mu x v).card :=
    one_lt_card.mpr ⟨z, mem_filter.mpr ⟨mem_univ _, hz⟩, y,
      mem_filter.mpr ⟨mem_univ _, hy⟩, hzy⟩
  exact_mod_cast hcard

end CD.Graph

end

/-! ## LocalDefs -/

/-! Local input for Lemma 2.3. The three coloring properties below concern
colorings of the same edge-deleted graph, including colorings obtained after
a change. LocalWitness itself just asks for criticality and a coloring. -/

noncomputable section
open Finset
open scoped Classical

namespace CD.Graph

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)

/-- The two endpoints are high and satisfy Lemma 2.3(b). -/
def Good (H : ℚ) (x : V) (e : E) : Prop :=
  2*H ≤ G.d (G.a e) ∧ 2*H ≤ G.d (G.b e) ∧
  G.ell H (G.a e) ≤ G.d x - 1 ∧ G.ell H (G.b e) ≤ G.d x - 1 ∧
  G.ell H (G.a e) + G.ell H (G.b e) ≤
    G.d x - 2 + G.mu x (G.a e) + G.mu x (G.b e)

/-- Standard local coloring inputs, with the edge `i = xy` left uncolored. -/
structure ColorFacts (Δ : ℕ) (x y : V) (i : E) : Prop where
  /-- Elementarity of the two-edge fan. -/
  fan : ∀ (c : E → Fin Δ), G.Coloring (univ.erase i) c →
    ∀ (z : V) (e : E), x ≠ z → y ≠ z → e ≠ i → e ∈ G.inc y → e ∈ G.inc z →
    c e ∈ G.miss i c x →
    Disjoint (G.miss i c x) (G.miss i c y) ∧
    Disjoint (G.miss i c x) (G.miss i c z) ∧
    Disjoint (G.miss i c y) (G.miss i c z)
  /-- Endpoint consequence of the four-vertex Kierstead path estimate. -/
  kier : ∀ (c : E → Fin Δ), G.Coloring (univ.erase i) c →
    ∀ (z t : V) (e f : E), x ≠ z → y ≠ z → x ≠ t → y ≠ t → z ≠ t →
    e ≠ i → e ∈ G.inc y → e ∈ G.inc z → f ≠ i → f ∈ G.inc z → f ∈ G.inc t →
    c e ∈ G.miss i c x → c f ∈ G.miss i c x ∪ G.miss i c y →
    (Δ : ℚ) + 1 ≤ G.d x + G.d t
  /-- Exchange two colors on a chain at an endpoint t distinct from x,y.
  The chain connecting x to y is left unchanged at x,y. -/
  exchange : ∀ (c : E → Fin Δ), G.Coloring (univ.erase i) c →
    ∀ (t : V) (a b : Fin Δ), x ≠ t → y ≠ t →
    a ∈ G.miss i c x → b ∈ G.miss i c y → a ∈ G.miss i c t →
    ∃ c' : E → Fin Δ, G.Coloring (univ.erase i) c' ∧
      (∀ f ∈ G.inc x ∪ G.inc y, c' f = c f) ∧ b ∈ G.miss i c' t ∧
      (∀ f, c' f = c f ∨ (c f = a ∧ c' f = b) ∨ (c f = b ∧ c' f = a))

/-- A coloring witnessing that e is the second edge of a fan with first
edge i = xy. The orientation of e is arbitrary. -/
def LocalWitness (H : ℚ) (x : V) (e : E) : Prop :=
  ∃ (Δ : ℕ) (y z : V) (i : E) (c : E → Fin Δ),
    (Δ : ℚ) = 3*H - 1 ∧ (G.a e = y ∧ G.b e = z ∨ G.a e = z ∧ G.b e = y) ∧
    x ≠ y ∧ x ≠ z ∧ i ∈ G.inc x ∧ i ∈ G.inc y ∧ e ≠ i ∧
    G.Coloring (univ.erase i) c ∧ c e ∈ G.miss i c x ∧ G.Critical Δ

end CD.Graph

end

/-! ## LocalCounts -/

/-! Exact cardinalities of the color sets used in Lemma 2.3.
The uncolored edge is counted at both endpoints and never contributes a color. -/

noncomputable section
open Finset
open scoped Classical

namespace CD.Graph

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)

variable {Δ : ℕ} {i : E} {c : E → Fin Δ} {x y z : V} {H : ℚ}

omit [Fintype V] in
theorem two_ends (hxy : x ≠ y) (hx : i ∈ G.inc x) (hy : i ∈ G.inc y)
    (hz : i ∈ G.inc z) : z = x ∨ z = y := by
  rw [mem_inc] at hx hy hz
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rcases hz with hz | hz <;>
    first | exact Or.inl (hz.symm.trans hx) | exact Or.inr (hz.symm.trans hy)
          | exact (hxy (hx.symm.trans hy)).elim

/-- Edges from v to S. All uses below have v outside S. -/
def toSet (v : V) (S : Finset V) : Finset E :=
  S.biUnion (fun u => G.inc v ∩ G.inc u)

omit [Fintype V] in
theorem mem_toSet {v : V} {S : Finset V} {f : E} :
    f ∈ G.toSet v S ↔ ∃ u ∈ S, f ∈ G.inc v ∧ f ∈ G.inc u := by
  simp [toSet]

theorem toSet_card {v : V} {S : Finset V} (hv : v ∉ S) :
    ((G.toSet v S).card : ℚ) = ∑ u ∈ S, G.mu v u := by
  have dis : (S : Set V).PairwiseDisjoint (fun u => G.inc v ∩ G.inc u) := by
    intro u hu t ht hne
    refine disjoint_left.mpr fun f hf hg => ?_
    have hvt : v ≠ t := fun h => hv (h.symm ▸ ht : v ∈ S)
    have hvu : v ≠ u := fun h => hv (h.symm ▸ hu : v ∈ S)
    rcases G.two_ends hvu (mem_inter.mp hf).1 (mem_inter.mp hf).2 (mem_inter.mp hg).2 with h|h
    · exact hvt h.symm
    · exact hne h.symm
  rw [toSet, card_biUnion dis, Nat.cast_sum]
  refine sum_congr rfl fun u hu => ?_
  exact (G.mu_eq (fun h : v = u => hv (h.symm ▸ hu : v ∈ S))).symm

/-- The missing colors at v together with colors on edges from v to S. -/
def colorPool (i : E) (c : E → Fin Δ) (v : V) (S : Finset V) : Finset (Fin Δ) :=
  G.miss i c v ∪ ((G.toSet v S).erase i).image c

omit [Fintype V] in
theorem mem_pool {v : V} {S : Finset V} {a : Fin Δ} :
    a ∈ G.colorPool i c v S ↔ a ∈ G.miss i c v ∨
      ∃ t ∈ S, ∃ f : E, f ≠ i ∧ f ∈ G.inc v ∧ f ∈ G.inc t ∧ c f = a := by
  rw [colorPool, mem_union, mem_image]
  apply or_congr_right
  constructor
  · rintro ⟨f,hf,rfl⟩
    obtain ⟨hfi,hfv⟩ := mem_erase.mp hf
    obtain ⟨t,ht,hv,htf⟩ := (G.mem_toSet).mp hfv
    exact ⟨t,ht,f,hfi,hv,htf,rfl⟩
  · rintro ⟨t,ht,f,hfi,hv,htf,rfl⟩
    exact ⟨f,mem_erase.mpr ⟨hfi, G.mem_toSet.mpr ⟨t,ht,hv,htf⟩⟩,rfl⟩

theorem pool_card (hc : G.Coloring (univ.erase i) c) {v : V} {S : Finset V}
    (hv : v ∉ S) :
    ((G.colorPool i c v S).card : ℚ) =
      (Δ : ℚ) - G.d v + (if i ∈ G.inc v then 1 else 0) +
      (∑ u ∈ S, G.mu v u) - (if i ∈ G.toSet v S then 1 else 0) := by
  have sub : (G.toSet v S).erase i ⊆ G.inc v ∩ univ.erase i := by
    intro f hf
    obtain ⟨hne,h⟩ := mem_erase.mp hf
    obtain ⟨_,_,hv',_⟩ := G.mem_toSet.mp h
    exact mem_inter.mpr ⟨hv',mem_erase.mpr ⟨hne,mem_univ _⟩⟩
  have inj : Set.InjOn c ↑((G.toSet v S).erase i) :=
    fun f hf g hg eq => hc v f (sub hf) g (sub hg) eq
  have dis : Disjoint (G.miss i c v) (((G.toSet v S).erase i).image c) := by
    refine disjoint_left.mpr fun a ha h => ?_
    obtain ⟨f,hf,rfl⟩ := mem_image.mp h
    exact G.mem_miss.mp ha f (mem_inter.mp (sub hf)).1 (mem_erase.mp hf).1 rfl
  rw [colorPool, card_union_of_disjoint dis, card_image_of_injOn inj, Nat.cast_add,
    G.miss_card hc, ← G.toSet_card hv]
  by_cases hi : i ∈ G.toSet v S
  · rw [if_pos hi]
    have hm := congrArg (fun n : ℕ => (n : ℚ)) (card_erase_add_one hi)
    push_cast at hm
    linarith
  · have he : (G.toSet v S).erase i = G.toSet v S := by
      ext f
      rw [mem_erase]
      exact ⟨And.right, fun h => ⟨fun e => hi (e ▸ h),h⟩⟩
    rw [if_neg hi, he, sub_zero]

def lows (H : ℚ) := univ.filter (fun t => G.d t < 2*H)

theorem mem_lows {v : V} : v ∈ G.lows H ↔ G.d v < 2*H := by
  simp [lows]

theorem pool_lows (hc : G.Coloring (univ.erase i) c)
    (hΔ : (Δ : ℚ) = 3*H - 1) (hx : G.d x < 2*H) (hix : i ∈ G.inc x)
    {v : V} (hv : 2*H ≤ G.d v) :
    ((G.colorPool i c v (G.lows H)).card : ℚ) = G.ell H v := by
  have h : i ∈ G.toSet v (G.lows H) ↔ i ∈ G.inc v := by
    rw [mem_toSet]
    exact ⟨fun ⟨_,_,h',_⟩ => h', fun h' => ⟨x,G.mem_lows.mpr hx,h',hix⟩⟩
  have nv : v ∉ G.lows H := fun h' => hv.not_gt (G.mem_lows.mp h')
  rw [G.pool_card hc nv, hΔ, if_congr h rfl rfl]
  unfold ell mass lows
  ring

theorem pool_erase (hc : G.Coloring (univ.erase i) c)
    (hΔ : (Δ : ℚ) = 3*H - 1) (hx : G.d x < 2*H) (hix : i ∈ G.inc x)
    {v : V} (hv : 2*H ≤ G.d v) :
    ((G.colorPool i c v ((G.lows H).erase x)).card : ℚ) =
      G.ell H v - G.mu x v + (if i ∈ G.inc v then 1 else 0) := by
  have nv : v ∉ G.lows H := fun h' => hv.not_gt (G.mem_lows.mp h')
  have hxv : x ≠ v := fun eq => nv (eq ▸ G.mem_lows.mpr hx)
  have h : i ∉ G.toSet v ((G.lows H).erase x) := by
    intro hi
    obtain ⟨t,ht,hiv,hit⟩ := G.mem_toSet.mp hi
    rcases G.two_ends hxv hix hiv hit with eq|eq
    · exact (mem_erase.mp ht).1 eq
    · exact nv (eq ▸ (mem_erase.mp ht).2)
  rw [G.pool_card hc (fun hv' => nv (mem_erase.mp hv').2), hΔ, if_neg h, G.mu_symm x v]
  have hs : (∑ u ∈ (G.lows H).erase x, G.mu v u) + G.mu v x = G.mass (2*H) v :=
    sum_erase_add _ _ (G.mem_lows.mpr hx)
  unfold ell
  linarith

theorem color_limit {A B : Finset (Fin Δ)} (h : Disjoint A B) :
    (A.card : ℚ) + B.card ≤ Δ := by
  have l := card_le_card (subset_univ (A ∪ B))
  rw [card_union_of_disjoint h, card_fin] at l
  exact_mod_cast l

theorem color_limit_three {A B C : Finset (Fin Δ)}
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C) :
    (A.card : ℚ) + B.card + C.card ≤ Δ := by
  have h := color_limit (disjoint_union_left.mpr ⟨hac,hbc⟩)
  rwa [card_union_of_disjoint hab,Nat.cast_add] at h

end CD.Graph

end

/-! ## High -/

/-!
# First round at a high vertex

The fan hypothesis records the two counts for a maximal multi-fan centered
at the paying vertex. The second bound counts only colors missing at the
initial neighbor. They all occur on edges to the other vertices of the fan.
-/

noncomputable section
open Finset
open scoped Classical

namespace CD

/-- The two counting consequences of a maximal fan. The functions `w` and `d`
give the edge multiplicity from the center and the neighbor degree. -/
def HighFan {V : Type} [Fintype V] (H : ℚ) (w d : V → ℚ) : Prop :=
  ∀ x, d x < 2 * H → 0 < w x → ∃ I : Finset V, x ∈ I ∧
    2 + (∑ v ∈ I, (3 * H - 1 - d v)) ≤ ∑ v ∈ I, w v ∧
    3 * H - d x + w x ≤ ∑ v ∈ I, w v

/-- In the multiple-low-neighbor case it suffices to keep two vertices.
Each yields a saving of at least H - 1 from its deficiency. -/
private theorem two_low {V : Type} [Fintype V] {H : ℚ} {w d pay : V → ℚ}
    {I : Finset V} {x y : V}
    (hH : 1 ≤ H) (hd : ∀ v, d v ≤ 3 * H - 1)
    (hcap : ∀ v, 2 * H ≤ d v → pay v ≤ 0)
    (hone : ∀ v, pay v ≤ w v)
    (hp : ∀ v, d v < 2 * H → pay v ≤ 2 * H - d v)
    (hfan : 2 + (∑ v ∈ I, (3 * H - 1 - d v)) ≤ ∑ v ∈ I, w v)
    (hx : x ∈ I) (hy : y ∈ I) (hne : y ≠ x)
    (hxl : d x < 2 * H) (hyl : d y < 2 * H) :
    ∑ v, pay v ≤ (∑ v, w v) - 2 * H := by
  have hnon : ∀ v, 0 ≤ 3 * H - 1 - d v - pay v := by
    intro v
    rcases lt_or_ge (d v) (2 * H) with h|h
    · linarith only [hp v h, hH]
    · linarith only [hcap v h, hd v]
  have hsub : ({y, x} : Finset V) ⊆ I := by
    simpa only [insert_subset_iff, singleton_subset_iff] using And.intro hy hx
  have hsav : 2 * (H - 1) ≤ ∑ v ∈ I, (3 * H - 1 - d v - pay v) := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => hnon v))
    rw [sum_pair hne]
    linarith only [hp x hxl, hp y hyl]
  rw [sum_sub_distrib] at hsav
  have hrest : ∑ v ∈ Iᶜ, pay v ≤ ∑ v ∈ Iᶜ, w v :=
    sum_le_sum fun v _ => hone v
  linarith only [hfan, hsav, hrest, sum_compl_add_sum I pay, sum_compl_add_sum I w]

/-- Claim 3.2. After the first discharging rule a high vertex retains at
least 2H. Here `pay v` is the total sent to vertex v over all parallel edges. -/
theorem high {V : Type} [Fintype V] {H D : ℚ} {w d pay : V → ℚ}
    (hH : 1 ≤ H) (hh : 2 * H ≤ D) (hd : ∀ v, d v ≤ 3 * H - 1)
    (hw : ∀ v, 0 ≤ w v) (hs : ∑ v, w v = D)
    (hpair : ∀ v, 0 < w v → 3 * H + w v ≤ D + d v)
    (hcap : ∀ v, pay v ≤ w v * rate H D (d v))
    (hone : ∀ v, pay v ≤ w v)
    (hp : ∀ v, d v < 2 * H → pay v ≤ 2 * H - d v)
    (hf : HighFan H w d) : ∑ v, pay v ≤ D - 2 * H := by
  let S := univ.filter fun v => d v < 2 * H ∧ 0 < w v
  have hS (v) : v ∈ S ↔ d v < 2 * H ∧ 0 < w v := by simp [S]
  have hhigh (v) (hv : 2 * H ≤ d v) : pay v ≤ 0 := by
    simpa [rate, not_lt_of_ge hv] using hcap v
  have hpaid : ∑ v, pay v ≤ ∑ v ∈ S, pay v := by
    have hc : ∑ v ∈ Sᶜ, pay v ≤ 0 := by
      apply sum_nonpos
      intro v hv
      rcases lt_or_ge (d v) (2 * H) with h|h
      · have hn : ¬0 < w v := fun hwv => mem_compl.mp hv ((hS v).mpr ⟨h, hwv⟩)
        exact (hone v).trans (le_of_not_gt hn)
      · exact hhigh v h
    linarith only [hc, sum_compl_add_sum S pay]
  by_cases hne : S.Nonempty
  · obtain ⟨x, hx, hmax⟩ := S.exists_max_image (fun v => q H (d v)) hne
    obtain ⟨hl, hpos⟩ := (hS x).mp hx
    obtain ⟨I, hxI, hfan, hmiss⟩ := hf x hl hpos
    by_cases htwo : ∃ y ∈ I, y ≠ x ∧ d y < 2 * H
    · obtain ⟨y, hyI, hyx, hyl⟩ := htwo
      rw [← hs]
      exact two_low hH hd hhigh hone hp hfan hxI hyI hyx hl hyl
    -- The other fan vertices are all high, so their edges reduce the
    -- number of edges to low vertices by at least 3H - d(x).
    have hsub : I.erase x ⊆ Sᶜ := by
      intro v hv
      obtain ⟨hn, hvi⟩ := mem_erase.mp hv
      exact mem_compl.mpr fun hvS => htwo ⟨v, hvi, hn, ((hS v).mp hvS).1⟩
    have hwt : ∑ v ∈ I.erase x, w v ≤ ∑ v ∈ Sᶜ, w v :=
      sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => hw v
    have hq : q H (d x) ≤ 2 * H - d x := min_le_right _ _
    have hsum : ∑ v ∈ S, w v ≤ H + (D - 2 * H) - q H (d x) := by
      linarith only [hwt, hmiss, hq, sum_erase_add I w hxI, sum_compl_add_sum S w, hs]
    have hden : 0 < H + (D - 2 * H) - q H (d x) := by
      linarith only [hpair x hpos, hpos, hq]
    let R := (D - 2 * H) / (H + (D - 2 * H) - q H (d x))
    have hR : 0 ≤ R := div_nonneg (sub_nonneg.mpr hh) hden.le
    calc
      ∑ v, pay v ≤ ∑ v ∈ S, pay v := hpaid
      _ ≤ ∑ v ∈ S, w v * R := by
        apply sum_le_sum
        intro v hv
        refine (hcap v).trans (mul_le_mul_of_nonneg_left ?_ (hw v))
        rw [rate, if_pos ⟨hh, ((hS v).mp hv).1⟩]
        exact div_le_div_of_nonneg_left (sub_nonneg.mpr hh) hden
          (sub_le_sub_left (hmax v hv) _)
      _ = (∑ v ∈ S, w v) * R := (sum_mul _ _ _).symm
      _ ≤ (H + (D - 2 * H) - q H (d x)) * R := mul_le_mul_of_nonneg_right hsum hR
      _ = D - 2 * H := mul_div_cancel₀ _ hden.ne'
  · rw [not_nonempty_iff_eq_empty.mp hne, sum_empty] at hpaid
    exact hpaid.trans (sub_nonneg.mpr hh)

end CD

end

/-! ## Fans -/

/-! # Counting missing colors of an elementary fan

Only elementarity and closure of the leaf set of a maximal fan are used.
The statements about the coloring refer to actual edges of the multigraph.
FanConstruction and FanElementarity below prove existence from criticality. -/

noncomputable section
open Finset
open scoped Classical

namespace CD.Graph

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)

/-- Colors on the parallel edges between x and v, with e uncolored. -/
def bundleColors {n : ℕ} (e : E) (c : E → Fin n) (x v : V) : Finset (Fin n) :=
  ((G.inc x ∩ G.inc v).erase e).image c

/-- The elementary closed set supplied by a maximal fan with center x
and first leaf u. No fan counting inequality is included in these data. -/
structure Fan (H : ℚ) (x u : V) where
  n : ℕ
  palette : (n : ℚ) = 3 * H - 1
  e : E
  hx : e ∈ G.inc x
  hu : e ∈ G.inc u
  c : E → Fin n
  coloring : G.Coloring (univ.erase e) c
  I : Finset V
  first : u ∈ I
  noCenter : x ∉ I
  elementary : (↑(insert x I) : Set V).PairwiseDisjoint (G.miss e c)
  closed : I.biUnion (G.miss e c) ⊆ I.biUnion (G.bundleColors e c x)

/-- Input from the maximal multi-fan lemma, for each ordered adjacent pair. -/
def FanData (H : ℚ) : Prop :=
  ∀ x u, 0 < G.mu x u → Nonempty (G.Fan H x u)

variable {G} {H : ℚ} {x u : V}

namespace Fan

variable (F : G.Fan H x u)

private theorem leaf_missing (v : V) :
    3 * H - 1 - G.d v + (if u = v then 1 else 0) ≤
      ((G.miss F.e F.c v).card : ℚ) := by
  rw [G.miss_card F.coloring, F.palette]
  by_cases h : u = v
  · subst v
    simp [F.hu]
  · rw [if_neg h]
    split <;> linarith

private theorem root_missing :
    ((G.miss F.e F.c u).card : ℚ) = 3 * H - G.d u := by
  rw [G.miss_card F.coloring, F.palette, if_pos F.hu]
  ring

private theorem leaf_capacity {v : V} (hv : v ∈ F.I) :
    ((G.bundleColors F.e F.c x v).card : ℚ) ≤
      G.mu x v - (if u = v then 1 else 0) := by
  have hne : x ≠ v := by
    intro h
    exact F.noCenter (h.symm ▸ hv)
  unfold bundleColors
  rw [G.mu_eq hne]
  refine le_trans (Nat.cast_le.mpr card_image_le) ?_
  by_cases h : u = v
  · subst v
    rw [if_pos rfl]
    have he := card_erase_add_one (mem_inter.mpr ⟨F.hx, F.hu⟩)
    have he' := congrArg Nat.cast (α := ℕ) (β := ℚ) he
    rw [Nat.cast_add, Nat.cast_one] at he'
    exact le_of_eq (eq_sub_of_add_eq he')
  · rw [if_neg h, sub_zero]
    exact Nat.cast_le.mpr (card_le_card (erase_subset _ _))

omit [Fintype V] in
/-- Every missing color at u occurs on an edge to another leaf. -/
private theorem root_cover :
    G.miss F.e F.c u ⊆ (F.I.erase u).biUnion (G.bundleColors F.e F.c x) := by
  intro i hi
  obtain ⟨v, hv, hcol⟩ := mem_biUnion.mp
    (F.closed (mem_biUnion.mpr ⟨u, F.first, hi⟩))
  have hne : v ≠ u := by
    intro h
    subst v
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hcol
    obtain ⟨hne, hin⟩ := mem_erase.mp hf
    exact (mem_sdiff.mp hi).2
      (mem_image.mpr ⟨f, mem_erase.mpr ⟨hne, (mem_inter.mp hin).2⟩, rfl⟩)
  exact mem_biUnion.mpr ⟨v, mem_erase.mpr ⟨hne, hv⟩, hcol⟩

/-- Count the edges carrying the missing colors at the first leaf. -/
theorem root_count :
    3 * H - G.d u ≤ ∑ v ∈ F.I.erase u, G.mu x v := by
  rw [← F.root_missing]
  have h := (card_le_card F.root_cover).trans card_biUnion_le
  have h' := (Nat.cast_le (α := ℚ)).mpr h
  rw [Nat.cast_sum] at h'
  refine h'.trans (sum_le_sum fun v hv => ?_)
  obtain ⟨hne, hmem⟩ := mem_erase.mp hv
  simpa [hne.symm] using F.leaf_capacity hmem

/-- Lemma 2.1(b). The two copies of one arise from the additional missing
color at u and exclusion of the uncolored edge from the capacity. -/
theorem all_count :
    2 + (∑ v ∈ F.I, (3 * H - 1 - G.d v)) ≤ ∑ v ∈ F.I, G.mu x v := by
  have hd : (↑F.I : Set V).PairwiseDisjoint (G.miss F.e F.c) := by
    intro y hy z hz hne
    exact F.elementary (mem_insert_of_mem hy) (mem_insert_of_mem hz) hne
  have h := (card_le_card F.closed).trans card_biUnion_le
  rw [card_biUnion hd] at h
  have h' := (Nat.cast_le (α := ℚ)).mpr h
  rw [Nat.cast_sum, Nat.cast_sum] at h'
  have hl := sum_le_sum (s := F.I) fun v _ => F.leaf_missing v
  have hr := sum_le_sum (s := F.I) fun _ hv => F.leaf_capacity hv
  rw [sum_add_distrib, sum_ite_eq_of_mem _ _ _ F.first] at hl
  rw [sum_sub_distrib, sum_ite_eq_of_mem _ _ _ F.first] at hr
  linarith only [hl, h', hr]

/-- Three-vertex bound for each leaf distinct from the first leaf. -/
theorem triple {v : V} (hv : v ∈ F.I.erase u) :
    6 * H ≤ G.d x + G.d u + G.d v := by
  obtain ⟨hvu, hvI⟩ := mem_erase.mp hv
  have hxu : x ≠ u := fun h => F.noCenter (h.symm ▸ F.first)
  have hxv : x ≠ v := fun h => F.noCenter (h.symm ▸ hvI)
  have hx : x ∈ insert x F.I := mem_insert_self _ _
  have hu : u ∈ insert x F.I := mem_insert_of_mem F.first
  have hv : v ∈ insert x F.I := mem_insert_of_mem hvI
  have hxu' := F.elementary hx hu hxu
  have hxv' := F.elementary hx hv hxv
  have huv' := F.elementary hu hv hvu.symm
  have h := card_le_univ ((G.miss F.e F.c x ∪ G.miss F.e F.c u) ∪ G.miss F.e F.c v)
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hxv', huv'⟩),
    card_union_of_disjoint hxu', Fintype.card_fin] at h
  have h' := (Nat.cast_le (α := ℚ)).mpr h
  simp only [Nat.cast_add, G.miss_card F.coloring, F.palette, if_pos F.hx, if_pos F.hu] at h'
  split at h' <;> linarith only [h']

end Fan

variable (G)

theorem medium_fan (h : G.FanData H) (x u : V) (hxu : 0 < G.mu x u) :
    3 * H - G.d u ≤
      ∑ v ∈ univ.filter (fun v => 6 * H ≤ G.d x + G.d u + G.d v), G.mu x v := by
  obtain ⟨F⟩ := h x u hxu
  refine F.root_count.trans (sum_le_sum_of_subset_of_nonneg ?_ (fun v _ _ => G.mu_nonneg x v))
  exact fun v hv => mem_filter.mpr ⟨mem_univ _, F.triple hv⟩

theorem high_fan (h : G.FanData H) (v : V) : HighFan H (G.mu v) G.d := by
  intro x _ hvx
  obtain ⟨F⟩ := h v x hvx
  refine ⟨F.I, F.first, F.all_count, ?_⟩
  rw [← sum_erase_add _ _ F.first]
  exact add_le_add_right F.root_count _

end CD.Graph

end

/-! ## FanConstruction -/

/-! Construct a maximal set of leaves using actual colored edges.
We keep only the first occurrence of each leaf. Later occurrences
introduce no new missing colors and are unnecessary for extension. -/

noncomputable section
open Finset
open scoped Classical

namespace CD.Graph

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)

/-- A multi-fan with distinct leaves, center x and initial blank edge e = xu.
Each step uses a new edge to a new leaf with a color missing at a previous leaf. -/
inductive MultiFan {Δ : ℕ} (x u : V) (e : E) (c : E → Fin Δ) : Finset V → Prop
  | start (hne : x ≠ u) (hx : e ∈ G.inc x) (hu : e ∈ G.inc u) :
      MultiFan x u e c {u}
  | step {I : Finset V} (prev : MultiFan x u e c I) {y v : V} {f : E}
      (hy : y ∈ I) (hv : v ∉ I) (hne : x ≠ v)
      (hfx : f ∈ G.inc x) (hfv : f ∈ G.inc v) (hfe : f ≠ e)
      (hm : c f ∈ G.miss e c y) : MultiFan x u e c (insert v I)

omit [Fintype V] in
theorem MultiFan.base {Δ : ℕ} {x u : V} {e : E} {c : E → Fin Δ} {I : Finset V}
    (F : G.MultiFan x u e c I) : u ∈ I ∧ x ∉ I := by
  induction F with
  | start hne _ _ => simp [hne]
  | step _ _ _ hne _ _ _ _ ih => exact ⟨mem_insert_of_mem ih.1, by simp [hne, ih.2]⟩

/-- The elementarity assertion of Lemma 2.1, restricted to the fans needed here. -/
def FanElementary (Δ : ℕ) : Prop :=
  ∀ {x u : V} {e : E} {c : E → Fin Δ} {I : Finset V},
    G.Coloring (univ.erase e) c → G.MultiFan x u e c I →
      (↑(insert x I) : Set V).PairwiseDisjoint (G.miss e c)

omit [Fintype V] in
theorem other_endpoint {x : V} {f : E} (hf : f ∈ G.inc x) :
    ∃ v, x ≠ v ∧ f ∈ G.inc v := by
  rcases G.mem_inc.mp hf with h|h
  · exact ⟨G.b f, h ▸ G.loopless f, G.mem_inc.mpr (Or.inr rfl)⟩
  · exact ⟨G.a f, h ▸ (G.loopless f).symm, G.mem_inc.mpr (Or.inl rfl)⟩

/-- Among all multi-fans with a fixed first edge choose a largest leaf set.
Every color missing at a leaf must occur on a colored edge from the center
to a leaf of the same fan, since any outside leaf could be appended. -/
theorem fanData_of_elementary {Δ : ℕ} {H : ℚ} (hΔ : (Δ : ℚ) = 3*H-1)
    (hc : G.Critical Δ) (hel : G.FanElementary Δ) : G.FanData H := by
  intro x u hxu
  have hne : x ≠ u := by
    intro h
    rw [h,G.mu_self] at hxu
    exact (lt_irrefl _ hxu)
  rw [G.mu_eq hne] at hxu
  obtain ⟨e, he⟩ := card_pos.mp (Nat.cast_pos.mp hxu)
  obtain ⟨hx,hu⟩ := mem_inter.mp he
  obtain ⟨c,hc'⟩ := hc.deleted e
  let S := (univ : Finset (Finset V)).filter (G.MultiFan x u e c)
  have hS : S.Nonempty := ⟨{u}, mem_filter.mpr ⟨mem_univ _, .start hne hx hu⟩⟩
  obtain ⟨I, hI, hmax⟩ := exists_max_image S card hS
  have F : G.MultiFan x u e c I := (mem_filter.mp hI).2
  have El := hel hc' F
  obtain ⟨huI,hxI⟩ := MultiFan.base G F
  refine ⟨⟨Δ, hΔ, e, hx, hu, c, hc', I, huI, hxI, El, ?_⟩⟩
  intro i hi
  obtain ⟨y, hy, hm⟩ := mem_biUnion.mp hi
  have hxy : x ≠ y := by intro h; exact hxI (h.symm ▸ hy)
  have hm' : i ∉ G.miss e c x :=
    fun hi' => disjoint_left.mp (El (mem_insert_self _ _) (mem_insert_of_mem hy) hxy) hi' hm
  have him : i ∈ ((G.inc x).erase e).image c := by
    by_contra hn
    exact hm' (mem_sdiff.mpr ⟨mem_univ _, hn⟩)
  obtain ⟨f, hf, rfl⟩ := mem_image.mp him
  obtain ⟨hfe, hfx⟩ := mem_erase.mp hf
  obtain ⟨v, hxv, hfv⟩ := G.other_endpoint hfx
  have hv : v ∈ I := by
    by_contra h
    have h' : insert v I ∈ S :=
      mem_filter.mpr ⟨mem_univ _, F.step hy h hxv hfx hfv hfe hm⟩
    have h'' := hmax _ h'
    simp [h] at h''
  exact mem_biUnion.mpr ⟨v, hv, mem_image.mpr
    ⟨f, mem_erase.mpr ⟨hfe, mem_inter.mpr ⟨hfx,hfv⟩⟩, rfl⟩⟩

end CD.Graph

end

/-! ## Seed -/

/-! Construct all the starting data of the auxiliary tree directly from
one fixed coloring of the graph with an edge at x removed. The natural
numbers labeling colors in the tree are the values of the finite colors. -/

noncomputable section
open Finset
open scoped Classical

namespace CD.Graph

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
variable {Δ : ℕ} {H : ℚ} {x y v : V} {i : E} {c : E → Fin Δ}

def seedNeighbors (x : V) := univ.filter fun z => 0 < G.mu x z

/-- There is no edge in the bundle from x to itself. -/
def seedBundle (x z : V) : Finset E :=
  if z = x then ∅ else G.inc x ∩ G.inc z

def seedB (H : ℚ) (x : V) (i : E) (c : E → Fin Δ) (v : V) : Finset ℕ :=
  (G.colorPool i c v ((univ.filter fun z => G.d z < H).erase x)).image Fin.val

omit [Fintype V] in
theorem seedBundle_mem {z : V} {f : E} :
    f ∈ G.seedBundle x z ↔ x ≠ z ∧ f ∈ G.inc x ∧ f ∈ G.inc z := by
  by_cases h : z = x
  · simp [h,seedBundle]
  · simp [seedBundle,h,Ne.symm h]

theorem seedBundle_size (x z : V) : ((G.seedBundle x z).card : ℚ) = G.mu x z := by
  by_cases h : z = x
  · simp [h,seedBundle,G.mu_self]
  · rw [seedBundle, if_neg h, G.mu_eq (Ne.symm h)]

theorem seedNeighbor_of_bundle {z : V} {f : E} (hf : f ∈ G.seedBundle x z) :
    z ∈ G.seedNeighbors x := by
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  rw [← G.seedBundle_size]
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨f,hf⟩)

omit [Fintype V] in
private theorem proper_at_touch (hp : G.Coloring (univ.erase i) c)
    (e : E) (he : e ≠ i) (f : E) (hf : f ≠ i) (heq : (c e).val = (c f).val)
    (h : G.a e = G.a f ∨ G.a e = G.b f ∨ G.b e = G.a f ∨ G.b e = G.b f) :
    e = f := by
  have key (z : V) (hz : e ∈ G.inc z) (hz' : f ∈ G.inc z) : e = f :=
    hp z e (mem_inter.mpr ⟨hz, mem_erase.mpr ⟨he, mem_univ _⟩⟩)
      f (mem_inter.mpr ⟨hz', mem_erase.mpr ⟨hf, mem_univ _⟩⟩) (Fin.ext heq)
  rcases h with h|h|h|h
  · exact key _ (G.mem_inc.mpr (Or.inl h)) (G.mem_inc.mpr (Or.inl rfl))
  · exact key _ (G.mem_inc.mpr (Or.inl h)) (G.mem_inc.mpr (Or.inr rfl))
  · exact key _ (G.mem_inc.mpr (Or.inr h)) (G.mem_inc.mpr (Or.inl rfl))
  · exact key _ (G.mem_inc.mpr (Or.inr h)) (G.mem_inc.mpr (Or.inr rfl))

/-- Cardinality on page 3 for the small-vertex pool. -/
theorem seedB_size (hΔ : (Δ : ℚ) = 3*H-1) (hx : G.d x < H) (hne : x ≠ y)
    (hix : i ∈ G.inc x) (hiy : i ∈ G.inc y) (hp : G.Coloring (univ.erase i) c)
    (hv : 2*H ≤ G.d v) :
    ((G.seedB H x i c v).card : ℚ) = G.p H v - G.mu x v + if v = y then 1 else 0 := by
  let S := univ.filter fun z => G.d z < H
  have hxS : x ∈ S := mem_filter.mpr ⟨mem_univ _,hx⟩
  have hvS : v ∉ S := by
    intro h
    linarith only [hv, hx, G.d_nonneg x, (mem_filter.mp h).2]
  have hxv : x ≠ v := fun h => hvS (h ▸ hxS)
  have nev : i ∉ G.toSet v (S.erase x) := by
    intro h
    obtain ⟨t,ht,hiv,hit⟩ := G.mem_toSet.mp h
    rcases G.two_ends hxv hix hiv hit with h|h
    · exact (mem_erase.mp ht).1 h
    · exact hvS (h ▸ (mem_erase.mp ht).2)
  have hiv : i ∈ G.inc v ↔ v = y :=
    ⟨fun h => (G.two_ends hne hix hiy h).resolve_left hxv.symm, fun h => h.symm ▸ hiy⟩
  have hs : (∑ z ∈ S.erase x, G.mu v z) + G.mu v x = G.mass H v :=
    sum_erase_add _ _ hxS
  change (((G.colorPool i c v (S.erase x)).image Fin.val).card : ℚ) = _
  rw [card_image_of_injective _ Fin.val_injective, G.pool_card hp
    (fun h => hvS (mem_erase.mp h).2), hΔ, if_neg nev, if_congr hiv rfl rfl,
    G.mu_symm x v]
  unfold p
  linarith

private theorem seed_edge {a : Fin Δ} (ha : a ∉ G.miss i c x) :
    ∃ z ∈ G.seedNeighbors x, ∃ f ∈ G.seedBundle x z, f ≠ i ∧ c f = a := by
  have h : a ∈ ((G.inc x).erase i).image c := by
    by_contra hn
    exact ha (mem_sdiff.mpr ⟨mem_univ _, hn⟩)
  obtain ⟨f, hf, hcol⟩ := mem_image.mp h
  obtain ⟨hfi,hfx⟩ := mem_erase.mp hf
  obtain ⟨z,hxz,hfz⟩ := G.other_endpoint hfx
  have hfb := G.seedBundle_mem.mpr ⟨hxz,hfx,hfz⟩
  exact ⟨z, G.seedNeighbor_of_bundle hfb, f, hfb, hfi, hcol⟩

/-- A color missing at the root occurs at x on an edge whose other end
is necessarily a new vertex. This gives the first unlabeled step. -/
private theorem first_choice (H : ℚ) (hc : G.Critical Δ) (hne : x ≠ y)
    (hix : i ∈ G.inc x) (hiy : i ∈ G.inc y) (hp : G.Coloring (univ.erase i) c) :
    ∃ z, z ≠ y ∧ ∃ f ∈ G.seedBundle x z, f ≠ i ∧
      (c f).val ∈ G.seedB H x i c y ∧ z ∈ G.seedNeighbors x := by
  have hcard : 0 < ((G.miss i c y).card : ℚ) := by
    rw [G.miss_card hp, if_pos hiy]
    linarith only [hc.max y]
  obtain ⟨a,ha⟩ := card_pos.mp (Nat.cast_pos.mp hcard)
  have hax : a ∉ G.miss i c x :=
    fun h => disjoint_left.mp (G.ends_disjoint hc hne hix hiy hp) h ha
  obtain ⟨z,hz,f,hf,hfi,rfl⟩ := G.seed_edge hax
  have hzy : z ≠ y := by
    intro h
    subst z
    exact G.mem_miss.mp ha f (G.seedBundle_mem.mp hf).2.2 hfi rfl
  exact ⟨z,hzy,f,hf,hfi,mem_image.mpr ⟨c f, G.mem_pool.mpr (Or.inl ha), rfl⟩,hz⟩

/-- From a fixed coloring obtain the full seed, including the size of B
for every endpoint of a good edge. No path extension is assumed. -/
def makeSeed (hΔ : (Δ : ℚ) = 3*H-1) (hc : G.Critical Δ) (hx : G.d x < H)
    (hne : x ≠ y) (hix : i ∈ G.inc x) (hiy : i ∈ G.inc y)
    (hp : G.Coloring (univ.erase i) c) :
    Seed G.a G.b (G.p H) (G.mu x) (G.Good H x) (G.r x) (3*H - G.d x) where
  N := G.seedNeighbors x
  r_eq := rfl
  root := y
  first := (G.first_choice H hc hne hix hiy hp).choose
  root_mem := G.seedNeighbor_of_bundle (G.seedBundle_mem.mpr ⟨hne,hix,hiy⟩)
  distinct := (G.first_choice H hc hne hix hiy hp).choose_spec.1
  φ := fun f => (c f).val
  e₀ := i
  bundle := G.seedBundle x
  root_edge := G.seedBundle_mem.mpr ⟨hne,hix,hiy⟩
  bundle_size := G.seedBundle_size x
  A := (G.miss i c x).image Fin.val
  B := G.seedB H x i c
  missing := by
    rw [card_image_of_injective _ Fin.val_injective, G.miss_card hp, if_pos hix, hΔ]
    ring
  first_step := (G.first_choice H hc hne hix hiy hp).choose_spec.2
  present := by
    intro v b hb hm
    obtain ⟨a,_,rfl⟩ := mem_image.mp hb
    have hax : a ∉ G.miss i c x := fun h => hm (mem_image.mpr ⟨a,h,rfl⟩)
    obtain ⟨z,hz,f,hf,hfi,hc'⟩ := G.seed_edge hax
    exact ⟨z,hz,f,hf,hfi,congrArg Fin.val hc'⟩
  proper := G.proper_at_touch hp
  loopless := G.loopless
  sizes := by
    intro e he v hv
    apply G.seedB_size hΔ hx hne hix hiy hp
    exact hv.elim (fun h => h ▸ he.1) (fun h => h ▸ he.2.1)

private theorem realized_seed (hΔ : (Δ : ℚ) = 3*H-1) (hc : G.Critical Δ)
    (hx : G.d x < H) :
    ∃ s : Seed G.a G.b (G.p H) (G.mu x) (G.Good H x) (G.r x) (3*H - G.d x),
      ∃ (y : V) (i : E) (c : E → Fin Δ) (hne : x ≠ y)
        (hix : i ∈ G.inc x) (hiy : i ∈ G.inc y) (hp : G.Coloring (univ.erase i) c),
        s = G.makeSeed hΔ hc hx hne hix hiy hp := by
  have hn : 0 < ((G.inc x).card : ℚ) := by rw [← G.d_eq]; exact hc.pos x
  obtain ⟨i,hix⟩ := card_pos.mp (Nat.cast_pos.mp hn)
  obtain ⟨y,hne,hiy⟩ := G.other_endpoint hix
  obtain ⟨c,hp⟩ := hc.deleted i
  exact ⟨_, y, i, c, hne, hix, hiy, hp, rfl⟩

/-- Fix one seed at x from the criticality hypotheses. -/
def chosenSeed (hΔ : (Δ : ℚ) = 3*H-1) (hc : G.Critical Δ) (hx : G.d x < H) :
    Seed G.a G.b (G.p H) (G.mu x) (G.Good H x) (G.r x) (3*H - G.d x) :=
  (G.realized_seed hΔ hc hx).choose

theorem chosenSeed_eq (hΔ : (Δ : ℚ) = 3*H-1) (hc : G.Critical Δ) (hx : G.d x < H) :
    ∃ (y : V) (i : E) (c : E → Fin Δ) (hne : x ≠ y)
      (hix : i ∈ G.inc x) (hiy : i ∈ G.inc y) (hp : G.Coloring (univ.erase i) c),
      G.chosenSeed hΔ hc hx = G.makeSeed hΔ hc hx hne hix hiy hp :=
  (G.realized_seed hΔ hc hx).choose_spec

theorem seed_exists (hΔ : (Δ : ℚ) = 3*H-1) (hc : G.Critical Δ) :
    ∀ x, G.d x < H →
      Nonempty (Seed G.a G.b (G.p H) (G.mu x) (G.Good H x) (G.r x) (3*H - G.d x)) :=
  fun _ hx => ⟨G.chosenSeed hΔ hc hx⟩

end CD.Graph

end

/-! ## TwoColorCount -/

/-! # The endpoint bound in a two-colored subgraph -/

noncomputable section
open Finset
open scoped Classical

namespace CD.Graph

variable {V E : Type} [Fintype E] (G : Graph V E)

/-- Sum the vertex degrees in T, counting both ends of every edge. -/
private theorem twoIncidence (S : Finset V) (T : Finset E)
    (hT : ∀ f ∈ T, G.a f ∈ S ∧ G.b f ∈ S) :
    ∑ u ∈ S, (G.inc u ∩ T).card = 2 * T.card := by
  calc
    _ = ∑ u ∈ S, ∑ f ∈ T, (if f ∈ G.inc u then 1 else 0 : ℕ) := by
      refine sum_congr rfl fun u _ => ?_
      rw [sum_boole, filter_mem_eq_inter, inter_comm, Nat.cast_id]
    _ = ∑ f ∈ T, (2 : ℕ) := by
      rw [sum_comm]
      refine sum_congr rfl fun f hf => ?_
      obtain ⟨ha,hb⟩ := hT f hf
      have heq (u : V) : (if f ∈ G.inc u then 1 else 0 : ℕ) =
          (if G.a f = u then 1 else 0) + (if G.b f = u then 1 else 0) := by
        by_cases h : G.a f = u
        · have hn : G.b f ≠ u := fun h' => G.loopless f (h.trans h'.symm)
          simp [G.mem_inc, h, hn]
        · simp [G.mem_inc, h]
      simp_rw [heq]
      rw [sum_add_distrib, sum_ite_eq_of_mem _ _ _ ha, sum_ite_eq_of_mem _ _ _ hb]
    _ = _ := by simp [mul_comm]

/-- If x, y, z are three distinct vertices missing one of the two colors,
the sum of degrees is at most twice the number of vertices minus three. -/
theorem twoColorCount {Δ : ℕ} {e : E} {c : E → Fin Δ} {α β : Fin Δ} {x y z : V}
    (hp : G.Coloring (univ.erase e) c) (S : Finset V) (T : Finset E)
    (hT : ∀ f ∈ T, f ≠ e ∧ (c f = α ∨ c f = β) ∧ G.a f ∈ S ∧ G.b f ∈ S)
    (hxs : x ∈ S) (hys : y ∈ S) (hzs : z ∈ S)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : α ∈ G.miss e c x ∨ β ∈ G.miss e c x)
    (hy : α ∈ G.miss e c y ∨ β ∈ G.miss e c y)
    (hz : α ∈ G.miss e c z ∨ β ∈ G.miss e c z) :
    2 * T.card + 3 ≤ 2 * S.card := by
  have sub (u : V) : G.inc u ∩ T ⊆ G.inc u ∩ univ.erase e := by
    intro f hf
    obtain ⟨hu,ht⟩ := mem_inter.mp hf
    exact mem_inter.mpr ⟨hu, mem_erase.mpr ⟨(hT f ht).1, mem_univ _⟩⟩
  have count (u : V) : (G.inc u ∩ T).card = ((G.inc u ∩ T).image c).card :=
    (card_image_of_injOn (fun f hf g hg hfg => hp u f (sub u hf) g (sub u hg) hfg)).symm
  have colors (u : V) : (G.inc u ∩ T).image c ⊆ ({α, β} : Finset (Fin Δ)) := by
    intro i hi
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hi
    simpa using (hT f (mem_inter.mp hf).2).2.1
  have upper (u : V) : (G.inc u ∩ T).card ≤ 2 := by
    rw [count]
    refine (card_le_card (colors u)).trans ?_
    by_cases h : α = β
    · simp [h]
    · exact (card_pair h).le
  have one (u : V) (hu : α ∈ G.miss e c u ∨ β ∈ G.miss e c u) :
      (G.inc u ∩ T).card ≤ 1 := by
    rw [count]
    rcases hu with ha|hb
    · rw [← card_singleton β]
      apply card_le_card
      intro i hi
      obtain ⟨f, hf, rfl⟩ := mem_image.mp hi
      obtain ⟨hfu,hft⟩ := mem_inter.mp hf
      exact mem_singleton.mpr ((hT f hft).2.1.resolve_left
        (G.mem_miss.mp ha f hfu (hT f hft).1))
    · rw [← card_singleton α]
      apply card_le_card
      intro i hi
      obtain ⟨f, hf, rfl⟩ := mem_image.mp hi
      obtain ⟨hfu,hft⟩ := mem_inter.mp hf
      exact mem_singleton.mpr ((hT f hft).2.1.resolve_right
        (G.mem_miss.mp hb f hfu (hT f hft).1))
  let loss (u : V) := 2 - (G.inc u ∩ T).card
  have hs : ({x,y,z} : Finset V) ⊆ S := by
    simpa only [insert_subset_iff, singleton_subset_iff] using And.intro hxs ⟨hys, hzs⟩
  have hl : 3 ≤ ∑ u ∈ S, loss u := by
    refine le_trans ?_ (sum_le_sum_of_subset hs)
    rw [sum_insert (by simp [hxy,hxz]), sum_pair hyz]
    unfold loss
    have h1 := one x hx
    have h2 := one y hy
    have h3 := one z hz
    omega
  have he : (∑ u ∈ S, loss u) + 2 * T.card = 2 * S.card := by
    rw [← G.twoIncidence S T (fun f hf => (hT f hf).2.2), ← sum_add_distrib]
    calc
      _ = ∑ _u ∈ S, 2 := sum_congr rfl fun u _ => Nat.sub_add_cancel (upper u)
      _ = _ := by simp [mul_comm]
  omega

end CD.Graph

end

/-! ## Chain -/

/-!
# Components of two colors

Connectivity is membership in every set containing the starting vertex and
closed across the selected edges. This includes isolated vertices.
-/

noncomputable section
open Finset
open scoped Classical

namespace CD.Graph

variable {V E : Type} (G : Graph V E)

def Connected {Δ : ℕ} (e : E) (c : E → Fin Δ) (α β : Fin Δ) (x y : V) : Prop :=
  ∀ P : V → Prop, P x →
    (∀ f, f ≠ e → c f = α ∨ c f = β → (P (G.a f) ↔ P (G.b f))) → P y

theorem connected_refl (e : E) {Δ : ℕ} (c : E → Fin Δ) (α β : Fin Δ) (x : V) :
    G.Connected e c α β x x := fun _ hx _ => hx

theorem connected_iff {e : E} {Δ : ℕ} {c : E → Fin Δ} {α β : Fin Δ} (x : V)
    {f : E} (hne : f ≠ e) (h : c f = α ∨ c f = β) :
    G.Connected e c α β x (G.a f) ↔ G.Connected e c α β x (G.b f) :=
  ⟨fun ha P hx hc => (hc f hne h).mp (ha P hx hc),
   fun hb P hx hc => (hc f hne h).mpr (hb P hx hc)⟩

variable {Δ : ℕ} {e : E} {c : E → Fin Δ} {α β : Fin Δ} {x y z : V}

theorem connected_symm (h : G.Connected e c α β x y) : G.Connected e c α β y x := by
  intro P hy hc
  by_contra hx
  exact h (fun v => ¬ P v) hx (fun f hne hf => not_congr (hc f hne hf)) hy

theorem connected_trans (h₁ : G.Connected e c α β x y) (h₂ : G.Connected e c α β y z) :
    G.Connected e c α β x z := fun P hx hc => h₂ P (h₁ P hx hc) hc

theorem connected_swap (h : G.Connected e c α β x y) : G.Connected e c β α x y :=
  fun P hx hc => h P hx (fun f hne hf => hc f hne hf.symm)

/-- Grow a vertex set by one vertex and one new internal edge at each step.
Maximality of a set admitting this lower bound forces it to be closed. -/
private theorem component_size (S : Finset V) (T : Finset E)
    (hx : x ∈ S) (ht : ∀ f ∈ T, G.a f ∈ S ∧ G.b f ∈ S)
    (hclosed : ∀ U ⊆ S, x ∈ U → (∀ f ∈ T, G.a f ∈ U ↔ G.b f ∈ U) → S ⊆ U) :
    S.card ≤ T.card + 1 := by
  let B (U : Finset V) := T.filter fun f => G.a f ∈ U ∧ G.b f ∈ U
  let A := S.powerset.filter fun U => x ∈ U ∧ U.card ≤ (B U).card + 1
  have ha : A.Nonempty := by
    refine ⟨{x}, mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hx),
      mem_singleton.mpr rfl, ?_⟩⟩
    rw [card_singleton]
    omega
  obtain ⟨U, hU, hmax⟩ := A.exists_max_image Finset.card ha
  obtain ⟨hp, hxu, hsize⟩ := mem_filter.mp hU
  have hus := mem_powerset.mp hp
  have grow (f : E) (hf : f ∈ T) (v : V) (hv : v ∈ S)
      (hnew : G.a f ∈ insert v U ∧ G.b f ∈ insert v U)
      (hold : G.a f ∈ U ∧ G.b f ∈ U → v ∈ U) : v ∈ U := by
    by_contra hnot
    have hfb : f ∉ B U := fun hb => hnot (hold (mem_filter.mp hb).2)
    have hmore : insert f (B U) ⊆ B (insert v U) := by
      refine insert_subset_iff.mpr ⟨mem_filter.mpr ⟨hf, hnew⟩, ?_⟩
      intro g hg
      obtain ⟨hgt, hag, hbg⟩ := mem_filter.mp hg
      exact mem_filter.mpr ⟨hgt, mem_insert_of_mem hag, mem_insert_of_mem hbg⟩
    have hbound := card_le_card hmore
    rw [card_insert_of_not_mem hfb] at hbound
    have ha' : insert v U ∈ A := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset_iff.mpr ⟨hv, hus⟩),
        mem_insert_of_mem hxu, ?_⟩
      rw [card_insert_of_not_mem hnot]
      omega
    have hle := hmax _ ha'
    rw [card_insert_of_not_mem hnot] at hle
    omega
  have hs : S ⊆ U := by
    apply hclosed U hus hxu
    intro f hf
    constructor
    · intro ha
      exact grow f hf _ (ht f hf).2 ⟨mem_insert_of_mem ha, mem_insert_self _ _⟩ And.right
    · intro hb
      exact grow f hf _ (ht f hf).1 ⟨mem_insert_self _ _, mem_insert_of_mem hb⟩ And.left
  exact (card_le_card hs).trans (hsize.trans
    (Nat.add_le_add_right (card_le_card (filter_subset _ _)) _))

variable [Fintype V] [Fintype E]

/-- A two-color component contains at most two distinct vertices missing a
color from the pair. The conclusion also applies if one misses both. -/
theorem connected_unique (hp : G.Coloring (univ.erase e) c)
    (hxy : G.Connected e c α β x y) (hxz : G.Connected e c α β x z) (hne : x ≠ y)
    (hx : α ∈ G.miss e c x ∨ β ∈ G.miss e c x)
    (hy : α ∈ G.miss e c y ∨ β ∈ G.miss e c y)
    (hz : α ∈ G.miss e c z ∨ β ∈ G.miss e c z) : z = x ∨ z = y := by
  let S := univ.filter fun v => G.Connected e c α β x v
  let T := univ.filter fun f => f ≠ e ∧ (c f = α ∨ c f = β) ∧ G.a f ∈ S ∧ G.b f ∈ S
  have hs (v : V) : v ∈ S ↔ G.Connected e c α β x v := by simp [S]
  have hxs : x ∈ S := (hs x).mpr (G.connected_refl _ _ _ _ _)
  have ht (f : E) (hf : f ∈ T) :
      f ≠ e ∧ (c f = α ∨ c f = β) ∧ G.a f ∈ S ∧ G.b f ∈ S :=
    (mem_filter.mp hf).2
  have hbound : S.card ≤ T.card + 1 := by
    apply G.component_size S T hxs (fun f hf => (ht f hf).2.2)
    intro U hu hxu huc v hv
    apply (hs v).mp hv (fun u => u ∈ U) hxu
    intro f hfe hcol
    have hiff : G.a f ∈ S ↔ G.b f ∈ S := by
      rw [hs, hs]
      exact G.connected_iff x hfe hcol
    constructor
    · intro ha
      have ht' : f ∈ T :=
        mem_filter.mpr ⟨mem_univ _, hfe, hcol, hu ha, hiff.mp (hu ha)⟩
      exact (huc f ht').mp ha
    · intro hb
      have ht' : f ∈ T :=
        mem_filter.mpr ⟨mem_univ _, hfe, hcol, hiff.mpr (hu hb), hu hb⟩
      exact (huc f ht').mpr hb
  by_contra h
  have hxz' : x ≠ z := fun hzx => h (Or.inl hzx.symm)
  have hyz' : y ≠ z := fun hzy => h (Or.inr hzy.symm)
  have hcount := G.twoColorCount hp S T ht hxs ((hs y).mpr hxy) ((hs z).mpr hxz)
    hne hxz' hyz' hx hy hz
  omega

end CD.Graph

end

/-! ## Kempe -/

/-! # Kempe changes for a partially colored multigraph

Interchange two colors on every component avoiding a specified vertex.
The operation leaves the dummy label of the deleted edge unchanged.
On the remaining edges incident with any one vertex it acts by a single
permutation, hence preserves properness. -/
noncomputable section
open Finset
open scoped Classical

namespace CD.Graph

variable {V E : Type} (G : Graph V E)
variable {Δ : ℕ} {e : E} {c : E → Fin Δ} {x z : V} {α β : Fin Δ}

def flipOutside (e : E) (c : E → Fin Δ) (α β : Fin Δ) (x : V) (f : E) : Fin Δ :=
  if f = e ∨ G.Connected e c α β x (G.a f) then c f else Equiv.swap α β (c f)

theorem flip_cases (e : E) (c : E → Fin Δ) (α β : Fin Δ) (x : V) (f : E) :
    G.flipOutside e c α β x f = c f ∨
    (c f = α ∧ G.flipOutside e c α β x f = β) ∨
    (c f = β ∧ G.flipOutside e c α β x f = α) := by
  unfold flipOutside
  split
  · exact Or.inl rfl
  by_cases ha : c f = α
  · exact Or.inr (Or.inl ⟨ha, by simp [ha]⟩)
  by_cases hb : c f = β
  · exact Or.inr (Or.inr ⟨hb, by simp [hb]⟩)
  exact Or.inl (Equiv.swap_apply_of_ne_of_ne ha hb)

variable [Fintype E]

theorem flip_at (α β : Fin Δ) (x z : V) {f : E} (hf : f ∈ G.inc z) (hne : f ≠ e) :
    G.flipOutside e c α β x f =
      if G.Connected e c α β x z then c f else Equiv.swap α β (c f) := by
  unfold flipOutside
  simp only [hne, false_or]
  by_cases h : c f = α ∨ c f = β
  · rcases G.mem_inc.mp hf with ha|hb
    · rw [ha]
    · rw [G.connected_iff x hne h, hb]
  · have hn := not_or.mp h
    simp only [Equiv.swap_apply_of_ne_of_ne hn.1 hn.2, ite_self]

theorem flip_keep (hz : G.Connected e c α β x z) (f : E) (hf : f ∈ G.inc z) :
    G.flipOutside e c α β x f = c f := by
  by_cases h : f = e
  · simp [flipOutside, h]
  rw [G.flip_at α β x z hf h, if_pos hz]

theorem flip_coloring (hc : G.Coloring (univ.erase e) c) (α β : Fin Δ) (x : V) :
    G.Coloring (univ.erase e) (G.flipOutside e c α β x) := by
  intro z f hf g hg h
  apply hc z f hf g hg
  rw [G.flip_at α β x z (mem_inter.mp hf).1 (mem_erase.mp (mem_inter.mp hf).2).1,
      G.flip_at α β x z (mem_inter.mp hg).1 (mem_erase.mp (mem_inter.mp hg).2).1] at h
  split at h
  · exact h
  · exact (Equiv.swap α β).injective h

theorem flip_keep_miss (hz : G.Connected e c α β x z) {γ : Fin Δ} (hγ : γ ∈ G.miss e c z) :
    γ ∈ G.miss e (G.flipOutside e c α β x) z := by
  apply G.mem_miss.mpr
  intro f hf hne
  rw [G.flip_keep hz f hf]
  exact G.mem_miss.mp hγ f hf hne

theorem flip_miss (hz : ¬ G.Connected e c α β x z) {γ : Fin Δ} (hγ : γ ∈ G.miss e c z) :
    Equiv.swap α β γ ∈ G.miss e (G.flipOutside e c α β x) z := by
  apply G.mem_miss.mpr
  intro f hf hne
  rw [G.flip_at α β x z hf hne, if_neg hz]
  exact fun h => G.mem_miss.mp hγ f hf hne ((Equiv.swap α β).injective h)

theorem flip_other (x : V) {γ : Fin Δ} (hγ : γ ∈ G.miss e c z) (ha : γ ≠ α) (hb : γ ≠ β) :
    γ ∈ G.miss e (G.flipOutside e c α β x) z := by
  by_cases hz : G.Connected e c α β x z
  · exact G.flip_keep_miss hz hγ
  · simpa only [Equiv.swap_apply_of_ne_of_ne ha hb] using G.flip_miss hz hγ

variable [Fintype V]

/-- A missing color at each endpoint forces the two endpoints into the
same component of the corresponding two-color subgraph. -/
theorem ends_connected (hc : G.Critical Δ) {y : V} (hne : x ≠ y)
    (hx : e ∈ G.inc x) (hy : e ∈ G.inc y) (hp : G.Coloring (univ.erase e) c)
    (ha : α ∈ G.miss e c x) (hb : β ∈ G.miss e c y) :
    G.Connected e c α β x y := by
  by_contra h
  have h₁ := G.flip_keep_miss (G.connected_refl e c α β x) ha
  have h₂ := G.flip_miss h hb
  rw [Equiv.swap_apply_right] at h₂
  exact disjoint_left.mp (G.ends_disjoint hc hne hx hy (G.flip_coloring hp α β x)) h₁ h₂

/-- Exchange α and β off the component of x and y. The two-color
component has no third endpoint, so the exchange acts at t. -/
theorem exchange_exact (hc : G.Critical Δ) {x y : V} {i : E}
    (hne : x ≠ y) (hx : i ∈ G.inc x) (hy : i ∈ G.inc y)
    {c : E → Fin Δ} (hp : G.Coloring (univ.erase i) c)
    {t : V} {a b : Fin Δ} (hxt : x ≠ t) (hyt : y ≠ t)
    (ha : a ∈ G.miss i c x) (hb : b ∈ G.miss i c y)
    (ht : a ∈ G.miss i c t ∨ b ∈ G.miss i c t) :
    ∃ c' : E → Fin Δ, G.Coloring (univ.erase i) c' ∧
      (∀ f ∈ G.inc x ∪ G.inc y, c' f = c f) ∧
      (∀ f ∈ G.inc t, f ≠ i → c' f = Equiv.swap a b (c f)) ∧
      (∀ f, c' f = c f ∨ (c f = a ∧ c' f = b) ∨ (c f = b ∧ c' f = a)) := by
  have hxy := G.ends_connected hc hne hx hy hp ha hb
  have hout : ¬G.Connected i c a b x t := by
    intro h
    exact (G.connected_unique hp hxy h hne (Or.inl ha) (Or.inr hb) ht).elim
      (fun h' => hxt h'.symm) (fun h' => hyt h'.symm)
  refine ⟨G.flipOutside i c a b x, G.flip_coloring hp a b x, ?_, ?_,
    G.flip_cases i c a b x⟩
  · intro f hf
    exact (mem_union.mp hf).elim (G.flip_keep (G.connected_refl i c a b x) f)
      (G.flip_keep hxy f)
  · intro f hf hfi
    rw [G.flip_at a b x t hf hfi, if_neg hout]

/-- Exchange as used in Lemma 2.3. -/
theorem exchange (hc : G.Critical Δ) {x y : V} {i : E}
    (hne : x ≠ y) (hx : i ∈ G.inc x) (hy : i ∈ G.inc y) :
    ∀ (c : E → Fin Δ), G.Coloring (univ.erase i) c →
    ∀ (t : V) (a b : Fin Δ), x ≠ t → y ≠ t →
    a ∈ G.miss i c x → b ∈ G.miss i c y → a ∈ G.miss i c t →
    ∃ c' : E → Fin Δ, G.Coloring (univ.erase i) c' ∧
      (∀ f ∈ G.inc x ∪ G.inc y, c' f = c f) ∧ b ∈ G.miss i c' t ∧
      (∀ f, c' f = c f ∨ (c f = a ∧ c' f = b) ∨ (c f = b ∧ c' f = a)) := by
  intro c hp t a b hxt hyt ha hb ht
  obtain ⟨c', hp', hkeep, ht', h⟩ :=
    G.exchange_exact hc hne hx hy hp hxt hyt ha hb (Or.inl ht)
  refine ⟨c', hp', hkeep, G.mem_miss.mpr ?_, h⟩
  intro f hf hfi heq
  rw [ht' f hf hfi] at heq
  exact G.mem_miss.mp ht f hf hfi ((Equiv.swap a b).injective
    (heq.trans (Equiv.swap_apply_left a b).symm))

end CD.Graph

end

/-! ## FanSwap -/

/-! # Switching outside the two-color component of the center -/

noncomputable section
open Finset
open scoped Classical

namespace CD.Graph

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)

/-- Keep the component through x fixed and interchange a and b everywhere
else. In the fixed component at most one vertex can be missing b. -/
theorem kempe {Δ : ℕ} {e : E} {c : E → Fin Δ}
    (hc : G.Coloring (univ.erase e) c) {x : V} {a b : Fin Δ}
    (ha : a ∈ G.miss e c x) (hb : b ∉ G.miss e c x) :
    ∃ (S : Finset V) (c' : E → Fin Δ), x ∈ S ∧ G.Coloring (univ.erase e) c' ∧
      (∀ f ∈ G.inc x, c' f = c f) ∧
      (∀ u i, i ≠ a → i ≠ b → i ∈ G.miss e c u → i ∈ G.miss e c' u) ∧
      (∀ u ∈ S, b ∈ G.miss e c u → b ∈ G.miss e c' u) ∧
      (∀ u ∉ S, b ∈ G.miss e c u → a ∈ G.miss e c' u) ∧
      (∀ u ∈ S, ∀ v ∈ S, b ∈ G.miss e c u → b ∈ G.miss e c v → u = v) := by
  let S := univ.filter (G.Connected e c a b x)
  have hS (u : V) : u ∈ S ↔ G.Connected e c a b x u := by simp [S]
  have hx := G.connected_refl e c a b x
  refine ⟨S, G.flipOutside e c a b x, (hS x).mpr hx, G.flip_coloring hc a b x,
    G.flip_keep hx, ?_, ?_, ?_, ?_⟩
  · exact fun _ _ hia hib hi => G.flip_other x hi hia hib
  · exact fun u hu hi => G.flip_keep_miss ((hS u).mp hu) hi
  · intro u hu hi
    simpa using G.flip_miss (mt (hS u).mpr hu) hi
  · intro u hu v hv hmu hmv
    have hxu : x ≠ u := fun h => hb (h.symm ▸ hmu)
    rcases G.connected_unique hc ((hS u).mp hu) ((hS v).mp hv) hxu
        (Or.inl ha) (Or.inr hmu) (Or.inr hmv) with hvx|hvu
    · exact (hb (hvx ▸ hmv)).elim
    · exact hvu.symm

end CD.Graph

end

/-! ## FanElementarity -/

/-! Elementarity of the fans with distinct leaves used for the degree bounds. -/

noncomputable section
open Finset
open scoped Classical
namespace CD.Graph

variable {V E : Type} [Fintype E] (G : Graph V E)
variable {Δ : ℕ} {x u y v : V} {e f : E} {c : E → Fin Δ} {I : Finset V}

theorem incident_choice {z : V} (hne : x ≠ y)
    (hx : e ∈ G.inc x) (hy : e ∈ G.inc y) (hz : e ∈ G.inc z) : z = x ∨ z = y := by
  rw [G.mem_inc] at hx hy hz
  rcases hx with hx|hx <;> rcases hy with hy|hy <;> rcases hz with hz|hz
    <;> first | exact Or.inl (hz.symm.trans hx) | exact Or.inr (hz.symm.trans hy)
              | exact (hne (hx.symm.trans hy)).elim

/-- Move the uncolored edge from xy to xv by copying the color of xv to xy. -/
theorem pivot (hc : G.Coloring (univ.erase e) c)
    (hne : x ≠ y) (hx : e ∈ G.inc x) (hy : e ∈ G.inc y)
    (hfx : f ∈ G.inc x) (hfe : f ≠ e) (hm : c f ∈ G.miss e c y) :
    G.Coloring (univ.erase f) (fun k => if k = e then c f else c k) := by
  have key {z : V} (hz : e ∈ G.inc z) {k : E} (hk : k ∈ G.inc z)
      (hkf : k ≠ f) (hke : k ≠ e) (h : c k = c f) : False := by
    rcases G.incident_choice hne hx hy hz with rfl | rfl
    · exact hkf (hc z k (mem_inter.mpr ⟨hk, mem_erase.mpr ⟨hke, mem_univ _⟩⟩)
        f (mem_inter.mpr ⟨hfx, mem_erase.mpr ⟨hfe, mem_univ _⟩⟩) h)
    · exact G.mem_miss.mp hm k hk hke h
  intro z j hj k hk heq
  dsimp only at heq
  simp only [mem_inter, mem_erase, mem_univ, and_true] at hj hk
  by_cases hje : j = e
  · subst j
    by_cases hke : k = e
    · exact hke.symm
    rw [if_pos rfl, if_neg hke] at heq
    exact (key hj.1 hk.1 hk.2 hke heq.symm).elim
  by_cases hke : k = e
  · subst k
    rw [if_neg hje, if_pos rfl] at heq
    exact (key hk.1 hj.1 hj.2 hje heq).elim
  rw [if_neg hje, if_neg hke] at heq
  exact hc z j (mem_inter.mpr ⟨hj.1, mem_erase.mpr ⟨hje, mem_univ _⟩⟩)
    k (mem_inter.mpr ⟨hk.1, mem_erase.mpr ⟨hke, mem_univ _⟩⟩) heq

/-- Move the blank to any leaf. All colors missing at the center or that
leaf remain missing there. Vertices outside the fan are untouched. -/
theorem shift_leaf (F : G.MultiFan x u e c I) (hc : G.Coloring (univ.erase e) c)
    {z : V} (hz : z ∈ I) :
    ∃ (g : E) (c' : E → Fin Δ), g ∈ G.inc x ∧ g ∈ G.inc z ∧
      G.Coloring (univ.erase g) c' ∧ G.miss e c x ⊆ G.miss g c' x ∧
      G.miss e c z ⊆ G.miss g c' z ∧
      ∀ w ∉ I, w ≠ x → ∀ k ∈ G.inc w, k ≠ e ∧ k ≠ g ∧ c' k = c k := by
  induction F generalizing z with
  | start hne hx hu =>
    obtain rfl := mem_singleton.mp hz
    refine ⟨e, c, hx, hu, hc, Subset.rfl, Subset.rfl, ?_⟩
    intro w hw hwx k hk
    have hke : k ≠ e := by
      intro h
      subst k
      exact (G.incident_choice hne hx hu hk).elim hwx (fun h => hw (mem_singleton.mpr h))
    exact ⟨hke,hke,rfl⟩
  | @step I F y v f hy hv hne hfx hfv hfe hm ih =>
    rcases mem_insert.mp hz with rfl | hz
    · obtain ⟨g, c', hgx, hgy, hc', cx, cy, ext⟩ := ih hy
      have hxy : x ≠ y := by
        intro h
        exact (MultiFan.base G F).2 (h.symm ▸ hy)
      obtain ⟨_, hfg, hcf⟩ := ext z hv hne.symm f hfv
      have hm' : c' f ∈ G.miss g c' y := hcf.symm ▸ cy hm
      let d := fun k => if k = g then c' f else c' k
      refine ⟨f, d, hfx, hfv, G.pivot hc' hxy hgx hgy hfx hfg hm', ?_, ?_, ?_⟩
      · intro i hi
        apply G.mem_miss.mpr
        intro k hk hkf
        dsimp [d]
        split
        · exact G.mem_miss.mp (cx hi) f hfx hfg
        · exact G.mem_miss.mp (cx hi) k hk (by assumption)
      · intro i hi
        apply G.mem_miss.mpr
        intro k hk _
        obtain ⟨hke, hkg, hck⟩ := ext z hv hne.symm k hk
        simpa [d, hkg, hck] using G.mem_miss.mp hi k hk hke
      · intro w hw hwx k hk
        obtain ⟨hke,hkg,hck⟩ := ext w (fun h => hw (mem_insert_of_mem h)) hwx k hk
        have hkf : k ≠ f := by
          intro h
          subst k
          exact (G.incident_choice hne hfx hfv hk).elim hwx
            (fun h => hw (mem_insert.mpr (Or.inl h)))
        exact ⟨hke,hkf,by simp [d,hkg,hck]⟩
    · obtain ⟨g,c',hgx,hgz,hc',cx,cz,ext⟩ := ih hz
      exact ⟨g,c',hgx,hgz,hc',cx,cz,
        fun w hw => ext w (fun h => hw (mem_insert_of_mem h))⟩

variable [Fintype V]

/-- No color missing at the center is missing at a leaf. -/
theorem center_disjoint (hc : G.Critical Δ) (hp : G.Coloring (univ.erase e) c)
    (F : G.MultiFan x u e c I) {z : V} (hz : z ∈ I) :
    Disjoint (G.miss e c x) (G.miss e c z) := by
  have hne : x ≠ z := fun h => (MultiFan.base G F).2 (h.symm ▸ hz)
  obtain ⟨g, d, hx, hz', hd, h₁, h₂, _⟩ := G.shift_leaf F hp hz
  exact (G.ends_disjoint hc hne hx hz' hd).mono h₁ h₂

/-- A swap of two colors away from the center preserves the fan.
At a step with color b, its parent must be in S. Otherwise the
newly missing color a would be missing there and at the center
of the already constructed prefix. -/
private theorem fan_of_swap (hc : G.Critical Δ) (F : G.MultiFan x u e c I)
    {a b : Fin Δ} {S : Finset V} {c' : E → Fin Δ}
    (ha : a ∈ G.miss e c x) (ha' : a ∈ G.miss e c' x)
    (hp' : G.Coloring (univ.erase e) c')
    (fix : ∀ f ∈ G.inc x, c' f = c f)
    (keep : ∀ z i, i ≠ a → i ≠ b → i ∈ G.miss e c z → i ∈ G.miss e c' z)
    (inside : ∀ z ∈ S, b ∈ G.miss e c z → b ∈ G.miss e c' z)
    (outside : ∀ z ∉ S, b ∈ G.miss e c z → a ∈ G.miss e c' z) :
    G.MultiFan x u e c' I := by
  induction F with
  | start hne hx hu => exact .start hne hx hu
  | @step I _ y v f hy hv hne hfx hfv hfe hm ih =>
    refine ih.step hy hv hne hfx hfv hfe ?_
    rw [fix f hfx]
    by_cases hb : c f = b
    · rw [hb] at hm ⊢
      apply inside _ _ hm
      by_contra h
      exact disjoint_left.mp (G.center_disjoint hc hp' ih hy) ha' (outside _ h hm)
    · exact keep _ _ (G.mem_miss.mp ha f hfx hfe) hb hm

/-- The multi-fan elementary lemma by the two-color interchange argument. -/
theorem fanElementary (hc : G.Critical Δ) : G.FanElementary Δ := by
  intro x u e c I hp F
  have hx : e ∈ G.inc x := by
    induction F with
    | start _ hx _ => exact hx
    | step _ _ _ _ _ _ _ _ ih => exact ih
  intro y hy' v hv' hne
  change Disjoint (G.miss e c y) (G.miss e c v)
  rcases mem_insert.mp hy' with rfl | hy <;> rcases mem_insert.mp hv' with rfl | hv
  · exact (hne rfl).elim
  · exact G.center_disjoint hc hp F hv
  · exact (G.center_disjoint hc hp F hy).symm
  rw [disjoint_left]
  intro b hby hbv
  have hb : b ∉ G.miss e c x :=
    fun h => disjoint_left.mp (G.center_disjoint hc hp F hy) h hby
  have hcard : 0 < ((G.miss e c x).card : ℚ) := by
    rw [G.miss_card hp, if_pos hx]
    linarith only [hc.max x]
  obtain ⟨a,ha⟩ := card_pos.mp (Nat.cast_pos.mp hcard)
  obtain ⟨S,c',_,hp',fix,keep,inside,outside,uniq⟩ := G.kempe hp ha hb
  have ha' : a ∈ G.miss e c' x := by
    apply G.mem_miss.mpr
    intro f hf hfe
    rw [fix f hf]
    exact G.mem_miss.mp ha f hf hfe
  have F' := G.fan_of_swap hc F ha ha' hp' fix keep inside outside
  have hS (z : V) (hz : z ∈ I) (h : b ∈ G.miss e c z) : z ∈ S := by
    by_contra hnot
    exact disjoint_left.mp (G.center_disjoint hc hp' F' hz) ha' (outside z hnot h)
  exact hne (uniq y (hS y hy hby) v (hS v hv hbv) hby hbv)

theorem fanData {H : ℚ} (hΔ : (Δ : ℚ) = 3*H-1) (hc : G.Critical Δ) :
    G.FanData H :=
  G.fanData_of_elementary hΔ hc (G.fanElementary hc)

end CD.Graph

end

/-! ## LocalChange -/

/-! Changing one color on an edge from y to a low vertex.
An auxiliary color missing at both x and t suffices, since the
two-color exchange preserves all colors at y, including the edge yz. -/

noncomputable section
open Finset
open scoped Classical

namespace CD.Graph

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)

variable {Δ : ℕ} {i e f : E} {c : E → Fin Δ} {x y z t : V} {H : ℚ}

omit [Fintype V] in
theorem put_color (hc : G.Coloring (univ.erase i) c)
    {b : Fin Δ} (hy : b ∈ G.miss i c y) (ht : b ∈ G.miss i c t)
    (hyt : y ≠ t) (hfy : f ∈ G.inc y) (hft : f ∈ G.inc t) :
    G.Coloring (univ.erase i) (fun g => if g = f then b else c g) := by
  intro v j hj k hk heq
  change (if j = f then b else c j) = (if k = f then b else c k) at heq
  have at_end (hv : f ∈ G.inc v) : b ∈ G.miss i c v := by
    rcases G.two_ends hyt hfy hft hv with rfl|rfl
    · exact hy
    · exact ht
  by_cases hjf : j = f
  · subst j
    by_cases hkf : k = f
    · exact hkf.symm
    rw [if_pos rfl, if_neg hkf] at heq
    exact (G.mem_miss.mp (at_end (mem_inter.mp hj).1) k
      (mem_inter.mp hk).1 (mem_erase.mp (mem_inter.mp hk).2).1 heq.symm).elim
  by_cases hkf : k = f
  · subst k
    rw [if_neg hjf, if_pos rfl] at heq
    exact (G.mem_miss.mp (at_end (mem_inter.mp hk).1) j
      (mem_inter.mp hj).1 (mem_erase.mp (mem_inter.mp hj).2).1 heq).elim
  rw [if_neg hjf, if_neg hkf] at heq
  exact hc v j hj k hk heq

private theorem common_missing (hc : G.Coloring (univ.erase i) c)
    (hix : i ∈ G.inc x) (hlt : G.d x + G.d t < (Δ : ℚ) + 1) :
    ∃ a, a ∈ G.miss i c x ∧ a ∈ G.miss i c t := by
  by_contra! h
  have dis : Disjoint (G.miss i c x) (G.miss i c t) :=
    disjoint_left.mpr fun a ha => h a ha
  have lim := color_limit dis
  rw [G.miss_card hc, G.miss_card hc, if_pos hix] at lim
  split at lim <;> linarith

set_option maxHeartbeats 750000 in
/-- If β occurs on yt with t low, make β missing at y while preserving
all colors at x, the color on yz and membership of β in the colorPool at z. -/
theorem free_at_y (cf : G.ColorFacts Δ x y i)
    (hc : G.Coloring (univ.erase i) c) (hd : G.d y ≤ (Δ : ℚ))
    (hlt : G.d x + G.d t < (Δ : ℚ) + 1)
    (hix : i ∈ G.inc x) (hiy : i ∈ G.inc y)
    (hxy : x ≠ y) (hxt : x ≠ t) (hyt : y ≠ t) (hyz : y ≠ z) (hzt : z ≠ t)
    (hey : e ∈ G.inc y) (hez : e ∈ G.inc z) (ha : c e ∈ G.miss i c x)
    (hfi : f ≠ i) (hfy : f ∈ G.inc y) (hft : f ∈ G.inc t)
    (hb : c f ∉ G.miss i c x) {S : Finset V} (hz : c f ∈ G.colorPool i c z S) :
    ∃ c' : E → Fin Δ, G.Coloring (univ.erase i) c' ∧ c' e ∈ G.miss i c' x ∧
      c f ∈ G.miss i c' y ∧ c f ∈ G.colorPool i c' z S := by
  obtain ⟨a,hax,hat⟩ := G.common_missing hc hix hlt
  have bpos : 0 < ((G.miss i c y).card : ℚ) := by
    rw [G.miss_card hc, if_pos hiy]
    linarith
  obtain ⟨b,hby⟩ := card_pos.mp (Nat.cast_pos.mp bpos)
  have hfa : c f ≠ a := fun h => hb (h.symm ▸ hax)
  have hfb : c f ≠ b := G.mem_miss.mp hby f hfy hfi
  obtain ⟨d,hdc,deq,dbt,dchg⟩ := cf.exchange c hc t a b hxt hyt hax hby hat
  have dby : b ∈ G.miss i d y := by
    refine G.mem_miss.mpr fun g hg hgi => ?_
    rw [deq _ (mem_union_right _ hg)]
    exact G.mem_miss.mp hby g hg hgi
  have dβ (g : E) : d g = c f ↔ c g = c f := by
    rcases dchg g with eq|⟨eq,eq'⟩|⟨eq,eq'⟩
    · rw [eq]
    · simp [eq,eq',hfa.symm,hfb.symm]
    · simp [eq,eq',hfa.symm,hfb.symm]
  have nfx : f ∉ G.inc x := by
    intro h
    exact (G.two_ends hyt hfy hft h).elim hxy hxt
  have nfz : f ∉ G.inc z := by
    intro h
    exact (G.two_ends hyt hfy hft h).elim hyz.symm hzt
  let d' : E → Fin Δ := fun g => if g = f then b else d g
  refine ⟨d', G.put_color hdc dby dbt hyt hfy hft, ?_, ?_, ?_⟩
  · have nef : e ≠ f := fun h => nfz (h ▸ hez)
    refine G.mem_miss.mpr fun g hg hgi => ?_
    have ngf : g ≠ f := fun h => nfx (h ▸ hg)
    change (if g = f then b else d g) ≠ (if e = f then b else d e)
    rw [if_neg ngf,if_neg nef,deq g (mem_union_left _ hg),deq e (mem_union_right _ hey)]
    exact G.mem_miss.mp ha g hg hgi
  · refine G.mem_miss.mpr fun g hg hgi heq => ?_
    by_cases eq : g = f
    · exact hfb (by simpa [d',eq] using heq.symm)
    have hh : d g = c f := by simpa [d',eq] using heq
    exact eq (hc y g (mem_inter.mpr ⟨hg,mem_erase.mpr ⟨hgi,mem_univ _⟩⟩)
      f (mem_inter.mpr ⟨hfy,mem_erase.mpr ⟨hfi,mem_univ _⟩⟩) ((dβ g).mp hh))
  · have same (g : E) (hg : g ∈ G.inc z) : d' g = c f ↔ c g = c f := by
      have ngf : g ≠ f := fun h => nfz (h ▸ hg)
      simpa [d',ngf] using dβ g
    rw [G.mem_pool] at hz ⊢
    rcases hz with h|⟨u,hu,g,hgi,hgz,hgu,hβ⟩
    · exact Or.inl (G.mem_miss.mpr fun g hg hgi h' =>
        G.mem_miss.mp h g hg hgi ((same g hg).mp h'))
    · exact Or.inr ⟨u,hu,g,hgi,hgz,hgu,(same g hgz).mpr hβ⟩

end CD.Graph

end

/-! ## DirectStep -/

/-! # The auxiliary color on page 7 and a direct step of type (A1)

The proof uses colorings with one deleted edge. A protected color is
preserved as a whole color class, excluding the respective blank edge. -/

noncomputable section
open Finset
open scoped Classical

namespace CD.Graph

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
variable {Δ : ℕ} {i e f : E} {x y z t : V} {c : E → Fin Δ}
variable {θ : Fin Δ} {Q : Finset (Fin Δ)}

def smallAt (Δ : ℕ) (x : V) : Prop := 3 * G.d x < (Δ : ℚ) + 1

def tinyOthers (Δ : ℕ) (x : V) : Finset V :=
  (univ.filter (G.smallAt Δ)).erase x

/-- Integrality of the degrees is important for the last unit of slack. -/
theorem small_budget (hx : G.smallAt Δ x) (ht : G.smallAt Δ t) :
    2 * G.d x + G.d t ≤ (Δ : ℚ) := by
  unfold smallAt at hx ht
  rw [G.d_eq] at hx ht
  rw [G.d_eq, G.d_eq]
  have hx' : 3 * (G.inc x).card < Δ + 1 := by exact_mod_cast hx
  have ht' : 3 * (G.inc t).card < Δ + 1 := by exact_mod_cast ht
  have h : 2 * (G.inc x).card + (G.inc t).card ≤ Δ := by omega
  exact_mod_cast h

/-- Spare color on page 7. The edge f at t has a color outside the candidate
set, so that at most d(t) - 1 of the candidates can occur there. -/
theorem auxiliary_color (hp : G.Coloring (univ.erase i) c)
    (hix : i ∈ G.inc x) (hx : G.smallAt Δ x) (ht : G.smallAt Δ t)
    (hQ : (Q.card : ℚ) ≤ G.d x + 1) (hfi : f ≠ i) (hft : f ∈ G.inc t)
    (hnot : c f ∉ G.miss i c x \ Q) :
    ∃ a ∈ G.miss i c x \ Q, a ∈ G.miss i c t := by
  by_contra! h
  let W := G.miss i c x \ Q
  have hs : insert (c f) W ⊆ ((G.inc t).erase i).image c := by
    apply insert_subset_iff.mpr
    refine ⟨mem_image.mpr ⟨f, mem_erase.mpr ⟨hfi, hft⟩, rfl⟩, ?_⟩
    intro a ha
    by_contra hn
    exact h a ha (mem_sdiff.mpr ⟨mem_univ _, hn⟩)
  have hc := ((card_le_card hs).trans card_image_le).trans
    (card_le_card (erase_subset _ _))
  rw [card_insert_of_not_mem hnot] at hc
  have hl : (W.card : ℚ) + 1 ≤ G.d t := by
    rw [G.d_eq]
    exact_mod_cast hc
  have hu : ((G.miss i c x).card : ℚ) ≤ W.card + (Q.card : ℚ) := by
    have he : G.miss i c x ⊆ W ∪ Q := by
      intro a ha
      by_cases hq : a ∈ Q
      · exact mem_union_right _ hq
      · exact mem_union_left _ (mem_sdiff.mpr ⟨ha, hq⟩)
    exact_mod_cast (card_le_card he).trans (card_union_le W Q)
  rw [G.miss_card hp, if_pos hix] at hu
  linarith only [hl, hu, hQ, G.small_budget hx ht]

/-- Make θ missing at t by an exchange avoiding every incidence at x
and y. Only θ and one color outside Q can change. -/
theorem make_missing (hc : G.Critical Δ) (hp : G.Coloring (univ.erase i) c)
    (hxy : x ≠ y) (hix : i ∈ G.inc x) (hiy : i ∈ G.inc y)
    (hx : G.smallAt Δ x) (ht : G.smallAt Δ t) (hxt : x ≠ t) (hyt : y ≠ t)
    (hθ : θ ∈ G.miss i c y) (hQ : (Q.card : ℚ) ≤ G.d x + 1)
    (hfi : f ≠ i) (hft : f ∈ G.inc t) (hnot : c f ∉ G.miss i c x \ Q) :
    ∃ a ∈ G.miss i c x \ Q, ∃ d : E → Fin Δ, G.Coloring (univ.erase i) d ∧
      (∀ g ∈ G.inc x ∪ G.inc y, d g = c g) ∧ θ ∈ G.miss i d t ∧
      (∀ g, d g = c g ∨ (c g = a ∧ d g = θ) ∨ (c g = θ ∧ d g = a)) := by
  obtain ⟨a,ha,hat⟩ := G.auxiliary_color hp hix hx ht hQ hfi hft hnot
  exact ⟨a, ha, G.exchange hc hxy hix hiy c hp t a θ hxt hyt (mem_sdiff.mp ha).1 hθ hat⟩

omit [Fintype V] in
/-- The missing set at the center does not change when moving the blank
between two edges there and transferring the old color in the opposite direction. -/
theorem pivot_miss (c : E → Fin Δ) (hix : i ∈ G.inc x) (hei : e ≠ i)
    (hex : e ∈ G.inc x) :
    G.miss e (fun k => if k = i then c e else c k) x = G.miss i c x := by
  ext a
  rw [G.mem_miss, G.mem_miss]
  constructor
  · intro hm k hk hki
    by_cases hke : k = e
    · subst k
      simpa using hm i hix hei.symm
    · simpa [hki] using hm k hk hke
  · intro hm k hk _
    split
    · exact hm e hex hei
    · exact hm k hk (by assumption)

/-- The small neighbor used for a color in Bᵧ is distinct from y. -/
theorem adjacent_not_small (hc : G.Critical Δ) (hxy : x ≠ y)
    (hix : i ∈ G.inc x) (hiy : i ∈ G.inc y) (hx : G.smallAt Δ x) :
    ¬ G.smallAt Δ y := by
  intro hy
  have hpos : 0 < G.mu x y := by
    rw [G.mu_eq hxy]
    exact Nat.cast_pos.mpr (card_pos.mpr ⟨i, mem_inter.mpr ⟨hix,hiy⟩⟩)
  linarith only [G.small_budget hx hy, G.d_nonneg x, G.critical_pair hc x y hpos, hpos]

omit [Fintype V] in
theorem same_miss {d : E → Fin Δ} (i : E) (hs : ∀ g ∈ G.inc x, d g = c g) :
    G.miss i d x = G.miss i c x := by
  ext a
  rw [G.mem_miss, G.mem_miss]
  exact ⟨fun h g hg hgi => (hs g hg) ▸ h g hg hgi,
    fun h g hg hgi => (hs g hg).symm ▸ h g hg hgi⟩

set_option maxHeartbeats 500000 in
/-- Preliminary part of (A1). If β occurs at y then it occurs on an
edge to another small vertex. Replace it by θ after freeing θ there. -/
theorem direct_free (hc : G.Critical Δ) (hp : G.Coloring (univ.erase i) c)
    (hxy : x ≠ y) (hix : i ∈ G.inc x) (hiy : i ∈ G.inc y) (hx : G.smallAt Δ x)
    (hθ : θ ∈ G.miss i c y) (hQ : (Q.card : ℚ) ≤ G.d x + 1)
    {β : Fin Δ} (hβx : β ∉ G.miss i c x)
    (hβ : β ∈ G.colorPool i c y (G.tinyOthers Δ x)) :
    ∃ d : E → Fin Δ, G.Coloring (univ.erase i) d ∧ (∀ g ∈ G.inc x, d g = c g) ∧
      β ∈ G.miss i d y ∧
      (∀ a, a ≠ β → a ≠ θ → a ∉ G.miss i c x \ Q → ∀ k, d k = a ↔ c k = a) := by
  rcases G.mem_pool.mp hβ with h | ⟨t, ht, f, hfi, hfy, hft, hcf⟩
  · exact ⟨c, hp, fun _ _ => rfl, h, fun _ _ _ _ _ => Iff.rfl⟩
  obtain ⟨htx, ht'⟩ := mem_erase.mp ht
  have hsmall : G.smallAt Δ t := (mem_filter.mp ht').2
  have hyt : y ≠ t := fun he => G.adjacent_not_small hc hxy hix hiy hx (he.symm ▸ hsmall)
  have hf : c f ∉ G.miss i c x \ Q := by
    rw [hcf]
    exact fun h => hβx (mem_sdiff.mp h).1
  obtain ⟨a, ha, d, hd, hfix, hdt, changes⟩ :=
    G.make_missing hc hp hxy hix hiy hx hsmall htx.symm hyt hθ hQ hfi hft hf
  have hdy : θ ∈ G.miss i d y := by
    rw [G.same_miss (c := c) i (fun g hg => hfix g (mem_union_right _ hg))]
    exact hθ
  have hfx : f ∉ G.inc x :=
    fun hg => (G.two_ends hyt hfy hft hg).elim hxy htx.symm
  let d' (k : E) := if k = f then θ else d k
  refine ⟨d', G.put_color hd hdy hdt hyt hfy hft, ?_, ?_, ?_⟩
  · intro k hk
    have hne : k ≠ f := fun h => hfx (h ▸ hk)
    exact (if_neg hne).trans (hfix k (mem_union_left _ hk))
  · apply G.mem_miss.mpr
    intro k hky hki heq
    by_cases hk : k = f
    · have hθβ : θ = β := by simpa [d',hk] using heq
      exact G.mem_miss.mp hθ f hfy hfi (hcf.trans hθβ.symm)
    · have heq' : d k = β := by simpa [d',hk] using heq
      rw [hfix k (mem_union_right _ hky)] at heq'
      exact hk (hp y k (mem_inter.mpr ⟨hky, mem_erase.mpr ⟨hki, mem_univ _⟩⟩)
        f (mem_inter.mpr ⟨hfy, mem_erase.mpr ⟨hfi, mem_univ _⟩⟩) (heq'.trans hcf.symm))
  · intro j hjβ hjθ hj k
    have hja : j ≠ a := fun h => hj (h.symm ▸ ha)
    by_cases hk : k = f
    · simp [d',hk,hcf,hjθ.symm,hjβ.symm]
    simp only [d', if_neg hk]
    rcases changes k with h|⟨h,h'⟩|⟨h,h'⟩
    · rw [h]
    · simp [h,h',hja.symm,hjθ.symm]
    · simp [h,h',hja.symm,hjθ.symm]

/-- One complete reduction of type (A1) of Lemma 4.1. Besides the
two specified colors only colors in A outside Q can change. -/
theorem direct_step (hc : G.Critical Δ) (hp : G.Coloring (univ.erase i) c)
    (hxy : x ≠ y) (hix : i ∈ G.inc x) (hiy : i ∈ G.inc y) (hx : G.smallAt Δ x)
    (hθ : θ ∈ G.miss i c y) (hQ : (Q.card : ℚ) ≤ G.d x + 1)
    (hei : e ≠ i) (hex : e ∈ G.inc x)
    (hβ : c e ∈ G.colorPool i c y (G.tinyOthers Δ x)) :
    ∃ d : E → Fin Δ, G.Coloring (univ.erase e) d ∧ G.miss e d x = G.miss i c x ∧
      (∀ a, a ≠ c e → a ≠ θ → a ∉ G.miss i c x \ Q → ∀ f,
        (f ≠ e ∧ d f = a) ↔ (f ≠ i ∧ c f = a)) := by
  have hβx : c e ∉ G.miss i c x := fun h => G.mem_miss.mp h e hex hei rfl
  obtain ⟨d, hd, hfix, hβy, hpres⟩ := G.direct_free hc hp hxy hix hiy hx hθ hQ hβx hβ
  have he := hfix e hex
  have hde : d e ∈ G.miss i d y := he.symm ▸ hβy
  refine ⟨fun k => if k = i then d e else d k, G.pivot hd hxy hix hiy hex hei hde,
    (G.pivot_miss d hix hei hex).trans (G.same_miss i hfix), ?_⟩
  intro a hβa hθa ha k
  by_cases hki : k = i
  · simp [hki,he,hβa.symm]
  by_cases hke : k = e
  · simp [hke,he,hβa.symm]
  simp only [if_neg hki]
  exact and_congr (iff_of_true hke hki) (hpres a hβa hθa ha k)

end CD.Graph

end

/-! ## Pivot -/

/-! Moving the uncolored edge at x preserves every color pool at all
colors other than the one moved. -/

noncomputable section
open Finset
open scoped Classical
namespace CD.Graph

variable {V E : Type} [Fintype E] (G : Graph V E)
variable {Δ : ℕ} {x y : V} {i j : E} {c d : E → Fin Δ}

/-- An unchanged color class preserves membership in a pool, even if the
two colorings leave different edges blank. -/
theorem pool_of_class {β : Fin Δ}
    (h : ∀ f, (f ≠ i ∧ c f = β) ↔ (f ≠ j ∧ d f = β)) (v : V) (S : Finset V) :
    β ∈ G.colorPool i c v S ↔ β ∈ G.colorPool j d v S := by
  rw [G.mem_pool,G.mem_pool]
  apply or_congr
  · rw [G.mem_miss,G.mem_miss]
    constructor
    · intro hm f hfv hfj heq
      obtain ⟨hfi,he⟩ := (h f).mpr ⟨hfj,heq⟩
      exact hm f hfv hfi he
    · intro hm f hfv hfi heq
      obtain ⟨hfj,he⟩ := (h f).mp ⟨hfi,heq⟩
      exact hm f hfv hfj he
  · constructor
    · rintro ⟨t,ht,f,hfi,hfv,hft,heq⟩
      obtain ⟨hfj,he⟩ := (h f).mp ⟨hfi,heq⟩
      exact ⟨t,ht,f,hfj,hfv,hft,he⟩
    · rintro ⟨t,ht,f,hfj,hfv,hft,heq⟩
      obtain ⟨hfi,he⟩ := (h f).mpr ⟨hfj,heq⟩
      exact ⟨t,ht,f,hfi,hfv,hft,he⟩

/-- Pivot from the uncolored edge i to an incident edge j whose color is
missing at y. The missing set at the common end x stays fixed. -/
theorem pivot_pool (hxy : x ≠ y) (hix : i ∈ G.inc x) (hiy : i ∈ G.inc y)
    (hjx : j ∈ G.inc x) (hji : j ≠ i)
    (hc : G.Coloring (univ.erase i) c) (hθ : c j ∈ G.miss i c y) :
    ∃ d : E → Fin Δ, G.Coloring (univ.erase j) d ∧ d i = c j ∧
      (∀ f, f ≠ i → d f = c f) ∧ G.miss i c x = G.miss j d x ∧
      (∀ (v : V) (S : Finset V) (β : Fin Δ), β ≠ c j →
        (β ∈ G.colorPool i c v S ↔ β ∈ G.colorPool j d v S)) := by
  let d := fun f => if f = i then c j else c f
  refine ⟨d, G.pivot hc hxy hix hiy hjx hji hθ, if_pos rfl, fun _ h => if_neg h,
    (G.pivot_miss c hix hji hjx).symm, ?_⟩
  intro v S β hβ
  refine G.pool_of_class (fun f => ?_) v S
  by_cases hfi : f = i
  · simp [d,hfi,hβ.symm]
  by_cases hfj : f = j
  · simp [d,hfj,hβ.symm]
  simp [d,hfi,hfj]

end CD.Graph

end

/-! ## LocalProof -/

/-! Local color separation and its numerical consequences for the two ends
of the second edge of a fan starting at a small vertex. -/

noncomputable section
open Finset
open scoped Classical

namespace CD.Graph

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)

variable {Δ : ℕ} {i e : E} {c : E → Fin Δ} {x y z : V} {H : ℚ}

private theorem fan_high (cf : G.ColorFacts Δ x y i)
    (hd : ∀ v, G.d v ≤ 3*H-1) (hx : G.d x < H)
    (hΔ : (Δ : ℚ) = 3*H-1) (hxy : x ≠ y) (hix : i ∈ G.inc x) (hiy : i ∈ G.inc y)
    (hc : G.Coloring (univ.erase i) c) (hyz : y ≠ z)
    (hei : e ≠ i) (hey : e ∈ G.inc y) (hez : e ∈ G.inc z)
    (ha : c e ∈ G.miss i c x) :
    2*H ≤ G.d y ∧ 2*H ≤ G.d z := by
  have hxz : x ≠ z := fun h => G.mem_miss.mp ha e (h.symm ▸ hez) hei rfl
  have niz : i ∉ G.inc z := fun h => (G.two_ends hxy hix hiy h).elim hxz.symm hyz.symm
  obtain ⟨s,t,u⟩ := cf.fan c hc z e hxz hyz hei hey hez ha
  have hl := color_limit_three s t u
  rw [G.miss_card hc, G.miss_card hc, G.miss_card hc, if_pos hix, if_pos hiy, if_neg niz] at hl
  constructor <;> linarith only [hx, hΔ, hl, hd y, hd z]

/-- The fourth vertex on the Kierstead path cannot be low. This also
covers the possible return edge to x when the last color is missing at x. -/
private theorem avoid_z (cf : G.ColorFacts Δ x y i)
    (hx : G.d x < H) (hΔ : (Δ : ℚ) = 3*H-1)
    (hy : 2*H ≤ G.d y) (hz : 2*H ≤ G.d z)
    (hxz : x ≠ z) (hyz : y ≠ z) (hc : G.Coloring (univ.erase i) c)
    (hei : e ≠ i) (hey : e ∈ G.inc y) (hez : e ∈ G.inc z)
    (ha : c e ∈ G.miss i c x)
    {S : Finset V} (hs : ∀ t ∈ S, G.d t < 2*H)
    {b : Fin Δ} (hb : b ∈ G.miss i c x ∪ G.miss i c y)
    (hxb : x ∈ S → b ∈ G.miss i c x) :
    b ∉ G.colorPool i c z S := by
  intro h
  rcases G.mem_pool.mp h with h|⟨t,ht,f,hfi,hfz,hft,rfl⟩
  · obtain ⟨_,s,u⟩ := cf.fan c hc z e hxz hyz hei hey hez ha
    exact disjoint_left.mp (disjoint_union_left.mpr ⟨s,u⟩) hb h
  · have hxt : x ≠ t := fun eq =>
      G.mem_miss.mp (hxb (eq.symm ▸ ht)) f (eq.symm ▸ hft) hfi rfl
    have hyt : y ≠ t := fun eq => hy.not_gt (eq.symm ▸ hs t ht)
    have hzt : z ≠ t := fun eq => hz.not_gt (eq.symm ▸ hs t ht)
    have bound := cf.kier c hc z t e f hxz hyz hxt hyt hzt hei hey hez hfi hfz hft ha hb
    linarith only [bound,hx,hΔ,hs t ht]

set_option maxHeartbeats 1200000 in
/-- Lemma 2.3, before deriving the local coloring facts from criticality.
Both the single-vertex and combined bounds are counted in the original coloring. -/
theorem local_good_aux (cf : G.ColorFacts Δ x y i)
    (hh : 1 ≤ H) (hd : ∀ v, G.d v ≤ 3*H-1) (hx : G.d x < H)
    (hΔ : (Δ : ℚ) = 3*H-1) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hix : i ∈ G.inc x) (hiy : i ∈ G.inc y) (hc : G.Coloring (univ.erase i) c)
    (hei : e ≠ i) (hey : e ∈ G.inc y) (hez : e ∈ G.inc z)
    (ha : c e ∈ G.miss i c x) :
    2*H ≤ G.d y ∧ 2*H ≤ G.d z ∧
    G.ell H y ≤ G.d x - 1 ∧ G.ell H z ≤ G.d x - 1 ∧
    G.ell H y + G.ell H z ≤ G.d x - 2 + G.mu x y + G.mu x z ∧
    Disjoint (G.miss i c x) (G.colorPool i c y (G.lows H)) ∧
    Disjoint (G.miss i c x) (G.colorPool i c z (G.lows H)) ∧
    Disjoint (G.colorPool i c y ((G.lows H).erase x))
      (G.colorPool i c z ((G.lows H).erase x)) := by
  obtain ⟨hy,hz⟩ := G.fan_high cf hd hx hΔ hxy hix hiy hc hyz hei hey hez ha
  have hx' : G.d x < 2*H := by linarith
  have niz : i ∉ G.inc z := fun h => (G.two_ends hxy hix hiy h).elim hxz.symm hyz.symm
  have ay : Disjoint (G.miss i c x) (G.colorPool i c y (G.lows H)) := by
    refine disjoint_left.mpr fun b hb hp => ?_
    rcases G.mem_pool.mp hp with hp|⟨t,ht,f,hfi,hfy,hft,rfl⟩
    · exact disjoint_left.mp (cf.fan c hc z e hxz hyz hei hey hez ha).1 hb hp
    · have ht' := G.mem_lows.mp ht
      have hyt : y ≠ t := fun h => hy.not_gt (h.symm ▸ ht')
      exact (not_le_of_gt ht') (G.fan_high cf hd hx hΔ hxy hix hiy hc hyt hfi hfy hft hb).2
  have az : Disjoint (G.miss i c x) (G.colorPool i c z (G.lows H)) := by
    refine disjoint_left.mpr fun b hb => ?_
    exact G.avoid_z cf hx hΔ hy hz hxz hyz hc hei hey hez ha
      (fun _ ht => G.mem_lows.mp ht) (mem_union_left _ hb) (fun _ => hb)
  let S := (G.lows H).erase x
  have sub (v : V) : G.colorPool i c v S ⊆ G.colorPool i c v (G.lows H) := by
    intro b hb
    rw [G.mem_pool] at hb ⊢
    rcases hb with h|⟨t,ht,h⟩
    · exact Or.inl h
    · exact Or.inr ⟨t,(mem_erase.mp ht).2,h⟩
  have hS : ∀ t ∈ S, G.d t < 2*H := fun _ ht => G.mem_lows.mp (mem_erase.mp ht).2
  have nox : x ∉ S := fun h => (mem_erase.mp h).1 rfl
  have yz : Disjoint (G.colorPool i c y S) (G.colorPool i c z S) := by
    refine disjoint_left.mpr fun b hb hz' => ?_
    have nb : b ∉ G.miss i c x := fun h => disjoint_left.mp ay h (sub y hb)
    rcases G.mem_pool.mp hb with hb|⟨t,ht,f,hfi,hfy,hft,rfl⟩
    · exact G.avoid_z cf hx hΔ hy hz hxz hyz hc hei hey hez ha hS
        (mem_union_right _ hb) (fun h => (nox h).elim) hz'
    · have hxt := (mem_erase.mp ht).1.symm
      have hyt : y ≠ t := fun h => hy.not_gt (h.symm ▸ hS t ht)
      have hzt : z ≠ t := fun h => hz.not_gt (h.symm ▸ hS t ht)
      obtain ⟨c',hc',ha',hm',hz''⟩ := G.free_at_y cf hc (by linarith [hd y])
        (by linarith [hS t ht]) hix hiy hxy hxt hyt hyz hzt hey hez ha hfi hfy hft nb hz'
      exact G.avoid_z cf hx hΔ hy hz hxz hyz hc' hei hey hez ha' hS
        (mem_union_right _ hm') (fun h => (nox h).elim) hz''
  have l := color_limit ay
  have r := color_limit az
  have total := color_limit_three (Disjoint.mono_right (sub y) ay)
    (Disjoint.mono_right (sub z) az) yz
  rw [G.miss_card hc, if_pos hix, G.pool_lows hc hΔ hx' hix hy] at l
  rw [G.miss_card hc, if_pos hix, G.pool_lows hc hΔ hx' hix hz] at r
  unfold S at total
  rw [G.miss_card hc, if_pos hix, G.pool_erase hc hΔ hx' hix hy, if_pos hiy,
    G.pool_erase hc hΔ hx' hix hz, if_neg niz] at total
  exact ⟨hy,hz,by linarith only [l],by linarith only [r],by linarith only [total],ay,az,yz⟩

end CD.Graph

end

/-! ## KierFinal -/

/-! # The final recoloring on a four-vertex Kierstead path -/

noncomputable section
open Finset
open scoped Classical

namespace CD.Graph

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)

/-- A path x,y,z,t cannot have the color of yz missing at both x and t
and the color of zt missing at y. Move the blank twice, first to yz
and then to zt, where both endpoints now miss the original color of yz. -/
theorem kier_final {Δ : ℕ} (hc : G.Critical Δ) {x y z t : V} {i e f : E} {c : E → Fin Δ}
    (hp : G.Coloring (univ.erase i) c) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hxt : x ≠ t) (hyt : y ≠ t) (hzt : z ≠ t) (hix : i ∈ G.inc x) (hiy : i ∈ G.inc y)
    (hei : e ≠ i) (hey : e ∈ G.inc y) (hez : e ∈ G.inc z)
    (hfi : f ≠ i) (hfz : f ∈ G.inc z) (hft : f ∈ G.inc t)
    (ha : c e ∈ G.miss i c x) (hb : c f ∈ G.miss i c y) (hat : c e ∈ G.miss i c t) :
    False := by
  have hab := G.mem_miss.mp hb e hey hei
  have hfe : f ≠ e := fun h => hab (congrArg c h.symm)
  have hiz : i ∉ G.inc z := fun h =>
    (G.incident_choice hxy hix hiy h).elim hxz.symm hyz.symm
  have hit : i ∉ G.inc t := fun h =>
    (G.incident_choice hxy hix hiy h).elim hxt.symm hyt.symm
  have het : e ∉ G.inc t := fun h =>
    (G.incident_choice hyz hey hez h).elim hyt.symm hzt.symm
  let c₁ (k : E) := if k = i then c e else c k
  have hp₁ : G.Coloring (univ.erase e) c₁ := G.pivot hp hxy.symm hiy hix hey hei ha
  have hf₁ : c₁ f = c f := if_neg hfi
  have hb₁ : c₁ f ∈ G.miss e c₁ y := by
    rw [hf₁, G.mem_miss]
    intro k hky _
    by_cases h : k = i
    · simpa [c₁,h] using hab
    · simpa [c₁,h] using G.mem_miss.mp hb k hky h
  have haz₁ : c e ∈ G.miss e c₁ z := by
    apply G.mem_miss.mpr
    intro k hk hke hcol
    have hki : k ≠ i := fun h => hiz (h ▸ hk)
    rw [show c₁ k = c k from if_neg hki] at hcol
    exact hke (hp z k (mem_inter.mpr ⟨hk, mem_erase.mpr ⟨hki, mem_univ _⟩⟩)
      e (mem_inter.mpr ⟨hez, mem_erase.mpr ⟨hei, mem_univ _⟩⟩) hcol)
  let c₂ (k : E) := if k = e then c₁ f else c₁ k
  have hp₂ : G.Coloring (univ.erase f) c₂ := G.pivot hp₁ hyz.symm hez hey hfz hfe hb₁
  have haz₂ : c e ∈ G.miss f c₂ z := by
    apply G.mem_miss.mpr
    intro k hk _
    by_cases h : k = e
    · simpa [c₂,h,hf₁] using hab.symm
    · simpa [c₂,h] using G.mem_miss.mp haz₁ k hk h
  have hat₂ : c e ∈ G.miss f c₂ t := by
    apply G.mem_miss.mpr
    intro k hk _
    have hki : k ≠ i := fun h => hit (h ▸ hk)
    have hke : k ≠ e := fun h => het (h ▸ hk)
    simpa [c₂,c₁,hki,hke] using G.mem_miss.mp hat k hk hki
  exact disjoint_left.mp (G.ends_disjoint hc hzt hfz hft hp₂) haz₂ hat₂

end CD.Graph

end

/-! ## KierSpare -/

/-! Two elementary missing-color counts for a four-vertex path. -/
noncomputable section
open Finset
open scoped Classical

namespace CD.Graph
variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)

theorem miss_nonempty {Δ : ℕ} (hc : G.Critical Δ) {y : V} {i : E}
    {c : E → Fin Δ} (hy : i ∈ G.inc y) (hp : G.Coloring (univ.erase i) c) :
    (G.miss i c y).Nonempty := by
  have h : 0 < ((G.miss i c y).card : ℚ) := by
    rw [G.miss_card hp, if_pos hy]
    linarith only [hc.max y]
  exact card_pos.mp (Nat.cast_pos.mp h)

/-- If the two missing sets together have size greater than Δ and omit a
common color δ, their intersection contains a color different from a. -/
theorem kier_spare {Δ : ℕ} (hc : G.Critical Δ) {x y t : V} {i : E} {c : E → Fin Δ}
    (hne : x ≠ y) (hx : i ∈ G.inc x) (hy : i ∈ G.inc y) (hp : G.Coloring (univ.erase i) c)
    (hd : G.d x + G.d t < (Δ : ℚ) + 1) {δ : Fin Δ}
    (hδ : δ ∈ G.miss i c y) (hn : δ ∉ G.miss i c t) (a : Fin Δ) :
    ∃ γ ∈ G.miss i c x, γ ∈ G.miss i c t ∧ γ ≠ a := by
  have dx : δ ∉ G.miss i c x :=
    fun h => disjoint_left.mp (G.ends_disjoint hc hne hx hy hp) h hδ
  have hδ' : δ ∉ G.miss i c x ∪ G.miss i c t := by simp [dx, hn]
  have hb := card_le_card (subset_univ (insert δ (G.miss i c x ∪ G.miss i c t)))
  rw [card_insert_of_not_mem hδ', card_univ, Fintype.card_fin] at hb
  by_contra hn'
  have hi : G.miss i c x ∩ G.miss i c t ⊆ ({a} : Finset (Fin Δ)) := by
    intro γ hγ
    obtain ⟨h1,h2⟩ := mem_inter.mp hγ
    exact mem_singleton.mpr (Classical.byContradiction fun h => hn' ⟨γ,h1,h2,h⟩)
  have hci := card_le_card hi
  rw [card_singleton] at hci
  have hct := card_union_add_card_inter (G.miss i c x) (G.miss i c t)
  have hsum : (G.miss i c x).card + (G.miss i c t).card ≤ Δ := by omega
  have hs : ((G.miss i c x).card : ℚ) + (G.miss i c t).card ≤ Δ := by exact_mod_cast hsum
  rw [G.miss_card hp, G.miss_card hp, if_pos hx] at hs
  split at hs <;> linarith only [hd, hs]

end CD.Graph

end

/-! ## Kierstead -/

/-!
# The end degrees of a four-vertex Kierstead path

KiersteadSum.lean proves the full four-degree inequality.
The discharging proof only needs d(x) + d(t) ≥ Δ + 1 for the path
x, y, z, t. We derive this directly by Kempe exchanges. Write X, Y, T
for the missing colors at x, y, t respectively. Write i = xy, e = yz,
f = zt, with i blank, α = c(e) ∈ X and c(f) ∈ X ∪ Y.

If the bound fails, every δ ∈ Y present at t permits a choice of
γ ∈ X ∩ T different from α. Swapping γ and δ off the component of x
then makes δ missing at t. The edges at x and y stay fixed throughout.
-/
noncomputable section
open Finset
open scoped Classical

namespace CD.Graph

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)

/-- Basic data retained by each change under the contrary degree hypothesis. -/
private structure Arm {Δ : ℕ} (x y z t : V) (i e f : E) (c : E → Fin Δ) : Prop where
  hc : G.Critical Δ
  hd : G.d x + G.d t < (Δ : ℚ) + 1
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

namespace Arm

variable {G} {Δ : ℕ} {x y z t : V} {i e f : E} {c : E → Fin Δ}
    (p : G.Arm x y z t i e f c)
include p

private theorem distinct : c f ≠ c e := by
  intro h
  have hfe := p.hp z f (mem_inter.mpr ⟨p.hfz, mem_erase.mpr ⟨p.hfi, mem_univ _⟩⟩)
    e (mem_inter.mpr ⟨p.hez, mem_erase.mpr ⟨p.hei, mem_univ _⟩⟩) h
  have het : e ∈ G.inc t := hfe ▸ p.hft
  exact (G.incident_choice p.hyz p.hey p.hez het).elim p.hyt.symm p.hzt.symm

private theorem change {a b : Fin Δ} (ha : a ∈ G.miss i c x) (hb : b ∈ G.miss i c y)
    (ht : a ∈ G.miss i c t ∨ b ∈ G.miss i c t) :
    ∃ c' : E → Fin Δ, G.Arm x y z t i e f c' ∧ c' e = c e ∧
      c' f = Equiv.swap a b (c f) ∧ G.miss i c' x = G.miss i c x ∧
      G.miss i c' y = G.miss i c y ∧
      (∀ γ ∈ G.miss i c t, Equiv.swap a b γ ∈ G.miss i c' t) := by
  obtain ⟨c', hp, hkeep, ht', _⟩ :=
    G.exchange_exact p.hc p.hxy p.hix p.hiy p.hp p.hxt p.hyt ha hb ht
  have preserve (v : V) (hv : G.inc v ⊆ G.inc x ∪ G.inc y) :
      G.miss i c' v = G.miss i c v := by
    ext k
    rw [G.mem_miss, G.mem_miss]
    exact ⟨fun h g hg hgi => (hkeep g (hv hg)) ▸ h g hg hgi,
      fun h g hg hgi => (hkeep g (hv hg)).symm ▸ h g hg hgi⟩
  have hx := preserve x subset_union_left
  have hy := preserve y subset_union_right
  have he := hkeep e (mem_union.mpr (Or.inr p.hey))
  have hα : c' e ∈ G.miss i c' x := by rw [he, hx]; exact p.ha
  refine ⟨c', { p with hp := hp, ha := hα }, he, ht' f p.hft p.hfi, hx, hy, ?_⟩
  intro γ hγ
  apply G.mem_miss.mpr
  intro g hg hgi h
  rw [ht' g hg hgi] at h
  exact G.mem_miss.mp hγ g hg hgi ((Equiv.swap a b).injective h)

/-- If f has color in X, make a color of Y missing at t. This keeps
the color of f and preserves the absence of α at t whenever it holds. -/
private theorem prepare (hb : c f ∈ G.miss i c x) :
    ∃ (c' : E → Fin Δ) (δ : Fin Δ), G.Arm x y z t i e f c' ∧
      c' f ∈ G.miss i c' x ∧ δ ∈ G.miss i c' y ∧ δ ∈ G.miss i c' t ∧
      (c e ∈ G.miss i c t → c' e ∈ G.miss i c' t) := by
  obtain ⟨δ, hδ⟩ := G.miss_nonempty p.hc p.hiy p.hp
  by_cases hd : δ ∈ G.miss i c t
  · exact ⟨c, δ, p, hb, hδ, hd, id⟩
  obtain ⟨γ, hg, hgt, hga⟩ :=
    G.kier_spare p.hc p.hxy p.hix p.hiy p.hp p.hd hδ hd (c e)
  obtain ⟨c', p', he, hf, hx, hy, ht⟩ := p.change hg hδ (Or.inl hgt)
  have hbg := G.mem_miss.mp hgt f p.hft p.hfi
  have hbd : c f ≠ δ := fun h =>
    disjoint_left.mp (G.ends_disjoint p.hc p.hxy p.hix p.hiy p.hp) (h ▸ hb) hδ
  have had := G.mem_miss.mp hδ e p.hey p.hei
  refine ⟨c', δ, p', ?_, ?_, ?_, ?_⟩
  · rw [hf, Equiv.swap_apply_of_ne_of_ne hbg hbd, hx]
    exact hb
  · rw [hy]
    exact hδ
  · simpa only [Equiv.swap_apply_left] using ht γ hgt
  · intro hat
    rw [he]
    simpa only [Equiv.swap_apply_of_ne_of_ne hga.symm had] using ht (c e) hat

/-- Once α is missing at t, change the color of f to one in Y. The
two pivots of the final recoloring now yield a contradiction. -/
private theorem finish (hb : c f ∈ G.miss i c x) (hat : c e ∈ G.miss i c t) : False := by
  obtain ⟨c', δ, p', hb', hδ, hδt, ha⟩ := p.prepare hb
  obtain ⟨c'', q, he, hf, _, hy, ht⟩ := p'.change hb' hδ (Or.inr hδt)
  have hb'' : c'' f ∈ G.miss i c'' y := by
    rw [hf, Equiv.swap_apply_left, hy]
    exact hδ
  have hat' : c'' e ∈ G.miss i c'' t := by
    rw [he]
    have had := G.mem_miss.mp hδ e p'.hey p'.hei
    simpa only [Equiv.swap_apply_of_ne_of_ne p'.distinct.symm had] using ht (c' e) (ha hat)
  exact G.kier_final q.hc q.hp q.hxy q.hxz q.hyz q.hxt q.hyt q.hzt q.hix q.hiy
    q.hei q.hey q.hez q.hfi q.hfz q.hft q.ha hb'' hat'

/-- Make α missing at t by exchanging it with an absent color of Y. -/
private theorem fromX (hb : c f ∈ G.miss i c x) : False := by
  obtain ⟨c', δ, p', hb', hδ, hδt, _⟩ := p.prepare hb
  obtain ⟨c'', q, he, hf, hx, _, ht⟩ := p'.change p'.ha hδ (Or.inr hδt)
  apply q.finish
  · have hbd := G.mem_miss.mp hδt f p'.hft p'.hfi
    rw [hf, Equiv.swap_apply_of_ne_of_ne p'.distinct hbd, hx]
    exact hb'
  · rw [he]
    simpa only [Equiv.swap_apply_right] using ht δ hδt

/-- Reduce the case where f has color in Y to the preceding case. -/
private theorem fromY (hb : c f ∈ G.miss i c y) : False := by
  have hn : c f ∉ G.miss i c t := fun h => G.mem_miss.mp h f p.hft p.hfi rfl
  obtain ⟨γ, hg, hgt, _⟩ :=
    G.kier_spare p.hc p.hxy p.hix p.hiy p.hp p.hd hb hn (c e)
  obtain ⟨_, q, _, hf, hx, _, _⟩ := p.change hg hb (Or.inl hgt)
  apply q.fromX
  rw [hf, Equiv.swap_apply_right, hx]
  exact hg

end Arm

/-- Endpoint form of the four-vertex Kierstead path bound. -/
theorem kierstead {Δ : ℕ} (hc : G.Critical Δ) {x y : V} {i : E}
    (hne : x ≠ y) (hx : i ∈ G.inc x) (hy : i ∈ G.inc y) :
    ∀ (c : E → Fin Δ), G.Coloring (univ.erase i) c →
    ∀ (z t : V) (e f : E), x ≠ z → y ≠ z → x ≠ t → y ≠ t → z ≠ t →
    e ≠ i → e ∈ G.inc y → e ∈ G.inc z → f ≠ i → f ∈ G.inc z → f ∈ G.inc t →
    c e ∈ G.miss i c x → c f ∈ G.miss i c x ∪ G.miss i c y →
    (Δ : ℚ) + 1 ≤ G.d x + G.d t := by
  intro c hp z t e f hxz hyz hxt hyt hzt hei hey hez hfi hfz hft ha hb
  by_contra! hd
  have p : G.Arm x y z t i e f c :=
    ⟨hc, hd, hp, hne, hxz, hyz, hxt, hyt, hzt, hx, hy, hei, hey, hez, hfi, hfz, hft, ha⟩
  exact (mem_union.mp hb).elim p.fromX p.fromY

end CD.Graph

end

/-! ## Local -/

/-! Lemma 2.3. All coloring inputs in this deduction follow from criticality. -/

noncomputable section
open Finset
open scoped Classical

namespace CD.Graph

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)

theorem colorFacts {Δ : ℕ} (crit : G.Critical Δ) {x y : V} {i : E}
    (hxy : x ≠ y) (hix : i ∈ G.inc x) (hiy : i ∈ G.inc y) :
    G.ColorFacts Δ x y i := by
  refine ⟨?_, G.kierstead crit hxy hix hiy, G.exchange crit hxy hix hiy⟩
  intro c hc z e hxz hyz hei hey hez ha
  have first : G.MultiFan y x i c {x} := .start hxy.symm hiy hix
  have both : G.MultiFan y x i c (insert z {x}) :=
    .step first (mem_singleton_self x) (by simp [hxz.symm]) hyz hey hez hei ha
  have el := G.fanElementary crit hc both
  have X : x ∈ insert y (insert z ({x} : Finset V)) := by simp
  have Y : y ∈ insert y (insert z ({x} : Finset V)) := by simp
  have Z : z ∈ insert y (insert z ({x} : Finset V)) := by simp
  exact ⟨el X Y hxy,el X Z hxz,el Y Z hyz⟩

/-- A witnessed edge satisfies both endpoint bounds and the combined bound
from Lemma 2.3(b), regardless of its orientation in the multigraph representation. -/
theorem local_good {H : ℚ} {x : V} {e : E} (hh : 1 ≤ H)
    (hd : ∀ v, G.d v ≤ 3*H-1) (hx : G.d x < H) (h : G.LocalWitness H x e) :
    G.Good H x e := by
  obtain ⟨Δ,y,z,i,c,hΔ,ends,hxy,hxz,hix,hiy,hei,hc,ha,crit⟩ := h
  have hyz : y ≠ z := by
    rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact G.loopless e
    · exact (G.loopless e).symm
  have hey : e ∈ G.inc y := G.mem_inc.mpr
    (ends.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2))
  have hez : e ∈ G.inc z := G.mem_inc.mpr
    (ends.elim (fun h => Or.inr h.2) (fun h => Or.inl h.1))
  obtain ⟨hy,hz,ly,lz,hs,_⟩ :=
    G.local_good_aux (G.colorFacts crit hxy hix hiy) hh hd hx hΔ hxy hxz hyz
      hix hiy hc hei hey hez ha
  unfold Good
  rcases ends with ⟨a,b⟩ | ⟨a,b⟩
  · rw [a,b]
    exact ⟨hy,hz,ly,lz,hs⟩
  · rw [a,b]
    exact ⟨hz,hy,lz,ly,by linarith only [hs]⟩

end CD.Graph

end

/-! ## Avoid -/

/-! The small-neighbor version of Lemma 2.3, with the pivot x excluded. -/

noncomputable section
open Finset
open scoped Classical

namespace CD.Graph

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)

variable {Δ : ℕ} {H : ℚ} {x y z : V} {i e : E} {c : E → Fin Δ}

omit [Fintype V] in
theorem pool_mono {S T : Finset V} (h : S ⊆ T) (v : V) :
    G.colorPool i c v S ⊆ G.colorPool i c v T := by
  intro b hb
  rw [G.mem_pool] at hb ⊢
  rcases hb with h'|⟨t,ht,h'⟩
  · exact Or.inl h'
  · exact Or.inr ⟨t,h ht,h'⟩

theorem pool_avoid (crit : G.Critical Δ) (hΔ : (Δ : ℚ) = 3*H-1) (hh : 1 ≤ H)
    (hx : G.d x < H) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hix : i ∈ G.inc x) (hiy : i ∈ G.inc y) (hc : G.Coloring (univ.erase i) c)
    (hei : e ≠ i) (hey : e ∈ G.inc y) (hez : e ∈ G.inc z)
    (ha : c e ∈ G.miss i c x) :
    Disjoint (G.miss i c x) (G.colorPool i c y ((univ.filter fun t => G.d t < H).erase x)) ∧
    Disjoint (G.miss i c x) (G.colorPool i c z ((univ.filter fun t => G.d t < H).erase x)) ∧
    Disjoint (G.colorPool i c y ((univ.filter fun t => G.d t < H).erase x))
      (G.colorPool i c z ((univ.filter fun t => G.d t < H).erase x)) := by
  have hd : ∀ v, G.d v ≤ 3*H-1 := fun v => (crit.max v).trans_eq hΔ
  obtain ⟨_,_,_,_,_,ay,az,yz⟩ := G.local_good_aux (G.colorFacts crit hxy hix hiy)
    hh hd hx hΔ hxy hxz hyz hix hiy hc hei hey hez ha
  let S := (univ.filter fun t => G.d t < H).erase x
  have sub : S ⊆ G.lows H := by
    intro t ht
    apply G.mem_lows.mpr
    linarith only [hh,(mem_filter.mp (mem_erase.mp ht).2).2]
  have sub' : S ⊆ (G.lows H).erase x := fun _ h => mem_erase.mpr ⟨(mem_erase.mp h).1,sub h⟩
  exact ⟨ay.mono_right (G.pool_mono sub y), az.mono_right (G.pool_mono sub z),
    yz.mono (G.pool_mono sub' y) (G.pool_mono sub' z)⟩

/-- The cardinality identity on page 3 for the smaller pool. -/
theorem pool_size_small (hc : G.Coloring (univ.erase i) c) (hΔ : (Δ : ℚ) = 3*H-1)
    (hx : G.d x < H) (hix : i ∈ G.inc x) {v : V} (hv : H ≤ G.d v) :
    ((G.colorPool i c v ((univ.filter fun t => G.d t < H).erase x)).card : ℚ) =
      G.p H v - G.mu x v + (if i ∈ G.inc v then 1 else 0) := by
  let S := univ.filter fun t => G.d t < H
  have hxS : x ∈ S := mem_filter.mpr ⟨mem_univ _,hx⟩
  have nv : v ∉ S := fun h => hv.not_gt (mem_filter.mp h).2
  have hxv : x ≠ v := fun eq => nv (eq ▸ hxS)
  have h : i ∉ G.toSet v (S.erase x) := by
    intro hi
    obtain ⟨t,ht,hiv,hit⟩ := G.mem_toSet.mp hi
    rcases G.two_ends hxv hix hiv hit with eq|eq
    · exact (mem_erase.mp ht).1 eq
    · exact nv (eq ▸ (mem_erase.mp ht).2)
  rw [G.pool_card hc (fun hv' => nv (mem_erase.mp hv').2), hΔ, if_neg h, G.mu_symm x v]
  have hs : (∑ u ∈ S.erase x, G.mu v u) + G.mu v x = G.mass H v :=
    sum_erase_add _ _ hxS
  unfold p
  unfold S at hs
  linarith

end CD.Graph

end

/-! ## Concrete -/

/-! From genuine edge colorings to the records of Section 4. -/
noncomputable section
open Finset
open scoped Classical
namespace CD.Graph
variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)

variable {Δ : ℕ} {H : ℚ} {x y : V} {i j : E} {c d : E → Fin Δ} {a : Fin Δ}

def record (H : ℚ) (x : V) (i : E) (c : E → Fin Δ) : CD.Record V E :=
  ⟨fun e => (c e).val, i, (G.miss i c x).image Fin.val, G.seedB H x i c⟩

theorem fixed_class (h : ∀ f, (f ≠ j ∧ d f = a) ↔ (f ≠ i ∧ c f = a)) :
    Fixed (G.record H x i c) (G.record H x j d) a.val := by
  constructor
  · simp only [record, mem_image, Fin.val_inj, exists_eq_right]
    intro ha
    refine G.mem_miss.mpr fun e hx hj he => ?_
    obtain ⟨hi,hc⟩ := (h e).mp ⟨hj,he⟩
    exact G.mem_miss.mp ha e hx hi hc
  · simpa only [Record.uses, record, Fin.val_inj] using h
  · intro v
    simp only [record, seedB, mem_image, Fin.val_inj, exists_eq_right]
    exact (G.pool_of_class h v _).mpr

theorem route_base (hΔ : (Δ:ℚ)=3*H-1) (hc : G.Critical Δ)
    (hx : G.d x < H) (hxy : x ≠ y) (hix : i ∈ G.inc x) (hiy : i ∈ G.inc y)
    (hp : G.Coloring (univ.erase i) c) (ρ : ℕ) (hr : ρ ∈ (G.record H x i c).A) :
    (∃ e, (G.record H x i c).uses e ρ ∧ touches G.a G.b e y) ∧
    ∀ e, (G.record H x i c).uses e ρ → touches G.a G.b e y →
    G.Good H x e ∧ ∀ v, touches G.a G.b e v →
      Disjoint ((G.record H x i c).B v) (G.record H x i c).A := by
  have hh : 1 ≤ H := by
    have h1 : 1 ≤ G.d x := by
      rw [G.d_eq]; exact Nat.one_le_cast.mpr (card_pos.mpr ⟨i,hix⟩)
    exact h1.trans hx.le
  obtain ⟨r,hrm,rfl⟩ := mem_image.mp hr
  constructor
  · have hn := disjoint_left.mp (G.ends_disjoint hc hxy hix hiy hp) hrm
    rw [G.mem_miss] at hn
    push_neg at hn
    obtain ⟨e,hey,hei,hc'⟩ := hn
    exact ⟨e,⟨hei,congrArg Fin.val hc'⟩,G.mem_inc.mp hey⟩
  · intro e he hey
    have hei : e ≠ i := he.1
    have hcol : c e = r := Fin.ext he.2
    have ha : c e ∈ G.miss i c x := hcol.symm ▸ hrm
    have he' := G.mem_inc.mpr (show G.a e = y ∨ G.b e = y from hey)
    obtain ⟨u,hyu,heu⟩ := G.other_endpoint he'
    have hxu : x ≠ u := fun h => G.mem_miss.mp ha e (h.symm ▸ heu) hei rfl
    have ends : G.a e = y ∧ G.b e = u ∨ G.a e = u ∧ G.b e = y := by
      rcases hey with hl|hl <;> rcases G.mem_inc.mp heu with hu|hu
      · exact (hyu (hl.symm.trans hu)).elim
      · exact Or.inl ⟨hl,hu⟩
      · exact Or.inr ⟨hu,hl⟩
      · exact (hyu (hl.symm.trans hu)).elim
    have hd (v : V) : G.d v ≤ 3*H-1 := (hc.max v).trans hΔ.le
    refine ⟨G.local_good hh hd hx ⟨Δ,y,u,i,c,hΔ,ends,hxy,hxu,hix,hiy,hei,hp,ha,hc⟩, ?_⟩
    intro v hv
    have dis := G.pool_avoid hc hΔ hh hx hxy hxu hyu hix hiy hp hei he' heu ha
    have hv' := G.two_ends hyu he' heu (G.mem_inc.mpr hv)
    have hdis : Disjoint (G.miss i c x)
        (G.colorPool i c v ((univ.filter fun t => G.d t < H).erase x)) := by
      rcases hv' with rfl|rfl
      · exact dis.1
      · exact dis.2.1
    refine disjoint_left.mpr ?_
    intro n hn hm
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hn
    obtain ⟨a',ha',hab⟩ := mem_image.mp hm
    exact disjoint_left.mp hdis ha' ((Fin.ext hab : a' = b).symm ▸ hb)
end CD.Graph

end

/-! ## Leg -/

/-! One step of an admissible sequence. β is the color at x. The set L
is empty for a direct step and contains one label for an indirect step. -/
noncomputable section
open Finset
open scoped Classical
namespace CD.Graph

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)

structure Leg (H : ℚ) (x : V) (s : Record V E) (y z : V) (j : E) (β : ℕ)
    (L : Finset ℕ) : Prop where
  bundle : j ∈ G.seedBundle x z
  color : s.uses j β
  kind : (L = ∅ ∧ β ∈ s.B y) ∨
    ∃ f w α, L = {α} ∧ s.uses f α ∧
      (G.a f = y ∧ G.b f = w ∨ G.b f = y ∧ G.a f = w) ∧
      G.Good H x f ∧ α ∈ s.A ∧ β ∈ s.B w

namespace Leg
variable {G} {H : ℚ} {x y z : V} {s t : Record V E}
  {j : E} {β : ℕ} {L : Finset ℕ}

theorem labels (h : G.Leg H x s y z j β L) : L ⊆ s.A ∧ L.card ≤ 1 := by
  rcases h.kind with ⟨rfl,_⟩ | ⟨f,w,a,rfl,_,_,_,ha,_⟩ <;> simp [*]

theorem transfer (h : G.Leg H x s y z j β L) (hb : Fixed s t β)
    (hl : ∀ a ∈ L, Fixed s t a) : G.Leg H x t y z j β L := by
  refine ⟨h.bundle, (hb.edges j).mpr h.color, ?_⟩
  rcases h.kind with ⟨rfl,hb'⟩ | ⟨f,w,a,rfl,hf,hy,hg,ha,hw⟩
  · exact .inl ⟨rfl,hb.marks y hb'⟩
  have hfa := hl a (mem_singleton.mpr rfl)
  exact .inr ⟨f,w,a,rfl,(hfa.edges f).mpr hf,hy,hg,hfa.missing ha,hb.marks w hw⟩

end Leg
end CD.Graph

end

/-! ## Walk -/

/-! A presentation of an admissible path in which its first step can be
removed. B contains its colors at x and P contains the labels of (A2). -/
noncomputable section
open Finset
open scoped Classical
namespace CD.Graph

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)

inductive Route (H : ℚ) (x : V) (s : Record V E) :
    V → V → ℕ → Finset ℕ → Finset ℕ → Prop
  | nil (y : V) : Route H x s y y 0 ∅ ∅
  | cons {y z t : V} {j : E} {β n : ℕ} {B P L : Finset ℕ}
      (step : G.Leg H x s y z j β L) (tail : Route H x s z t n B P)
      (fresh : β ∉ B) (unused : Disjoint L P) :
      Route H x s y t (n+1) (insert β B) (L ∪ P)

namespace Route

variable {G} {H : ℚ} {x y z t : V} {s d : Record V E}
    {j : E} {β n : ℕ} {B P L : Finset ℕ}

theorem sizes (w : G.Route H x s y t n B P) :
    P.card ≤ n ∧ P ⊆ s.A ∧ B.card = n := by
  induction w with
  | nil => simp
  | @cons y z t j β n B P L leg _ fresh _ ih =>
    obtain ⟨h₁,h₂⟩ := leg.labels
    obtain ⟨h₃,h₄,h₅⟩ := ih
    have h₆ := card_union_le L P
    exact ⟨by omega, union_subset h₁ h₄, by rw [card_insert_of_not_mem fresh, h₅]⟩

theorem append (w : G.Route H x s y t n B P)
    (leg : G.Leg H x s t z j β L) (fresh : β ∉ B) (unused : Disjoint L P) :
    G.Route H x s y z (n+1) (insert β B) (L ∪ P) := by
  induction w with
  | nil =>
    simp only [union_empty]
    have h := Route.cons leg (.nil z) (by simp) (by simp)
    simpa using h
  | @cons y v t f a n B P W step _ ha hW ih =>
    have hβ := not_or.mp (mt mem_insert.mpr fresh)
    obtain ⟨h₁,h₂⟩ := disjoint_union_right.mp unused
    have h := Route.cons step (ih leg hβ.2 h₂)
      (fun h => (mem_insert.mp h).elim (Ne.symm hβ.1) ha)
      (disjoint_union_right.mpr ⟨h₁.symm,hW⟩)
    rw [insert_comm, union_left_comm]
    exact h

theorem transfer (w : G.Route H x s y t n B P)
    (hb : ∀ a ∈ B, Fixed s d a) (hp : ∀ a ∈ P, Fixed s d a) :
    G.Route H x d y t n B P := by
  induction w with
  | nil => exact .nil _
  | cons step _ fresh unused ih =>
    exact .cons (step.transfer (hb _ (mem_insert_self _ _))
      (fun a ha => hp a (mem_union_left _ ha)))
      (ih (fun a ha => hb a (mem_insert_of_mem ha))
        (fun a ha => hp a (mem_union_right _ ha))) fresh unused

/-- Cutting at a specified step retains only the suffix after its edge at x. -/
theorem cut (w : G.Route H x s y t n B P) {θ : ℕ} (hθ : θ ∈ B) :
    ∃ (z : V) (j : E) (k : ℕ) (B' P' : Finset ℕ),
      j ∈ G.seedBundle x z ∧ s.uses j θ ∧ k < n ∧ P' ⊆ P ∧
      G.Route H x s z t k B' P' ∧ θ ∉ B' := by
  induction w with
  | nil => simp at hθ
  | @cons y z t j β n B P L step tail fresh _ ih =>
    rcases mem_insert.mp hθ with rfl|hθ
    · exact ⟨z,j,n,B,P,step.bundle,step.color,Nat.lt_succ_self _,subset_union_right,tail,fresh⟩
    obtain ⟨v,f,k,C,Q,hf,he,hk,hq,ht,hc⟩ := ih hθ
    exact ⟨v,f,k,C,Q,hf,he,Nat.lt_succ_of_lt hk,hq.trans subset_union_right,ht,hc⟩

end Route
end CD.Graph

end

/-! ## RouteState -/

/-! Realizations of the records in the induction for Lemma 4.1.
The length bound follows from the distinct colors at x. A color
missing at y which occurs later in the route gives a direct shortcut. -/
noncomputable section
open Finset
open scoped Classical
namespace CD.Graph

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
variable {Δ : ℕ} {H : ℚ} {x y t : V} {i : E} {c : E → Fin Δ}
    {n : ℕ} {B P : Finset ℕ}

theorem route_seen (w : G.Route H x (G.record H x i c) y t n B P) :
    B ⊆ ((G.inc x).erase i).image (fun e => (c e).val) := by
  induction w with
  | nil => simp
  | @cons y z t j β n B P L leg tail fresh unused ih =>
    exact insert_subset (mem_image.mpr
      ⟨j,mem_erase.mpr ⟨leg.color.1,(G.seedBundle_mem.mp leg.bundle).2.1⟩,leg.color.2⟩) ih

theorem used_bound (w : G.Route H x (G.record H x i c) y t n B P)
    {a : ℕ} (ha : a ∈ B) : a < Δ ∧ a ∉ (G.record H x i c).A := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp (G.route_seen w ha)
  refine ⟨(c j).isLt, ?_⟩
  intro hm
  obtain ⟨b,hb,h⟩ := mem_image.mp hm
  exact G.mem_miss.mp hb j (mem_erase.mp hj).2 (mem_erase.mp hj).1 (Fin.ext h.symm)

theorem missing_bound {a : ℕ} (ha : a ∈ (G.record H x i c).A) : a < Δ := by
  obtain ⟨b,_,rfl⟩ := mem_image.mp ha
  exact b.isLt

theorem route_size (hi : i ∈ G.inc x)
    (w : G.Route H x (G.record H x i c) y t n B P) :
    P.card + 1 ≤ (G.inc x).card := by
  have h := (card_le_card (G.route_seen w)).trans card_image_le
  obtain ⟨hP,_,hB⟩ := w.sizes
  have h' := card_erase_add_one hi
  omega

/-- An admissible record is realized by an actual coloring of the graph
with the blank edge at the initial leaf of the remaining route. -/
def routeOK (Δ : ℕ) (H : ℚ) (x t : V) (n : ℕ) (s : Record V E) (P : Finset ℕ) : Prop :=
  ∃ (y : V) (i : E) (c : E → Fin Δ) (B : Finset ℕ), s = G.record H x i c ∧
    x ≠ y ∧ i ∈ G.inc x ∧ i ∈ G.inc y ∧ G.Coloring (univ.erase i) c ∧
    G.Route H x s y t n B P

theorem route_cut (hxy : x ≠ y) (hix : i ∈ G.inc x) (hiy : i ∈ G.inc y)
    (hp : G.Coloring (univ.erase i) c)
    (w : G.Route H x (G.record H x i c) y t (n+1) B P)
    {θ : Fin Δ} (hθ : θ ∈ G.miss i c y) (hθB : θ.val ∈ B) :
    ∃ k s P', k ≤ n ∧ G.routeOK Δ H x t k s P' ∧ P' ⊆ P ∧
      ∀ a ∈ (G.record H x i c).A, Fixed (G.record H x i c) s a := by
  obtain ⟨z,j,k,C,Q,hj,hjθ,hk,hQ,tail,hθC⟩ := w.cut hθB
  obtain ⟨hxz,hjx,hjz⟩ := G.seedBundle_mem.mp hj
  have hji : j ≠ i := hjθ.1
  have hθj : c j = θ := Fin.ext hjθ.2
  let d (f : E) := if f = i then c j else c f
  have hd : G.Coloring (univ.erase j) d :=
    G.pivot hp hxy hix hiy hjx hji (hθj.symm ▸ hθ)
  have fix (a : ℕ) (ha : a < Δ) (hat : a ≠ θ.val) :
      Fixed (G.record H x i c) (G.record H x j d) a := by
    let b : Fin Δ := ⟨a,ha⟩
    have hbj : b ≠ c j := fun h => hat (congrArg Fin.val (h.trans hθj))
    apply G.fixed_class (a := b)
    intro f
    by_cases hfi : f = i
    · simp [d,hfi,hbj.symm]
    by_cases hfj : f = j
    · simp [d,hfj,hbj.symm]
    simp [d,hfi,hfj]
  have fixA (a : ℕ) (ha : a ∈ (G.record H x i c).A) :
      Fixed (G.record H x i c) (G.record H x j d) a :=
    fix a (G.missing_bound ha) (fun h => (G.used_bound w hθB).2 (h ▸ ha))
  have new := tail.transfer (d := G.record H x j d)
    (fun a ha => fix a (G.used_bound tail ha).1 (fun h => hθC (h ▸ ha)))
    (fun a ha => fixA a (tail.sizes.2.1 ha))
  exact ⟨k,_,Q,Nat.le_of_lt_succ hk,⟨z,j,d,C,rfl,hxz,hjx,hjz,hd,new⟩,hQ,fixA⟩

end CD.Graph

end

/-! ## ViaPrepare -/

/-! # Preparation for a step of type (A2)

At a small endpoint t of the edge carrying β, first free θ, then free
the first label α, and finally free θ again. The auxiliary colors are
chosen in the current coloring, each time outside the protected set Q. -/

noncomputable section
open Finset
open scoped Classical

namespace CD.Graph

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
variable {Δ : ℕ} {i j k l : E} {x y u t : V} {c : E → Fin Δ}
variable {θ α : Fin Δ} {Q : Finset (Fin Δ)}

omit [Fintype E] in
private theorem keep_iff {d : E → Fin Δ}
    (sw : ∀ g, d g = c g ∨ (c g = α ∧ d g = θ) ∨ (c g = θ ∧ d g = α))
    {a : Fin Δ} (ha : a ≠ α) (hb : a ≠ θ) (g : E) :
    d g = a ↔ c g = a := by
  rcases sw g with h|⟨h,h'⟩|⟨h,h'⟩
  · rw [h]
  · simp [h,h',ha.symm,hb.symm]
  · simp [h,h',ha.symm,hb.symm]

set_option maxHeartbeats 650000 in
theorem free_two (hc : G.Critical Δ) (hp : G.Coloring (univ.erase i) c)
    (hxy : x ≠ y) (hix : i ∈ G.inc x) (hiy : i ∈ G.inc y)
    (hx : G.smallAt Δ x) (ht : G.smallAt Δ t) (hxt : x ≠ t) (hyt : y ≠ t)
    (hθ : θ ∈ G.miss i c y) (hQ : (Q.card : ℚ) ≤ G.d x + 1)
    (hα : α ∈ G.miss i c x) (hαQ : α ∈ Q)
    (hki : k ≠ i) (hkt : k ∈ G.inc t) (hβ : c k ∉ G.miss i c x) (hβθ : c k ≠ θ) :
    ∃ d : E → Fin Δ, G.Coloring (univ.erase i) d ∧
      (∀ f ∈ G.inc x ∪ G.inc y, d f = c f) ∧
      θ ∈ G.miss i d t ∧ α ∈ G.miss i d t ∧
      (∀ a, a ≠ θ → a ≠ α → a ∉ G.miss i c x \ Q → ∀ f, d f = a ↔ c f = a) := by
  have hβa : c k ≠ α := fun h => hβ (h.symm ▸ hα)
  have hβQ : c k ∉ G.miss i c x \ Q := fun h => hβ (mem_sdiff.mp h).1
  obtain ⟨a,ha,d₁,hp₁,fix₁,ht₁,sw₁⟩ :=
    G.make_missing hc hp hxy hix hiy hx ht hxt hyt hθ hQ hki hkt hβQ
  have hx₁ := G.same_miss (x := x) i (fun f hf => fix₁ f (mem_union_left _ hf))
  have hy₁ := G.same_miss (x := y) i (fun f hf => fix₁ f (mem_union_right _ hf))
  have hα₁ : α ∈ G.miss i d₁ x := hx₁.symm ▸ hα
  have hθ₁ : θ ∈ G.miss i d₁ y := hy₁.symm ▸ hθ
  obtain ⟨d₂,hp₂,fix₂,act₂,sw₂⟩ :=
    G.exchange_exact hc hxy hix hiy hp₁ hxt hyt hα₁ hθ₁ (Or.inr ht₁)
  have ht₂ : α ∈ G.miss i d₂ t := by
    apply G.mem_miss.mpr
    intro f hf hfi h
    rw [act₂ f hf hfi] at h
    exact G.mem_miss.mp ht₁ f hf hfi ((Equiv.swap α θ).injective
      (h.trans (Equiv.swap_apply_right α θ).symm))
  have hx₂ := G.same_miss (x := x) i (fun f hf => fix₂ f (mem_union_left _ hf))
  have hy₂ := G.same_miss (x := y) i (fun f hf => fix₂ f (mem_union_right _ hf))
  have hθ₂ : θ ∈ G.miss i d₂ y := hy₂.symm ▸ hθ₁
  have hk₂ : d₂ k = c k :=
    (keep_iff sw₂ hβa hβθ k).mpr ((keep_iff sw₁ (fun h : c k = a => hβQ (h.symm ▸ ha)) hβθ k).mpr rfl)
  have hβ₂ : d₂ k ∉ G.miss i d₂ x \ Q := by rwa [hk₂,hx₂,hx₁]
  obtain ⟨b,hb,d₃,hp₃,fix₃,ht₃,sw₃⟩ :=
    G.make_missing hc hp₂ hxy hix hiy hx ht hxt hyt hθ₂ hQ hki hkt hβ₂
  rw [hx₂,hx₁] at hb
  have hαb : α ≠ b := fun h => (mem_sdiff.mp hb).2 (h ▸ hαQ)
  have hαθ : α ≠ θ :=
    fun h => disjoint_left.mp (G.ends_disjoint hc hxy hix hiy hp) hα (h.symm ▸ hθ)
  refine ⟨d₃,hp₃,fun f hf => (fix₃ f hf).trans ((fix₂ f hf).trans (fix₁ f hf)),ht₃,?_,?_⟩
  · exact G.mem_miss.mpr fun f hf hfi h =>
      G.mem_miss.mp ht₂ f hf hfi ((keep_iff sw₃ hαb hαθ f).mp h)
  · intro δ hδθ hδα hδ f
    have hδa : δ ≠ a := fun h => hδ (h.symm ▸ ha)
    have hδb : δ ≠ b := fun h => hδ (h.symm ▸ hb)
    exact (keep_iff sw₃ hδb hδθ f).trans
      ((keep_iff sw₂ hδα hδθ f).trans (keep_iff sw₁ hδa hδθ f))

/-- The two possibilities needed before the alternating-path step. -/
def Prepared (x y u : V) (i : E) (c : E → Fin Δ) (β θ α : Fin Δ) : Prop :=
  β ∈ G.miss i c u ∨ ∃ t k, x ≠ t ∧ y ≠ t ∧ u ≠ t ∧ k ≠ i ∧
    k ∈ G.inc u ∧ k ∈ G.inc t ∧ c k = β ∧ θ ∈ G.miss i c t ∧ α ∈ G.miss i c t

theorem via_prepare (hc : G.Critical Δ) (hp : G.Coloring (univ.erase i) c)
    (hxy : x ≠ y) (hix : i ∈ G.inc x) (hiy : i ∈ G.inc y)
    (hx : G.smallAt Δ x) (hu : ¬ G.smallAt Δ u)
    (hθ : θ ∈ G.miss i c y) (hQ : (Q.card : ℚ) ≤ G.d x + 1)
    (hα : α ∈ G.miss i c x) (hαQ : α ∈ Q) {β : Fin Δ}
    (hβ : β ∉ G.miss i c x) (hθβ : θ ≠ β)
    (hbu : β ∈ G.colorPool i c u (G.tinyOthers Δ x)) :
    ∃ d : E → Fin Δ, G.Coloring (univ.erase i) d ∧
      (∀ f ∈ G.inc x ∪ G.inc y, d f = c f) ∧ G.Prepared x y u i d β θ α ∧
      (∀ a, a ≠ θ → a ≠ α → a ∉ G.miss i c x \ Q → ∀ f, d f = a ↔ c f = a) := by
  rcases G.mem_pool.mp hbu with hm | ⟨t,ht,k,hki,hku,hkt,hck⟩
  · exact ⟨c,hp,fun _ _ => rfl,Or.inl hm,fun _ _ _ _ _ => Iff.rfl⟩
  obtain ⟨htx,ht'⟩ := mem_erase.mp ht
  have hsmall : G.smallAt Δ t := (mem_filter.mp ht').2
  have hyt : y ≠ t := fun h => G.adjacent_not_small hc hxy hix hiy hx (h.symm ▸ hsmall)
  have hut : u ≠ t := fun h => hu (h.symm ▸ hsmall)
  obtain ⟨d,hd,fix,htθ,htα,pres⟩ :=
    G.free_two hc hp hxy hix hiy hx hsmall htx.symm hyt hθ hQ hα hαQ hki hkt
      (by rwa [hck]) (by rw [hck]; exact hθβ.symm)
  have hβα : β ≠ α := fun h => hβ (h.symm ▸ hα)
  have hbk := (pres β hθβ.symm hβα (fun h => hβ (mem_sdiff.mp h).1) k).mpr hck
  exact ⟨d,hd,fix,Or.inr ⟨t,k,htx.symm,hyt,hut,hki,hku,hkt,hbk,htθ,htα⟩,pres⟩

end CD.Graph

end

/-! ## Punctured -/

/-! # Separating the two arms after removing an edge at x

The original uncolored edge is assigned one fresh color, keeping the two
colors under consideration unchanged. This permits use of the ordinary
two-color component theorem on the graph with the new edge deleted.
-/
noncomputable section
open Finset
open scoped Classical

namespace CD.Graph
variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)

theorem punctured {Δ : ℕ} {i j : E} {c : E → Fin Δ} {θ β : Fin Δ} {x y t : V}
    (hp : G.Coloring (univ.erase i) c) (hij : i ≠ j) (_hix : i ∈ G.inc x)
    (_hiy : i ∈ G.inc y) (hjx : j ∈ G.inc x) (hβ : c j = β)
    (hθ : θ ∈ G.miss i c y) (hxy : x ≠ y) (hxt : x ≠ t) (hyt : y ≠ t)
    (ht : θ ∈ G.miss i c t ∨ β ∈ G.miss i c t) (hci : c i ≠ θ ∧ c i ≠ β)
    (h : G.Connected j c θ β y x) : ¬ G.Connected j c θ β y t := by
  let d (f : E) : Fin (Δ + 1) := if f = i then Fin.last Δ else (c f).castSucc
  have fresh (a : Fin Δ) : Fin.last Δ ≠ a.castSucc := by
    intro h
    have heq : Δ = a.val := congrArg (fun b : Fin (Δ + 1) => b.val) h
    exact a.isLt.ne' heq
  have col {f : E} {a : Fin Δ} (he : d f = a.castSucc) : f ≠ i ∧ c f = a := by
    by_cases hf : f = i
    · rw [show d f = Fin.last Δ from if_pos hf] at he
      exact (fresh a he).elim
    · rw [show d f = (c f).castSucc from if_neg hf] at he
      have heq : (c f).val = a.val := congrArg (fun b : Fin (Δ + 1) => b.val) he
      exact ⟨hf, Fin.ext heq⟩
  have hd : G.Coloring (univ.erase j) d := by
    intro v f hf g hg heq
    by_cases hgi : g = i
    · by_cases hfi : f = i
      · exact hfi.trans hgi.symm
      · rw [show d g = Fin.last Δ from if_pos hgi,
          show d f = (c f).castSucc from if_neg hfi] at heq
        exact (fresh _ heq.symm).elim
    rw [show d g = (c g).castSucc from if_neg hgi] at heq
    obtain ⟨hfi, hfg⟩ := col heq
    exact hp v f (mem_inter.mpr ⟨(mem_inter.mp hf).1, mem_erase.mpr ⟨hfi, mem_univ _⟩⟩)
      g (mem_inter.mpr ⟨(mem_inter.mp hg).1, mem_erase.mpr ⟨hgi, mem_univ _⟩⟩) hfg
  have transfer {v : V} (hv : G.Connected j c θ β y v) :
      G.Connected j d θ.castSucc β.castSucc y v := by
    intro P hy hcl
    apply hv P hy
    intro f hfj hf
    have hfi : f ≠ i := by
      rintro rfl
      exact hf.elim hci.1 hci.2
    apply hcl f hfj
    rw [show d f = (c f).castSucc from if_neg hfi]
    exact hf.imp (congrArg Fin.castSucc) (congrArg Fin.castSucc)
  have miss' {v : V} {a : Fin Δ} (ha : a ∈ G.miss i c v) :
      a.castSucc ∈ G.miss j d v := by
    refine G.mem_miss.mpr fun f hf _ heq => ?_
    exact G.mem_miss.mp ha f hf (col heq).1 (col heq).2
  have hx : β.castSucc ∈ G.miss j d x := by
    refine G.mem_miss.mpr fun f hf hfj heq => ?_
    obtain ⟨hfi, hfβ⟩ := col heq
    exact hfj (hp x f (mem_inter.mpr ⟨hf, mem_erase.mpr ⟨hfi, mem_univ _⟩⟩)
      j (mem_inter.mpr ⟨hjx, mem_erase.mpr ⟨hij.symm, mem_univ _⟩⟩) (hfβ.trans hβ.symm))
  intro ht'
  have hu := G.connected_unique hd (transfer h) (transfer ht') hxy.symm
    (Or.inl (miss' hθ)) (Or.inr hx) (ht.imp miss' miss')
  exact hu.elim hyt.symm hxt.symm

end CD.Graph

end

/-! ## SwapOn -/

/-! # Partial colorings on an arbitrary subset of the edges

We use this version when two edges at x have both been temporarily
removed. The set of vertices on which the swap is made can be given
by any predicate closed along edges of the two chosen colors. -/
noncomputable section
open Finset
open scoped Classical

namespace CD.Graph

variable {V E : Type} [Fintype E] (G : Graph V E)
variable {Δ : ℕ} {S : Finset E} {c : E → Fin Δ} {x y : V} {α β γ : Fin Δ}
    {P : V → Prop} {i j : E}

def FreeOn (S : Finset E) (c : E → Fin Δ) (x : V) (γ : Fin Δ) : Prop :=
  ∀ f ∈ G.inc x, f ∈ S → c f ≠ γ

def ClosedOn (S : Finset E) (c : E → Fin Δ) (α β : Fin Δ) (P : V → Prop) : Prop :=
  ∀ f ∈ S, c f = α ∨ c f = β → (P (G.a f) ↔ P (G.b f))

def swapOn (P : V → Prop) (c : E → Fin Δ) (α β : Fin Δ) (f : E) : Fin Δ :=
  if P (G.a f) then Equiv.swap α β (c f) else c f

theorem swapOn_inc (h : G.ClosedOn S c α β P) {v : V} {f : E}
    (hf : f ∈ G.inc v) (hfs : f ∈ S) :
    G.swapOn P c α β f = if P v then Equiv.swap α β (c f) else c f := by
  unfold swapOn
  by_cases hcol : c f = α ∨ c f = β
  · rcases G.mem_inc.mp hf with ha|hb
    · rw [ha]
    · rw [h f hfs hcol, hb]
  · have hn := not_or.mp hcol
    simp only [Equiv.swap_apply_of_ne_of_ne hn.1 hn.2, ite_self]

omit [Fintype E] in
theorem swapOn_fixed (P : V → Prop) (c : E → Fin Δ) (hα : γ ≠ α) (hβ : γ ≠ β)
    (f : E) : G.swapOn P c α β f = γ ↔ c f = γ := by
  unfold swapOn
  split
  · rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_of_ne_of_ne hα hβ]
  · rfl

theorem swapOn_free (h : G.ClosedOn S c α β P) (hx : P x) (hγ : G.FreeOn S c x γ) :
    G.FreeOn S (G.swapOn P c α β) x (Equiv.swap α β γ) := by
  intro f hf hs hcol
  rw [G.swapOn_inc h hf hs, if_pos hx] at hcol
  exact hγ f hf hs ((Equiv.swap α β).injective hcol)

theorem swapOn_preserve (h : G.ClosedOn S c α β P) (hx : ¬ P x)
    (hγ : G.FreeOn S c x γ) : G.FreeOn S (G.swapOn P c α β) x γ := by
  intro f hf hs
  rw [G.swapOn_inc h hf hs, if_neg hx]
  exact hγ f hf hs

theorem swapOn_coloring (hp : G.Coloring S c) (h : G.ClosedOn S c α β P) :
    G.Coloring S (G.swapOn P c α β) := by
  intro v f hf g hg hcol
  apply hp v f hf g hg
  rw [G.swapOn_inc h (mem_inter.mp hf).1 (mem_inter.mp hf).2,
    G.swapOn_inc h (mem_inter.mp hg).1 (mem_inter.mp hg).2] at hcol
  split at hcol
  · exact (Equiv.swap α β).injective hcol
  · exact hcol

theorem erase_two (hp : G.Coloring (univ.erase i) c) (j : E) :
    G.Coloring ((univ.erase i).erase j) c := by
  intro v e he f hf
  exact hp v e (mem_inter.mpr ⟨(mem_inter.mp he).1, (mem_erase.mp (mem_inter.mp he).2).2⟩)
    f (mem_inter.mpr ⟨(mem_inter.mp hf).1, (mem_erase.mp (mem_inter.mp hf).2).2⟩)

theorem still_free_after_erase (j : E) (hm : γ ∈ G.miss i c x) :
    G.FreeOn ((univ.erase i).erase j) c x γ :=
  fun f hf hs => G.mem_miss.mp hm f hf (mem_erase.mp (mem_erase.mp hs).2).1

theorem free_removed (hp : G.Coloring (univ.erase i) c) (hji : j ≠ i) (hjx : j ∈ G.inc x) :
    G.FreeOn ((univ.erase i).erase j) c x (c j) := by
  intro f hf hs hcol
  obtain ⟨hfj, hfi⟩ := mem_erase.mp hs
  exact hfj (hp x f (mem_inter.mpr ⟨hf, hfi⟩)
    j (mem_inter.mpr ⟨hjx, mem_erase.mpr ⟨hji, mem_univ _⟩⟩) hcol)

/-- Insert the edge i after freeing its new color at both ends. -/
theorem fill_two (hp : G.Coloring ((univ.erase i).erase j) c)
    (hxy : x ≠ y) (hix : i ∈ G.inc x) (hiy : i ∈ G.inc y)
    (hx : G.FreeOn ((univ.erase i).erase j) c x γ)
    (hy : G.FreeOn ((univ.erase i).erase j) c y γ) :
    G.Coloring (univ.erase j) (fun f => if f = i then γ else c f) := by
  have hmiss (v : V) (hv : i ∈ G.inc v) : G.FreeOn ((univ.erase i).erase j) c v γ := by
    rcases G.incident_choice hxy hix hiy hv with rfl|rfl
    · exact hx
    · exact hy
  have hin (v : V) (f : E) (hf : f ∈ G.inc v ∩ univ.erase j) (hfi : f ≠ i) :
      f ∈ G.inc v ∩ (univ.erase i).erase j := by
    obtain ⟨hv, hs⟩ := mem_inter.mp hf
    exact mem_inter.mpr ⟨hv, mem_erase.mpr ⟨(mem_erase.mp hs).1,
      mem_erase.mpr ⟨hfi, mem_univ _⟩⟩⟩
  intro v f hf g hg heq
  dsimp only at heq
  by_cases hfi : f = i
  · subst f
    by_cases hgi : g = i
    · exact hgi.symm
    rw [if_pos rfl, if_neg hgi] at heq
    exact (hmiss v (mem_inter.mp hf).1 g (mem_inter.mp hg).1
      (mem_inter.mp (hin v g hg hgi)).2 heq.symm).elim
  by_cases hgi : g = i
  · subst g
    rw [if_neg hfi, if_pos rfl] at heq
    exact (hmiss v (mem_inter.mp hg).1 f (mem_inter.mp hf).1
      (mem_inter.mp (hin v f hf hfi)).2 heq).elim
  rw [if_neg hfi, if_neg hgi] at heq
  exact hp v f (hin v f hf hfi) g (hin v g hg hgi) heq

end CD.Graph

end

/-! ## ArmSwap -/

/-! # The final two-color path in Case 2.2

After the exchange through y, the component on α,β at y has one or
two edges. Interchanging its colors frees α at y without touching x. -/
noncomputable section
open Finset
open scoped Classical

namespace CD.Graph

variable {V E : Type} [Fintype E] (G : Graph V E)
variable {Δ : ℕ} {S : Finset E} {c : E → Fin Δ}
    {x y u : V} {l : E} {α β : Fin Δ}

theorem arm_swap (hp : G.Coloring S c)
    (hxy : x ≠ y) (hxu : x ≠ u) (hyu : y ≠ u)
    (hl : l ∈ S) (hly : l ∈ G.inc y) (hlu : l ∈ G.inc u) (ha : c l = α)
    (hx : G.FreeOn S c x α) (hy : G.FreeOn S c y β)
    (hshort : G.FreeOn S c u β ∨
      ∃ t k, x ≠ t ∧ y ≠ t ∧ u ≠ t ∧ k ∈ S ∧ k ∈ G.inc u ∧
        k ∈ G.inc t ∧ c k = β ∧ G.FreeOn S c t α) :
    ∃ d : E → Fin Δ, G.Coloring S d ∧ G.FreeOn S d x α ∧
      G.FreeOn S d y α ∧ (∀ δ, δ ≠ α → δ ≠ β → ∀ f, d f = δ ↔ c f = δ) := by
  have shot : ∃ t : V, x ≠ t ∧ ((t = u ∧ G.FreeOn S c u β) ∨
      ∃ k, u ≠ t ∧ k ∈ S ∧ k ∈ G.inc u ∧
        k ∈ G.inc t ∧ c k = β ∧ G.FreeOn S c t α) := by
    rcases hshort with h|⟨t, k, hxt, _, hut, rest⟩
    · exact ⟨u, hxu, Or.inl ⟨rfl, h⟩⟩
    · exact ⟨t, hxt, Or.inr ⟨k, hut, rest⟩⟩
  obtain ⟨t, hxt, h⟩ := shot
  let P := fun v : V => v = y ∨ v = u ∨ v = t
  have both (f : E) (hf : f ∈ S) (hcol : c f = α ∨ c f = β)
      (v : V) (hv : f ∈ G.inc v) (hv' : P v) (w : V) (hw : f ∈ G.inc w) : P w := by
    have through_l (hl' : f = l) : P w := by
      subst f
      exact (G.incident_choice hyu hly hlu hw).elim Or.inl (fun he => Or.inr (Or.inl he))
    have pair (j : E) (hj : j ∈ S) (hjv : j ∈ G.inc v) (heq : c f = c j) : f = j :=
      hp v f (mem_inter.mpr ⟨hv, hf⟩) j (mem_inter.mpr ⟨hjv, hj⟩) heq
    rcases hv' with rfl|hv'
    · exact through_l (pair l hl hly ((hcol.resolve_right (hy f hv hf)).trans ha.symm))
    by_cases hfu : v = u
    · subst v
      rcases hcol with hfa|hfb
      · exact through_l (pair l hl hlu (hfa.trans ha.symm))
      · rcases h with ⟨_, hfree⟩|⟨k, hut, hk, hku, hkt, hkb, _⟩
        · exact (hfree f hv hf hfb).elim
        · have heq := pair k hk hku (hfb.trans hkb.symm)
          exact Or.inr (G.incident_choice hut hku hkt (heq ▸ hw))
    have hvt := hv'.resolve_left hfu
    subst v
    rcases h with ⟨htu, _⟩|⟨k, hut, hk, hku, hkt, hkb, hfree⟩
    · exact (hfu htu).elim
    · have heq := pair k hk hkt ((hcol.resolve_left (hfree f hv hf)).trans hkb.symm)
      exact Or.inr (G.incident_choice hut hku hkt (heq ▸ hw))
  have hclosed : G.ClosedOn S c α β P := by
    intro f hf hcol
    have hfa : f ∈ G.inc (G.a f) := G.mem_inc.mpr (Or.inl rfl)
    have hfb : f ∈ G.inc (G.b f) := G.mem_inc.mpr (Or.inr rfl)
    exact ⟨fun h' => both f hf hcol _ hfa h' _ hfb, fun h' => both f hf hcol _ hfb h' _ hfa⟩
  have hx' : ¬P x := by simp [P, hxy, hxu, hxt]
  have hy' : P y := Or.inl rfl
  have hfree := G.swapOn_free hclosed hy' hy
  rw [Equiv.swap_apply_right] at hfree
  exact ⟨G.swapOn P c α β, G.swapOn_coloring hp hclosed,
    G.swapOn_preserve hclosed hx' hx, hfree, fun δ hn hm => G.swapOn_fixed P c hn hm⟩

end CD.Graph

end

/-! ## ViaStep -/

/-!
# The alternating-chain step in Case (A2)

Temporarily remove j = xz in addition to the blank i = xy. Interchange
θ and β on the component of y in the graph with these two edges removed.
If x lies outside, both x and y now miss β. If x lies inside, x and y are
the endpoints, so the other arm at u is untouched. Its short α,β path
then frees α at y. Either way i can be colored while j remains blank.
-/
noncomputable section
open Finset
open scoped Classical

namespace CD.Graph

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)

set_option maxHeartbeats 850000 in
theorem via_prepared {Δ : ℕ} {x y u : V} {i j l : E} {c : E → Fin Δ} {θ : Fin Δ}
    (hc : G.Critical Δ) (hp : G.Coloring (univ.erase i) c)
    (hxy : x ≠ y) (hxu : x ≠ u) (hyu : y ≠ u)
    (hix : i ∈ G.inc x) (hiy : i ∈ G.inc y) (hji : j ≠ i) (hjx : j ∈ G.inc x)
    (hli : l ≠ i) (hly : l ∈ G.inc y) (hlu : l ∈ G.inc u)
    (ha : c l ∈ G.miss i c x) (hθ : θ ∈ G.miss i c y) (_hθb : θ ≠ c j)
    (hprep : c j ∈ G.miss i c u ∨ ∃ t k, x ≠ t ∧ y ≠ t ∧ u ≠ t ∧ k ≠ i ∧
      k ∈ G.inc u ∧ k ∈ G.inc t ∧ c k = c j ∧ θ ∈ G.miss i c t ∧ c l ∈ G.miss i c t) :
    ∃ d : E → Fin Δ, G.Coloring (univ.erase j) d ∧
      (∀ a ∈ G.miss i c x, a ≠ c l → a ∈ G.miss j d x) ∧
      (∀ δ, δ ≠ θ → δ ≠ c j → δ ≠ c l → ∀ f, (f ≠ j ∧ d f = δ) ↔ (f ≠ i ∧ c f = δ)) := by
  have hat := G.mem_miss.mp hθ l hly hli
  have hab := (G.mem_miss.mp ha j hjx hji).symm
  have hlj : l ≠ j := fun h => hab (congrArg c h)
  -- Give i a dummy label outside the two colors of the chain.
  let m (g : E) := if g = i then c l else c g
  have mi : m i ≠ θ ∧ m i ≠ c j := by simpa [m] using And.intro hat hab
  have mj : m j = c j := if_neg hji
  have hm : G.Coloring (univ.erase i) m := by
    intro v f hf g hg h
    have hf' := (mem_erase.mp (mem_inter.mp hf).2).1
    have hg' := (mem_erase.mp (mem_inter.mp hg).2).1
    apply hp v f hf g hg
    simpa [m,hf',hg'] using h
  have missing {v : V} {a : Fin Δ} (hv : a ∈ G.miss i c v) : a ∈ G.miss i m v := by
    apply G.mem_miss.mpr
    intro f hf hfi
    simpa [m,hfi] using G.mem_miss.mp hv f hf hfi
  let S := (univ.erase i).erase j
  let P := fun v => G.Connected j m θ (c j) y v
  have closed : G.ClosedOn S c θ (c j) P := by
    intro f hf h
    obtain ⟨hfj, hfi⟩ := mem_erase.mp hf
    apply G.connected_iff y hfj
    simpa only [m, if_neg (mem_erase.mp hfi).1] using h
  let d := G.swapOn P c θ (c j)
  have hd : G.Coloring S d := G.swapOn_coloring (G.erase_two hp j) closed
  have py : P y := G.connected_refl _ _ _ _ _
  have hy : G.FreeOn S d y (c j) := by
    have h := G.swapOn_free closed py (G.still_free_after_erase j hθ)
    rw [Equiv.swap_apply_left] at h
    exact h
  -- Find a color for i, allowing one further swap along the short arm.
  have ready : ∃ (a : Fin Δ) (d' : E → Fin Δ), (a = c j ∨ a = c l) ∧
      G.Coloring S d' ∧ G.FreeOn S d' x a ∧ G.FreeOn S d' y a ∧
      (∀ δ, δ ≠ c l → δ ≠ c j → ∀ f, d' f = δ ↔ d f = δ) := by
    by_cases px : P x
    · have off {t : V} (hxt : x ≠ t) (hyt : y ≠ t)
          (ht : θ ∈ G.miss i c t ∨ c j ∈ G.miss i c t) : ¬ P t :=
        G.punctured hm hji.symm hix hiy hjx mj (missing hθ) hxy hxt hyt
          (ht.imp missing missing) mi px
      have hx : G.FreeOn S d x (c l) := by
        intro f hf hs heq
        exact G.still_free_after_erase j ha f hf hs ((G.swapOn_fixed P c hat hab f).mp heq)
      have hl : l ∈ S := mem_erase.mpr ⟨hlj,mem_erase.mpr ⟨hli,mem_univ _⟩⟩
      have hdl : d l = c l := (G.swapOn_fixed P c hat hab l).mpr rfl
      refine ⟨c l, ?_⟩
      apply Exists.imp (fun _ h => And.intro (Or.inr rfl) h)
      apply G.arm_swap hd hxy hxu hyu hl hly hlu hdl hx hy
      rcases hprep with hu | ⟨t,k,hxt,hyt,hut,hki,hku,hkt,hk,ht,hat'⟩
      · exact Or.inl (G.swapOn_preserve closed (off hxu hyu (Or.inr hu))
          (G.still_free_after_erase j hu))
      · have hkj : k ≠ j := by
          intro h
          have hkx : k ∈ G.inc x := h.symm ▸ hjx
          exact (G.incident_choice hut hku hkt hkx).elim hxu hxt
        have hks : k ∈ S := mem_erase.mpr ⟨hkj,mem_erase.mpr ⟨hki,mem_univ _⟩⟩
        have pt := off hxt hyt (Or.inl ht)
        have hdk : d k = c j := by
          rw [show d k = _ from G.swapOn_inc closed hkt hks, if_neg pt, hk]
        exact Or.inr ⟨t,k,hxt,hyt,hut,hks,hku,hkt,hdk,
          G.swapOn_preserve closed pt (G.still_free_after_erase j hat')⟩
    · exact ⟨c j, d, Or.inl rfl, hd, G.swapOn_preserve closed px
        (G.free_removed hp hji hjx), hy, fun _ _ _ _ => Iff.rfl⟩
  obtain ⟨a, d', ha', hp', hx', hy', hfix⟩ := ready
  let r := fun f => if f = i then a else d' f
  have pres (δ : Fin Δ) (ht : δ ≠ θ) (hb : δ ≠ c j) (hl : δ ≠ c l) (f : E) :
      (f ≠ j ∧ r f = δ) ↔ (f ≠ i ∧ c f = δ) := by
    have hδ : a ≠ δ := fun h => ha'.elim (fun h' => hb (h.symm.trans h'))
      (fun h' => hl (h.symm.trans h'))
    by_cases hi : f = i
    · simp [r,hi,hδ]
    by_cases hj : f = j
    · simp [hj,hb.symm]
    have heq := (hfix δ hl hb f).trans (G.swapOn_fixed P c ht hb f)
    simp [r,hi,heq,hj]
  refine ⟨r, G.fill_two hp' hxy hix hiy hx' hy', ?_, pres⟩
  intro δ hδ hl
  have hn : δ ≠ θ := fun h => disjoint_left.mp (G.ends_disjoint hc hxy hix hiy hp)
    hδ (h.symm ▸ hθ)
  have hb := (G.mem_miss.mp hδ j hjx hji).symm
  apply G.mem_miss.mpr
  intro f hf hfj h
  obtain ⟨hfi,hc'⟩ := (pres δ hn hb hl f).mp ⟨hfj,h⟩
  exact G.mem_miss.mp hδ f hf hfi hc'

end CD.Graph

end

/-! ## ViaFull -/

/-! # One complete reduction using the auxiliary edge of type (A2) -/

noncomputable section
open Finset
open scoped Classical

namespace CD.Graph

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
variable {Δ : ℕ} {i j l : E} {x y u : V} {c : E → Fin Δ}
variable {θ : Fin Δ} {Q : Finset (Fin Δ)}

/-- The first label c l is the only color missing at x which might no
longer be missing. Every other color protected by Q keeps its entire
color class. Here j is the new blank edge at x. -/
theorem via_step (hc : G.Critical Δ) (hp : G.Coloring (univ.erase i) c)
    (hxy : x ≠ y) (hxu : x ≠ u) (hyu : y ≠ u)
    (hix : i ∈ G.inc x) (hiy : i ∈ G.inc y)
    (hji : j ≠ i) (hjx : j ∈ G.inc x)
    (hli : l ≠ i) (hly : l ∈ G.inc y) (hlu : l ∈ G.inc u)
    (ha : c l ∈ G.miss i c x) (hθ : θ ∈ G.miss i c y) (hθb : θ ≠ c j)
    (hx : G.smallAt Δ x) (hu : ¬ G.smallAt Δ u)
    (hQ : (Q.card : ℚ) ≤ G.d x + 1) (haQ : c l ∈ Q)
    (hbu : c j ∈ G.colorPool i c u (G.tinyOthers Δ x)) :
    ∃ d : E → Fin Δ, G.Coloring (univ.erase j) d ∧
      (∀ a ∈ G.miss i c x, a ≠ c l → a ∈ G.miss j d x) ∧
      (∀ δ, δ ≠ θ → δ ≠ c j → δ ≠ c l → δ ∉ G.miss i c x \ Q →
        ∀ f, (f ≠ j ∧ d f = δ) ↔ (f ≠ i ∧ c f = δ)) := by
  have hbx : c j ∉ G.miss i c x := fun h => G.mem_miss.mp h j hjx hji rfl
  obtain ⟨p,hp',fix,prep,keep⟩ :=
    G.via_prepare hc hp hxy hix hiy hx hu hθ hQ ha haQ hbx hθb hbu
  have px := G.same_miss (x := x) i (fun f hf => fix f (mem_union_left _ hf))
  have py := G.same_miss (x := y) i (fun f hf => fix f (mem_union_right _ hf))
  have pj := fix j (mem_union_left _ hjx)
  have pl := fix l (mem_union_right _ hly)
  have ha' : p l ∈ G.miss i p x := by rwa [pl,px]
  have hθ' : θ ∈ G.miss i p y := by rwa [py]
  have hθb' : θ ≠ p j := by rwa [pj]
  have prep' : G.Prepared x y u i p (p j) θ (p l) := by rwa [pj,pl]
  obtain ⟨d,hd,miss,pres⟩ :=
    G.via_prepared hc hp' hxy hxu hyu hix hiy hji hjx hli hly hlu ha' hθ' hθb' prep'
  rw [px,pl] at miss
  rw [pj,pl] at pres
  refine ⟨d,hd,miss,?_⟩
  intro δ hδθ hδj hδl hδQ f
  exact (pres δ hδθ hδj hδl f).trans (and_congr Iff.rfl (keep δ hδθ hδl hδQ f))

end CD.Graph

end

/-! ## MoveSeed -/

/-! # Realization of a single admissible step on the given graph
The protections and labels in the abstract tree are natural numbers.
For the two recolorings we restrict them to the actual finite palette. -/

noncomputable section
open Finset
open scoped Classical
namespace CD.Graph

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
variable {Δ : ℕ} {H : ℚ} {x y z : V} {i j : E} {c : E → Fin Δ}
variable {θ : Fin Δ} {Q L : Finset ℕ} {β : ℕ}

theorem tinyOthers_eq (hΔ : (Δ : ℚ) = 3 * H - 1) (x : V) :
    G.tinyOthers Δ x = (univ.filter fun v => G.d v < H).erase x := by
  unfold tinyOthers
  congr 1
  ext v
  simp only [mem_filter,mem_univ,true_and,smallAt]
  constructor <;> intro h <;> linarith only [hΔ,h]

set_option maxHeartbeats 700000 in
theorem move_seed (hΔ : (Δ : ℚ) = 3 * H - 1) (hc : G.Critical Δ)
    (hx : G.d x < H) (hxy : x ≠ y) (hix : i ∈ G.inc x) (hiy : i ∈ G.inc y)
    (hp : G.Coloring (univ.erase i) c) (hθ : θ ∈ G.miss i c y) (hθb : θ.val ≠ β)
    (hQ : (Q.card : ℚ) ≤ G.d x + 1) (hL : L ⊆ Q)
    (leg : G.Leg H x (G.record H x i c) y z j β L) :
    ∃ d : E → Fin Δ, G.Coloring (univ.erase j) d ∧
      ∀ a : ℕ, a ≠ β → a ≠ θ.val → a ∉ L → a ∉ (G.record H x i c).A \ Q →
        a < Δ → Fixed (G.record H x i c) (G.record H x j d) a := by
  let P := univ.filter fun a : Fin Δ => a.val ∈ Q
  have memP (a : Fin Δ) : a ∈ P ↔ a.val ∈ Q := by simp [P]
  have hP : (P.card : ℚ) ≤ G.d x + 1 := by
    have hs : P.image Fin.val ⊆ Q := by
      intro a ha
      obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
      exact (memP b).mp hb
    have hc' := card_le_card hs
    rw [card_image_of_injective _ Fin.val_injective] at hc'
    exact (Nat.cast_le.mpr hc').trans hQ
  have hsmall : G.smallAt Δ x := by unfold smallAt; linarith
  have hji : j ≠ i := leg.color.1
  have hjx : j ∈ G.inc x := (G.seedBundle_mem.mp leg.bundle).2.1
  have hjβ : (c j).val = β := leg.color.2
  have hpool (v : V) (hb : β ∈ (G.record H x i c).B v) :
      c j ∈ G.colorPool i c v (G.tinyOthers Δ x) := by
    rw [G.tinyOthers_eq hΔ]
    obtain ⟨a,ha,heq⟩ := mem_image.mp hb
    exact (Fin.ext (heq.trans hjβ.symm) : a = c j) ▸ ha
  have keep (d : E → Fin Δ)
      (hs : ∀ a : Fin Δ, a ≠ c j → a ≠ θ → a.val ∉ L → a ∉ G.miss i c x \ P →
        ∀ f, (f ≠ j ∧ d f = a) ↔ (f ≠ i ∧ c f = a)) :
      ∀ a : ℕ, a ≠ β → a ≠ θ.val → a ∉ L → a ∉ (G.record H x i c).A \ Q →
        a < Δ → Fixed (G.record H x i c) (G.record H x j d) a := by
    intro a ha hb hl hn hlt
    let b : Fin Δ := ⟨a,hlt⟩
    have hbj : b ≠ c j := fun h => ha ((congrArg Fin.val h).trans hjβ)
    have hbθ : b ≠ θ := fun h => hb (congrArg Fin.val h)
    have hout : b ∉ G.miss i c x \ P := by
      intro h
      obtain ⟨hm,hp'⟩ := mem_sdiff.mp h
      exact hn (mem_sdiff.mpr ⟨mem_image.mpr ⟨b, hm, rfl⟩, mt (memP b).mpr hp'⟩)
    exact G.fixed_class (hs b hbj hbθ hl hout)
  rcases leg.kind with ⟨_,hb⟩ | ⟨l,u,α,hLα,hcol,hends,hgood,ha,hb⟩
  · obtain ⟨d,hd,_,fixed⟩ := G.direct_step hc hp hxy hix hiy hsmall hθ hP hji hjx (hpool y hb)
    exact ⟨d,hd,keep d (fun a hj ht _ => fixed a hj ht)⟩
  · have hli : l ≠ i := hcol.1
    have hla : (c l).val = α := hcol.2
    obtain ⟨a,ham,haeq⟩ := mem_image.mp ha
    have hal : c l ∈ G.miss i c x := (Fin.ext (haeq.trans hla.symm) : a = c l) ▸ ham
    have hlL : (c l).val ∈ L := by rw [hla,hLα]; exact mem_singleton_self _
    have hlP := (memP (c l)).mpr (hL hlL)
    have hyu : y ≠ u := by
      intro eq
      apply G.loopless l
      rcases hends with h|h
      · exact (h.1.trans eq).trans h.2.symm
      · exact (h.2.trans eq.symm).trans h.1.symm
    have hly : l ∈ G.inc y := G.mem_inc.mpr (hends.imp And.left And.left)
    have hlu : l ∈ G.inc u := G.mem_inc.mpr (hends.symm.imp And.right And.right)
    have hhigh : 2 * H ≤ G.d u := by
      rcases hends with h|h
      · exact h.2 ▸ hgood.2.1
      · exact h.2 ▸ hgood.1
    have hu : ¬ G.smallAt Δ u := by unfold smallAt; linarith only [hhigh,hΔ,hx,G.d_nonneg x]
    have hxu : x ≠ u := fun h => hu (h ▸ hsmall)
    have hθj : θ ≠ c j := fun h => hθb ((congrArg Fin.val h).trans hjβ)
    obtain ⟨d,hd,_,fixed⟩ :=
      G.via_step hc hp hxy hxu hyu hix hiy hji hjx hli hly hlu hal hθ hθj
        hsmall hu hP hlP (hpool u hb)
    refine ⟨d,hd,keep d ?_⟩
    intro b hbj hbθ hbL
    exact fixed b hbθ hbj (fun h => hbL (h.symm ▸ hlL))

end CD.Graph

end

/-! ## Prepare -/

/-! Exceptional first label in the induction proving Lemma 4.1(b).
Move a forbidden label α in the pool at v to an unprotected color.
The exchanges preserve the whole coloring at x and y. -/

noncomputable section
open Finset
open scoped Classical

namespace CD.Graph

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)

variable {Δ : ℕ} {x y v : V} {i : E} {c d : E → Fin Δ} {θ α : Fin Δ}
    {Q : Finset (Fin Δ)}

omit [Fintype E] in
private theorem ex_keep {a b : Fin Δ}
    (chg : ∀ f, d f = c f ∨ (c f = a ∧ d f = b) ∨ (c f = b ∧ d f = a))
    {j : Fin Δ} (ja : j ≠ a) (jb : j ≠ b) (f : E) : d f = j ↔ c f = j := by
  rcases chg f with h|⟨e,h⟩|⟨e,h⟩
  · rw [h]
  · simp [e,h,ja.symm,jb.symm]
  · simp [e,h,ja.symm,jb.symm]

private theorem reserve_color (hc : G.Coloring (univ.erase i) c)
    (hix : i ∈ G.inc x) (hx : G.smallAt Δ x) (hQ : (Q.card : ℚ) ≤ G.d x) :
    (G.miss i c x \ Q).Nonempty := by
  by_contra h
  have sub : G.miss i c x ⊆ Q := by
    intro a ha
    by_contra hn
    exact h ⟨a,mem_sdiff.mpr ⟨ha,hn⟩⟩
  have cap : ((G.miss i c x).card : ℚ) ≤ Q.card := Nat.cast_le.mpr (card_le_card sub)
  rw [G.miss_card hc,if_pos hix] at cap
  unfold smallAt at hx
  linarith only [cap,hx,hQ,G.d_nonneg x]

set_option maxHeartbeats 1400000 in
/-- The case γ = α. The color class of every protected color other than
α, and of each specified color at x other than θ, remains fixed. -/
theorem prepare_label (crit : G.Critical Δ) (hc : G.Coloring (univ.erase i) c)
    (hxy : x ≠ y) (hix : i ∈ G.inc x) (hiy : i ∈ G.inc y) (hx : G.smallAt Δ x)
    (hθ : θ ∈ G.miss i c y) (hQ : (Q.card : ℚ) ≤ G.d x)
    (hxv : x ≠ v) (hyv : y ≠ v) (hα : α ∈ G.miss i c x) (hαQ : α ∈ Q)
    (hb : α ∈ G.colorPool i c v (G.tinyOthers Δ x)) :
    ∃ l ∈ G.miss i c x \ Q, ∃ d : E → Fin Δ, G.Coloring (univ.erase i) d ∧
      (∀ g ∈ G.inc x ∪ G.inc y, d g = c g) ∧
      l ∈ G.colorPool i d v (G.tinyOthers Δ x) ∧
      (∀ a, a ≠ α → a ≠ θ → a ∉ G.miss i c x \ Q → ∀ f, d f = a ↔ c f = a) := by
  have hQ' : (Q.card : ℚ) ≤ G.d x + 1 := by linarith
  have nθ : θ ∉ G.miss i c x := fun h =>
    disjoint_left.mp (G.ends_disjoint crit hxy hix hiy hc) h hθ
  have nα : α ≠ θ := fun h => nθ (h ▸ hα)
  have out : α ∉ G.miss i c x \ Q := fun h => (mem_sdiff.mp h).2 hαQ
  rcases G.mem_pool.mp hb with hm|⟨t,ht,f,hfi,hfv,hft,hf⟩
  · -- α is missing at v. First make θ missing there, then l.
    obtain ⟨l,hl⟩ := G.reserve_color hc hix hx hQ
    obtain ⟨d,hd,dh,hθv,dc⟩ := G.exchange crit hxy hix hiy c hc v α θ hxv hyv hα hθ hm
    have hat : l ∈ G.miss i d x := by
      rw [G.same_miss (c := c) i (fun g hg => dh g (mem_union_left _ hg))]
      exact (mem_sdiff.mp hl).1
    have hθy : θ ∈ G.miss i d y := by
      rw [G.same_miss (c := c) i (fun g hg => dh g (mem_union_right _ hg))]
      exact hθ
    obtain ⟨p,hp,ph,ps,pc⟩ := G.exchange_exact crit hxy hix hiy hd hxv hyv hat hθy (Or.inr hθv)
    refine ⟨l,hl,p,hp,fun g hg => (ph g hg).trans (dh g hg),G.mem_pool.mpr (Or.inl ?_),?_⟩
    · refine G.mem_miss.mpr fun g hg hgi heq => ?_
      rw [ps g hg hgi] at heq
      exact G.mem_miss.mp hθv g hg hgi ((Equiv.swap l θ).injective
        (heq.trans (Equiv.swap_apply_right l θ).symm))
    · intro a ha hb hn g
      have hal : a ≠ l := fun h => hn (h.symm ▸ hl)
      exact (ex_keep pc hal hb g).trans (ex_keep dc ha hb g)
  · -- α is on f = vt. Free θ at t, color f with θ and then with l.
    have hxt := (mem_erase.mp ht).1.symm
    have ht' : G.smallAt Δ t := (mem_filter.mp (mem_erase.mp ht).2).2
    have hyt : y ≠ t := fun h => G.adjacent_not_small crit hxy hix hiy hx (h.symm ▸ ht')
    have hof : c f ∉ G.miss i c x \ Q := hf.symm ▸ out
    obtain ⟨u,hu,d,hd,dh,hθt,dc⟩ := G.make_missing crit hc hxy hix hiy hx ht' hxt hyt
      hθ hQ' hfi hft hof
    have dfx : G.miss i d x = G.miss i c x :=
      G.same_miss i (fun g hg => dh g (mem_union_left _ hg))
    have hθy : θ ∈ G.miss i d y := by
      rw [G.same_miss (c := c) i (fun g hg => dh g (mem_union_right _ hg))]
      exact hθ
    obtain ⟨p,hp,ph,ps,pc⟩ := G.exchange_exact crit hxy hix hiy hd hxt hyt
      (dfx.symm ▸ hα : α ∈ G.miss i d x) hθy (Or.inr hθt)
    have df : d f = α := (ex_keep dc (fun h : α = u => out (h.symm ▸ hu)) nα f).mpr hf
    have pf : p f = θ := by rw [ps f hft hfi,df,Equiv.swap_apply_left]
    have pfx : G.miss i p x = G.miss i c x :=
      (G.same_miss i (fun g hg => ph g (mem_union_left _ hg))).trans dfx
    have hfout : p f ∉ G.miss i p x \ Q := by
      rw [pfx,pf]
      exact fun h => nθ (mem_sdiff.mp h).1
    obtain ⟨l,hl,hlt⟩ := G.auxiliary_color hp hix hx ht' hQ' hfi hft hfout
    have hθy' : θ ∈ G.miss i p y := by
      rw [G.same_miss (c := d) i (fun g hg => ph g (mem_union_right _ hg))]
      exact hθy
    obtain ⟨r,hr,rh,rs,rc⟩ := G.exchange_exact crit hxy hix hiy hp hxt hyt
      (mem_sdiff.mp hl).1 hθy' (Or.inl hlt)
    rw [pfx] at hl
    refine ⟨l,hl,r,hr,fun g hg => (rh g hg).trans ((ph g hg).trans (dh g hg)),?_,?_⟩
    · exact G.mem_pool.mpr (Or.inr ⟨t,ht,f,hfi,hfv,hft,by rw [rs f hft hfi,pf,Equiv.swap_apply_right]⟩)
    · intro a ha hb hn g
      have hal : a ≠ l := fun h => hn (h.symm ▸ hl)
      refine (ex_keep rc hal hb g).trans ((ex_keep pc ha hb g).trans ?_)
      exact ex_keep dc (fun h : a = u => hn (h.symm ▸ hu)) hb g

end CD.Graph

end

/-! ## PrepareSeed -/

/-! Transfer the exceptional-label preparation to natural-number color labels. -/

noncomputable section
open Finset
open scoped Classical

namespace CD.Graph

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)

variable {Δ : ℕ} {H : ℚ} {x y v : V} {i : E} {c : E → Fin Δ}
    {θ : Fin Δ} {Q : Finset ℕ} {α : ℕ}

set_option maxHeartbeats 700000 in
theorem prepare_seed (hΔ : (Δ : ℚ) = 3*H-1) (crit : G.Critical Δ)
    (hc : G.Coloring (univ.erase i) c) (hxy : x ≠ y) (hix : i ∈ G.inc x)
    (hiy : i ∈ G.inc y) (hx : G.d x < H) (hθ : θ ∈ G.miss i c y)
    (hQ : (Q.card : ℚ) ≤ G.d x) (hxv : x ≠ v)
    (hα : α ∈ (G.record H x i c).A) (hαQ : α ∈ Q) (hb : α ∈ (G.record H x i c).B v) :
    ∃ d : E → Fin Δ, G.Coloring (univ.erase i) d ∧
      (∀ g ∈ G.inc x ∪ G.inc y, d g = c g) ∧
      (∃ fresh ∈ (G.record H x i d).A \ Q, fresh ∈ (G.record H x i d).B v) ∧
      (∀ a : ℕ, a ≠ α → a ≠ θ.val → a ∉ (G.record H x i c).A \ Q → a < Δ →
        CD.Fixed (G.record H x i c) (G.record H x i d) a) := by
  have hyv : y ≠ v := by
    intro h
    obtain ⟨he,hg⟩ := G.route_base hΔ crit hx hxy hix hiy hc α hα
    obtain ⟨e,hu,hey⟩ := he
    exact disjoint_left.mp ((hg e hu hey).2 y hey) (h.symm ▸ hb) hα
  let F := univ.filter fun a : Fin Δ => a.val ∈ Q
  have inF (a : Fin Δ) : a ∈ F ↔ a.val ∈ Q := by simp [F]
  have hf : (F.card : ℚ) ≤ G.d x := by
    have sub : F.image Fin.val ⊆ Q := by
      intro a ha
      obtain ⟨b,hb',rfl⟩ := mem_image.mp ha
      exact (inF b).mp hb'
    have h := card_le_card sub
    rw [card_image_of_injective _ Fin.val_injective] at h
    exact (Nat.cast_le.mpr h).trans hQ
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hα
  have hs : G.smallAt Δ x := by unfold smallAt; linarith only [hΔ,hx]
  have same : G.tinyOthers Δ x = (univ.filter fun t => G.d t < H).erase x := by
    unfold tinyOthers
    congr 1
    ext t
    simp only [mem_filter,mem_univ,true_and,smallAt]
    constructor <;> intro h <;> linarith only [hΔ,h]
  have bv : a ∈ G.colorPool i c v (G.tinyOthers Δ x) := by
    obtain ⟨b,hb',heq⟩ := mem_image.mp hb
    rw [same]
    exact (Fin.ext heq : b = a) ▸ hb'
  obtain ⟨l,hl,d,hd,hfix,hlv,hkeep⟩ :=
    G.prepare_label crit hc hxy hix hiy hs hθ hf hxv hyv ha ((inF _).mpr hαQ) bv
  have deq : G.miss i d x = G.miss i c x :=
    G.same_miss i (fun g hg => hfix g (mem_union_left _ hg))
  refine ⟨d,hd,hfix,⟨l.val,?_,?_⟩,?_⟩
  · refine mem_sdiff.mpr ⟨mem_image.mpr ⟨l,?_,rfl⟩,fun h => (mem_sdiff.mp hl).2 ((inF l).mpr h)⟩
    exact deq.symm ▸ (mem_sdiff.mp hl).1
  · rw [same] at hlv
    exact mem_image.mpr ⟨l,hlv,rfl⟩
  · intro n hna hnθ hn hlt
    let b : Fin Δ := ⟨n,hlt⟩
    have hba : b ≠ a := fun h => hna (congrArg Fin.val h)
    have hbθ : b ≠ θ := fun h => hnθ (congrArg Fin.val h)
    have hbn : b ∉ G.miss i c x \ F := by
      intro h
      obtain ⟨u,w⟩ := mem_sdiff.mp h
      exact hn (mem_sdiff.mpr ⟨mem_image.mpr ⟨b,u,rfl⟩,fun j => w ((inF b).mpr j)⟩)
    exact G.fixed_class (a := b) (fun g => and_congr_right fun _ => hkeep _ hba hbθ hbn g)

end CD.Graph

end

/-! ## RouteStep -/

/-! Reduce an actual path of positive length and handle its first label.
No label in the tail is lost. Even when moving the uncolored edge changes
the missing set at x, only the first label may disappear from it. -/
noncomputable section
open Finset
open scoped Classical
namespace CD.Graph

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
variable {Δ : ℕ} {H : ℚ} {x y z t : V} {i j : E} {c : E → Fin Δ}
    {n β : ℕ} {B P L : Finset ℕ} {θ : Fin Δ}

private theorem theta_out (hc : G.Critical Δ) (hxy : x ≠ y)
    (hix : i ∈ G.inc x) (hiy : i ∈ G.inc y) (hp : G.Coloring (univ.erase i) c)
    (hθ : θ ∈ G.miss i c y) : θ.val ∉ (G.record H x i c).A := by
  intro h
  obtain ⟨a,ha,heq⟩ := mem_image.mp h
  exact disjoint_left.mp (G.ends_disjoint hc hxy hix hiy hp)
    ((Fin.ext heq : a = θ) ▸ ha) hθ

set_option maxHeartbeats 650000 in
theorem route_reduce (hΔ : (Δ : ℚ) = 3*H-1) (hc : G.Critical Δ) (hx : G.d x < H)
    (hxy : x ≠ y) (hix : i ∈ G.inc x) (hiy : i ∈ G.inc y)
    (hp : G.Coloring (univ.erase i) c) (hθ : θ ∈ G.miss i c y)
    (leg : G.Leg H x (G.record H x i c) y z j β L)
    (tail : G.Route H x (G.record H x i c) z t n B P)
    (fresh : β ∉ B) (unused : Disjoint L P) (hθB : θ.val ∉ insert β B)
    (Q : Finset ℕ) (hq : L ∪ P ⊆ Q) (hqa : Q ⊆ (G.record H x i c).A)
    (hQ : Q.card ≤ (G.inc x).card + 1) :
    ∃ k s P', k ≤ n ∧ G.routeOK Δ H x t k s P' ∧ P' ⊆ L ∪ P ∧
      ∀ a ∈ Q, a ∉ L → Fixed (G.record H x i c) s a := by
  have hθx := G.theta_out (H := H) hc hxy hix hiy hp hθ
  have hθb : θ.val ≠ β := fun h => hθB (mem_insert.mpr (.inl h))
  have hn : (Q.card : ℚ) ≤ G.d x + 1 := by rw [G.d_eq]; exact_mod_cast hQ
  obtain ⟨d,hd,hfix⟩ := G.move_seed hΔ hc hx hxy hix hiy hp hθ hθb hn
    (subset_union_left.trans hq) leg
  have hβx := (G.used_bound (.cons leg tail fresh unused) (mem_insert_self β B)).2
  have hf (a : ℕ) (ha : a ∈ Q) (hl : a ∉ L) :
      Fixed (G.record H x i c) (G.record H x j d) a :=
    hfix a (fun h => hβx (h ▸ hqa ha)) (fun h => hθx (h ▸ hqa ha)) hl
      (fun h => (mem_sdiff.mp h).2 ha) (G.missing_bound (hqa ha))
  have hB (a : ℕ) (ha : a ∈ B) : Fixed (G.record H x i c) (G.record H x j d) a := by
    obtain ⟨hlt,hnot⟩ := G.used_bound tail ha
    exact hfix a (fun h => fresh (h ▸ ha)) (fun h => hθB (mem_insert_of_mem (h ▸ ha)))
      (fun h => hnot (leg.labels.1 h)) (fun h => hnot (mem_sdiff.mp h).1) hlt
  have new := tail.transfer hB
    (fun a ha => hf a (hq (mem_union_right _ ha)) (disjoint_left.mp unused.symm ha))
  obtain ⟨hxz,hjx,hjz⟩ := G.seedBundle_mem.mp leg.bundle
  exact ⟨n,_,P,le_rfl,⟨z,j,d,B,rfl,hxz,hjx,hjz,hd,new⟩,subset_union_right,hf⟩

set_option maxHeartbeats 950000 in
/-- For a conflict with the first label, first expose a fresh conflicting
color outside the labels. The first labeled edge is unchanged because
all edges incident with y keep their colors, even though the entire color
class of its label need not be preserved. -/
theorem route_prepare (hΔ : (Δ : ℚ) = 3*H-1) (hc : G.Critical Δ) (hx : G.d x < H)
    (hxy : x ≠ y) (hix : i ∈ G.inc x) (hiy : i ∈ G.inc y)
    (hp : G.Coloring (univ.erase i) c) (hθ : θ ∈ G.miss i c y)
    (leg : G.Leg H x (G.record H x i c) y z j β L)
    (tail : G.Route H x (G.record H x i c) z t n B P)
    (fresh : β ∉ B) (unused : Disjoint L P) (hθB : θ.val ∉ insert β B)
    (ρ : ℕ) (hr : ρ ∈ (G.record H x i c).A \ (L ∪ P))
    (e : E) (he : (G.record H x i c).uses e ρ)
    (v : V) (hv : touches G.a G.b e v)
    (α : ℕ) (hα : α ∈ L) (hb : α ∈ (G.record H x i c).B v) :
    ∃ s b, G.routeOK Δ H x t (n+1) s (L ∪ P) ∧ Fixed (G.record H x i c) s ρ ∧
      b ∈ s.A \ (L ∪ P) ∧ b ∈ s.B v := by
  have hθx := G.theta_out (H := H) hc hxy hix hiy hp hθ
  have w := Route.cons leg tail fresh unused
  have hαA := leg.labels.1 hα
  obtain ⟨hrA,hrP⟩ := mem_sdiff.mp hr
  have hxv : x ≠ v := by
    intro h
    obtain ⟨a,ha,hval⟩ := mem_image.mp hrA
    exact G.mem_miss.mp ha e (h.symm ▸ G.mem_inc.mpr hv) he.1
      (Fin.ext (he.2.trans hval.symm))
  let Q := insert ρ (L ∪ P)
  have hn : (Q.card : ℚ) ≤ G.d x := by
    rw [G.d_eq]
    exact Nat.cast_le.mpr ((card_insert_le ρ (L ∪ P)).trans (G.route_size hix w))
  have hαQ : α ∈ Q := mem_insert_of_mem (mem_union_left _ hα)
  obtain ⟨d,hd,hs,⟨b,hbQ,hbv⟩,hfix⟩ :=
    G.prepare_seed hΔ hc hp hxy hix hiy hx hθ hn hxv hαA hαQ hb
  have hf (a : ℕ) (ha : a ∈ Q) (hne : a ≠ α) :
      Fixed (G.record H x i c) (G.record H x i d) a := by
    have hA : a ∈ (G.record H x i c).A := (insert_subset hrA w.sizes.2.1) ha
    exact hfix a hne (fun h => hθx (h ▸ hA)) (fun h => (mem_sdiff.mp h).2 ha)
      (G.missing_bound hA)
  have hB (a : ℕ) (ha : a ∈ insert β B) :
      Fixed (G.record H x i c) (G.record H x i d) a := by
    obtain ⟨hlt,hnot⟩ := G.used_bound w ha
    exact hfix a (fun h => hnot (h.symm ▸ hαA)) (fun h => hθB (h ▸ ha))
      (fun h => hnot (mem_sdiff.mp h).1) hlt
  have new := tail.transfer (fun a ha => hB a (mem_insert_of_mem ha))
    (fun a ha => hf a (mem_insert_of_mem (mem_union_right _ ha))
      (fun h => disjoint_left.mp unused hα (h ▸ ha)))
  have oldβ := hB β (mem_insert_self _ _)
  have step : G.Leg H x (G.record H x i d) y z j β L := by
    refine ⟨leg.bundle,(oldβ.edges j).mpr leg.color,?_⟩
    rcases leg.kind with ⟨hl,hby⟩ | ⟨f,u,a,hl,hfa,hfu,hg,ha,hbu⟩
    · exact .inl ⟨hl,oldβ.marks y hby⟩
    have hfy : f ∈ G.inc y := G.mem_inc.mpr (hfu.elim (fun h => .inl h.1) (fun h => .inr h.1))
    have hfd : (d f).val = a := (congrArg Fin.val (hs f (mem_union_right _ hfy))).trans hfa.2
    have had : a ∈ (G.record H x i d).A := by
      change a ∈ (G.miss i d x).image Fin.val
      rw [G.same_miss (c := c) i (fun f h => hs f (mem_union_left _ h))]
      exact ha
    exact .inr ⟨f,u,a,hl,⟨hfa.1,hfd⟩,hfu,hg,had,oldβ.marks u hbu⟩
  exact ⟨_,b,⟨y,i,d,_,rfl,hxy,hix,hiy,hd,.cons step new fresh unused⟩,
    hf ρ (mem_insert_self _ _) (fun h => hrP (h.symm ▸ mem_union_left P hα)),
    mem_sdiff.mpr ⟨(mem_sdiff.mp hbQ).1,fun h => (mem_sdiff.mp hbQ).2 (mem_insert_of_mem h)⟩,hbv⟩

end CD.Graph

end

/-! ## TraceRoute -/

/-! The path in the growing tree is read from its root. Reduction uses
the same steps read from the opposite end of the inductive data. -/
noncomputable section
open Finset
open scoped Classical
namespace CD.Graph
variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)

variable {Δ : ℕ} {H : ℚ} {x y t : V} {i : E} {c : E → Fin Δ}
  {Y : Finset V} {P : Finset ℕ}

private def Located (x : V) (i : E) (c : E → Fin Δ) (Y : Finset V) (B : Finset ℕ) : Prop :=
  ∀ β ∈ B, ∃ z ∈ Y, ∃ e ∈ G.seedBundle x z, e ≠ i ∧ (c e).val = β

omit [Fintype V] in
private theorem located_step (hp : G.Coloring (univ.erase i) c)
    {B : Finset ℕ} {z : V} {e : E} (hl : G.Located x i c Y B)
    (hz : z ∉ Y) (he : e ∈ G.seedBundle x z) (hne : e ≠ i) :
    (c e).val ∉ B ∧ G.Located x i c (insert z Y) (insert (c e).val B) := by
  constructor
  · intro hb
    obtain ⟨u,hu,f,hf,hfi,hcol⟩ := hl _ hb
    obtain ⟨hxz,hex,hez⟩ := G.seedBundle_mem.mp he
    obtain ⟨hxu,hfx,hfu⟩ := G.seedBundle_mem.mp hf
    have eq := hp x f (mem_inter.mpr ⟨hfx, mem_erase.mpr ⟨hfi,mem_univ _⟩⟩) e
      (mem_inter.mpr ⟨hex, mem_erase.mpr ⟨hne,mem_univ _⟩⟩) (Fin.ext hcol)
    subst f
    exact (G.two_ends hxz hex hez hfu).elim hxu.symm (fun h => hz (h ▸ hu))
  · intro β hb
    rcases mem_insert.mp hb with rfl|hb
    · exact ⟨z,mem_insert_self _ _,e,he,hne,rfl⟩
    obtain ⟨u,hu,f,hf,hfi,hcol⟩ := hl _ hb
    exact ⟨u,mem_insert_of_mem hu,f,hf,hfi,hcol⟩

theorem trace_route (hΔ : (Δ:ℚ)=3*H-1) (hc : G.Critical Δ)
    (hx : G.d x < H) (hxy : x ≠ y) (hix : i ∈ G.inc x) (hiy : i ∈ G.inc y)
    (hp : G.Coloring (univ.erase i) c)
    (w : (G.makeSeed hΔ hc hx hxy hix hiy hp).Trace Y t P) :
    ∃ n B, G.Route H x (G.record H x i c) y t n B P := by
  suffices k : ∃ n B, G.Route H x (G.record H x i c) y t n B P ∧ G.Located x i c Y B by
    obtain ⟨n,B,r,_⟩ := k
    exact ⟨n,B,r⟩
  induction w with
  | root => exact ⟨0,∅,.nil _,by simp [Located]⟩
  | @direct Y u P z e _ hz _ he hne hb ih =>
    obtain ⟨n,B,r,hl⟩ := ih
    obtain ⟨hnew,hl'⟩ := G.located_step hp hl hz he hne
    have leg : G.Leg H x (G.record H x i c) u z e (c e).val ∅ :=
      ⟨he,⟨hne,rfl⟩,Or.inl ⟨rfl,hb⟩⟩
    have ht := r.append leg hnew (by simp)
    rw [empty_union] at ht
    exact ⟨_,_,ht,hl'⟩
  | @via Y u P z e f v _ hz _ he hne hf hu hgood hcol hb ih =>
    obtain ⟨n,B,r,hl⟩ := ih
    obtain ⟨hnew,hl'⟩ := G.located_step hp hl hz he hne
    have leg : G.Leg H x (G.record H x i c) u z e (c e).val {(c f).val} :=
      ⟨he,⟨hne,rfl⟩,Or.inr ⟨f,v,(c f).val,rfl,⟨hf,rfl⟩,hu,hgood,(mem_sdiff.mp hcol).1,hb⟩⟩
    have ht := r.append leg hnew (disjoint_singleton_left.mpr (mem_sdiff.mp hcol).2)
    rw [show ({(c f).val} : Finset ℕ) ∪ P = insert (c f).val P by ext k; simp] at ht
    exact ⟨_,_,ht,hl'⟩
end CD.Graph

end

/-! ## Routes -/

/-! The induction of Lemma 4.1 applies to every actual admissible route.
All the fields of the reduction system are proved from criticality. -/
noncomputable section
open Finset
open scoped Classical
namespace CD.Graph

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
variable {Δ : ℕ} {H : ℚ} {x y t : V} {i : E} {c : E → Fin Δ}
    {n : ℕ} {B P : Finset ℕ}

set_option maxHeartbeats 950000 in
/-- Realize each reduction by a proper edge coloring. If θ occurs at a
later step, cut to that edge. Otherwise remove the first step and allow
only its label to be lost. -/
def routeSystem (hΔ : (Δ : ℚ) = 3*H-1) (hc : G.Critical Δ) (hx : G.d x < H)
    (t : V) : ReductionSystem G.a G.b (G.Good H x) t where
  D := (G.inc x).card
  ok := G.routeOK Δ H x t
  size := by
    rintro n s P ⟨y,i,c,B,rfl,_,hix,_,_,w⟩
    exact G.route_size hix w
  labels := by
    rintro n s P ⟨y,i,c,B,_,_,_,_,_,w⟩
    exact w.sizes.2.1
  start := by
    rintro s P ⟨y,i,c,B,rfl,hxy,hix,hiy,hp,w⟩ a ha
    cases w
    exact (G.route_base hΔ hc hx hxy hix hiy hp a ha).1
  base := by
    rintro s P ⟨y,i,c,B,rfl,hxy,hix,hiy,hp,w⟩ a ha
    cases w
    exact (G.route_base hΔ hc hx hxy hix hiy hp a ha).2
  step := by
    rintro n s P ⟨y,i,c,B,rfl,hxy,hix,hiy,hp,w⟩
    have hcard : 0 < ((G.miss i c y).card : ℚ) := by
      rw [G.miss_card hp, if_pos hiy]
      linarith only [hc.max y]
    obtain ⟨θ,hθ⟩ := card_pos.mp (Nat.cast_pos.mp hcard)
    by_cases hθB : θ.val ∈ B
    · obtain ⟨k,d,Q,hk,ho,hq,hf⟩ := G.route_cut hxy hix hiy hp w hθ hθB
      refine ⟨∅, empty_subset _, by simp, ?_, ?_⟩
      · intro U _ hu _
        exact ⟨k,d,Q,hk,ho,hq,fun a ha _ => hf a (hu ha)⟩
      · intro _ _ _ _ _ _ _ a ha
        exact (not_mem_empty a ha).elim
    · cases w with
      | @cons y z t j β n B P L leg tail fresh unused =>
        refine ⟨L,subset_union_left,leg.labels.2,?_,?_⟩
        · exact G.route_reduce hΔ hc hx hxy hix hiy hp hθ leg tail fresh unused hθB
        · intro ρ hr e he _ v hv α ha hb
          exact G.route_prepare hΔ hc hx hxy hix hiy hp hθ leg tail fresh unused hθB
            ρ hr e he v hv α ha hb

/-- The initial state for a concrete route. -/
theorem real_path (hΔ : (Δ : ℚ) = 3*H-1) (hc : G.Critical Δ) (hx : G.d x < H)
    (hxy : x ≠ y) (hix : i ∈ G.inc x) (hiy : i ∈ G.inc y)
    (hp : G.Coloring (univ.erase i) c)
    (w : G.Route H x (G.record H x i c) y t n B P) :
    PathInput G.a G.b (G.Good H x) (fun f => (c f).val) i
      ((G.miss i c x).image Fin.val) (G.seedB H x i c) t P :=
  ⟨G.routeSystem hΔ hc hx t,n,y,i,c,B,rfl,hxy,hix,hiy,hp,w⟩

/-- All paths grown on the initial coloring satisfy the input of the
abstract counting and switching arguments. -/
theorem routes (hΔ : (Δ : ℚ) = 3*H-1) (hc : G.Critical Δ) (hx : G.d x < H)
    (hxy : x ≠ y) (hix : i ∈ G.inc x) (hiy : i ∈ G.inc y)
    (hp : G.Coloring (univ.erase i) c) :
    (G.makeSeed hΔ hc hx hxy hix hiy hp).Routes := by
  intro Y t P hw
  obtain ⟨n,B,w⟩ := G.trace_route hΔ hc hx hxy hix hiy hp hw
  exact G.real_path hΔ hc hx hxy hix hiy hp w

theorem chosen_routes (hΔ : (Δ : ℚ) = 3*H-1) (hc : G.Critical Δ) (hx : G.d x < H) :
    (G.chosenSeed hΔ hc hx).Routes := by
  obtain ⟨y,i,c,hxy,hix,hiy,hp,heq⟩ := G.chosenSeed_eq hΔ hc hx
  rw [heq]
  exact G.routes hΔ hc hx hxy hix hiy hp

end CD.Graph

end

/-! ## Roster -/

/-!
# Stability of the chosen root paths

For every built tree, record the owner of each step color. A perturbation
that keeps the colors at x and all protected classes preserves the tree
if it keeps each step color at its owner. A certificate at a given owner
needs only the steps of other owners, since one can stop just before
the first use of this owner. The proof proceeds by induction on Built.
-/
noncomputable section
open Finset
open scoped Classical
namespace CD.Seed
variable {V E : Type} {a b : E → V} {p μ : V → ℚ} {good : E → Prop} {r K : ℚ}
variable {d d' : Seed a b p μ good r K}

structure Aligned (d d' : Seed a b p μ good r K) (L : Finset ℕ) : Prop where
  root : d'.root = d.root
  A : d'.A = d.A
  N : d'.N = d.N
  edge : d'.e₀ = d.e₀
  bundle : d'.bundle = d.bundle
  fix : ∀ z, ∀ e ∈ d.bundle z, d'.φ e = d.φ e
  protect : ∀ f, f ≠ d.e₀ → d.φ f ∈ L → d'.φ f = d.φ f

theorem Aligned.mono {L M : Finset ℕ} (h : Aligned d d' L) (hm : M ⊆ L) :
    Aligned d d' M :=
  { h with protect := fun f hf hφ => h.protect f hf (hm hφ) }

structure SimpleStar (d : Seed a b p μ good r K) : Prop where
  absent : ∀ z, ∀ e ∈ d.bundle z, e ≠ d.e₀ → d.φ e ∉ d.A
  unique : ∀ z, ∀ e ∈ d.bundle z, e ≠ d.e₀ → ∀ t, ∀ f ∈ d.bundle t, f ≠ d.e₀ →
    d.φ e = d.φ f → z = t

def Stage.L (s : d.Stage) := s.tagged.image s.label

def Stage.Follows (s : d.Stage) (d' : Seed a b p μ good r K) : Prop :=
  ∀ y ∈ s.T, d'.Trace (s.Y y) y (s.P y)

structure Roster (s : d.Stage) where
  steps : Finset ℕ
  owner : ℕ → V
  count : steps.card + 1 = s.T.card
  support : ∀ c ∈ steps, ∃ z ∈ s.T, ∃ e ∈ d.bundle z, e ≠ d.e₀ ∧ d.φ e = c
  specified : ∀ c ∈ steps, c ∈ d.B (owner c)
  location : ∀ c ∈ steps, owner c ∈ s.T ∨
    ∃ e, good e ∧ (a e = owner c ∨ b e = owner c)
  transfer : ∀ d', Aligned d d' s.L → (∀ c ∈ steps, c ∈ d'.B (owner c)) → s.Follows d'
  shield : ∀ d', d'.Routes → ∀ ρ ∈ d.A \ s.L, Aligned d d' (insert ρ s.L) →
    ∀ v ∈ steps.image owner, (∀ c ∈ steps, owner c ≠ v → c ∈ d'.B (owner c)) →
    Disjoint (d'.B v) d'.A

variable {s t : d.Stage} {ρ : ℕ} {z y w : V} {e f : E}

theorem Roster.apart (l : Roster s) (h : SimpleStar d) : Disjoint l.steps d.A := by
  apply disjoint_left.mpr
  intro c hc
  obtain ⟨z,_,e,he,hne,rfl⟩ := l.support c hc
  exact h.absent z e he hne

theorem Stage.avoid_at (s : d.Stage) (h : s.Follows d') (hd : d'.Routes)
    (hρ : ρ ∈ d.A \ s.L) (hA : d'.A = d.A) (hy : y ∈ s.T) :
    Disjoint (d'.B y) d'.A := by
  have hm : ρ ∈ d'.A \ s.P y := by rw [hA]; exact s.spare_at hρ hy
  obtain ⟨f,_,_,hfy,_,ha,hb⟩ := (hd _ _ _ (h _ hy)).finish hm
  exact hfy.elim (fun he => he ▸ ha) (fun he => he ▸ hb)

theorem Stage.avoid_opposite (s : d.Stage) (h : s.Follows d') (hd : d'.Routes)
    (hA : d'.A = d.A) (hy : y ∈ s.T) (hf : f ≠ d'.e₀)
    (hyf : a f = y ∧ b f = w ∨ b f = y ∧ a f = w) (hc : d'.φ f ∈ d.A \ s.P y) :
    Disjoint (d'.B w) d'.A := by
  rw [← hA] at hc
  obtain ⟨g,hg,hc',hgy,_,ha,hb⟩ := (hd _ _ _ (h _ hy)).finish hc
  have hfg : g = f := by
    apply d'.proper _ hg _ hf hc'
    rcases hyf with ⟨rfl,_⟩|⟨rfl,_⟩ <;> rcases hgy with h|h <;> tauto
  subst g
  exact hyf.elim (fun h => h.2 ▸ hb) (fun h => h.2 ▸ ha)

theorem Stage.follows_grow (s : d.Stage) (hy : y ∈ s.T) (hz : z ∈ d.N) (fresh : z ∉ s.T)
    (Q : Finset ℕ) (trace : d.Trace (insert z (s.Y y)) z Q)
    (U : Finset V) (l : V → ℕ)
    (hU : U ⊆ ((insert z s.T).erase d.root).erase d.first)
    (hl : U.image l ⊆ d.A) (old : s.L ⊆ U.image l)
    (new : Q ⊆ U.image l)
    (h : s.Follows d') (htrace : d'.Trace (insert z (s.Y y)) z Q) :
    (s.grow hy hz fresh Q trace U l hU hl old new).Follows d' := by
  intro v hv
  change v ∈ insert z s.T at hv
  change d'.Trace (Function.update s.Y z (insert z (s.Y y)) v) v (Function.update s.P z Q v)
  by_cases heq : v = z
  · subst v
    simpa using htrace
  · rw [Function.update_of_ne heq, Function.update_of_ne heq]
    exact h v ((mem_insert.mp hv).resolve_left heq)

/-- Inductive extension of the record for either type of step. -/
theorem Roster.extend (l : Roster s) (hs : SimpleStar d) (fresh : z ∉ s.T)
    (he : e ∈ d.bundle z) (hne : e ≠ d.e₀) (hb : d.φ e ∈ d.B w)
    (ht : t.T = insert z s.T) (hL : s.L ⊆ t.L)
    (loc : w ∈ s.T ∨ ∃ f, good f ∧ (a f = w ∨ b f = w))
    (tr : ∀ d', Aligned d d' t.L → s.Follows d' → d.φ e ∈ d'.B w → t.Follows d')
    (av : ∀ d', d'.Routes → ∀ ρ ∈ d.A \ t.L, Aligned d d' (insert ρ t.L) →
      s.Follows d' → Disjoint (d'.B w) d'.A) :
    Nonempty (Roster t) := by
  let c := d.φ e
  have hn : c ∉ l.steps := by
    intro hi
    obtain ⟨v,hv,f,hf,hf₀,hfc⟩ := l.support c hi
    exact fresh (hs.unique v f hf hf₀ z e he hne hfc ▸ hv)
  let o := Function.update l.owner c w
  have oc : o c = w := Function.update_self _ _ _
  have oo : ∀ i ∈ l.steps, o i = l.owner i := fun i hi =>
    Function.update_of_ne (show i ≠ c from fun h => hn (h ▸ hi)) _ _
  have sub : s.T ⊆ t.T := ht.symm ▸ subset_insert _ _
  refine ⟨⟨insert c l.steps,o,?_,?_,?_,?_,?_,?_⟩⟩
  · rw [ht,card_insert_of_not_mem fresh,card_insert_of_not_mem hn,l.count]
  · intro i hi
    rcases mem_insert.mp hi with rfl|h
    · exact ⟨z,by rw [ht]; exact mem_insert_self _ _,e,he,hne,rfl⟩
    · obtain ⟨v,hv,f,hf⟩ := l.support _ h
      exact ⟨v,sub hv,f,hf⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl|h
    · rw [oc]; exact hb
    · rw [oo i h]; exact l.specified i h
  · intro i hi
    rcases mem_insert.mp hi with rfl|h
    · rw [oc]; exact loc.imp_left (@sub _)
    · rw [oo i h]; exact (l.location i h).imp_left (@sub _)
  · intro d' al h
    apply tr d' al
    · apply l.transfer _ (al.mono hL)
      intro i hi
      rw [← oo i hi]
      exact h _ (mem_insert_of_mem hi)
    · rw [← oc]
      exact h _ (mem_insert_self _ _)
  · intro d' hd j hj al v hv h
    have hal := al.mono (insert_subset_insert j hL)
    by_cases hv' : v ∈ l.steps.image l.owner
    · apply l.shield _ hd j (mem_sdiff.mpr ⟨(mem_sdiff.mp hj).1,
        fun h' => (mem_sdiff.mp hj).2 (hL h')⟩) hal v hv'
      intro i hi hne'
      rw [← oo i hi] at hne' ⊢
      exact h i (mem_insert_of_mem hi) hne'
    · have heq : v = w := by
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
        rcases mem_insert.mp hi with rfl|hi
        · exact oc
        · exact (hv' (mem_image.mpr ⟨_,hi,(oo i hi).symm⟩)).elim
      subst v
      apply av d' hd j hj al
      apply l.transfer _ (hal.mono (subset_insert _ _))
      intro i hi
      have hiw : l.owner i ≠ w := fun h' => hv' (mem_image.mpr ⟨_,hi,h'⟩)
      rw [← oo i hi] at hiw ⊢
      exact h i (mem_insert_of_mem hi) hiw


theorem initial_roster : Nonempty (Roster d.initial) := by
  obtain ⟨e, he, hne, hb, hz⟩ := d.first_step
  refine ⟨⟨{d.φ e},fun _ => d.root,?_,?_,?_,?_,?_,?_⟩⟩
  · change ({d.φ e} : Finset ℕ).card + 1 = ({d.first,d.root} : Finset V).card
    simp [d.distinct]
  · intro c hc
    exact ⟨d.first,mem_insert_self _ _,e,he,hne,(mem_singleton.mp hc).symm⟩
  · intro c hc
    rw [mem_singleton.mp hc]
    exact hb
  · exact fun _ _ => .inl d.initial.root_mem
  · intro d' al h v hv
    have hr : d'.Trace {d.root} d.root ∅ := by
      rw [← al.root]
      exact .root
    rcases mem_insert.mp hv with eq|eq
    · subst v
      have ht := Trace.direct hr (show d.first ∉ ({d.root} : Finset V) by simpa using d.distinct)
        (show d.first ∈ d'.N by rw [al.N]; exact hz)
        (show e ∈ d'.bundle d.first by rw [al.bundle]; exact he)
        (show e ≠ d'.e₀ by rw [al.edge]; exact hne)
        (show d'.φ e ∈ d'.B d.root by rw [al.fix _ _ he]; exact h _ (mem_singleton_self _))
      simpa [initial] using ht
    · have hvr := mem_singleton.mp eq
      subst v
      simpa [initial,d.distinct.symm] using hr
  · intro d' hd j hj al v hv _
    obtain ⟨_,_,rfl⟩ := mem_image.mp hv
    have hρ : j ∈ d'.A \ ∅ := by
      rw [al.A,sdiff_empty]
      exact (mem_sdiff.mp hj).1
    have hr : d'.Trace {d.root} d.root ∅ := by rw [← al.root]; exact .root
    obtain ⟨f,_,_,hfy,_,ha,hb⟩ := (hd _ _ _ hr).finish hρ
    exact hfy.elim (fun h => h ▸ ha) (fun h => h ▸ hb)

theorem Stage.via_labels (s : d.Stage) (hy : y ∈ s.T) (hz : z ∈ d.N) (fresh : z ∉ s.T)
    (he : e ∈ d.bundle z) (hne : e ≠ d.e₀) (hf : f ≠ d.e₀)
    (hyf : a f = y ∧ b f = w ∨ b f = y ∧ a f = w)
    (hgood : good f) (hc : d.φ f ∈ d.A \ s.P y) (hb : d.φ e ∈ d.B w) :
    (s.addVia hy hz fresh he hne hf hyf hgood hc hb).L = insert (d.φ f) s.L := by
  change (insert z s.tagged).image (Function.update s.label z (d.φ f)) = _
  have ht : z ∉ s.tagged := by
    intro h
    exact fresh (mem_erase.mp (mem_erase.mp (s.tag_mem h)).2).2
  rw [image_insert, Function.update_self]
  exact congrArg (insert (d.φ f)) (image_congr (fun v hv =>
    Function.update_of_ne (show v ≠ z from fun h => ht (h ▸ hv)) _ _))

theorem Built.roster (simple : SimpleStar d) (hs : d.Built s) : Nonempty (Roster s) := by
  induction hs with
  | start => exact initial_roster
  | @direct s prev y z e hy hz fresh he hne hb ih =>
    obtain ⟨l⟩ := ih
    apply l.extend (t := s.addDirect hy hz fresh he hne hb) simple fresh he hne hb rfl Subset.rfl (.inl hy)
    · intro d' al tr h
      unfold Stage.addDirect
      apply Stage.follows_grow _ _ _ _ _ _ _ _ _ _ _ _ tr
      exact .direct (tr y hy) (fun hh => fresh (s.visited _ hy hh))
        (by rw [al.N]; exact hz)
        (e := e) (by rw [al.bundle]; exact he)
        (by rw [al.edge]; exact hne) (by rw [al.fix _ _ he]; exact h)
    · intro d' hd i hi al tr
      exact s.avoid_at tr hd hi al.A hy
  | @via s prev y z w e f hy hz fresh he hne hf hyf hg hc hb ih =>
    obtain ⟨l⟩ := ih
    have hL := s.via_labels hy hz fresh he hne hf hyf hg hc hb
    have loc : a f = w ∨ b f = w := hyf.elim (fun h => .inr h.2) (fun h => .inl h.2)
    apply l.extend simple fresh he hne hb rfl (by rw [hL]; exact subset_insert _ _)
      (.inr ⟨f,hg,loc⟩)
    · intro d' al tr h
      have hfix := al.protect f hf (by rw [hL]; exact mem_insert_self _ _)
      unfold Stage.addVia
      apply Stage.follows_grow _ _ _ _ _ _ _ _ _ _ _ _ tr
      rw [← hfix]
      exact .via (tr y hy) (fun hh => fresh (s.visited _ hy hh))
        (by rw [al.N]; exact hz)
        (e := e) (by rw [al.bundle]; exact he)
        (by rw [al.edge]; exact hne)
        (f := f) (by rw [al.edge]; exact hf) hyf hg
        (by rw [al.A,hfix]; exact hc) (by rw [al.fix _ _ he]; exact h)
    · intro d' hd i _ al tr
      have hfix := al.protect f hf (mem_insert_of_mem (by rw [hL]; exact mem_insert_self _ _))
      exact s.avoid_opposite tr hd al.A hy (f := f) (by rw [al.edge]; exact hf) hyf
        (by rw [hfix]; exact hc)

end CD.Seed

end

/-! ## Archive -/

/-! A certificate survives at v when every step not owned by v
is preserved. For a vertex which is not an owner, all steps remain,
so use the matching edge through v. -/
noncomputable section
open Finset
open scoped Classical
namespace CD.Seed

variable {V E : Type} {a b : E → V} {p μ : V → ℚ} {good : E → Prop} {r K : ℚ}
variable {d d' : Seed a b p μ good r K} {s : d.Stage} {ρ : ℕ}

theorem Aligned.refl (d : Seed a b p μ good r K) (L : Finset ℕ) : Aligned d d L :=
  ⟨rfl,rfl,rfl,rfl,rfl,fun _ _ _ => rfl,fun _ _ _ => rfl⟩

namespace Roster

variable [Fintype E] (l : Roster s)

def W (ρ : ℕ) := l.steps.image l.owner ∪ endsOf a b (s.J ρ)

theorem locate (hd : d.Routes) (hρ : ρ ∈ d.A \ s.L) {v : V} (hv : v ∈ l.W ρ) :
    v ∈ d.N ∨ ∃ e, good e ∧ (a e = v ∨ b e = v) := by
  rcases mem_union.mp hv with hv'|hv'
  · obtain ⟨c,hc,rfl⟩ := mem_image.mp hv'
    exact (l.location c hc).imp_left (fun h => s.inside h)
  · obtain ⟨e,he,he'⟩ := s.ends_mem hv'
    exact .inr ⟨e,(s.local_info hd hρ he).1,he'⟩

theorem avoid (hd' : d'.Routes) (hρ : ρ ∈ d.A \ s.L)
    (hal : Aligned d d' (insert ρ s.L)) {v : V} (hv : v ∈ l.W ρ)
    (guarded : ∀ c ∈ l.steps, l.owner c ≠ v → c ∈ d'.B (l.owner c)) :
    Disjoint (d'.B v) d'.A := by
  by_cases ho : v ∈ l.steps.image l.owner
  · exact l.shield d' hd' ρ hρ hal v ho guarded
  have tr := l.transfer d' (hal.mono (subset_insert _ _)) (fun c hc =>
    guarded c hc (fun h => ho (mem_image.mpr ⟨c,hc,h⟩)))
  by_cases hin : v ∈ s.T
  · exact s.avoid_at tr hd' hρ hal.A hin
  obtain ⟨f,hf,hfv⟩ := s.ends_mem ((mem_union.mp hv).resolve_left ho)
  obtain ⟨hf₀,hfρ,hft⟩ := s.mem_J.mp hf
  have hr : d'.φ f = ρ :=
    (hal.protect f hf₀ (mem_insert.mpr (.inl hfρ))).trans hfρ
  have hne : f ≠ d'.e₀ := by rw [hal.edge]; exact hf₀
  rcases hfv with h|h
  · have hy : b f ∈ s.T := hft.resolve_left (fun h' => hin (h ▸ h'))
    exact s.avoid_opposite tr hd' hal.A hy hne (.inr ⟨rfl,h⟩) (hr.symm ▸ s.spare_at hρ hy)
  · have hy : a f ∈ s.T := hft.resolve_right (fun h' => hin (h ▸ h'))
    exact s.avoid_opposite tr hd' hal.A hy hne (.inl ⟨rfl,h⟩) (hr.symm ▸ s.spare_at hρ hy)

end Roster
end CD.Seed

end

/-! ## Aligned -/

/-! # Stability of seeds under changes off the component of x

The seed data come from actual colorings of the same graph after
deleting i = xy. The first child may change, but the root and all
colored edges at x stay fixed, as do the protected color classes. -/
noncomputable section
open Finset
open scoped Classical
namespace CD.Graph
variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
variable {Δ : ℕ} {H : ℚ} {x y : V} {i : E} {c : E → Fin Δ}
variable (hΔ : (Δ : ℚ) = 3*H-1) (hc : G.Critical Δ) (hx : G.d x < H)
    (hne : x ≠ y) (hix : i ∈ G.inc x) (hiy : i ∈ G.inc y)
    (hp : G.Coloring (univ.erase i) c)

theorem makeSeed_simple : Seed.SimpleStar (G.makeSeed hΔ hc hx hne hix hiy hp) := by
  constructor
  · intro z e he hei h
    obtain ⟨a,ha,heq⟩ := mem_image.mp h
    have ha' : a = c e := Fin.ext heq
    exact G.mem_miss.mp ha e (G.seedBundle_mem.mp he).2.1 hei ha'.symm
  · intro z e he hei t f hf hfi heq
    obtain ⟨hxz,hex,hez⟩ := G.seedBundle_mem.mp he
    obtain ⟨hxt,hfx,hft⟩ := G.seedBundle_mem.mp hf
    have hef : e = f :=
      hp x e (mem_inter.mpr ⟨hex,mem_erase.mpr ⟨hei,mem_univ _⟩⟩)
        f (mem_inter.mpr ⟨hfx,mem_erase.mpr ⟨hfi,mem_univ _⟩⟩) (Fin.ext heq)
    subst f
    exact ((G.two_ends hxz hex hez hft).resolve_left hxt.symm).symm

theorem seed_high {v : V} (hv : v ∈ (G.makeSeed hΔ hc hx hne hix hiy hp).N) :
    2*H ≤ G.d v := by
  have hm : 0 < G.mu x v := (mem_filter.mp hv).2
  linarith only [G.critical_pair hc x v hm, hm, hΔ, hx]

theorem aligned_flip {c' : E → Fin Δ} {L : Finset ℕ} {β γ : Fin Δ}
    (hp' : G.Coloring (univ.erase i) c')
    (hal : Seed.Aligned (G.makeSeed hΔ hc hx hne hix hiy hp)
      (G.makeSeed hΔ hc hx hne hix hiy hp') L) (hb : β.val ∉ L) (hg : γ.val ∉ L) :
    Seed.Aligned (G.makeSeed hΔ hc hx hne hix hiy hp)
      (G.makeSeed hΔ hc hx hne hix hiy (G.flip_coloring hp' β γ x)) L := by
  have keep := G.flip_keep (G.connected_refl i c' β γ x)
  have hmiss : G.miss i (G.flipOutside i c' β γ x) x = G.miss i c' x := by
    ext δ
    rw [G.mem_miss, G.mem_miss]
    constructor
    · intro h f hf hfi
      rw [← keep f hf]
      exact h f hf hfi
    · intro h f hf hfi
      rw [keep f hf]
      exact h f hf hfi
  refine ⟨rfl, ?_, rfl, rfl, rfl, ?_, ?_⟩
  · change (G.miss i (G.flipOutside i c' β γ x) x).image Fin.val = _
    rw [hmiss]
    exact hal.A
  · intro z e he
    have hex := (G.seedBundle_mem.mp he).2.1
    exact (congrArg Fin.val (keep e hex)).trans (hal.fix z e he)
  · intro f hfi hfl
    have hcf : (c' f).val = (c f).val := hal.protect f hfi hfl
    have hn (δ : Fin Δ) (hd : δ.val ∉ L) : c' f ≠ δ := by
      intro h
      apply hd
      rw [← h, hcf]
      exact hfl
    rcases G.flip_cases i c' β γ x f with h|⟨h,_⟩|⟨h,_⟩
    · exact (congrArg Fin.val h).trans hcf
    · exact (hn β hb h).elim
    · exact (hn γ hg h).elim

end CD.Graph

end

/-! ## Start -/

/-! The first step of type (A1), an extra color when d(x) = 3, and the
integral cardinal bounds on seeds and stages used in Section 4.2. -/

noncomputable section
open Finset
open scoped Classical

namespace CD.Graph

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)

theorem first_move {Δ : ℕ} (hc : G.Critical Δ) (x : V) :
    ∃ (y z : V) (i j : E) (c : E → Fin Δ), x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      i ∈ G.inc x ∧ i ∈ G.inc y ∧ j ∈ G.inc x ∧ j ∈ G.inc z ∧ j ≠ i ∧
      G.Coloring (univ.erase i) c ∧ c j ∈ G.miss i c y := by
  have hn : 0 < ((G.inc x).card : ℚ) := by rw [← G.d_eq]; exact hc.pos x
  obtain ⟨i,hix⟩ := card_pos.mp (Nat.cast_pos.mp hn)
  obtain ⟨y,hxy,hiy⟩ := G.other_endpoint hix
  obtain ⟨c,hp⟩ := hc.deleted i
  have hcard : 0 < ((G.miss i c y).card : ℚ) := by
    rw [G.miss_card hp, if_pos hiy]
    linarith only [hc.max y]
  obtain ⟨a,ha⟩ := card_pos.mp (Nat.cast_pos.mp hcard)
  have hax : a ∉ G.miss i c x :=
    fun h => disjoint_left.mp (G.ends_disjoint hc hxy hix hiy hp) h ha
  have hcol : a ∈ ((G.inc x).erase i).image c := by
    by_contra hn
    exact hax (mem_sdiff.mpr ⟨mem_univ _, hn⟩)
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hcol
  obtain ⟨hji,hjx⟩ := mem_erase.mp hj
  obtain ⟨z,hxz,hjz⟩ := G.other_endpoint hjx
  have hyz : y ≠ z := fun h => G.mem_miss.mp ha j (h.symm ▸ hjz) hji rfl
  exact ⟨y,z,i,j,c,hxy,hxz,hyz,hix,hiy,hjx,hjz,hji,hp,ha⟩

theorem other_step {Δ : ℕ} {x : V} {i : E} {c : E → Fin Δ}
    (hi : i ∈ G.inc x) (hp : G.Coloring (univ.erase i) c)
    (h : G.d x = 3) (θ : Fin Δ) :
    ∃ β, β ≠ θ ∧ β ∉ G.miss i c x := by
  by_contra hn
  have hsub : (univ : Finset (Fin Δ)) ⊆ insert θ (G.miss i c x) := by
    intro β _
    by_cases hβ : β = θ
    · exact mem_insert.mpr (Or.inl hβ)
    · exact mem_insert_of_mem (by_contra (fun hm => hn ⟨β,hβ,hm⟩))
  have hcard := (card_le_card hsub).trans (card_insert_le θ (G.miss i c x))
  rw [card_univ, Fintype.card_fin] at hcard
  have hq := (Nat.cast_le (α := ℚ)).mpr hcard
  rw [Nat.cast_add, Nat.cast_one, G.miss_card hp, h, if_pos hi] at hq
  linarith

variable {Δ : ℕ} {H : ℚ} {x : V}

theorem small_inc_count (hΔ : (Δ : ℚ) = 3*H-1) (hx : G.d x < H) :
    (G.inc x).card ≤ Δ / 3 := by
  rw [G.d_eq] at hx
  have h : 3 * ((G.inc x).card : ℚ) < (Δ : ℚ) + 1 := by linarith
  have h' : 3 * (G.inc x).card < Δ + 1 := by exact_mod_cast h
  omega

theorem small_seen_count (hΔ : (Δ : ℚ) = 3*H-1) (hx : G.d x < H)
    (i : E) (c : E → Fin Δ) : (((G.inc x).erase i).image c).card ≤ Δ / 3 :=
  card_image_le.trans ((card_le_card (erase_subset _ _)).trans (G.small_inc_count hΔ hx))

theorem seed_large (hΔ : (Δ : ℚ) = 3*H-1) (hx : G.d x < H)
    (s : Seed G.a G.b (G.p H) (G.mu x) (G.Good H x) (G.r x) (3*H - G.d x)) :
    2 * (Δ / 3) + 1 ≤ s.A.card := by
  have h := G.small_inc_count hΔ hx
  have eq : (s.A.card : ℚ) + (G.inc x).card = (Δ : ℚ) + 1 := by
    rw [s.missing, ← G.d_eq]
    linarith
  have eq' : s.A.card + (G.inc x).card = Δ + 1 := by exact_mod_cast eq
  omega

theorem seed_stage_small (hΔ : (Δ : ℚ) = 3*H-1) (hx : G.d x < H)
    {s : Seed G.a G.b (G.p H) (G.mu x) (G.Good H x) (G.r x) (3*H - G.d x)}
    (t : s.Stage) : t.T.card ≤ Δ / 3 := by
  have hs : (s.N.card : ℚ) ≤ (G.inc x).card := by
    rw [← G.d_eq]
    linarith only [s.r_eq, G.r_bound x]
  exact (card_le_card t.inside).trans ((Nat.cast_le.mp hs).trans (G.small_inc_count hΔ hx))

end CD.Graph

end

/-! ## Backing -/

/-!
# Realizations of the auxiliary tree

A realization consists of one fixed tree and a family of proper colorings
preserving all colors at x and all classes used as labels, as well as ρ.
A member of this family need not realize every step. If a step needs a
color at v, the path stopping before its first use already certifies v.
-/

noncomputable section
open Finset
open scoped Classical

namespace CD.Graph
variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
variable {Δ : ℕ} {H : ℚ} {x y : V} {i : E} {c : E → Fin Δ}

structure Backing (H : ℚ) (Δ : ℕ) (x : V) (i : E)
    (t : CountTree G.a G.b (G.p H) (G.mu x) (G.Good H x) (G.r x) (3*H - G.d x))
    (ρ : ℕ) where
  delta : (Δ : ℚ) = 3*H-1
  hh : 1 ≤ H
  hx : G.d x < H
  available : ρ ∈ t.A \ t.tagged.image t.label
  large : 2 * (Δ / 3) + 1 ≤ t.A.card
  tree_small : t.T.card ≤ Δ / 3
  W : Finset V
  high : ∀ v ∈ W, 2*H ≤ G.d v
  covers : endsOf G.a G.b (t.J ρ) ⊆ W
  steps : Finset ℕ
  cardinal : steps.card + 1 = t.T.card
  apart : Disjoint steps t.A
  owner : ℕ → V
  owner_mem : ∀ b ∈ steps, owner b ∈ W
  specified : ∀ b ∈ steps, b ∈ t.B (owner b)
  allowed : (E → Fin Δ) → Prop
  start : E → Fin Δ
  base : allowed start
  initial : G.seedB H x i start = t.B
  proper : ∀ c, allowed c → G.Coloring (univ.erase i) c
  same : ∀ c, allowed c → (G.miss i c x).image Fin.val = t.A
  stable : ∀ c, allowed c → ∀ β γ : Fin Δ,
    β.val ∉ t.A → γ.val ∈ t.spare ρ → allowed (G.flipOutside i c β γ x)
  avoid : ∀ c, allowed c → ∀ v ∈ W,
    (∀ b ∈ steps, owner b ≠ v → b ∈ G.seedB H x i c (owner b)) →
    Disjoint (G.seedB H x i c v) t.A

variable (hΔ : (Δ : ℚ) = 3*H-1) (hc : G.Critical Δ) (hx : G.d x < H)
    (hne : x ≠ y) (hix : i ∈ G.inc x) (hiy : i ∈ G.inc y)
    (hp : G.Coloring (univ.erase i) c)

theorem makeSeed_backed
    (routes : ∀ c' : E → Fin Δ, ∀ hp' : G.Coloring (univ.erase i) c',
      (G.makeSeed hΔ hc hx hne hix hiy hp').Routes)
    (s : (G.makeSeed hΔ hc hx hne hix hiy hp).Stage)
    (hm : (G.makeSeed hΔ hc hx hne hix hiy hp).Maximal s)
    {ρ : ℕ} (hρ : ρ ∈ (G.makeSeed hΔ hc hx hne hix hiy hp).A \ s.L) :
    Nonempty (G.Backing H Δ x i (s.toTree (routes c hp) hm) ρ) := by
  let d := G.makeSeed hΔ hc hx hne hix hiy hp
  have h1 : 1 ≤ G.d x := by
    rw [G.d_eq]
    exact Nat.one_le_cast.mpr (card_pos.mpr ⟨i,hix⟩)
  have star := G.makeSeed_simple hΔ hc hx hne hix hiy hp
  obtain ⟨l⟩ := Seed.Built.roster star hm.1
  let allowed := fun c' : E → Fin Δ => ∃ hp' : G.Coloring (univ.erase i) c',
    Seed.Aligned d (G.makeSeed hΔ hc hx hne hix hiy hp') (insert ρ s.L)
  refine ⟨⟨hΔ,h1.trans hx.le,hx,hρ,G.seed_large hΔ hx d,G.seed_stage_small hΔ hx s,
    l.W ρ,?_,subset_union_right,l.steps,l.count,l.apart star,l.owner,
    fun b hb => mem_union.mpr (.inl (mem_image_of_mem _ hb)),l.specified,
    allowed,c,⟨hp,Seed.Aligned.refl d _⟩,rfl,fun _ h => h.choose,
    ?_,?_,?_⟩⟩
  · intro v hv
    rcases l.locate (routes c hp) hρ hv with hv'|⟨e,he,hev⟩
    · exact G.seed_high hΔ hc hx hne hix hiy hp hv'
    · exact hev.elim (fun h => h ▸ he.1) (fun h => h ▸ he.2.1)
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
      G.aligned_flip hΔ hc hx hne hix hiy hp hp' hal hβ hγ⟩
  · intro c' h v hv hkeep
    obtain ⟨hp',hal⟩ := h
    have hav := l.avoid (routes c' hp') hρ hal hv hkeep
    rw [hal.A] at hav
    exact hav

end CD.Graph

end

/-! ## TipSwap -/

/-! # Two candidate endpoints of a Kempe chain

When x is already missing one color, at least one of two further
vertices missing a color lies outside the component of x. Applying
the Kempe change there preserves all colors incident with x. -/
noncomputable section
open Finset
open scoped Classical

namespace CD.Graph

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)

theorem tipSwap {Δ : ℕ} {i : E} {c : E → Fin Δ} {x t t' : V} {β γ : Fin Δ}
    (hp : G.Coloring (univ.erase i) c) (hγ : γ ∈ G.miss i c x)
    (hxt : x ≠ t) (hxt' : x ≠ t') (hne : t ≠ t')
    (ht : β ∈ G.miss i c t ∨ γ ∈ G.miss i c t)
    (ht' : β ∈ G.miss i c t' ∨ γ ∈ G.miss i c t') :
    ∃ t₀ : V, (t₀ = t ∨ t₀ = t') ∧ ∃ c' : E → Fin Δ,
      G.Coloring (univ.erase i) c' ∧ (∀ f ∈ G.inc x, c' f = c f) ∧
      (∀ δ, δ ≠ β → δ ≠ γ → ∀ f, c' f = δ ↔ c f = δ) ∧
      (∀ f ∈ G.inc t₀, f ≠ i → c' f = Equiv.swap β γ (c f)) := by
  have out : ∃ t₀ : V, (t₀ = t ∨ t₀ = t') ∧ ¬ G.Connected i c β γ x t₀ := by
    by_cases h : G.Connected i c β γ x t
    · refine ⟨t', Or.inr rfl, fun h' => ?_⟩
      exact (G.connected_unique hp h h' hxt (Or.inr hγ) ht ht').elim
        (fun heq => hxt' heq.symm) (fun heq => hne heq.symm)
    · exact ⟨t, Or.inl rfl, h⟩
  obtain ⟨t₀, h₀, hnot⟩ := out
  refine ⟨t₀, h₀, G.flipOutside i c β γ x, G.flip_coloring hp β γ x,
    G.flip_keep (G.connected_refl i c β γ x), ?_, ?_⟩
  · intro δ hβ hγ' f
    rcases G.flip_cases i c β γ x f with h|⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · rw [h]
    · simp only [h₁,h₂,hβ.symm,hγ'.symm]
    · simp only [h₁,h₂,hβ.symm,hγ'.symm]
  · intro f hf hfi
    rw [G.flip_at β γ x t₀ hf hfi, if_neg hnot]

end CD.Graph

end

/-! ## Paired -/

/-!
# A concrete two-tip switch

This is the common-spare-color case of the separation argument on a
proper coloring of G − i. Only one missing color ρ is reserved here.
The proof does not assume the existence of a SwitchChart.
-/
noncomputable section
open Finset
open scoped Classical

namespace CD.Graph

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
variable {Δ : ℕ} {i : E} {c : E → Fin Δ} {x v w t u : V} {H : ℚ}
  {β γ ρ : Fin Δ} {S : Finset V}

/-- A missing color at v has tip v. A color on an edge from v to S
has the other endpoint of this edge as tip. -/
def PoolTip (i : E) (c : E → Fin Δ) (S : Finset V) (v : V) (β : Fin Δ) (t : V) : Prop :=
  (t = v ∧ β ∈ G.miss i c v) ∨
    (t ∈ S ∧ ∃ f, f ≠ i ∧ f ∈ G.inc v ∧ f ∈ G.inc t ∧ c f = β)

omit [Fintype V] in
theorem pool_tip (h : β ∈ G.colorPool i c v S) : ∃ t, G.PoolTip i c S v β t := by
  rcases G.mem_pool.mp h with h | ⟨t, ht, he⟩
  · exact ⟨v, .inl ⟨rfl,h⟩⟩
  · exact ⟨t, .inr ⟨ht,he⟩⟩

omit [Fintype V] in
theorem pool_tip_ne (hp : G.Coloring (univ.erase i) c)
    (hv : v ∉ S) (hw : w ∉ S) (hne : v ≠ w)
    (ht : G.PoolTip i c S v β t) (hu : G.PoolTip i c S w β u) : t ≠ u := by
  intro he
  subst u
  rcases ht with ⟨rfl,_⟩ | ⟨ht,f,hf,hfv,hft,hfc⟩
  · rcases hu with ⟨heq,_⟩ | ⟨ht,_⟩
    · exact hne heq
    · exact hv ht
  · rcases hu with ⟨heq,_⟩ | ⟨_,g,hg,hgw,hgt,hgc⟩
    · exact hw (heq ▸ ht)
    · have heq := hp t f (mem_inter.mpr ⟨hft,mem_erase.mpr ⟨hf,mem_univ _⟩⟩)
        g (mem_inter.mpr ⟨hgt,mem_erase.mpr ⟨hg,mem_univ _⟩⟩) (hfc.trans hgc.symm)
      subst g
      have hvt : v ≠ t := fun h => hv (h.symm ▸ ht)
      rcases G.two_ends hvt hfv hft hgw with h|h
      · exact hne h.symm
      · exact hw (h.symm ▸ ht)

omit [Fintype V] in
theorem pool_tip_change (ht : G.PoolTip i c S v β t) {c' : E → Fin Δ}
    (h : ∀ f ∈ G.inc t, f ≠ i → c' f = Equiv.swap β γ (c f)) :
    γ ∈ G.colorPool i c' v S := by
  apply G.mem_pool.mpr
  rcases ht with ⟨he,hb⟩ | ⟨ht,f,hf,hfv,hft,hfc⟩
  · subst t
    left
    apply G.mem_miss.mpr
    intro f hf hfi heq
    rw [h f hf hfi] at heq
    exact G.mem_miss.mp hb f hf hfi
      ((Equiv.swap_apply_eq_iff.mp heq).trans (Equiv.swap_apply_right _ _))
  · exact .inr ⟨t,ht,f,hf,hfv,hft,by rw [h f hft hf,hfc,Equiv.swap_apply_left]⟩

/-- At a small tip the incidence of β can be discarded when estimating
the number of unavailable colors. At a high tip no color is blocked. -/
theorem tip_block (hH : 1 < H) (hx : G.d x < H)
    (hS : S = (univ.filter fun z => G.d z < H).erase x)
    (hv : 2*H ≤ G.d v) (ht : G.PoolTip i c S v β t) :
    x ≠ t ∧ ∃ P : Finset (Fin Δ), (P.card : ℚ) + 1 < H ∧
      ∀ γ, γ ≠ β → γ ∉ P → β ∈ G.miss i c t ∨ γ ∈ G.miss i c t := by
  rcases ht with ⟨he,hb⟩ | ⟨ht,f,_,_,hft,hfc⟩
  · subst t
    exact ⟨fun h => by rw [h] at hx; linarith, ∅, by simpa using hH,
      fun _ _ _ => .inl hb⟩
  · rw [hS] at ht
    obtain ⟨hne,ht'⟩ := mem_erase.mp ht
    have hsmall := (mem_filter.mp ht').2
    have hb : β ∈ (G.inc t).image c := mem_image.mpr ⟨f,hft,hfc⟩
    refine ⟨hne.symm, ((G.inc t).image c).erase β, ?_, ?_⟩
    · rw [← Nat.cast_one (R := ℚ), ← Nat.cast_add, card_erase_add_one hb]
      rw [G.d_eq] at hsmall
      exact lt_of_le_of_lt (Nat.cast_le.mpr card_image_le) hsmall
    · intro γ hne' hγ
      right
      apply G.mem_miss.mpr
      exact fun e he _ heq => hγ (mem_erase.mpr ⟨hne',mem_image.mpr ⟨e,he,heq⟩⟩)

/-- A shared color β of two distinct high vertices' pools permits a
Kempe flip producing a missing-at-x color γ in one of the two new pools.
The changes preserve every edge at x and all classes outside {β,γ},
in particular the class of ρ. -/
theorem paired_swap (hΔ : (Δ : ℚ) = 3*H - 1) (hp : G.Coloring (univ.erase i) c)
    (hx : G.d x < H) (hi : i ∈ G.inc x)
    (hS : S = (univ.filter fun t => G.d t < H).erase x)
    (hv : 2*H ≤ G.d v) (hw : 2*H ≤ G.d w) (hne : v ≠ w)
    (hb : β ∈ G.colorPool i c v S) (hb' : β ∈ G.colorPool i c w S)
    (hρ : ρ ∈ G.miss i c x) (hβx : β ∉ G.miss i c x) :
    ∃ γ ∈ G.miss i c x, γ ≠ ρ ∧ ∃ c' : E → Fin Δ,
      G.Coloring (univ.erase i) c' ∧ (∀ f ∈ G.inc x, c' f = c f) ∧
      (∀ δ, δ ≠ β → δ ≠ γ → ∀ f, c' f = δ ↔ c f = δ) ∧
      (γ ∈ G.colorPool i c' v S ∨ γ ∈ G.colorPool i c' w S) := by
  have h1 : 1 ≤ G.d x := by
    rw [G.d_eq]
    exact Nat.one_le_cast.mpr (card_pos.mpr ⟨i,hi⟩)
  have hH := lt_of_le_of_lt h1 hx
  have out : ∀ z, 2*H ≤ G.d z → z ∉ S := by
    intro z hz hs
    rw [hS] at hs
    have hs' := (mem_filter.mp (mem_erase.mp hs).2).2
    linarith
  obtain ⟨t, ht⟩ := G.pool_tip hb
  obtain ⟨u, hu⟩ := G.pool_tip hb'
  have htu := G.pool_tip_ne hp (out v hv) (out w hw) hne ht hu
  obtain ⟨hxt, P, hP, hpt⟩ := G.tip_block hH hx hS hv ht
  obtain ⟨hxu, Q, hQ, hqu⟩ := G.tip_block hH hx hS hw hu
  have hmiss := G.miss_card hp x
  rw [if_pos hi] at hmiss
  have hcard : (P ∪ Q).card < ((G.miss i c x).erase ρ).card := by
    have hsum : ((P ∪ Q).card : ℚ) ≤ P.card + (Q.card : ℚ) := by
      rw [← Nat.cast_add]
      exact Nat.cast_le.mpr (card_union_le _ _)
    have he := congrArg (fun n : ℕ => (n : ℚ)) (card_erase_add_one hρ)
    push_cast at he
    apply (Nat.cast_lt (α := ℚ)).mp
    linarith only [hmiss,hΔ,hx,hP,hQ,hsum,he]
  obtain ⟨j, hj, hj'⟩ := exists_mem_not_mem_of_card_lt_card hcard
  obtain ⟨hjr,hjx⟩ := mem_erase.mp hj
  have hjb : j ≠ β := fun h => hβx (h ▸ hjx)
  obtain ⟨z,hz,c',hc',hfix,hrest,hchange⟩ :=
    G.tipSwap hp hjx hxt hxu htu (hpt j hjb (fun h => hj' (mem_union.mpr (.inl h))))
      (hqu j hjb (fun h => hj' (mem_union.mpr (.inr h))))
  refine ⟨j,hjx,hjr,c',hc',hfix,hrest,?_⟩
  rcases hz with rfl|rfl
  · exact .inl (G.pool_tip_change ht hchange)
  · exact .inr (G.pool_tip_change hu hchange)

end CD.Graph

end

/-! ## State -/

/-!
# Color states from actual edge colorings

A tip is chosen from its defining relation, which makes it compatible
with relabeling even outside the set of colors used by the argument.
-/
noncomputable section
open Finset
open scoped Classical

namespace CD.Graph

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
variable {Δ : ℕ} {H : ℚ} {x v w u z : V} {i : E} {c : E → Fin Δ} {β γ : Fin Δ}

private def pickTip (v : V) (P : V → Prop) : V :=
  if h : ∃ t, P t then h.choose else v

private theorem pickTip_spec {P : V → Prop} (v : V) (h : ∃ t, P t) :
    P (pickTip v P) := by
  rw [pickTip, dif_pos h]
  exact h.choose_spec

/-- The vertex state of a coloring of G − i, using natural numbers as
labels, as in the auxiliary tree. -/
def colorState (H : ℚ) (x : V) (i : E) (c : E → Fin Δ) : ColorState V where
  seen v := ((G.inc v).erase i).image fun f => (c f).val
  B := G.seedB H x i c
  tip v n := pickTip v (fun t => ∃ a : Fin Δ, a.val = n ∧
    G.PoolTip i c ((univ.filter fun t => G.d t < H).erase x) v a t)

theorem state_not_seen : β.val ∉ (G.colorState H x i c).seen v ↔ β ∈ G.miss i c v := by
  rw [G.mem_miss]
  constructor
  · intro hn f hf hfi heq
    exact hn (mem_image.mpr ⟨f, mem_erase.mpr ⟨hfi,hf⟩, congrArg Fin.val heq⟩)
  · intro hm h
    obtain ⟨f, hf, heq⟩ := mem_image.mp h
    exact hm f (mem_erase.mp hf).2 (mem_erase.mp hf).1 (Fin.ext heq)

theorem state_tip (h : β.val ∈ G.seedB H x i c v) :
    G.PoolTip i c ((univ.filter fun t => G.d t < H).erase x) v β
      ((G.colorState H x i c).tip v β.val) := by
  obtain ⟨α, hα, heq⟩ := mem_image.mp h
  have eq : α = β := Fin.ext heq
  subst α
  obtain ⟨t, ht⟩ := G.pool_tip hα
  let P (s : V) := ∃ a : Fin Δ, a.val = β.val ∧
    G.PoolTip i c ((univ.filter fun t => G.d t < H).erase x) v a s
  obtain ⟨a, he, htip⟩ := pickTip_spec (P := P) v ⟨t, β, rfl, ht⟩
  have he' : a = β := Fin.ext he
  rw [he'] at htip
  exact htip

theorem state_tips (hh : 1 ≤ H) (hx : G.d x < H) (hv : 2*H ≤ G.d v)
    (hb : β.val ∈ G.seedB H x i c v) :
    (G.colorState H x i c).tip v β.val ≠ x ∧
    (G.d ((G.colorState H x i c).tip v β.val) < H ↔
      β.val ∈ (G.colorState H x i c).seen ((G.colorState H x i c).tip v β.val)) := by
  rcases G.state_tip hb with ⟨ht, hm⟩ | ⟨ht,f,hf,_,hft,hcol⟩
  · rw [ht]
    have hnv : ¬ G.d v < H := by linarith
    have hne : v ≠ x := by intro he; rw [he] at hv; linarith
    exact ⟨hne, iff_of_false hnv (G.state_not_seen.mpr hm)⟩
  · obtain ⟨hn, hs⟩ := mem_erase.mp ht
    exact ⟨hn, iff_of_true (mem_filter.mp hs).2
      (mem_image.mpr ⟨f,mem_erase.mpr ⟨hf,hft⟩,congrArg Fin.val hcol⟩)⟩

theorem state_injective (hh : 1 ≤ H) (hp : G.Coloring (univ.erase i) c)
    (hv : 2*H ≤ G.d v) (hw : 2*H ≤ G.d w) (hne : v ≠ w)
    (hb : β.val ∈ G.seedB H x i c v) (hb' : β.val ∈ G.seedB H x i c w) :
    (G.colorState H x i c).tip v β.val ≠ (G.colorState H x i c).tip w β.val := by
  refine G.pool_tip_ne hp ?_ ?_ hne (G.state_tip hb) (G.state_tip hb')
  · intro h
    linarith only [hh, hv, (mem_filter.mp (mem_erase.mp h).2).2]
  · intro h
    linarith only [hh, hw, (mem_filter.mp (mem_erase.mp h).2).2]

theorem state_together (γ : Fin Δ) (hb : β.val ∈ G.seedB H x i c v) :
    G.Connected i c β γ x v ↔ G.Connected i c β γ x ((G.colorState H x i c).tip v β.val) := by
  rcases G.state_tip hb with ⟨ht, _⟩ | ⟨_,f,hf,hfv,hft,hcol⟩
  · rw [ht]
  · have he := G.connected_iff (c := c) (α := β) (β := γ) x hf (Or.inl hcol)
    rcases G.mem_inc.mp hfv with a | b <;> rcases G.mem_inc.mp hft with a' | b'
    · rw [← a', ← a]
    · rw [← b', ← a]
      exact he
    · rw [← a', ← b]
      exact he.symm
    · rw [← b', ← b]

theorem state_unique_tip (hp : G.Coloring (univ.erase i) c) (hg : γ ∈ G.miss i c x)
    (hu : G.Connected i c β γ x u) (hux : u ≠ x)
    (hmu : β.val ∉ (G.colorState H x i c).seen u ∨ γ.val ∉ (G.colorState H x i c).seen u)
    (hz : G.Connected i c β γ x z) (hzx : z ≠ x)
    (hmz : β.val ∉ (G.colorState H x i c).seen z ∨ γ.val ∉ (G.colorState H x i c).seen z) :
    u = z := by
  simp only [G.state_not_seen] at hmu hmz
  exact ((G.connected_unique hp hu hz hux.symm (Or.inr hg) hmu hmz).resolve_left hzx).symm

/-- Relabeling the colors incident to a vertex changes its seen colors
and its pool by the same permutation. The relation defining the tip is
transported unchanged to the corresponding new color. -/
private theorem state_relabel (H : ℚ) (x : V) {d : E → Fin Δ}
    (π : Equiv.Perm (Fin Δ)) (τ : Equiv.Perm ℕ)
    (hmap : ∀ a, (π a).val = τ a.val)
    (h : ∀ f ∈ G.inc v, f ≠ i → d f = π (c f)) :
    (G.colorState H x i d).seen v = ((G.colorState H x i c).seen v).image τ ∧
    (G.colorState H x i d).B v = ((G.colorState H x i c).B v).image τ ∧
    ∀ n, (G.colorState H x i d).tip v (τ n) = (G.colorState H x i c).tip v n := by
  let S := (univ.filter fun z => G.d z < H).erase x
  have miss (a : Fin Δ) : π a ∈ G.miss i d v ↔ a ∈ G.miss i c v := by
    rw [G.mem_miss, G.mem_miss]
    constructor
    · intro hn f hf hfi heq
      exact hn f hf hfi ((h f hf hfi).trans (congrArg π heq))
    · intro hn f hf hfi heq
      exact hn f hf hfi (π.injective ((h f hf hfi).symm.trans heq))
  have edge (a : Fin Δ) (t : V) :
      (∃ f, f ≠ i ∧ f ∈ G.inc v ∧ f ∈ G.inc t ∧ d f = π a) ↔
      (∃ f, f ≠ i ∧ f ∈ G.inc v ∧ f ∈ G.inc t ∧ c f = a) := by
    constructor
    · rintro ⟨f,hfi,hfv,hft,hc⟩
      exact ⟨f,hfi,hfv,hft,π.injective ((h f hfv hfi).symm.trans hc)⟩
    · rintro ⟨f,hfi,hfv,hft,hc⟩
      exact ⟨f,hfi,hfv,hft,(h f hfv hfi).trans (congrArg π hc)⟩
  have pool (a : Fin Δ) : π a ∈ G.colorPool i d v S ↔ a ∈ G.colorPool i c v S := by
    simp only [G.mem_pool, miss, edge]
  have tip (a : Fin Δ) (t : V) : G.PoolTip i d S v (π a) t ↔ G.PoolTip i c S v a t := by
    simp only [PoolTip, miss, edge]
  refine ⟨?_, ?_, ?_⟩
  · change ((G.inc v).erase i).image (fun f => (d f).val) =
      (((G.inc v).erase i).image (fun f => (c f).val)).image τ
    rw [image_image]
    apply image_congr
    intro f hf
    change (d f).val = τ (c f).val
    rw [h f (mem_erase.mp hf).2 (mem_erase.mp hf).1, hmap]
  · change (G.colorPool i d v S).image Fin.val =
      ((G.colorPool i c v S).image Fin.val).image τ
    rw [image_image]
    ext n
    constructor
    · intro hn
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hn
      obtain ⟨a,rfl⟩ := π.surjective b
      exact mem_image.mpr ⟨a,(pool a).mp hb,(hmap a).symm⟩
    · intro hn
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hn
      exact mem_image.mpr ⟨π a,(pool a).mpr ha,hmap a⟩
  · intro n
    apply congrArg (pickTip v)
    funext t
    apply propext
    constructor
    · rintro ⟨b,hb,ht⟩
      obtain ⟨a,rfl⟩ := π.surjective b
      exact ⟨a,τ.injective ((hmap a).symm.trans hb),(tip a t).mp ht⟩
    · rintro ⟨a,ha,ht⟩
      exact ⟨π a,(hmap a).trans (congrArg τ ha),(tip a t).mpr ht⟩

private theorem swap_val (α β a : Fin Δ) :
    (Equiv.swap α β a).val = Equiv.swap α.val β.val a.val := by
  by_cases ha : a = α
  · subst a
    rw [Equiv.swap_apply_left, Equiv.swap_apply_left]
  by_cases hb : a = β
  · subst a
    rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
  rw [Equiv.swap_apply_of_ne_of_ne ha hb, Equiv.swap_apply_of_ne_of_ne
    (show a.val ≠ α.val from fun h => ha (Fin.ext h))
    (show a.val ≠ β.val from fun h => hb (Fin.ext h))]

/-- A concrete Kempe change produces exactly the abstract state operation.
No injectivity assumption on the coloring is needed for this identity. -/
theorem state_flip (H : ℚ) (x : V) (i : E) (c : E → Fin Δ) (α β : Fin Δ) :
    G.colorState H x i (G.flipOutside i c α β x) =
      (G.colorState H x i c).flip {v | G.Connected i c α β x v} α.val β.val := by
  let s := G.colorState H x i c
  let d := G.flipOutside i c α β x
  let s' := G.colorState H x i d
  let r := s.flip {v | G.Connected i c α β x v} α.val β.val
  have local_eq (v : V) :
      s'.seen v = r.seen v ∧ s'.B v = r.B v ∧ ∀ n, s'.tip v n = r.tip v n := by
    by_cases hv : G.Connected i c α β x v
    · have h := G.state_relabel H x (v := v) (i := i) (c := c) (d := d)
        (Equiv.refl _) (Equiv.refl _) (fun _ => rfl) (fun f hf _ => G.flip_keep hv f hf)
      simpa [s', r, s, ColorState.flip, hv] using h
    · have hout : ∀ f ∈ G.inc v, f ≠ i → d f = Equiv.swap α β (c f) := by
        intro f hf hfi
        unfold d
        rw [G.flip_at α β x v hf hfi, if_neg hv]
      obtain ⟨he,hb,ht⟩ := G.state_relabel H x (Equiv.swap α β)
        (Equiv.swap α.val β.val) (swap_val α β) hout
      simp only [r, ColorState.flip, Set.mem_setOf_eq, if_neg hv]
      refine ⟨he, hb, fun n => ?_⟩
      simpa only [Equiv.swap_apply_self] using ht (Equiv.swap α.val β.val n)
  change ColorState.mk s'.seen s'.B s'.tip = ColorState.mk r.seen r.B r.tip
  rw [ColorState.mk.injEq]
  exact ⟨funext fun v => (local_eq v).1, funext fun v => (local_eq v).2.1,
    funext fun v => funext (local_eq v).2.2⟩

end CD.Graph

end

/-! ## ChartState -/

/-! # Natural-number labels for the concrete chain and tip lemmas

A natural number is converted back to a member of the finite palette
only when a color pool or a missing-color set supplies a witness. -/
noncomputable section
open Finset
open scoped Classical
namespace CD.Graph

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
variable {Δ : ℕ} {H : ℚ} {x v w u z : V} {i : E} {c : E → Fin Δ} {b g : ℕ}

def nchain (x : V) (i : E) (c : E → Fin Δ) (b g : ℕ) : Set V :=
  {z | ∃ β γ : Fin Δ, β.val = b ∧ γ.val = g ∧ G.Connected i c β γ x z}

omit [Fintype V] [Fintype E] in
theorem nchain_eq (x : V) (i : E) (c : E → Fin Δ) (β γ : Fin Δ) :
    G.nchain x i c β.val γ.val = {z | G.Connected i c β γ x z} := by
  ext z
  constructor
  · rintro ⟨β', γ', hb, hg, hc⟩
    obtain rfl := Fin.ext hb
    obtain rfl := Fin.ext hg
    exact hc
  · exact fun h => ⟨β, γ, rfl, rfl, h⟩

theorem nat_tips (hh : 1 ≤ H) (hx : G.d x < H) (hv : 2*H ≤ G.d v)
    (hb : b ∈ G.seedB H x i c v) :
    (G.colorState H x i c).tip v b ≠ x ∧
    (G.d ((G.colorState H x i c).tip v b) < H ↔
      b ∈ (G.colorState H x i c).seen ((G.colorState H x i c).tip v b)) := by
  obtain ⟨β, hβ, rfl⟩ := mem_image.mp hb
  exact G.state_tips hh hx hv hb

theorem nat_injective (hh : 1 ≤ H) (hp : G.Coloring (univ.erase i) c)
    (hv : 2*H ≤ G.d v) (hw : 2*H ≤ G.d w) (hne : v ≠ w)
    (hb : b ∈ G.seedB H x i c v) (hb' : b ∈ G.seedB H x i c w) :
    (G.colorState H x i c).tip v b ≠ (G.colorState H x i c).tip w b := by
  obtain ⟨β, hβ, rfl⟩ := mem_image.mp hb
  exact G.state_injective hh hp hv hw hne hb hb'

theorem nat_together (hg : g ∈ (G.miss i c x).image Fin.val) (hb : b ∈ G.seedB H x i c v) :
    v ∈ G.nchain x i c b g ↔ (G.colorState H x i c).tip v b ∈ G.nchain x i c b g := by
  obtain ⟨β, hβ, rfl⟩ := mem_image.mp hb
  obtain ⟨γ, hγ, rfl⟩ := mem_image.mp hg
  rw [G.nchain_eq]
  exact G.state_together γ hb

theorem nat_unique_tip (hp : G.Coloring (univ.erase i) c)
    (hb : b ∈ G.seedB H x i c v) (hg : g ∈ (G.miss i c x).image Fin.val)
    (hu : u ∈ G.nchain x i c b g) (hux : u ≠ x)
    (hmu : b ∉ (G.colorState H x i c).seen u ∨ g ∉ (G.colorState H x i c).seen u)
    (hz : z ∈ G.nchain x i c b g) (hzx : z ≠ x)
    (hmz : b ∉ (G.colorState H x i c).seen z ∨ g ∉ (G.colorState H x i c).seen z) :
    u = z := by
  obtain ⟨β, hβ, rfl⟩ := mem_image.mp hb
  obtain ⟨γ, hγ, rfl⟩ := mem_image.mp hg
  rw [G.nchain_eq] at hu hz
  exact G.state_unique_tip hp hγ hu hux hmu hz hzx hmz

end CD.Graph

end

/-! ## Charts -/

/-!
# From path reductions to actual switches

Every state used in the two-switch proof is represented by a proper
coloring of G − i. By choosing a representing coloring once per state,
the component used by each switch is unambiguous even when vertex data
do not uniquely determine the edge coloring.
-/

noncomputable section
open Finset
open scoped Classical

namespace CD.Graph

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E}
variable {Δ : ℕ} {H : ℚ} {x y : V} {i : E} {c : E → Fin Δ}

namespace Backing

variable {t : CountTree G.a G.b (G.p H) (G.mu x) (G.Good H x) (G.r x) (3*H - G.d x)}
variable {ρ : ℕ} (q : G.Backing H Δ x i t ρ)

def Fits (s : ColorState V) : Prop :=
  ∃ c, q.allowed c ∧ G.colorState H x i c = s

def Valid (s : ColorState V) : Prop := q.Fits s ∧ ∀ b ∈ q.steps, b ∈ s.B (q.owner b)

def Cert (s : ColorState V) (v : V) : Prop :=
  q.Fits s ∧ v ∈ q.W ∧ ∀ b ∈ q.steps, q.owner b ≠ v → b ∈ s.B (q.owner b)

def rep (s : ColorState V) : E → Fin Δ :=
  if h : q.Fits s then Classical.choose h else q.start

def component (s : ColorState V) : ℕ → ℕ → Set V := G.nchain x i (q.rep s)

variable {s : ColorState V} {v : V} {b g : ℕ}

theorem represents (hs : q.Fits s) :
    q.allowed (q.rep s) ∧ G.colorState H x i (q.rep s) = s := by
  rw [rep,dif_pos hs]
  exact Classical.choose_spec hs

theorem pool (hs : q.Fits s) (hb : b ∈ s.B v) : b ∈ G.seedB H x i (q.rep s) v := by
  change b ∈ (G.colorState H x i (q.rep s)).B v
  rw [(q.represents hs).2]
  exact hb

theorem missing (hs : q.Fits s) (hg : g ∈ t.spare ρ) :
    g ∈ (G.miss i (q.rep s) x).image Fin.val := by
  rw [q.same _ (q.represents hs).1]
  exact (mem_sdiff.mp (mem_erase.mp hg).2).1

theorem keepSafe (h : q.Cert s v) : Disjoint (s.B v) t.A := by
  have h' := q.avoid _ (q.represents h.1).1 v h.2.1
    (fun j hj hn => q.pool h.1 (h.2.2 j hj hn))
  change Disjoint ((G.colorState H x i (q.rep s)).B v) t.A at h'
  rwa [(q.represents h.1).2] at h'

theorem flip_fits (hs : q.Valid s) (hv : v ∈ q.W) (hb : b ∈ s.B v)
    (hg : g ∈ t.spare ρ) : q.Fits (s.flip (q.component s b g) b g) := by
  have hc : q.Cert s v := ⟨hs.1,hv,fun j hj _ => hs.2 j hj⟩
  have hba := disjoint_left.mp (q.keepSafe hc) hb
  obtain ⟨β,_,rfl⟩ := mem_image.mp (q.pool hs.1 hb)
  obtain ⟨γ,_,rfl⟩ := mem_image.mp (q.missing hs.1 hg)
  refine ⟨_, q.stable _ (q.represents hs.1).1 β γ hba hg, ?_⟩
  rw [G.state_flip, component, G.nchain_eq, (q.represents hs.1).2]

private theorem other_step (hs : q.Valid s) (hg : g ∈ t.spare ρ)
    (j : ℕ) (hj : j ∈ q.steps) (hne : j ≠ b) :
    j ∈ (s.flip (q.component s b g) b g).B (q.owner j) := by
  have hjg : j ≠ g := by
    intro heq
    subst j
    exact disjoint_left.mp q.apart hj (mem_sdiff.mp (mem_erase.mp hg).2).1
  exact (ColorState.flip_other _ (hs.2 j hj) hne hjg).1

include q in
theorem chart : Nonempty (SwitchChart t ρ) := by
  refine ⟨⟨q.available,Δ / 3,q.large,q.tree_small,x,fun z => G.d z < H,q.W,q.covers,
    q.steps,q.cardinal,q.apart,q.owner,q.owner_mem,G.colorState H x i q.start,q.initial,
    q.Valid,?_,q.Cert,?_,fun _ _ h => q.keepSafe h,fun _ h => h.2,?_,?_,?_,
    q.component,?_,?_,?_,?_⟩⟩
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
    apply q.other_step hs hg j hj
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
    · exact q.other_step hs hg j hj heq

end Backing

variable (G) (hΔ : (Δ : ℚ) = 3*H-1) (hc : G.Critical Δ) (hx : G.d x < H)
    (hne : x ≠ y) (hix : i ∈ G.inc x) (hiy : i ∈ G.inc y)
    (hp : G.Coloring (univ.erase i) c)

/-- No abstract switching assumption is needed once the path reductions
are available for each proper coloring of this deletion. -/
theorem makeSeed_charts
    (routes : ∀ c' : E → Fin Δ, ∀ hp' : G.Coloring (univ.erase i) c',
      (G.makeSeed hΔ hc hx hne hix hiy hp').Routes) :
    (G.makeSeed hΔ hc hx hne hix hiy hp).Charts (routes c hp) := by
  intro ρ hρ
  let d := G.makeSeed hΔ hc hx hne hix hiy hp
  obtain ⟨q⟩ := G.makeSeed_backed hΔ hc hx hne hix hiy hp routes
    (Classical.choose d.exists_maximal) (Classical.choose_spec d.exists_maximal)
    (ρ := ρ) hρ
  exact q.chart

end CD.Graph

end

/-! ## Paper -/

/-! # Criticality in the subgraph formulation

An arbitrary subgraph is given by a subset W of vertices and a subset F
of edges whose two endpoints belong to W. Distinct parallel edges may
be deleted independently. Restricting a coloring to the edges of F is
implemented by testing the coloring condition on F only. -/

noncomputable section
open Finset
open scoped Classical
namespace CD.Graph

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)

/-- The maximum degree is Δ, the chromatic index is Δ+1, and every
proper subgraph admits a Δ-edge-coloring. For a coloring of a subgraph
the labels on edges outside F are ignored. -/
structure PaperCritical (Δ : ℕ) : Prop where
  max : ∀ x, G.d x ≤ (Δ : ℚ)
  attained : ∃ x, G.d x = (Δ : ℚ)
  colorable : ∃ c : E → Fin (Δ + 1), G.Coloring univ c
  uncolorable : ∀ c : E → Fin Δ, ¬ G.Coloring univ c
  proper : ∀ (W : Finset V) (F : Finset E),
    (∀ e ∈ F, G.a e ∈ W ∧ G.b e ∈ W) → (W ≠ univ ∨ F ≠ univ) →
      ∃ c : E → Fin Δ, G.Coloring F c

variable {Δ : ℕ}

omit [Fintype V] in
/-- Give a deleted edge its own new color. -/
private theorem restore_edge {i : E} {c : E → Fin Δ}
    (hp : G.Coloring (univ.erase i) c) :
    ∃ d : E → Fin (Δ + 1), G.Coloring univ d := by
  let d (f : E) : Fin (Δ + 1) := if f = i then Fin.last Δ else (c f).castSucc
  refine ⟨d, ?_⟩
  intro x f hf g hg he
  have hval := congrArg Fin.val he
  by_cases hfi : f = i
  · by_cases hgi : g = i
    · exact hfi.trans hgi.symm
    · simp only [d, if_pos hfi, if_neg hgi, Fin.val_last, Fin.coe_castSucc] at hval
      exact ((c g).isLt.ne hval.symm).elim
  by_cases hgi : g = i
  · simp only [d, if_neg hfi, if_pos hgi, Fin.val_last, Fin.coe_castSucc] at hval
    exact ((c f).isLt.ne hval).elim
  simp only [d, if_neg hfi, if_neg hgi, Fin.coe_castSucc] at hval
  exact hp x f (mem_inter.mpr ⟨(mem_inter.mp hf).1,mem_erase.mpr ⟨hfi,mem_univ _⟩⟩)
    g (mem_inter.mpr ⟨(mem_inter.mp hg).1,mem_erase.mpr ⟨hgi,mem_univ _⟩⟩) (Fin.ext hval)

/-- Positive degree at every vertex ensures that even a proper subgraph
defined by removing vertices must omit an edge. -/
private theorem edge_omitted (h : ∀ x, 0 < G.d x)
    (W : Finset V) (F : Finset E)
    (hc : ∀ e ∈ F, G.a e ∈ W ∧ G.b e ∈ W) (hp : W ≠ univ ∨ F ≠ univ) :
    ∃ e, e ∉ F := by
  by_contra! hall
  have hF : F = univ := eq_univ_of_forall hall
  have hW : W = univ := by
    refine eq_univ_of_forall fun x => ?_
    have hx := h x
    rw [G.d_eq] at hx
    obtain ⟨e,he⟩ := card_pos.mp (Nat.cast_pos.mp hx)
    obtain ⟨ha,hb⟩ := hc e (hall e)
    exact (G.mem_inc.mp he).elim (fun hax => hax ▸ ha) (fun hbx => hbx ▸ hb)
  exact hp.elim (fun hn => hn hW) (fun hn => hn hF)

/-- Equivalence between the paper's definition and the version of
criticality used in the recoloring proofs. -/
theorem paper_iff : G.PaperCritical Δ ↔ G.Critical Δ := by
  constructor
  · intro h
    refine ⟨?_,h.max,h.attained,h.uncolorable,?_⟩
    · intro x
      rw [G.d_eq, Nat.cast_pos, card_pos]
      by_contra hnone
      have hsub (e : E) (_ : e ∈ (univ : Finset E)) :
          G.a e ∈ univ.erase x ∧ G.b e ∈ univ.erase x := by
        refine ⟨mem_erase.mpr ⟨?_,mem_univ _⟩,mem_erase.mpr ⟨?_,mem_univ _⟩⟩
        · exact fun he => hnone ⟨e, G.mem_inc.mpr (Or.inl he)⟩
        · exact fun he => hnone ⟨e, G.mem_inc.mpr (Or.inr he)⟩
      have hne : univ.erase x ≠ univ := by
        intro he
        have hm : x ∈ univ.erase x := by rw [he]; exact mem_univ _
        exact (mem_erase.mp hm).1 rfl
      obtain ⟨c,hc⟩ := h.proper _ _ hsub (Or.inl hne)
      exact h.uncolorable c hc
    · intro i
      have hne : univ.erase i ≠ univ := by
        intro he
        have hm : i ∈ univ.erase i := by rw [he]; exact mem_univ _
        exact (mem_erase.mp hm).1 rfl
      exact h.proper univ _ (fun _ _ => ⟨mem_univ _,mem_univ _⟩) (Or.inr hne)
  · intro h
    refine ⟨h.max,h.attained,?_,h.uncolorable,?_⟩
    · obtain ⟨x,_⟩ := h.attained
      have hp := h.pos x
      rw [G.d_eq] at hp
      obtain ⟨i,_⟩ := card_pos.mp (Nat.cast_pos.mp hp)
      obtain ⟨c,hc⟩ := h.deleted i
      exact G.restore_edge hc
    · intro W F hsub hproper
      obtain ⟨i,hi⟩ := G.edge_omitted h.pos W F hsub hproper
      obtain ⟨c,hc⟩ := h.deleted i
      refine ⟨c,?_⟩
      intro x f hf g hg he
      have sub : G.inc x ∩ F ⊆ G.inc x ∩ univ.erase i := by
        intro e he'
        obtain ⟨hex,hef⟩ := mem_inter.mp he'
        exact mem_inter.mpr ⟨hex, mem_erase.mpr ⟨fun h => hi (h ▸ hef), mem_univ _⟩⟩
      exact hc x f (sub hf) g (sub hg) he

end CD.Graph

end

/-! ## Sharp -/

/-! # Sharpness for every maximum degree at least two

The edges of the triangle are indexed by 0, ..., Δ. The first and last
edge meet vertex 2. The other Δ - 1 edges run between vertices 0 and 1.
-/
noncomputable section
open Finset
open scoped Classical

namespace CD

/-- The triangle of multiplicities Δ - 1, 1, 1 when Δ ≥ 2. -/
def triangle (Δ : ℕ) : Graph (Fin 3) (Fin (Δ + 1)) where
  a e := if e = 0 then 1 else 0
  b e := if e = 0 ∨ e = Fin.last Δ then 2 else 1
  loopless e := by
    by_cases h : e = 0
    · simp [h]
    · rw [if_neg h]
      split <;> decide

private theorem triangle_inc (Δ : ℕ) (hΔ : 2 ≤ Δ) :
    (triangle Δ).inc 0 = univ.erase 0 ∧
    (triangle Δ).inc 1 = univ.erase (Fin.last Δ) ∧
    (triangle Δ).inc 2 = {0, Fin.last Δ} := by
  have hne : (0 : Fin (Δ + 1)) ≠ Fin.last Δ := by
    simp only [ne_eq, Fin.ext_iff, Fin.val_zero, Fin.val_last]
    omega
  refine ⟨?_, ?_, ?_⟩ <;> ext e <;> rw [Graph.mem_inc]
  all_goals
    by_cases h : e = 0
    · simp [triangle, h, hne]
    · by_cases h' : e = Fin.last Δ
      · simp [triangle, h', hne.symm]
      · simp [triangle, h, h']

theorem triangle_degrees (Δ : ℕ) (hΔ : 2 ≤ Δ) :
    (triangle Δ).d 0 = (Δ : ℚ) ∧
    (triangle Δ).d 1 = (Δ : ℚ) ∧
    (triangle Δ).d 2 = 2 := by
  obtain ⟨h0, h1, h2⟩ := triangle_inc Δ hΔ
  have hne : (0 : Fin (Δ + 1)) ≠ Fin.last Δ := by
    simp only [ne_eq, Fin.ext_iff, Fin.val_zero, Fin.val_last]
    omega
  simp [Graph.d_eq, h0, h1, h2, card_erase_of_mem, card_pair hne]

/-- With only three vertices, any two edges of a loopless graph intersect. -/
private theorem three_uncolorable {E : Type} [Fintype E] (Δ : ℕ)
    (G : Graph (Fin 3) E) (hcard : Fintype.card E = Δ + 1) :
    ∀ c : E → Fin Δ, ¬ G.Coloring univ c := by
  intro c hc
  have hmeet : ∀ a b c d : Fin 3, a ≠ b → c ≠ d →
      ∃ x, (a = x ∨ b = x) ∧ (c = x ∨ d = x) := by decide
  have hinj : Function.Injective c := by
    intro e f h
    obtain ⟨x, he, hf⟩ :=
      hmeet (G.a e) (G.b e) (G.a f) (G.b f) (G.loopless e) (G.loopless f)
    exact hc x e (mem_inter.mpr ⟨G.mem_inc.mpr he, mem_univ _⟩)
      f (mem_inter.mpr ⟨G.mem_inc.mpr hf, mem_univ _⟩) h
  have hn := Fintype.card_le_of_injective c hinj
  rw [Fintype.card_fin, hcard] at hn
  omega

/-- After any edge is deleted the remaining Δ edges can all be given
different colors. The deleted edge's dummy color is never used. -/
private theorem after_deletion {E : Type} [Fintype E] (Δ : ℕ) (hΔ : 2 ≤ Δ)
    (G : Graph (Fin 3) E) (hcard : Fintype.card E = Δ + 1) (e : E) :
    ∃ c : E → Fin Δ, G.Coloring (univ.erase e) c := by
  let s := univ.erase e
  have hcount : Fintype.card ↥s = Fintype.card (Fin Δ) := by
    simp [s, card_erase_of_mem, hcard]
  let k : ↥s ≃ Fin Δ := Fintype.equivOfCardEq hcount
  refine ⟨fun f => if h : f ∈ s then k ⟨f, h⟩ else ⟨0, by omega⟩, ?_⟩
  intro x f hf g hg hfg
  have hfs : f ∈ s := (mem_inter.mp hf).2
  have hgs : g ∈ s := (mem_inter.mp hg).2
  simp only [dif_pos hfs, dif_pos hgs] at hfg
  exact congrArg Subtype.val (k.injective hfg)

theorem triangle_critical (Δ : ℕ) (hΔ : 2 ≤ Δ) : (triangle Δ).Critical Δ := by
  obtain ⟨h0, h1, h2⟩ := triangle_degrees Δ hΔ
  have hcases : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  have hd : (2 : ℚ) ≤ Δ := by exact_mod_cast hΔ
  refine ⟨?_, ?_, ⟨0, h0⟩, three_uncolorable Δ _ (Fintype.card_fin _),
    after_deletion Δ hΔ _ (Fintype.card_fin _)⟩
  · intro x
    rcases hcases x with rfl|rfl|rfl <;> linarith
  · intro x
    rcases hcases x with rfl|rfl|rfl <;> linarith

/-- For each Δ ≥ 2 the bound is attained, independently of any structural
assumption about critical multigraphs. -/
theorem sharp (Δ : ℕ) (hΔ : 2 ≤ Δ) :
    ∃ G : Graph (Fin 3) (Fin (Δ + 1)), G.Critical Δ ∧
      3 * Fintype.card (Fin (Δ + 1)) = (Δ + 1) * Fintype.card (Fin 3) := by
  exact ⟨triangle Δ, triangle_critical Δ hΔ, by simp [Nat.mul_comm]⟩

end CD

end

/-! ## Medium -/

noncomputable section
open Finset
open scoped Classical
namespace CD

/-! For a medium vertex the amount available from its high neighbors
is at least the amount required in Rule 1. The fan hypothesis counts
the edges whose other endpoints satisfy the three-vertex degree bound.
All sums use multiplicities, so parallel edges are retained. -/

private lemma rate_lower {H D d b : ℚ} (hl : D < 2 * H)
    (hb : 0 < b) (hs : b ≤ d - 2 * H) :
    b / (H + b - q H D) ≤ rate H d D := by
  have hq : q H D ≤ H := min_le_left _ _
  rw [rate, if_pos ⟨by linarith, hl⟩, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hq)]

/-- If at least mass `k` receives the stronger bound `t`, the total is
at least the baseline plus the improvement over this mass. -/
private lemma two_rates {V : Type} [Fintype V] {w f : V → ℚ}
    {P : V → Prop} [DecidablePred P] {k b t D : ℚ}
    (hw : ∀ v, 0 ≤ w v) (hs : ∑ v, w v = D)
    (hk : k ≤ ∑ v ∈ univ.filter P, w v) (hbt : b ≤ t)
    (hb : ∀ v, 0 < w v → b ≤ f v) (ht : ∀ v, 0 < w v → P v → t ≤ f v) :
    k * t + (D - k) * b ≤ ∑ v, w v * f v := by
  calc
    _ = D * b + k * (t - b) := by ring
    _ ≤ D * b + (∑ v ∈ univ.filter P, w v) * (t - b) :=
      add_le_add_left (mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hbt)) _
    _ ≤ _ := by
      rw [← hs, sum_filter, sum_mul, sum_mul, ← sum_add_distrib]
      refine sum_le_sum fun v _ => ?_
      rcases (hw v).eq_or_lt with hz | hpos
      · simp [← hz]
      by_cases hv : P v
      · rw [if_pos hv, ← mul_add, add_sub_cancel]
        exact mul_le_mul_of_nonneg_left (ht v hpos hv) (hw v)
      · rw [if_neg hv, zero_mul, add_zero]
        exact mul_le_mul_of_nonneg_left (hb v hpos) (hw v)

set_option maxHeartbeats 700000 in
/-- Claim 3.1. The fan count at each neighbor forces sufficient total rate. -/
theorem medium {V : Type} [Fintype V] {H D : ℚ} {w d : V → ℚ}
    (hH : 1 ≤ H) (hD : H ≤ D) (hl : D < 2*H)
    (hw : ∀ v, 0 ≤ w v) (hs : ∑ v, w v = D)
    (hfan : ∀ u, 0 < w u →
      3*H - d u ≤ ∑ v ∈ univ.filter (fun v => 6*H ≤ D + d u + d v), w v) :
    q H D ≤ R H w d D := by
  have Dpos : 0 < D := by linarith
  have hq : q H D = 2*H - D := min_eq_right (by linarith)
  have qpos : 0 < q H D := by linarith
  have qle : q H D ≤ H := by linarith
  obtain ⟨u, hu, hmin⟩ := (univ.filter (fun v => 0 < w v)).exists_min_image d (by
    obtain ⟨v, hv, hv'⟩ := exists_ne_zero_of_sum_ne_zero (by rw [hs]; exact Dpos.ne' : (∑ v, w v) ≠ 0)
    exact ⟨v, mem_filter.mpr ⟨hv, (hw v).lt_of_ne (Ne.symm hv')⟩⟩)
  let a := d u - 2*H
  have ha : a = d u - 2*H := rfl
  have amin : ∀ v, 0 < w v → a ≤ d v - 2*H := by
    intro v hv
    exact sub_le_sub_right (hmin v (mem_filter.mpr ⟨mem_univ v, hv⟩)) _
  unfold R
  by_cases h : q H D / 2 ≤ a
  · -- All edges already have sufficient rate.
    calc
      _ = (∑ v, w v) * (q H D / D) := by rw [hs, mul_div_cancel₀ _ Dpos.ne']
      _ ≤ _ := by
        rw [sum_mul]
        refine sum_le_sum fun v _ => ?_
        rcases (hw v).eq_or_lt with hz | hv
        · simp [← hz]
        apply mul_le_mul_of_nonneg_left _ (hw v)
        have L := rate_lower hl (show 0 < q H D / 2 by linarith) (h.trans (amin v hv))
        refine le_trans ?_ L
        rw [div_le_div_iff₀ Dpos (by linarith)]
        have hprod : q H D * q H D = q H D * (2*H - D) := congrArg (fun z => q H D * z) hq
        nlinarith only [hprod]
  · -- At least H-a edges have the improved rate.
    have mass : H - a ≤ ∑ v ∈ univ.filter (fun v => 6*H ≤ D + d u + d v), w v := by
      rw [show H - a = 3*H - d u by linarith]
      exact hfan u (mem_filter.mp hu).2
    have ha' : 0 < H - a := by linarith
    have hqa : 0 < q H D - a := by linarith
    have strong : ∀ v, 0 < w v → 6*H ≤ D + d u + d v →
        (q H D - a) / (H - a) ≤ rate H (d v) D := by
      intro v _ hv
      rw [show H - a = H + (q H D - a) - q H D by ring]
      exact rate_lower hl hqa (by linarith)
    rcases le_or_gt a 0 with ha0 | ha0
    · have base : ∀ v, 0 < w v → 0 ≤ rate H (d v) D := by
        intro v _
        unfold rate
        split
        · rename_i hhigh
          exact div_nonneg (sub_nonneg.mpr hhigh.1) (by linarith [hhigh.1])
        · exact le_rfl
      refine le_trans ?_ (two_rates hw hs mass (div_nonneg hqa.le ha'.le) base strong)
      rw [mul_div_cancel₀ _ ha'.ne', mul_zero, add_zero]
      linarith
    · have hb : 0 < H + a - q H D := by linarith
      have base : ∀ v, 0 < w v → a / (H + a - q H D) ≤ rate H (d v) D :=
        fun v hv => rate_lower hl ha0 (amin v hv)
      have gain : a / (H + a - q H D) ≤ (q H D - a) / (H - a) := by
        rw [div_le_div_iff₀ hb ha']
        nlinarith only [mul_nonneg (sub_nonneg.mpr qle)
          (show 0 ≤ q H D - 2*a by linarith)]
      refine le_trans ?_ (two_rates hw hs mass gain base strong)
      rw [show D - (H - a) = H + a - q H D by linarith,
        mul_div_cancel₀ _ ha'.ne', mul_div_cancel₀ _ hb.ne', sub_add_cancel]

end CD

end

/-! ## First -/

/-! The first rule as an actual transfer matrix.  An entry accounts for
all parallel edges joining its row vertex to its column vertex. -/
noncomputable section
open Finset
open scoped Classical
namespace CD.Graph
variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)

/-- The numerical consequences of the multi-fan theorem used in Rule 1. -/
structure FirstData (H : ℚ) : Prop where
  H1 : 1 ≤ H
  upper : ∀ v, G.d v ≤ 3*H-1
  pair : ∀ v x, 0 < G.mu v x → 3*H + G.mu v x ≤ G.d v + G.d x
  triple : ∀ x u, 0 < G.mu x u →
    3*H - G.d u ≤ ∑ v ∈ univ.filter (fun v => 6*H ≤ G.d x + G.d u + G.d v), G.mu x v
  fan : ∀ v, HighFan H (G.mu v) G.d

def pool (H : ℚ) (x : V) := R H (G.mu x) G.d (G.d x)

def factor (H : ℚ) (x : V) : ℚ :=
  if H ≤ G.d x ∧ G.d x < 2*H then q H (G.d x) / G.pool H x else 1

def pay (H : ℚ) (v x : V) : ℚ :=
  G.mu v x * rate H (G.d v) (G.d x) * G.factor H x

def M (H : ℚ) (v : V) : ℚ :=
  G.d v + (∑ u, G.pay H u v) - ∑ x, G.pay H v x

variable {H : ℚ}

theorem pool_bound (h : G.FirstData H) (x : V)
    (hx : H ≤ G.d x) (hl : G.d x < 2*H) :
    q H (G.d x) ≤ G.pool H x :=
  medium h.H1 hx hl (G.mu_nonneg x) rfl (h.triple x)

theorem factor_bounds (h : G.FirstData H) (x : V) :
    0 ≤ G.factor H x ∧ G.factor H x ≤ 1 := by
  unfold factor
  split
  · rename_i hm
    have hq : 0 < q H (G.d x) := lt_min (by linarith [h.H1]) (sub_pos.mpr hm.2)
    have hc := G.pool_bound h x hm.1 hm.2
    have hR := hq.trans_le hc
    exact ⟨div_nonneg hq.le hR.le, (div_le_one hR).mpr hc⟩
  · exact ⟨zero_le_one, le_rfl⟩

theorem rate_bounds {a b : ℚ} : 0 ≤ rate H a b ∧ rate H a b ≤ 1 := by
  have hq : q H b ≤ H := min_le_left _ _
  unfold rate
  split
  · rename_i hc
    have ha := sub_nonneg.mpr hc.1
    have hb : a - 2*H ≤ H + (a - 2*H) - q H b := by linarith
    refine ⟨div_nonneg ha (ha.trans hb), ?_⟩
    rcases ha.eq_or_lt with he | hp
    · rw [← he, zero_div]; exact zero_le_one
    · exact (div_le_one (hp.trans_le hb)).mpr hb
  · exact ⟨le_rfl, zero_le_one⟩

theorem pay_nonneg (h : G.FirstData H) (v x : V) : 0 ≤ G.pay H v x :=
  mul_nonneg (mul_nonneg (G.mu_nonneg v x) rate_bounds.1) (G.factor_bounds h x).1

theorem pay_cap (h : G.FirstData H) (v x : V) :
    G.pay H v x ≤ G.mu v x * rate H (G.d v) (G.d x) :=
  mul_le_of_le_one_right (mul_nonneg (G.mu_nonneg v x) rate_bounds.1)
    (G.factor_bounds h x).2

theorem pay_one (h : G.FirstData H) (v x : V) : G.pay H v x ≤ G.mu v x :=
  (G.pay_cap h v x).trans (mul_le_of_le_one_right (G.mu_nonneg v x) rate_bounds.2)

theorem pay_small (h : G.FirstData H) {x : V} (hx : G.d x < H) (v : V) :
    G.pay H v x = G.mu v x := by
  rcases (G.mu_nonneg v x).eq_or_lt with hz | hp
  · simp [pay, ← hz]
  have hv : 2*H < G.d v := by linarith [h.pair v x hp]
  have hl : G.d x < 2*H := by linarith [h.H1]
  have hq : q H (G.d x) = H := min_eq_left (by linarith)
  have hf : G.factor H x = 1 := if_neg fun h' => not_le_of_gt hx h'.1
  rw [pay, rate, if_pos ⟨hv.le, hl⟩, hq, add_sub_cancel_left,
    div_self (sub_pos.mpr hv).ne', hf, mul_one, mul_one]

theorem incoming_small (h : G.FirstData H) {x : V} (hx : G.d x < H) :
    ∑ v, G.pay H v x = G.d x := by
  exact sum_congr rfl fun v _ => (G.pay_small h hx v).trans (G.mu_symm v x)

theorem incoming_medium (h : G.FirstData H) {x : V}
    (hx : H ≤ G.d x) (hl : G.d x < 2*H) :
    ∑ v, G.pay H v x = 2*H - G.d x := by
  have hq : q H (G.d x) = 2*H - G.d x := min_eq_right (by linarith)
  have hc := G.pool_bound h x hx hl
  have hpos : 0 < G.pool H x := by linarith
  calc
    _ = G.pool H x * G.factor H x := by
      unfold pool R
      rw [sum_mul]
      exact sum_congr rfl fun v _ => by rw [pay, G.mu_symm v x]
    _ = _ := by rw [factor, if_pos ⟨hx, hl⟩, mul_div_cancel₀ _ hpos.ne', hq]

theorem pay_deficit (h : G.FirstData H) (v x : V) (hx : G.d x < 2*H) :
    G.pay H v x ≤ 2*H - G.d x := by
  have hle : G.pay H v x ≤ ∑ u, G.pay H u x :=
    single_le_sum (fun u _ => G.pay_nonneg h u x) (mem_univ v)
  apply hle.trans
  rcases lt_or_ge (G.d x) H with hs | hm
  · rw [G.incoming_small h hs]; linarith
  · exact (G.incoming_medium h hm hx).le

theorem M_low {x : V} (hx : G.d x < 2*H) :
    G.M H x = G.d x + ∑ v, G.pay H v x := by
  simp [M, pay, rate, not_le_of_gt hx]

theorem M_small (h : G.FirstData H) {x : V} (hx : G.d x < H) :
    G.M H x = 2*G.d x := by
  rw [G.M_low (by linarith [h.H1] : G.d x < 2*H), G.incoming_small h hx]
  ring

theorem M_high (h : G.FirstData H) {v : V} (hv : 2*H ≤ G.d v) :
    2*H ≤ G.M H v := by
  have hout := high h.H1 hv h.upper (G.mu_nonneg v) rfl (h.pair v)
    (G.pay_cap h v) (G.pay_one h v) (G.pay_deficit h v) (h.fan v)
  have hin : 0 ≤ ∑ u, G.pay H u v := sum_nonneg fun u _ => G.pay_nonneg h u v
  unfold M
  linarith

theorem M_large (h : G.FirstData H) {x : V} (hx : H ≤ G.d x) :
    2*H ≤ G.M H x := by
  rcases lt_or_ge (G.d x) (2*H) with hl | hh
  · rw [G.M_low hl, G.incoming_medium h hx hl]; linarith
  · exact G.M_high h hh

/-- Conservation holds without any structural input. -/
theorem M_sum (H : ℚ) : (∑ v, G.M H v) = 2 * (Fintype.card E : ℚ) := by
  unfold M
  rw [sum_sub_distrib, sum_add_distrib, G.degree_sum, sum_comm (f := fun v u => G.pay H u v)]
  ring

end CD.Graph

end

/-! ## Conserve -/

/-! A nonnegative budget on an edge is used by at most one recipient. -/

noncomputable section
open Finset
open scoped Classical
namespace CD

/-- The total charge redistributed along disjoint edge sets is at most
the total available on the edges. Parallel copies are counted separately. -/
theorem conserve {V E : Type} [Fintype V] [Fintype E]
    (S : V → Finset E) (w : E → ℚ) (hw : ∀ e, 0 ≤ w e)
    (h : ∀ x y e, e ∈ S x → e ∈ S y → x = y) :
    (∑ x, ∑ e ∈ S x, w e) ≤ ∑ e, w e := by
  have restrict (x : V) : (∑ e ∈ S x, w e) = ∑ e, if e ∈ S x then w e else 0 := by
    rw [← sum_filter]
    simp
  simp_rw [restrict]
  rw [sum_comm]
  refine sum_le_sum fun e _ => ?_
  by_cases he : ∃ x, e ∈ S x
  · obtain ⟨x, hx⟩ := he
    rw [sum_eq_single_of_mem x (mem_univ _), if_pos hx]
    intro y _ hy
    exact if_neg fun hye => hy (h y x e hye hx)
  · have hn : ∀ x, e ∉ S x := fun x hx => he ⟨x, hx⟩
    simpa [hn] using hw e

end CD

end

/-! ## Balance -/

/-! Rule 2. For accounting we reserve the shares on *all* high-high
edges, then spend only those assigned to a small vertex. Unspent shares
can be ignored for a lower bound. -/
noncomputable section
open Finset
open scoped Classical
namespace CD.Graph
variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)

def flag (H : ℚ) (v : V) : ℚ := if G.d v < 2*H then 0 else 1

def capacity (H : ℚ) (v : V) : ℚ := G.d v - G.mass (2*H) v

def share (H : ℚ) (v : V) : ℚ :=
  if G.d v < 2*H then 0 else (G.M H v - 2*H) / G.capacity H v

def keep (H : ℚ) (v : V) : ℚ := G.M H v - G.share H v * G.capacity H v

def weight (H : ℚ) (e : E) : ℚ :=
  G.share H (G.a e) * G.flag H (G.b e) + G.share H (G.b e) * G.flag H (G.a e)

def finalLower (H : ℚ) (S : V → Finset E) (v : V) : ℚ :=
  G.keep H v + ∑ e ∈ S v, G.weight H e

variable {H : ℚ}

theorem capacity_nonneg (H : ℚ) (v : V) : 0 ≤ G.capacity H v :=
  sub_nonneg.mpr (G.mass_le (2*H) v)

theorem capacity_sum (H : ℚ) (v : V) :
    ∑ u, G.mu v u * G.flag H u = G.capacity H v := by
  unfold capacity mass
  rw [show G.d v = ∑ u, G.mu v u from rfl]
  rw [sum_filter, ← sum_sub_distrib]
  exact sum_congr rfl fun u _ => by
    by_cases hu : G.d u < 2*H <;> simp [flag, hu]

theorem share_nonneg (h : G.FirstData H) (v : V) : 0 ≤ G.share H v := by
  unfold share
  split
  · exact le_rfl
  · rename_i hn
    exact div_nonneg (sub_nonneg.mpr (G.M_high h (le_of_not_gt hn))) (G.capacity_nonneg H v)

theorem weight_nonneg (h : G.FirstData H) (e : E) : 0 ≤ G.weight H e := by
  have hflag (v : V) : 0 ≤ G.flag H v := by unfold flag; split <;> norm_num
  exact add_nonneg (mul_nonneg (G.share_nonneg h _) (hflag _))
    (mul_nonneg (G.share_nonneg h _) (hflag _))

theorem keep_large (h : G.FirstData H) {v : V} (hv : H ≤ G.d v) : 2*H ≤ G.keep H v := by
  have hM := G.M_large h hv
  unfold keep share
  split
  · simpa using hM
  · by_cases hz : G.capacity H v = 0
    · simpa [hz] using hM
    · rw [div_mul_cancel₀ _ hz]; linarith

theorem keep_small (h : G.FirstData H) {v : V} (hv : G.d v < H) :
    G.keep H v = 2*G.d v := by
  have hl : G.d v < 2*H := by linarith [h.H1]
  simp [keep, share, hl, G.M_small h hv]

/-- Double-count the two end contributions of every edge. -/
theorem balance (H : ℚ) :
    (∑ v, G.keep H v) + (∑ e, G.weight H e) = 2 * (Fintype.card E : ℚ) := by
  unfold keep weight
  rw [sum_sub_distrib, G.edge_sum (G.share H) (G.flag H)]
  simp_rw [G.capacity_sum H]
  rw [sub_add_cancel, G.M_sum]

theorem budget (h : G.FirstData H) (S : V → Finset E)
    (hs : ∀ x e, e ∈ S x → G.d x < H ∧ G.Eligible H x e) :
    (∑ v, G.finalLower H S v) ≤ 2 * (Fintype.card E : ℚ) := by
  have hu : ∀ x y e, e ∈ S x → e ∈ S y → x = y := by
    intro x y e ex ey
    exact G.unique h.upper (hs x e ex).1 (hs y e ey).1 (hs x e ex).2 (hs y e ey).2
  unfold finalLower
  rw [sum_add_distrib, ← G.balance H]
  exact add_le_add le_rfl (conserve S _ (G.weight_nonneg h) hu)

theorem M_floor (h : G.FirstData H) (v : V) :
    G.capacity H v ≤ G.M H v := by
  have hin : 0 ≤ ∑ u, G.pay H u v := sum_nonneg fun u _ => G.pay_nonneg h u v
  have hout : ∑ x, G.pay H v x ≤ G.mass (2*H) v := by
    unfold mass
    rw [sum_filter]
    refine sum_le_sum fun x _ => ?_
    split
    · exact G.pay_one h v x
    · rename_i hx
      simp [pay, rate, hx]
  unfold M capacity
  linarith

theorem share_floor (h : G.FirstData H) {x v : V} (hx : G.d x < H)
    (hv : 2*H ≤ G.d v) (hl : G.ell H v ≤ G.d x - 1) :
    let s := G.d x - 1 - G.ell H v
    (H - G.d x + s) / (3*H - G.d x + s) ≤ G.share H v := by
  have he : G.capacity H v = 3*H - 1 - G.ell H v := by unfold capacity ell; ring
  have hden : 0 < G.capacity H v := by linarith [h.H1]
  dsimp only
  rw [share, if_neg (not_lt_of_ge hv),
    show 3*H - G.d x + (G.d x - 1 - G.ell H v) = G.capacity H v by linarith]
  exact div_le_div_of_nonneg_right (by linarith [G.M_floor h v]) hden.le

end CD.Graph

end

/-! ## Small -/

/-! Section 3.2. The two quantities `u` and `v` witnessing the hypothesis on each
edge are the endpoint slacks D − 1 − ℓ. No assumption is made that distinct
edges have distinct endpoints. -/

noncomputable section
open Finset
open scoped Classical
namespace CD

/-- The endpoint inequality of page 6, written with a common denominator on the left.
After clearing the positive denominators the difference is 2 u (D − u). -/
theorem endpoint_share {H D u : ℚ} (hH : 1 ≤ H) (hd : D < H)
    (hu : 0 ≤ u) (huD : u ≤ D-1) :
    (3*(H-D)+2*u)/(3*(3*H-D)) ≤ (H-D+u)/(3*H-D+u) := by
  have hK : 0 < 3*H-D := by linarith only [hH, hd]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_nonneg hu (show 0 ≤ D - u by linarith only [huD])]

/-- The combined payment from the two ends of a selected edge. -/
theorem edge_gain {H D r u v a b : ℚ}
    (hH : 1 ≤ H) (hd : D < H)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huD : u ≤ D-1) (hvD : v ≤ D-1)
    (hp : r ≤ u + v) (ha : (H-D+u)/(3*H-D+u) ≤ a) (hb : (H-D+v)/(3*H-D+v) ≤ b) :
    (6*(H-D)+2*r)/(3*(3*H-D)) ≤ a+b := by
  apply le_trans _ (add_le_add ((endpoint_share hH hd hu huD).trans ha)
    ((endpoint_share hH hd hv hvD).trans hb))
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith only [hp]) (by linarith only [hH, hd])

private theorem gain_identity {H D r : ℚ} (hH : 1 ≤ H) (hd : D < H) :
    2*D + (3*H-D-r)*((6*(H-D)+2*r)/(3*(3*H-D))) =
    2*H + 2*r*(2*D-r)/(3*(3*H-D)) := by
  have hK : 0 < 3*H-D := by linarith
  field_simp
  ring

/-- Section 3.2. Summing over any family supplied by Lemma 2.4 suffices. -/
theorem small {E : Type} {H D r : ℚ} {s : Finset E} {left right : E → ℚ}
    (hH : 1 ≤ H) (hd : D < H) (hr : 0 ≤ r) (hrd : r ≤ D - 2)
    (hc : 3*H - D - r ≤ (s.card : ℚ))
    (hs : ∀ e ∈ s, ∃ u v : ℚ, 0 ≤ u ∧ 0 ≤ v ∧ u ≤ D-1 ∧ v ≤ D-1 ∧ r ≤ u + v ∧
      (H-D+u)/(3*H-D+u) ≤ left e ∧ (H-D+v)/(3*H-D+v) ≤ right e) :
    2*H + 2*r*(2*D-r)/(3*(3*H-D)) ≤ 2*D + ∑ e ∈ s, (left e + right e) := by
  rw [← gain_identity hH hd]
  apply add_le_add_left
  have hK : 0 < 3*H-D := by linarith only [hrd, hr, hd]
  have hn : 0 ≤ (6*(H-D)+2*r)/(3*(3*H-D)) :=
    div_nonneg (by linarith only [hd, hr]) (by positivity)
  apply le_trans (mul_le_mul_of_nonneg_right hc hn)
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro e he
  obtain ⟨u, v, hu, hv, huD, hvD, hp, ha, hb⟩ := hs e he
  exact edge_gain hH hd hu hv huD hvD hp ha hb

theorem extra_nonneg {H D r : ℚ} (hH : 1 ≤ H) (hd : D < H)
    (hr : 0 ≤ r) (hrd : r ≤ D - 2) :
    0 ≤ 2*r*(2*D-r)/(3*(3*H-D)) := by
  exact div_nonneg (mul_nonneg (by linarith only [hr]) (by linarith only [hr, hrd]))
    (by linarith only [hH, hd])

/-- Equality in the final bound at this small vertex forces exactly two neighbors. -/
theorem small_zero_excess {H D r : ℚ} (hH : 1 ≤ H) (hd : D < H)
    (hr : 0 ≤ r) (hrd : r ≤ D - 2)
    (h : 2*H + 2*r*(2*D-r)/(3*(3*H-D)) ≤ 2*H) : r = 0 := by
  by_contra hne
  have hrp : 0 < r := lt_of_le_of_ne hr (Ne.symm hne)
  have hp : 0 < 2*r*(2*D-r)/(3*(3*H-D)) :=
    div_pos (mul_pos (by linarith only [hrp]) (by linarith only [hrd, hr]))
      (by linarith only [hH, hd])
  linarith only [hp, h]

/-- If a small vertex receives exactly its deficit, then precisely K
edges were selected, and both endpoint slacks vanish on every one. -/
theorem small_tight {E : Type} {H D r : ℚ} {s : Finset E} {left right : E → ℚ}
    (hH : 1 ≤ H) (hd : D < H) (hr : 0 ≤ r) (hrd : r ≤ D - 2)
    (hc : 3*H - D - r ≤ (s.card : ℚ))
    (hs : ∀ e ∈ s, ∃ u v : ℚ, 0 ≤ u ∧ 0 ≤ v ∧ u ≤ D-1 ∧ v ≤ D-1 ∧ r ≤ u + v ∧
      (H-D+u)/(3*H-D+u) ≤ left e ∧ (H-D+v)/(3*H-D+v) ≤ right e)
    (heq : 2*D + ∑ e ∈ s, (left e + right e) ≤ 2*H) :
    r = 0 ∧ (s.card : ℚ) = 3*H-D ∧
    ∀ e ∈ s, ∀ u v : ℚ, 0 ≤ u → 0 ≤ v → u ≤ D-1 → v ≤ D-1 →
      (H-D+u)/(3*H-D+u) ≤ left e → (H-D+v)/(3*H-D+v) ≤ right e → u = 0 ∧ v = 0 := by
  have hzero := small_zero_excess hH hd hr hrd ((small hH hd hr hrd hc hs).trans heq)
  subst r
  rw [sub_zero] at hc
  have hK : 0 < 3*H-D := by linarith
  let c := (6*(H-D)+2*0)/(3*(3*H-D))
  have hcpos : 0 < c := div_pos (by linarith) (by positivity)
  have hcid : (3*H-D)*c = 2*H - 2*D := by
    unfold c
    field_simp
    ring
  have hgain : ∀ e ∈ s, c ≤ left e + right e := by
    intro e he
    obtain ⟨u, v, hu, hv, huD, hvD, hp, ha, hb⟩ := hs e he
    exact edge_gain hH hd hu hv huD hvD hp ha hb
  have hh := sum_le_sum hgain
  rw [sum_const, nsmul_eq_mul] at hh
  have heqc : (s.card : ℚ) = 3*H-D :=
    le_antisymm (le_of_mul_le_mul_right (by linarith only [hh, heq, hcid]) hcpos) hc
  rw [heqc] at hh
  have hsum : (∑ _e ∈ s, c) = ∑ e ∈ s, (left e + right e) := by
    rw [sum_const, nsmul_eq_mul, heqc]
    linarith only [hh, heq, hcid]
  refine ⟨rfl, heqc, ?_⟩
  intro e he u v hu hv huD hvD ha hb
  have hboth := (sum_eq_sum_iff_of_le hgain).mp hsum e he
  have hmax := edge_gain hH hd hu hv huD hvD (le_refl (u + v)) ha hb
  rw [← hboth] at hmax
  unfold c at hmax
  rw [div_le_div_iff_of_pos_right (by positivity)] at hmax
  constructor <;> linarith only [hu, hv, hmax]

end CD

end

/-! ## Discharging -/

/-! A lower estimate for the two rounds. Only edges satisfying Lemma 2.3(b) are
used, which can only decrease the amount arriving at small vertices. -/
noncomputable section
open Finset
open scoped Classical
namespace CD.Graph
variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)


def selected (H : ℚ) (x : V) : Finset E :=
  univ.filter fun e => G.d x < H ∧ G.Good H x e ∧ G.Eligible H x e

/-- The exact statement needed from Lemma 2.4. -/
def Enough (H : ℚ) : Prop :=
  ∀ x, G.d x < H → 3*H - G.d x - G.r x ≤ ((G.selected H x).card : ℚ)

variable {H : ℚ}

theorem selected_sum (h : G.FirstData H) {x : V} (hx : G.d x < H) :
    G.finalLower H (G.selected H) x =
      2*G.d x + ∑ e ∈ G.selected H x, (G.share H (G.a e) + G.share H (G.b e)) := by
  rw [finalLower, G.keep_small h hx]
  apply congrArg (fun z : ℚ => 2*G.d x + z)
  refine sum_congr rfl fun e he => ?_
  obtain ⟨ha,hb,_⟩ := (mem_filter.mp he).2.2.1
  simp [weight, flag, not_lt_of_ge ha, not_lt_of_ge hb]

theorem selected_slacks (h : G.FirstData H) {x : V} {e : E} (he : e ∈ G.selected H x) :
    let u := G.d x - 1 - G.ell H (G.a e)
    let v := G.d x - 1 - G.ell H (G.b e)
    0 ≤ u ∧ 0 ≤ v ∧ u ≤ G.d x - 1 ∧ v ≤ G.d x - 1 ∧ G.r x ≤ u + v ∧
    (H-G.d x+u)/(3*H-G.d x+u) ≤ G.share H (G.a e) ∧
    (H-G.d x+v)/(3*H-G.d x+v) ≤ G.share H (G.b e) := by
  obtain ⟨hx, ⟨ha,hb,la,lb,lab⟩,_⟩ := (mem_filter.mp he).2
  have nn (v : V) : 0 ≤ G.ell H v :=
    add_nonneg (sub_nonneg.mpr (h.upper v)) (G.mass_nonneg _ _)
  exact ⟨sub_nonneg.mpr la, sub_nonneg.mpr lb, sub_le_self _ (nn _), sub_le_self _ (nn _),
    by linarith only [lab, G.pair_bound x (G.loopless e)],
    G.share_floor h hx ha la, G.share_floor h hx hb lb⟩

/-- Section 3.2, with the additional term that forces two neighbors at equality. -/
theorem small_gain (h : G.FirstData H) (hp : ∀ v, 0 < G.d v)
    (hs : G.Enough H) {x : V} (hx : G.d x < H) :
    2*H + 2*G.r x*(2*G.d x-G.r x)/(3*(3*H-G.d x)) ≤
    G.finalLower H (G.selected H) x := by
  rw [G.selected_sum h hx]
  exact small (left := fun e => G.share H (G.a e)) (right := fun e => G.share H (G.b e))
    h.H1 hx (G.r_nonneg h.upper h.pair x (hp x)) (G.r_bound x) (hs x hx)
    (fun _ he => ⟨_, _, G.selected_slacks h he⟩)

theorem final_ge (h : G.FirstData H) (hp : ∀ v, 0 < G.d v)
    (hs : G.Enough H) (x : V) : 2*H ≤ G.finalLower H (G.selected H) x := by
  rcases lt_or_ge (G.d x) H with hx | hx
  · exact le_trans (le_add_of_nonneg_right (extra_nonneg h.H1 hx
      (G.r_nonneg h.upper h.pair x (hp x)) (G.r_bound x))) (G.small_gain h hp hs hx)
  · exact le_add_of_le_of_nonneg (G.keep_large h hx)
      (sum_nonneg fun _ _ => G.weight_nonneg h _)

theorem final_budget (h : G.FirstData H) :
    (∑ x, G.finalLower H (G.selected H) x) ≤ 2 * (Fintype.card E : ℚ) := by
  refine G.budget h _ fun x e he => ?_
  exact ⟨(mem_filter.mp he).2.1, (mem_filter.mp he).2.2.2⟩

/-- Global bound from the two local structural inputs. -/
theorem discharge (h : G.FirstData H) (hp : ∀ v, 0 < G.d v) (hs : G.Enough H) :
    3*H * (Fintype.card V : ℚ) ≤ 3 * (Fintype.card E : ℚ) := by
  have hsum : (∑ _ : V, 2*H) ≤ 2 * (Fintype.card E : ℚ) :=
    (sum_le_sum (fun x _ => G.final_ge h hp hs x)).trans (G.final_budget h)
  rw [sum_const, card_univ, nsmul_eq_mul] at hsum
  linarith

def threshold (Δ : ℕ) : ℚ := ((Δ : ℚ) + 1) / 3

theorem first_of_fan {Δ : ℕ} (hΔ : 2 ≤ Δ) (hc : G.Critical Δ)
    (hf : G.FanData (threshold Δ)) : G.FirstData (threshold Δ) := by
  have hq : (2:ℚ) ≤ Δ := by exact_mod_cast hΔ
  refine ⟨by unfold threshold; linarith, fun v => ?_, fun v x hx => ?_,
    G.medium_fan hf, G.high_fan hf⟩
  · unfold threshold
    linarith [hc.max v]
  · unfold threshold
    linarith [G.critical_pair hc v x hx]

/-- Theorem 1.1 conditional on the multi-fan input and Lemma 2.4.
The conclusion is in natural numbers, with the actual vertex and edge types. -/
theorem degree_of_enough {Δ : ℕ} (hΔ : 2 ≤ Δ) (hc : G.Critical Δ)
    (hf : G.FanData (threshold Δ)) (hs : G.Enough (threshold Δ)) :
    (Δ+1) * Fintype.card V ≤ 3 * Fintype.card E := by
  have hm := G.discharge (G.first_of_fan hΔ hc hf) hc.pos hs
  rw [show 3 * threshold Δ = (Δ : ℚ) + 1 by unfold threshold; ring] at hm
  exact_mod_cast hm

end CD.Graph

end

/-! ## Core -/

/-! Interface between the edge-coloring arguments and discharging.
We use a concrete blank edge and coloring for the starting data.
The reduction isolates the path and switching data. The theorem
extension_of_critical discharges both requirements. -/
noncomputable section
open Finset
open scoped Classical
namespace CD.Graph
variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)

variable {Δ : ℕ} {H : ℚ} {x : V}

theorem threshold_eq (n : ℕ) : (n : ℚ) = 3 * threshold n - 1 := by
  unfold threshold
  ring

theorem first_round (hΔ : 2 ≤ Δ) (hc : G.Critical Δ) :
    G.FirstData (threshold Δ) :=
  G.first_of_fan hΔ hc (G.fanData (threshold_eq Δ) hc)

/-- The conditional reduction to the edge count of Lemma 2.4. -/
theorem degree_of_local_count (hΔ : 2 ≤ Δ) (hc : G.Critical Δ)
    (hs : G.Enough (threshold Δ)) :
    (Δ + 1) * Fintype.card V ≤ 3 * Fintype.card E :=
  G.degree_of_enough hΔ hc (G.fanData (threshold_eq Δ) hc) hs

/-- No extra hypothesis on fans, paths or switches is needed in this case. -/
theorem degree_no_small (hΔ : 2 ≤ Δ) (hc : G.Critical Δ)
    (hd : ∀ v, threshold Δ ≤ G.d v) :
    (Δ + 1) * Fintype.card V ≤ 3 * Fintype.card E :=
  G.degree_of_local_count hΔ hc (fun x hx => False.elim (not_lt_of_ge (hd x) hx))

def Covered (H : ℚ) (x : V) : Prop :=
  3*H - G.d x - G.r x ≤ ((G.selected H x).card : ℚ)

theorem count_from_tree (hx : G.d x < H)
    (ht : GrowData G.a G.b (G.p H) (G.mu x) (G.Good H x) (G.r x) (3*H - G.d x)) :
    G.Covered H x := by
  have h := count_edges ht.toSwitchData.toCountData
  apply h.trans
  apply Nat.cast_le.mpr
  apply card_le_card
  intro e he
  obtain ⟨he',hg,he''⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨he',hx,hg,he''⟩

/-- Remaining graph input at one vertex. The seed is fixed by criticality.
Routes quantify over the inductively defined paths in Grow.lean.
Charts are needed only at the single selected maximal stage. -/
def Extension (hc : G.Critical Δ) (hx : G.d x < threshold Δ) : Prop :=
  let d := G.chosenSeed (threshold_eq Δ) hc hx
  ∃ hd : d.Routes, d.Charts hd

theorem covered_of_extension {hc : G.Critical Δ} {hx : G.d x < threshold Δ}
    (h : G.Extension hc hx) : G.Covered (threshold Δ) x :=
  G.count_from_tree hx ⟨G.chosenSeed (threshold_eq Δ) hc hx, h⟩

theorem degree_of_extension (hΔ : 2 ≤ Δ) (hc : G.Critical Δ)
    (he : ∀ x, ∀ hx : G.d x < threshold Δ, G.Extension hc hx) :
    (Δ + 1) * Fintype.card V ≤ 3 * Fintype.card E :=
  G.degree_of_local_count hΔ hc fun x hx => G.covered_of_extension (he x hx)

end CD.Graph

end

/-! ## Equality -/

/-!
# Equality in the presence of a small vertex

Tightness forces all selected edges to join the same two neighbors of x.
Together with the edges at x these form a triangle with Δ + 1 edges. The
criticality argument uses only edge deletion and the absence of isolates.
-/
noncomputable section
open Finset
open scoped Classical

namespace CD.Graph

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
variable {Δ : ℕ} {H : ℚ} {x : V}

/-- Three vertices supporting more than Δ edges already constitute the
entire graph, since no deletion outside their edges can resolve the conflict. -/
theorem critical_triangle (hc : G.Critical Δ)
    (S : Finset V) (T : Finset E) (hs : S.card = 3) (ht : Δ < T.card)
    (hsupp : ∀ e ∈ T, G.a e ∈ S ∧ G.b e ∈ S) : Fintype.card V = 3 := by
  let ends (e : E) : Finset V := {G.a e, G.b e}
  have covers (e : E) (he : e ∈ T) : ends e ⊆ S := by
    simpa only [ends, insert_subset_iff, singleton_subset_iff] using hsupp e he
  have common (e : E) (he : e ∈ T) (f : E) (hf : f ∈ T) :
      ∃ v, e ∈ G.inc v ∧ f ∈ G.inc v := by
    have hinter : ¬ Disjoint (ends e) (ends f) := by
      intro hd
      have hu := card_le_card (union_subset (covers e he) (covers f hf))
      rw [card_union_of_disjoint hd, hs] at hu
      unfold ends at hu
      rw [card_pair (G.loopless e), card_pair (G.loopless f)] at hu
      omega
    obtain ⟨v, hve, hvf⟩ := not_disjoint_iff.mp hinter
    refine ⟨v, ?_, ?_⟩
    · simpa [G.mem_inc, ends, eq_comm] using hve
    · simpa [G.mem_inc, ends, eq_comm] using hvf
  have hall (i : E) : i ∈ T := by
    by_contra hnot
    obtain ⟨c, hp⟩ := hc.deleted i
    have incl (e : E) (he : e ∈ T) : e ∈ univ.erase i :=
      mem_erase.mpr ⟨fun h => hnot (h ▸ he), mem_univ _⟩
    have hinj : Set.InjOn c ↑T := by
      intro e he f hf h
      obtain ⟨v, he', hf'⟩ := common e he f hf
      exact hp v e (mem_inter.mpr ⟨he', incl e he⟩)
        f (mem_inter.mpr ⟨hf', incl f hf⟩) h
    have hb := card_le_card (subset_univ (T.image c))
    rw [card_image_of_injOn hinj, card_univ, Fintype.card_fin] at hb
    exact not_le_of_gt ht hb
  have hsu : S = univ := by
    apply eq_univ_of_forall
    intro v
    have hv := hc.pos v
    rw [G.d_eq] at hv
    obtain ⟨i, hi⟩ := card_pos.mp (Nat.cast_pos.mp hv)
    exact covers i (hall i) (by simpa [ends, eq_comm] using G.mem_inc.mp hi)
  simpa [hsu] using hs

private theorem final_eq (h : G.FirstData H) (hp : ∀ v, 0 < G.d v)
    (hs : G.Enough H) (heq : 3*H * (Fintype.card V : ℚ) = 3 * (Fintype.card E : ℚ))
    (x : V) : G.finalLower H (G.selected H) x = 2*H := by
  have low : ∀ v ∈ (univ : Finset V), 2*H ≤ G.finalLower H (G.selected H) v :=
    fun v _ => G.final_ge h hp hs v
  have he : (∑ _v : V, 2*H) = ∑ v, G.finalLower H (G.selected H) v := by
    refine le_antisymm (sum_le_sum low) ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
    linarith only [G.final_budget h, heq]
  exact ((sum_eq_sum_iff_of_le low).mp he x (mem_univ _)).symm

private theorem tight_edges (h : G.FirstData H) (hp : ∀ v, 0 < G.d v)
    (hs : G.Enough H) (hx : G.d x < H)
    (heq : G.finalLower H (G.selected H) x = 2*H) :
    G.r x = 0 ∧ ((G.selected H x).card : ℚ) = 3*H - G.d x ∧
    ∀ e ∈ G.selected H x, G.d x ≤ G.mu x (G.a e) + G.mu x (G.b e) := by
  rw [G.selected_sum h hx] at heq
  obtain ⟨hr, hcard, hz⟩ := small_tight
    (left := fun e => G.share H (G.a e)) (right := fun e => G.share H (G.b e))
    h.H1 hx (G.r_nonneg h.upper h.pair x (hp x)) (G.r_bound x) (hs x hx)
    (fun _ he => ⟨_, _, G.selected_slacks h he⟩) heq.le
  refine ⟨hr, hcard, ?_⟩
  intro e he
  obtain ⟨ha, hb, hau, hbu, _, hpa, hpb⟩ := G.selected_slacks h he
  obtain ⟨za, zb⟩ := hz e he _ _ ha hb hau hbu hpa hpb
  have hm := (mem_filter.mp he).2.2.1.2.2.2.2
  linarith only [za, zb, hm]

/-- If two ends of an edge account for all of the degree of x, then every
neighbor of x is one of those ends. -/
private theorem cover_neighbors {e : E}
    (hs : G.d x ≤ G.mu x (G.a e) + G.mu x (G.b e)) :
    (univ.filter fun v => 0 < G.mu x v) ⊆ ({G.a e, G.b e} : Finset V) := by
  intro v hv
  by_contra hnot
  have hpos := (mem_filter.mp hv).2
  have ht := sum_le_sum_of_subset_of_nonneg (f := G.mu x)
    (subset_univ ({v, G.a e, G.b e} : Finset V)) (fun y _ _ => G.mu_nonneg x y)
  rw [sum_insert hnot, sum_pair (G.loopless e)] at ht
  unfold d at hs
  linarith only [hs, hpos, ht]

private theorem triangle_at_x (h : G.FirstData H) (hc : G.Critical Δ)
    (hx : G.d x < H) (hΔ : 3 * H = (Δ : ℚ) + 1)
    (hr : G.r x = 0) (ht : ((G.selected H x).card : ℚ) = 3 * H - G.d x)
    (hends : ∀ e ∈ G.selected H x, G.d x ≤ G.mu x (G.a e) + G.mu x (G.b e)) :
    Fintype.card V = 3 := by
  let N := univ.filter fun v => 0 < G.mu x v
  have hn : N.card = 2 := by
    have hq : (N.card : ℚ) = 2 := sub_eq_zero.mp hr
    exact_mod_cast hq
  have hxn : x ∉ N := by simp [N, G.mu_self]
  have dis : Disjoint (G.inc x) (G.selected H x) := by
    refine disjoint_left.mpr fun e he he' => ?_
    obtain ⟨ha, hb, _⟩ := (mem_filter.mp he').2.2.1
    rcases G.mem_inc.mp he with ha' | hb'
    · rw [ha'] at ha
      linarith only [ha, hx, h.H1]
    · rw [hb'] at hb
      linarith only [hb, hx, h.H1]
  apply G.critical_triangle hc (insert x N) (G.inc x ∪ G.selected H x)
  · rw [card_insert_of_not_mem hxn, hn]
  · rw [card_union_of_disjoint dis]
    have hq : (Δ : ℚ) < ((G.inc x).card : ℚ) + (G.selected H x).card := by
      linarith only [ht, hΔ, G.d_eq x]
    exact_mod_cast hq
  intro e he
  rcases mem_union.mp he with hi | hs
  · have hp := G.pos_a e
    rcases G.mem_inc.mp hi with ha | hb
    · rw [ha] at hp
      exact ⟨mem_insert.mpr (Or.inl ha), mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, hp⟩)⟩
    · rw [G.mu_symm, hb] at hp
      exact ⟨mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, hp⟩), mem_insert.mpr (Or.inl hb)⟩
  · have heq : N = {G.a e, G.b e} :=
      eq_of_subset_of_card_le (G.cover_neighbors (hends e hs))
        (by rw [card_pair (G.loopless e), hn])
    simp [heq]

/-- The conditional equality statement from the concluding remarks. -/
theorem equality_three (hc : G.Critical Δ)
    (h : G.FirstData (threshold Δ)) (hs : G.Enough (threshold Δ))
    (heq : (Δ + 1) * Fintype.card V = 3 * Fintype.card E)
    (hx : G.d x < threshold Δ) : Fintype.card V = 3 := by
  have hΔ : 3 * threshold Δ = (Δ : ℚ) + 1 := by unfold threshold; ring
  have hq : 3 * threshold Δ * (Fintype.card V : ℚ) = 3 * (Fintype.card E : ℚ) := by
    rw [hΔ]
    exact_mod_cast heq
  have he := G.final_eq h hc.pos hs hq x
  obtain ⟨hr, ht, hc'⟩ := G.tight_edges h hc.pos hs hx he
  exact G.triangle_at_x h hc hx hΔ hr ht hc'

end CD.Graph

end

/-! ## Multiplicities -/

/-! Multiplicities of a three-vertex graph achieving equality.
Choosing a maximum-degree vertex w determines the opposite unit edge. -/

noncomputable section
open Finset
open scoped Classical

namespace CD.Graph

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)

/-- On three vertices, equality forces the family T_{a,b}. The endpoints
u and v of the unit edge are the other two vertices besides w. -/
theorem triangle_multiplicities {Δ : ℕ} (hc : G.Critical Δ)
    (heq : (Δ + 1) * Fintype.card V = 3 * Fintype.card E)
    (hV : Fintype.card V = 3) :
    ∃ u v w, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ G.mu u v = 1 ∧
      0 < G.mu u w ∧ 0 < G.mu v w ∧ G.mu u w + G.mu v w = (Δ : ℚ) := by
  obtain ⟨w,hw⟩ := hc.attained
  have hpair : ((univ : Finset V).erase w).card = 2 := by
    rw [card_erase_of_mem (mem_univ _),card_univ,hV]
  obtain ⟨u,v,huv,hu⟩ := card_eq_two.mp hpair
  have huw : u ≠ w := (mem_erase.mp (hu.symm ▸ (mem_insert_self u {v}) :
      u ∈ (univ : Finset V).erase w)).1
  have hvw : v ≠ w := (mem_erase.mp (hu.symm ▸
    (mem_insert_of_mem (mem_singleton_self v) : v ∈ ({u,v} : Finset V)) :
    v ∈ (univ : Finset V).erase w)).1
  have three (f : V → ℚ) : (∑ x, f x) = f u + f v + f w := by
    rw [← sum_erase_add _ _ (mem_univ w), hu, sum_pair huv]
  have du : G.d u = G.mu u v + G.mu u w := by
    rw [d,three,G.mu_self,zero_add]
  have dv : G.d v = G.mu u v + G.mu v w := by
    rw [d,three,G.mu_self,add_zero,G.mu_symm v u]
  have dw : G.mu u w + G.mu v w = (Δ : ℚ) := by
    rw [d,three,G.mu_self,add_zero,G.mu_symm w u,G.mu_symm w v] at hw
    exact hw
  rw [hV] at heq
  have edges : Fintype.card E = Δ + 1 := by omega
  have total := G.degree_sum
  rw [three,edges,Nat.cast_add,Nat.cast_one] at total
  have unit : G.mu u v = 1 := by linarith only [du,dv,dw,hw,total]
  exact ⟨u,v,w,huv,huw,hvw,unit,by linarith only [unit,dv,dw,hc.max v],
    by linarith only [unit,du,dw,hc.max u],dw⟩

end CD.Graph

end

/-! ## Minimum -/

/-! The rational average degree and the exact meaning of the minimum.
The parameters V and E range independently over arbitrary finite types. -/
noncomputable section
open Finset
open scoped Classical
namespace CD

def averages (Δ : ℕ) : Set ℚ :=
  {r | ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : Graph V E),
    G.PaperCritical Δ ∧ r = 2 * (Fintype.card E : ℚ) / (Fintype.card V : ℚ)}

theorem attained_min (Δ : ℕ) (hΔ : 2 ≤ Δ) :
    (2 * (Δ : ℚ) + 2) / 3 ∈ averages Δ := by
  have hc := triangle_critical Δ hΔ
  refine ⟨Fin 3, Fin (Δ+1), inferInstance, inferInstance, triangle Δ,
    (Graph.paper_iff _).mpr hc, ?_⟩
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  push_cast
  ring

namespace Graph

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) {Δ : ℕ}

theorem average_of_count (hc : G.PaperCritical Δ)
    (h : (Δ + 1) * Fintype.card V ≤ 3 * Fintype.card E) :
    (2 * (Δ : ℚ) + 2) / 3 ≤ 2 * (Fintype.card E : ℚ) / (Fintype.card V : ℚ) := by
  obtain ⟨x,_⟩ := hc.attained
  have hp : 0 < (Fintype.card V : ℚ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x⟩)
  have hq : ((Δ : ℚ) + 1) * (Fintype.card V : ℚ) ≤ 3 * (Fintype.card E : ℚ) := by
    exact_mod_cast h
  rw [div_le_div_iff₀ (by norm_num : (0:ℚ) < 3) hp]
  linarith

theorem equality_of_count (hΔ : 2 ≤ Δ) (hc : G.PaperCritical Δ)
    (hs : G.Enough (threshold Δ))
    (heq : (Δ + 1) * Fintype.card V = 3 * Fintype.card E)
    {x : V} (hx : G.d x < threshold Δ) :
    Fintype.card V = 3 ∧ ∃ u v w, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ G.mu u v = 1 ∧
      0 < G.mu u w ∧ 0 < G.mu v w ∧ G.mu u w + G.mu v w = (Δ : ℚ) := by
  have h := G.paper_iff.mp hc
  have ht := G.equality_three h (G.first_round hΔ h) hs heq hx
  exact ⟨ht,G.triangle_multiplicities h heq ht⟩
end Graph

/-- Sharpness needs only one of the triangles for each Δ. -/
theorem minimum_of_count (Δ : ℕ) (hΔ : 2 ≤ Δ)
    (bound : ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E),
      G.PaperCritical Δ → (Δ+1) * Fintype.card V ≤ 3 * Fintype.card E) :
    IsLeast (averages Δ) ((2 * (Δ : ℚ) + 2) / 3) := by
  refine ⟨attained_min Δ hΔ, ?_⟩
  rintro r ⟨V,E,iv,ie,G,hc,rfl⟩
  exact G.average_of_count hc (bound G hc)

end CD

end

/-! ## Main -/

/-! The unconditional theorems. All intermediate certificates are built
inside Lean, starting from the hypotheses in the paper. -/
noncomputable section
open Finset
open scoped Classical
namespace CD.Graph
variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)

variable {Δ : ℕ}

/-- The reductions and the chart for the maximal tree exist for
the seed selected from a critical graph. -/
theorem extension_of_critical (hc : G.Critical Δ)
    {x : V} (hx : G.d x < threshold Δ) : G.Extension hc hx := by
  obtain ⟨y,i,c,hxy,hix,hiy,hp,he⟩ := G.chosenSeed_eq (threshold_eq Δ) hc hx
  unfold Extension
  rw [he]
  exact ⟨G.routes (threshold_eq Δ) hc hx hxy hix hiy hp,
    G.makeSeed_charts (threshold_eq Δ) hc hx hxy hix hiy hp
      (fun _ hp' => G.routes (threshold_eq Δ) hc hx hxy hix hiy hp')⟩

/-- Lemma 2.4. The eligible edges satisfying both local bounds
number at least Δ + 1 - d(x) - (|N(x)| - 2). -/
theorem structural (hc : G.Critical Δ) : G.Enough (threshold Δ) :=
  fun _ hx => G.covered_of_extension (G.extension_of_critical hc hx)

/-- Theorem 1.1 in the edge-deletion formulation. -/
theorem critical_bound (hΔ : 2 ≤ Δ) (hc : G.Critical Δ) :
    (Δ + 1) * Fintype.card V ≤ 3 * Fintype.card E :=
  G.degree_of_local_count hΔ hc (G.structural hc)

/-- Theorem 1.1 in the original proper-subgraph formulation. -/
theorem main_bound (hΔ : 2 ≤ Δ) (hc : G.PaperCritical Δ) :
    (Δ + 1) * Fintype.card V ≤ 3 * Fintype.card E :=
  G.critical_bound hΔ (G.paper_iff.mp hc)

/-- Average-degree form of the bound. -/
theorem average_bound (hΔ : 2 ≤ Δ) (hc : G.PaperCritical Δ) :
    (2 * (Δ : ℚ) + 2) / 3 ≤ 2 * (Fintype.card E : ℚ) / (Fintype.card V : ℚ) :=
  G.average_of_count hc (G.main_bound hΔ hc)

/-- Equality in the presence of a vertex of degree below (Δ+1)/3.
There is no assertion about equality in the complementary case. -/
theorem equality_case (hΔ : 2 ≤ Δ) (hc : G.PaperCritical Δ)
    (heq : (Δ + 1) * Fintype.card V = 3 * Fintype.card E)
    {x : V} (hx : 3 * G.d x < (Δ : ℚ) + 1) :
    Fintype.card V = 3 ∧ ∃ u v w, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ G.mu u v = 1 ∧
      0 < G.mu u w ∧ 0 < G.mu v w ∧ G.mu u w + G.mu v w = (Δ : ℚ) :=
  G.equality_of_count hΔ hc (G.structural (G.paper_iff.mp hc)) heq
    (show G.d x < threshold Δ by unfold threshold; linarith)

end CD.Graph

namespace CD

/-- Corollary 1.2. The least element exists, and the value is exact for
every integer Δ ≥ 2. -/
theorem exact_minimum (Δ : ℕ) (hΔ : 2 ≤ Δ) :
    IsLeast (averages Δ) ((2 * (Δ : ℚ) + 2) / 3) :=
  minimum_of_count Δ hΔ fun G hc => G.main_bound hΔ hc

end CD

end

/-! ## Statement -/

/-! An independently readable statement, using only finite types,
natural numbers, endpoints and functions into the palette Fin Δ.
The hypotheses are the usual deletion characterization of a critical
multigraph. A function on all of E encodes a coloring of E minus i
by ignoring its value on i. -/
open Finset
open scoped Classical
namespace CD

theorem endpoint_bound {V E : Type} [Fintype V] [Fintype E]
    (a b : E → V) (loopless : ∀ e, a e ≠ b e) (Δ : ℕ) (hΔ : 2 ≤ Δ)
    (positive : ∀ x, 0 < (univ.filter fun e => a e = x ∨ b e = x).card)
    (upper : ∀ x, (univ.filter fun e => a e = x ∨ b e = x).card ≤ Δ)
    (attained : ∃ x, (univ.filter fun e => a e = x ∨ b e = x).card = Δ)
    (obstruction : ∀ c : E → Fin Δ, ∃ (x : V) (e f : E),
      e ≠ f ∧ (a e = x ∨ b e = x) ∧ (a f = x ∨ b f = x) ∧ c e = c f)
    (deletions : ∀ i : E, ∃ c : E → Fin Δ, ∀ (x : V) (e f : E), e ≠ i → f ≠ i →
      (a e = x ∨ b e = x) → (a f = x ∨ b f = x) → c e = c f → e = f) :
    (Δ + 1) * Fintype.card V ≤ 3 * Fintype.card E := by
  let G : Graph V E := ⟨a,b,loopless⟩
  apply G.critical_bound hΔ
  constructor
  · intro x
    rw [G.d_eq]
    exact Nat.cast_pos.mpr (positive x)
  · intro x
    rw [G.d_eq]
    exact Nat.cast_le.mpr (upper x)
  · obtain ⟨x,hx⟩ := attained
    refine ⟨x,?_⟩
    rw [G.d_eq, show (G.inc x).card = Δ from hx]
  · intro c hc
    obtain ⟨x,e,f,hn,he,hf,hcol⟩ := obstruction c
    exact hn (hc x e (mem_inter.mpr ⟨G.mem_inc.mpr he,mem_univ _⟩)
      f (mem_inter.mpr ⟨G.mem_inc.mpr hf,mem_univ _⟩) hcol)
  · intro i
    obtain ⟨c,hc⟩ := deletions i
    refine ⟨c,fun x e he f hf => ?_⟩
    obtain ⟨he',hei⟩ := mem_inter.mp he
    obtain ⟨hf',hfi⟩ := mem_inter.mp hf
    exact hc x e f (mem_erase.mp hei).1 (mem_erase.mp hfi).1 (G.mem_inc.mp he') (G.mem_inc.mp hf')

end CD

/-! ## Saturate -/

/-! # Saturation when a two-edge fan does not yield an eligible edge

The two disjoint color pools avoid the colors missing at x. Failure of
eligibility bounds their combined cardinality from below. At equality
there is no room for a further color at x outside the two pools.
-/
noncomputable section
open Finset
open scoped Classical

namespace CD.Graph

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
variable {Δ : ℕ} {H : ℚ} {x y z : V} {i e : E} {c : E → Fin Δ}

theorem saturate (crit : G.Critical Δ)
    (hΔ : (Δ : ℚ) = 3*H-1) (hh : 1 ≤ H) (hx : G.d x < H)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hix : i ∈ G.inc x) (hiy : i ∈ G.inc y) (hc : G.Coloring (univ.erase i) c)
    (hei : e ≠ i) (hey : e ∈ G.inc y) (hez : e ∈ G.inc z)
    (ha : c e ∈ G.miss i c x) (hn : ¬ G.Eligible H x e) :
    G.mu x y + G.mu x z ≤ G.d x - 2 ∧
    (G.d x - 2 ≤ G.mu x y + G.mu x z →
      (G.colorPool i c y ((univ.filter fun t => G.d t < H).erase x) ∪
       G.colorPool i c z ((univ.filter fun t => G.d t < H).erase x)) =
      univ \ G.miss i c x) := by
  have hd (v : V) : G.d v ≤ 3 * H - 1 := (crit.max v).trans hΔ.le
  obtain ⟨hy, hz, _⟩ := G.local_good_aux (G.colorFacts crit hxy hix hiy)
    hh hd hx hΔ hxy hxz hyz hix hiy hc hei hey hez ha
  obtain ⟨dy, dz, dyz⟩ := G.pool_avoid crit hΔ hh hx hxy hxz hyz hix hiy hc hei hey hez ha
  have niz : i ∉ G.inc z := fun h => (G.two_ends hxy hix hiy h).elim hxz.symm hyz.symm
  have hcost : 2 * (G.mu x y + G.mu x z) ≤ G.p H y + G.p H z := by
    unfold Eligible at hn
    have h := le_of_not_gt hn
    rcases G.mem_inc.mp hey with a | b <;> rcases G.mem_inc.mp hez with a' | b'
    · exact (hyz (a.symm.trans a')).elim
    · rwa [a, b'] at h
    · rw [a', b] at h
      linarith only [h]
    · exact (hyz (b.symm.trans b')).elim
  let U := (univ.filter fun t => G.d t < H).erase x
  let B := G.colorPool i c y U ∪ G.colorPool i c z U
  let C := univ \ G.miss i c x
  have sub : B ⊆ C := by
    intro b hb
    exact mem_sdiff.mpr ⟨mem_univ _, fun h =>
      disjoint_left.mp (disjoint_union_right.mpr ⟨dy,dz⟩) h hb⟩
  have sizeB : (B.card : ℚ) = G.p H y + G.p H z - (G.mu x y + G.mu x z) + 1 := by
    unfold B U
    rw [card_union_of_disjoint dyz, Nat.cast_add, G.pool_size_small hc hΔ hx hix
      (show H ≤ G.d y by linarith), G.pool_size_small hc hΔ hx hix
      (show H ≤ G.d z by linarith), if_pos hiy, if_neg niz]
    ring
  have sizeC : (C.card : ℚ) = G.d x - 1 := by
    have h := card_sdiff_add_card_eq_card (subset_univ (G.miss i c x))
    rw [card_univ, Fintype.card_fin] at h
    have heq : (C.card : ℚ) + (G.miss i c x).card = Δ := by exact_mod_cast h
    rw [G.miss_card hc, if_pos hix] at heq
    linarith only [heq]
  constructor
  · have hbc : (B.card : ℚ) ≤ C.card := Nat.cast_le.mpr (card_le_card sub)
    linarith only [hcost, hbc, sizeB, sizeC]
  · intro hm
    apply eq_of_subset_of_card_le sub
    have hcb : (C.card : ℚ) ≤ B.card := by linarith only [hcost, hm, sizeB, sizeC]
    exact Nat.cast_le.mp hcb

theorem saturate_three (crit : G.Critical Δ)
    (hΔ : (Δ : ℚ) = 3*H-1) (hh : 1 ≤ H) (hx : G.d x < H)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hix : i ∈ G.inc x) (hiy : i ∈ G.inc y) (hc : G.Coloring (univ.erase i) c)
    (hei : e ≠ i) (hey : e ∈ G.inc y) (hez : e ∈ G.inc z)
    (ha : c e ∈ G.miss i c x) (hn : ¬ G.Eligible H x e)
    (hd : G.d x ≤ 3) :
    G.d x = 3 ∧ G.mu x y = 1 ∧ G.mu x z = 0 ∧
      (G.colorPool i c y ((univ.filter fun t => G.d t < H).erase x) ∪
       G.colorPool i c z ((univ.filter fun t => G.d t < H).erase x)) =
      univ \ G.miss i c x := by
  obtain ⟨hb, hfull⟩ := G.saturate crit hΔ hh hx hxy hxz hyz hix hiy hc hei hey hez ha hn
  have hxy1 : 1 ≤ G.mu x y := by
    rw [G.mu_eq hxy]
    exact Nat.one_le_cast.mpr (card_pos.mpr ⟨i, mem_inter.mpr ⟨hix,hiy⟩⟩)
  have hxz0 := G.mu_nonneg x z
  refine ⟨?_, ?_, ?_, hfull ?_⟩ <;> linarith only [hd, hb, hxy1, hxz0]

end CD.Graph

end

/-! ## TwoArms -/

/-! A direct proof of the local count when the small vertex has degree
at most three. It uses no path or switching certificates. One pivot
provides two candidate edges per missing color. If both are ineligible,
their endpoint pools must both contain the other step color. -/
noncomputable section
open Finset
open scoped Classical
namespace CD.Graph
variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)

variable {Δ : ℕ} {H : ℚ} {x y z u v : V} {i j e f : E}
    {c : E → Fin Δ} {ρ β : Fin Δ}

private theorem arm_at (hc : G.Critical Δ) (hd : G.FirstData H)
    (hΔ : (Δ : ℚ) = 3*H-1) (hx : G.d x < H) (hxy : x ≠ y)
    (hi : i ∈ G.inc x) (hy : i ∈ G.inc y) (hp : G.Coloring (univ.erase i) c)
    (hr : ρ ∈ G.miss i c x) :
    ∃ (e : E) (u : V), e ≠ i ∧ e ∈ G.inc y ∧ e ∈ G.inc u ∧ c e = ρ ∧
      x ≠ u ∧ y ≠ u ∧ G.Good H x e := by
  have hn := disjoint_left.mp (G.ends_disjoint hc hxy hi hy hp) hr
  rw [G.mem_miss] at hn
  push_neg at hn
  obtain ⟨e,hey,hei,hcol⟩ := hn
  obtain ⟨u,hyu,heu⟩ := G.other_endpoint hey
  have hxu : x ≠ u := fun h => G.mem_miss.mp hr e (h.symm ▸ heu) hei hcol
  have ends : G.a e = y ∧ G.b e = u ∨ G.a e = u ∧ G.b e = y := by
    rcases G.mem_inc.mp hey with ha|hb <;> rcases G.mem_inc.mp heu with ha'|hb'
    · exact (hyu (ha.symm.trans ha')).elim
    · exact Or.inl ⟨ha,hb'⟩
    · exact Or.inr ⟨ha',hb⟩
    · exact (hyu (hb.symm.trans hb')).elim
  exact ⟨e,u,hei,hey,heu,hcol,hxu,hyu,G.local_good hd.H1 hd.upper hx
    ⟨Δ,y,u,i,c,hΔ,ends,hxy,hxu,hi,hy,hei,hp,hcol.symm ▸ hr,hc⟩⟩

private theorem arm_avoid (hc : G.Critical Δ) (hd : G.FirstData H)
    (hΔ : (Δ : ℚ) = 3*H-1) (hx : G.d x < H) (hxy : x ≠ y)
    (hxu : x ≠ u) (hyu : y ≠ u) (hi : i ∈ G.inc x) (hy : i ∈ G.inc y)
    (hp : G.Coloring (univ.erase i) c) (hei : e ≠ i) (hey : e ∈ G.inc y)
    (heu : e ∈ G.inc u) (hr : c e ∈ G.miss i c x) (hv : v = y ∨ v = u) :
    Disjoint (G.miss i c x)
      (G.colorPool i c v ((univ.filter fun t => G.d t < H).erase x)) := by
  have h := G.pool_avoid hc hΔ hd.H1 hx hxy hxu hyu hi hy hp hei hey heu hr
  rcases hv with rfl|rfl
  · exact h.1
  · exact h.2.1

private theorem high_end (he : G.Good H x e) (hv : e ∈ G.inc v) :
    2*H ≤ G.d v :=
  (G.mem_inc.mp hv).elim (fun h => h ▸ he.1) (fun h => h ▸ he.2.1)

private theorem one_of_two (hc : G.Critical Δ) (hd : G.FirstData H)
    (hΔ : (Δ : ℚ) = 3*H-1) (hx : G.d x < H) (h3 : G.d x ≤ 3)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hi : i ∈ G.inc x) (hy : i ∈ G.inc y) (hj : j ∈ G.inc x)
    (hz : j ∈ G.inc z) (hji : j ≠ i) (hp : G.Coloring (univ.erase i) c)
    (hθ : c j ∈ G.miss i c y) (hr : ρ ∈ G.miss i c x) :
    ∃ e ∈ G.selected H x, c e = ρ := by
  obtain ⟨e,u,hei,hey,heu,her,hxu,hyu,hge⟩ := G.arm_at hc hd hΔ hx hxy hi hy hp hr
  by_cases he : G.Eligible H x e
  · exact ⟨e, mem_filter.mpr ⟨mem_univ _,hx,hge,he⟩,her⟩
  have hθr : c j ≠ ρ := G.mem_miss.mp hr j hj hji
  obtain ⟨d,hpd,hdi,hfix,hA,hB⟩ := G.pivot_pool hxy hi hy hj hji hp hθ
  have hr' : ρ ∈ G.miss j d x := hA ▸ hr
  obtain ⟨f,w,hfj,hfz,hfw,hfr,hxw,hzw,hgf⟩ := G.arm_at hc hd hΔ hx hxz hj hz hpd hr'
  have hfi : f ≠ i := fun h => hθr (hdi.symm.trans (h ▸ hfr : d i = ρ))
  have hcfr := (hfix f hfi).symm.trans hfr
  by_cases hf : G.Eligible H x f
  · exact ⟨f,mem_filter.mpr ⟨mem_univ _,hx,hgf,hf⟩,hcfr⟩
  obtain ⟨hD,hmy,hmu,full⟩ := G.saturate_three hc hΔ hd.H1 hx hxy hxu hyu hi hy hp
    hei hey heu (her.symm ▸ hr) he h3
  obtain ⟨_,hmz,_,full'⟩ := G.saturate_three hc hΔ hd.H1 hx hxz hxw hzw hj hz hpd
    hfj hfz hfw (hfr.symm ▸ hr') hf h3
  have hef : e ≠ f := by
    intro heq
    have hez : e ∈ G.inc z := heq.symm ▸ hfz
    rcases G.two_ends hyu hey heu hez with hz'|hz'
    · exact hyz hz'.symm
    · rw [hz'] at hmz; linarith
  obtain ⟨β,hβθ,hβ⟩ := G.other_step hi hp hD (c j)
  let S := (univ.filter fun t => G.d t < H).erase x
  have hb : β ∈ G.colorPool i c y S ∪ G.colorPool i c u S := by
    rw [show G.colorPool i c y S ∪ G.colorPool i c u S = _ from full]
    exact mem_sdiff.mpr ⟨mem_univ _,hβ⟩
  have hb' : β ∈ G.colorPool j d z S ∪ G.colorPool j d w S := by
    rw [show G.colorPool j d z S ∪ G.colorPool j d w S = _ from full', ← hA]
    exact mem_sdiff.mpr ⟨mem_univ _,hβ⟩
  have hleft : ∃ v, (v = y ∨ v = u) ∧ e ∈ G.inc v ∧ β ∈ G.colorPool i c v S :=
    (mem_union.mp hb).elim (fun h => ⟨y,.inl rfl,hey,h⟩) (fun h => ⟨u,.inr rfl,heu,h⟩)
  have hright : ∃ v, (v = z ∨ v = w) ∧ f ∈ G.inc v ∧ β ∈ G.colorPool i c v S :=
    (mem_union.mp hb').elim (fun h => ⟨z,.inl rfl,hfz,(hB z S β hβθ).mpr h⟩)
      (fun h => ⟨w,.inr rfl,hfw,(hB w S β hβθ).mpr h⟩)
  obtain ⟨v,hv,hev,hbv⟩ := hleft
  obtain ⟨v',hv',hfv,hbv'⟩ := hright
  have hne : v ≠ v' := by
    intro heq
    subst v'
    exact hef (hp v e (mem_inter.mpr ⟨hev,mem_erase.mpr ⟨hei,mem_univ _⟩⟩) f
      (mem_inter.mpr ⟨hfv,mem_erase.mpr ⟨hfi,mem_univ _⟩⟩) (her.trans hcfr.symm))
  obtain ⟨γ,hγ,hγρ,c',hp',hkeep,hcols,hm⟩ := G.paired_swap hΔ hp hx hi rfl
    (G.high_end hge hev) (G.high_end hgf hfv) hne hbv hbv' hr hβ
  have saved (a : Fin Δ) (ha : a ∈ G.miss i c x) : a ∈ G.miss i c' x := by
    refine G.mem_miss.mpr fun g hg hgi => ?_
    rw [hkeep g hg]
    exact G.mem_miss.mp ha g hg hgi
  have hργ := hcols ρ (fun h => hβ (h ▸ hr)) hγρ.symm
  exfalso
  rcases hm with hm|hm
  · have her' := (hργ e).mpr her
    exact disjoint_left.mp (G.arm_avoid hc hd hΔ hx hxy hxu hyu hi hy hp'
      hei hey heu (her'.symm ▸ saved ρ hr) hv) (saved γ hγ) hm
  · have hθγ := G.mem_miss.mp hγ j hj hji
    have hθ' : c' j ∈ G.miss i c' y := by
      rw [hkeep j hj]
      exact G.mem_miss.mpr fun g hg hgi hcol => G.mem_miss.mp hθ g hg hgi
        ((hcols (c j) hβθ.symm hθγ g).mp hcol)
    obtain ⟨d',hpd',_,fix',A',B'⟩ := G.pivot_pool hxy hi hy hj hji hp' hθ'
    have hfr' := (fix' f hfi).trans ((hργ f).mpr hcfr)
    have havoid := G.arm_avoid hc hd hΔ hx hxz hxw hzw hj hz hpd' hfj hfz hfw
      (hfr'.symm ▸ (A' ▸ saved ρ hr : ρ ∈ G.miss j d' x)) hv'
    have hgb : γ ≠ c' j := by rw [hkeep j hj]; exact hθγ.symm
    exact disjoint_left.mp havoid (A' ▸ saved γ hγ) ((B' v' S γ hgb).mp hm)

/-- A distinct original edge for *every* missing color. -/
theorem covered_three (hc : G.Critical Δ) (hd : G.FirstData H)
    (hΔ : (Δ : ℚ) = 3*H-1) (hx : G.d x < H) (h3 : G.d x ≤ 3) :
    G.Covered H x := by
  obtain ⟨y,z,i,j,c,hxy,hxz,hyz,hi,hy,hj,hz,hji,hp,hθ⟩ := G.first_move hc x
  have hcard : (G.miss i c x).card ≤ (G.selected H x).card :=
    card_le_card_of_surjOn c (fun _ hr => G.one_of_two hc hd hΔ hx h3 hxy hxz hyz hi hy hj hz hji hp hθ hr)
  have h := (Nat.cast_le (α := ℚ)).mpr hcard
  rw [G.miss_card hp, if_pos hi] at h
  unfold Covered
  linarith only [h,hΔ,G.r_nonneg hd.upper hd.pair x (hc.pos x)]

theorem degree_small_three (hΔ : 2 ≤ Δ) (hc : G.Critical Δ)
    (h3 : ∀ x, G.d x < threshold Δ → G.d x ≤ 3) :
    (Δ+1) * Fintype.card V ≤ 3 * Fintype.card E :=
  G.degree_of_local_count hΔ hc fun x hx =>
    G.covered_three hc (G.first_round hΔ hc) (threshold_eq Δ) hx (h3 x hx)

/-- The unrestricted multiplicity result through maximum degree 11. -/
theorem degree_le_eleven (hΔ : 2 ≤ Δ) (h11 : Δ ≤ 11) (hc : G.Critical Δ) :
    (Δ+1) * Fintype.card V ≤ 3 * Fintype.card E := by
  apply G.degree_small_three hΔ hc
  intro x hx
  have hq : (Δ : ℚ) ≤ 11 := by exact_mod_cast h11
  unfold threshold at hx
  rw [G.d_eq] at hx ⊢
  have h4 : ((G.inc x).card : ℚ) < 4 := by linarith
  have h4n : (G.inc x).card < 4 := by exact_mod_cast h4
  exact_mod_cast (show (G.inc x).card ≤ 3 by omega)

end CD.Graph

end

/-! ## Audit -/

/-! ## Statements and trust audit
The printed definitions allow a direct check of the graph model. -/
#print CD.Graph
#print CD.Graph.inc
#print CD.Graph.Coloring
#print CD.Graph.PaperCritical
#print CD.averages
#check @CD.Graph.PaperCritical.colorable
#check @CD.Graph.PaperCritical.proper
#check CD.Graph.d_eq
#check CD.endpoint_bound
#check CD.Graph.paper_iff
#check CD.Graph.structural
#check CD.Graph.main_bound
#check CD.Graph.average_bound
#check CD.exact_minimum
#check CD.Graph.equality_case
#print axioms CD.Graph.paper_iff
#print axioms CD.Graph.fanElementary
#print axioms CD.Graph.kierstead
#print axioms CD.Graph.local_good
#print axioms CD.Graph.routes
#print axioms CD.Graph.makeSeed_charts
#print axioms CD.SwitchChart.pairwise
#print axioms CD.Graph.structural
#print axioms CD.Graph.discharge
#print axioms CD.Graph.degree_le_eleven
#print axioms CD.endpoint_bound
#print axioms CD.Graph.main_bound
#print axioms CD.Graph.average_bound
#print axioms CD.sharp
#print axioms CD.exact_minimum
#print axioms CD.Graph.equality_case
