import Lean
import Lean.Replay
import Lean.Util.CollectAxioms

/-!
Rebuild a logical environment by kernel replay, starting with only the
external imports of MinimumAverageDegree. The other proof modules import
only modules of this project. No project proof is loaded as an import here.
-/
open Lean

def audited : List Name := [
  `CD.Graph.theorem1_1,
  `CD.Graph.main_bound_rule_two,
  `CD.Graph.average_bound,
  `CD.Graph.lemma21a,
  `CD.Graph.lemma21b,
  `CD.Graph.kierstead_sum,
  `CD.Graph.lemma2_3,
  `CD.Graph.lemma2_4,
  `CD.Graph.claim3_1,
  `CD.Graph.claim3_2,
  `CD.Graph.lemma4_1,
  `CD.Graph.lemma4_1a,
  `CD.Graph.lemma4_1b,
  `CD.Graph.claim4_1_any,
  `CD.Graph.claim4_1_tree,
  `CD.Graph.claim4_1_final,
  `CD.sharp_family,
  `CD.exact_minimum,
  `CD.Graph.equality_with_small,
  `CD.Graph.equality_iff_three,
  `CD.Graph.paper_iff,
  `CD.Graph.two_connected,
  `CD.Graph.adjacent_degree,
  `CD.Graph.both_pool_sizes,
  `CD.Graph.Ex_disjoint,
  `CD.Graph.edge_rate,
  `CD.Graph.rule_one,
  `CD.Graph.rule_one_received,
  `CD.Graph.rule_two_endpoint,
  `CD.Graph.M2_small_gain,
  `CD.Graph.M2_critical,
  `CD.Graph.M2_sum,
  `CD.Graph.M2_eq_of_equality,
  `CD.Graph.structural,
  `CD.endpoint_bound]

def main (files : List String) : IO Unit := do
  let first :: _ := files | throw <| IO.userError "No compiled modules supplied"
  initSearchPath (← findSysroot)
  let (core, _) ← readModuleData first
  let base ← importModules core.imports {} (trustLevel := 0)
  let mut env := base
  let mut total := 0
  let mut count := 0
  let mut skipped := 0
  let mut ax : CollectAxioms.State := {}
  for path in files do
    let (md, _) ← readModuleData path
    let mut tab : Std.HashMap Name ConstantInfo := {}
    let mut n := 0
    for ci in md.constants do
      if ci.isUnsafe || ci.isPartial then
        IO.println s!"Compiler-only (outside logical environment) {ci.name}"
        skipped := skipped + 1
        continue
      if ci matches .axiomInfo _ then
        throw <| IO.userError s!"New logical axiom {ci.name}"
      if ci matches .thmInfo _ then
        n := n + 1
      tab := tab.insert ci.name ci
    env ← Environment.replay tab env
    for (key, ci) in tab.toList do
      if ci matches .thmInfo _ then
        unless (env.find? key) matches some (.thmInfo _) do
          throw <| IO.userError s!"Missing theorem {key}"
        ax := (((CollectAxioms.collect key).run env).run ax).2
    count := count + n
    total := total + tab.size
    IO.println s!"Kernel replay OK  {System.FilePath.fileName path}    logical={tab.size} theorems={n}"
  for name in audited do
    if base.contains name then throw <| IO.userError s!"Already in external imports {name}"
    unless (env.find? name) matches some (.thmInfo _) do
      throw <| IO.userError s!"Missing replayed theorem {name}"
    IO.println s!"Verified  {name}"
  for a in ax.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throw <| IO.userError s!"Unexpected transitive axiom {a}"
  IO.println s!"Replayed logical declarations {total}"
  IO.println s!"Theorems including auxiliary declarations {count}"
  IO.println s!"Compiler declarations excluded by replay (unsafe or partial) {skipped}"
  IO.println s!"New logical axioms 0"
  IO.println s!"Transitive axiom set {ax.axioms}"
  IO.println "Replay and axiom audit passed."

