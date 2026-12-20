import MinimumAverageDegree
import Ex
import PaperResults
import FirstRule
import RuleTwo
import Conclusion
import Triangles
import MultiFanFull
import KiersteadSum
import Admissible
import Connectivity
import TreePools

/-!
# A proof of the Average Degree Conjecture for edge-Δ-critical multigraphs
## Guantao Chen, Yuying Ma, Yimo Su and Shengze Wang

The checked statements below use the numbering of AvgDeg_2.pdf.
Every result is proved in the imported Lean sources. This file prints
their types and axiom dependencies for inspection.
-/
set_option format.width 106
#print CD.Graph
#print CD.Graph.inc
#print CD.Graph.Coloring
#print CD.Graph.PaperCritical
#print CD.Graph.Critical
#print CD.Graph.threshold
#print CD.Graph.Ex
#print CD.Graph.Bset
#print CD.Graph.FanSequence
#print CD.Graph.FanMaximal
#print CD.Graph.Admissible
#print CD.Seed.Stage.History
#check CD.Graph.theorem1_1
#print axioms CD.Graph.theorem1_1
#check CD.Graph.main_bound_rule_two
#print axioms CD.Graph.main_bound_rule_two
#check CD.Graph.average_bound
#print axioms CD.Graph.average_bound
#check CD.Graph.lemma21a
#print axioms CD.Graph.lemma21a
#check CD.Graph.lemma21b
#print axioms CD.Graph.lemma21b
#check CD.Graph.kierstead_sum
#print axioms CD.Graph.kierstead_sum
#check CD.Graph.lemma2_3
#print axioms CD.Graph.lemma2_3
#check CD.Graph.lemma2_4
#print axioms CD.Graph.lemma2_4
#check CD.Graph.claim3_1
#print axioms CD.Graph.claim3_1
#check CD.Graph.claim3_2
#print axioms CD.Graph.claim3_2
#check CD.Graph.lemma4_1
#print axioms CD.Graph.lemma4_1
#check CD.Graph.lemma4_1a
#print axioms CD.Graph.lemma4_1a
#check CD.Graph.lemma4_1b
#print axioms CD.Graph.lemma4_1b
#check CD.Graph.claim4_1_any
#print axioms CD.Graph.claim4_1_any
#check CD.Graph.claim4_1_tree
#print axioms CD.Graph.claim4_1_tree
#check CD.Graph.claim4_1_final
#print axioms CD.Graph.claim4_1_final
#check CD.sharp_family
#print axioms CD.sharp_family
#check CD.exact_minimum
#print axioms CD.exact_minimum
#check CD.Graph.equality_with_small
#print axioms CD.Graph.equality_with_small
#check CD.Graph.equality_iff_three
#print axioms CD.Graph.equality_iff_three
#check CD.Graph.paper_iff
#print axioms CD.Graph.paper_iff
#check CD.Graph.two_connected
#print axioms CD.Graph.two_connected
#check CD.Graph.adjacent_degree
#print axioms CD.Graph.adjacent_degree
#check CD.Graph.both_pool_sizes
#print axioms CD.Graph.both_pool_sizes
#check CD.Graph.Ex_disjoint
#print axioms CD.Graph.Ex_disjoint
#check CD.Graph.edge_rate
#print axioms CD.Graph.edge_rate
#check CD.Graph.rule_one
#print axioms CD.Graph.rule_one
#check CD.Graph.rule_one_received
#print axioms CD.Graph.rule_one_received
#check CD.Graph.rule_two_endpoint
#print axioms CD.Graph.rule_two_endpoint
#check CD.Graph.M2_small_gain
#print axioms CD.Graph.M2_small_gain
#check CD.Graph.M2_critical
#print axioms CD.Graph.M2_critical
#check CD.Graph.M2_sum
#print axioms CD.Graph.M2_sum
#check CD.Graph.M2_eq_of_equality
#print axioms CD.Graph.M2_eq_of_equality
#check CD.Graph.structural
#print axioms CD.Graph.structural
#check CD.endpoint_bound
#print axioms CD.endpoint_bound
