# A proof of the Average Degree Conjecture for edge-Δ-critical multigraphs

Lean 4 formalization of the 12-page AvgDeg_2.pdf by Guantao Chen, Yuying Ma, Yimo Su and Shengze Wang. This project covers the one theorem, five lemmas and three claims numbered in that PDF, as well as sharpness and the concluding remarks.

## Inspect the result

Open `Conclusion.lean`. The theorem `CD.Graph.theorem1_1` assumes a finite loopless multigraph, `2 ≤ Δ` and `G.PaperCritical Δ`. It concludes

    (2*(Δ : ℚ)+2)/3 ≤ (∑ v, ((G.inc v).card : ℚ)) / (Fintype.card V : ℚ).

Each edge copy has its own index. The two endpoint functions have no orientation constraint except that their values differ on each edge. A coloring on a set of edges is injective at each vertex when restricted to the specified edges. The proof uses exact rational arithmetic.

`CD.Graph.PaperCritical` specifies maximum degree exactly Δ, a coloring with Δ+1 colors, impossibility with Δ colors and a Δ-coloring for every proper subgraph. In the last clause the vertex and edge sets may both shrink. `CD.Graph.paper_iff` proves equivalence to the internal edge-deletion formulation, including the absence of isolated vertices. Theorems in `AvgDeg.lean` can be inspected by opening the corresponding printed types in `statements.txt`.

## Where each argument is checked

| Paper | File | Lean declarations in CD.Graph unless qualified |
| --- | --- | --- |
| Theorem 1.1 | Conclusion.lean, RuleTwo.lean | theorem1_1, main_bound_rule_two, average_bound_rule_two |
| Lemma 2.1 | MultiFanFull.lean | lemma21a, lemma21b |
| Lemma 2.2 | KiersteadSum.lean | kierstead_sum |
| Lemma 2.3 | PaperResults.lean | both_pool_sizes, lemma2_3 |
| Lemma 2.4 | PaperResults.lean, Ex.lean | Ex_disjoint, lemma2_4 |
| Claims 3.1 and 3.2 | PaperResults.lean | claim3_1, claim3_2 |
| Rule 1 | FirstRule.lean | edge_rate, rule_one, rule_one_received |
| Rule 2 | RuleTwo.lean | rule_two_endpoint, M2_sum, M2_critical |
| Lemma 4.1 | Admissible.lean | lemma4_1a, lemma4_1b, lemma4_1 |
| Claim 4.1 | TreePools.lean | claim4_1_any, claim4_1_tree, claim4_1_final |
| Two-connectivity on p. 6 | Connectivity.lean | two_connected |
| Sharp examples | Triangles.lean | CD.sharp_family |
| Concluding remarks | Conclusion.lean | equality_with_small, equality_iff_three |

`MinimumAverageDegree.lean` contains the core proofs adapted from an earlier Lean development of this result. It contains a second complete proof of the average bound via a lower estimate on the charges. For the manuscript's actual Rule 2 use `RuleTwo.lean`, which accounts for every assigned edge. The public theorem in `Conclusion.lean` uses this latter proof.

The core proof already obtains the endpoint estimate required of a four-vertex path. `KiersteadSum.lean` proves the full degree sum separately. Both cited tools in Section 2.1 are proved from graph hypotheses. Several auxiliary implications in the core take fan, path or discharging data. Their construction from graph criticality is checked in the same project. For instance, `extension_of_critical` supplies the construction used by `structural`, the internal form of Lemma 2.4.

The first step of a tree may be chosen arbitrarily in `claim4_1_any`. The history records its A2 vertices, including possible repetitions, by adding each to a finite set. `CD.Seed.Stage.record_A2` derives the extra inequalities used internally from the parent path. `CD.Seed.Stage.built_iff_history` and `finished_of_maximal` link this representation with the maximal construction.

Equality with at least one vertex of degree less than (Δ+1)/3 forces three vertices, Δ+1 edges and multiplicities 1, a, b with a+b=Δ. No classification without this small-vertex hypothesis is asserted. `CD.sharp_family` covers every a in the introductory examples. The historical Vizing conjecture for simple graphs is background.

## Reproduce

Use Lean 4.19.0, Python 3.10 or later and the pinned Mathlib revision in `lakefile.toml`. With elan and Git installed, run in the extracted directory

```sh
lake update
lake exe cache get
lake env python verify.py
```

Use `python3` in place of `python` if needed. No third-party Python modules are required. The recorded run used a local installation of the pinned toolchain and a compiled Mathlib cache. External dependencies and compiled project objects are excluded. The environment variable `LEAN_JOBS` controls the number of concurrent Lean processes and defaults to two.

The script screens sources, reports SHA-256 digests, compiles into a fresh temporary directory, prints declarations and runs `Replay.lean`. Replay starts with only the external imports of the core. Lean's kernel rechecks the logical declarations in all twelve proof modules. The replay API excludes unsafe or partial compiler artifacts. Their names appear in the transcript. Such artifacts cannot supply a proof in the fresh logical environment. The script rejects new logical axioms, checks every theorem's transitive axiom dependencies and confirms that the advertised results are present after replay. The accepted set is `propext`, `Classical.choice` and `Quot.sound`.

For an ordinary Lake build without the extra replay step use `lake build`. The audit entry point `AvgDeg.lean` prints types and adds no mathematical declarations. `Replay.lean` is a separately executed checking program.

## Files for review

- `status.csv` maps the results and their parts to the source declarations.
- `statements.txt` records the model and theorem types printed by Lean.
- `verification.log` is the complete build and replay transcript.
- `CHECKSUMS.sha256` lists file digests for this release, excluding the manifest itself.

The comparison of the manuscript to the formal statements is a mathematical reading. Lean checks those formal statements. Some arguments are different from the written proof and are explained in the report.

