# Kernel axiom audit

Lean reported dependencies for 48 distinct declarations in 28 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `VdW.FieldData.rest_lower` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `VdW.Setup.exists_cut` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `VdW.Setup.mass` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `VdW.Walls.good` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `VdW.Walls.type_eq` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `VdW.animalCount` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `VdW.bad_bound` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `VdW.blockApprox` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `VdW.blockEntropy` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `VdW.compl_hull_conn` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `VdW.cutPartition` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `VdW.domainField` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `VdW.domainTypes` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `VdW.entropyDensity_eq` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `VdW.ergodicLattice` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `VdW.example_squareWell` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `VdW.finite_hidden` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `VdW.freeEnergyAdmissible` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `VdW.gap` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `VdW.glueBound` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `VdW.glueEntropy` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `VdW.good_bound` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `VdW.hullBound` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `VdW.jjFacts` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `VdW.kink_of_gap` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `VdW.main_lower` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `VdW.mass_transport` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `VdW.meanCont` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `VdW.means_small` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `VdW.outer_label` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `VdW.patEntropy_le` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `VdW.pressureLower` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `VdW.pressure_spec` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `VdW.prob_hidden` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `VdW.prob_visible` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `VdW.scalarAE` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `VdW.scalarBasic` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `VdW.scalarCont` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `VdW.scalarLarge` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `VdW.splitEntropy` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `VdW.statesCompact` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `VdW.step_one` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `VdW.tendsto_relEnt` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `VdW.theorem_1_1` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `VdW.theorem_1_1_almost_every` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `VdW.theorem_1_2` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `VdW.theorem_1_3` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `VdW.variational` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
