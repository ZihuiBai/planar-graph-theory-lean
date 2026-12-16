# GraphFormalization

This Lean 4 library formalizes the five-color theorem, Kuratowski's theorem,
Tutte's characterization of facial cycles and Whitney's uniqueness theorems
for finite simple graphs. Planarity is defined componentwise using spherical
rotation systems. The sphere uniqueness theorem assumes this combinatorial
planarity condition and compares topological embeddings of the graph realization.

## Build

Install [Elan](https://github.com/leanprover/elan) and run the following
commands in the directory containing `lakefile.lean`. The project pins
Lean `v4.30.0-rc1` and the Mathlib revision in `lake-manifest.json`.

```sh
lake exe cache get
lake --wfail build
```

## Main results

```lean
import GraphFormalization.Planarity
```

| Public name | Statement for a finite simple graph | Source |
| --- | --- | --- |
| `Planarity.IsPlanar.fiveColorable` | Combinatorial planarity implies `G.Colorable 5`. | [PortPlacement](GraphFormalization/Coloring/FiveColor/PortPlacement.lean) |
| `Planarity.isPlanar_iff_no_K5_no_K33_topologicalMinor` | Combinatorial planarity is equivalent to excluding K₃,₃ and K₅ as topological minors. | [BoundaryGluing](GraphFormalization/Embeddings/BoundaryGluing.lean) |
| `Planarity.isPeripheralWalk_iff_existsUnique_face` | In a three-vertex-connected graph with a spherical rotation system, a simple cycle is peripheral exactly when its edge set bounds a unique face. | [TuttePeripheral](GraphFormalization/Topology/TuttePeripheral.lean) |
| `Planarity.whitney_unique` | Two spherical rotation systems on a three-vertex-connected graph agree up to simultaneous reversal at all vertices. | [WhitneyUniqueEmbedding](GraphFormalization/Topology/WhitneyUniqueEmbedding.lean) |
| `Planarity.whitney_sphere_unique_of_isPlanar` | For a three-vertex-connected graph satisfying `IsPlanar`, any two sphere embeddings `i` and `j` admit a sphere homeomorphism `H` with `H (i z) = j z` for every graph point `z`. | [WhitneyUniqueEmbedding](GraphFormalization/Topology/WhitneyUniqueEmbedding.lean) |
