# GraphFormalization

This Lean 4 library formalizes the five-color theorem, Kuratowski's theorem,
Tutte's characterization of peripheral cycles and Whitney's embedding
uniqueness theorems for finite simple graphs.

Planarity is defined componentwise using rotation systems. The library proves
that a topological embedding in the sphere implies combinatorial planarity.
The converse is not formalized here.

## Build

Install [Elan](https://github.com/leanprover/elan). From the project root, run

```sh
lake exe cache get
lake --wfail build
```

The project uses Lean 4.30.0-rc1. The Mathlib revision and its dependencies
are pinned in `lake-manifest.json`.

## Use

```lean
import GraphFormalization.Planarity

#check Planarity.IsPlanar.fiveColorable
#check Planarity.isPlanar_iff_no_K5_no_K33_topologicalMinor
#check Planarity.isPeripheralWalk_iff_existsUnique_face
#check Planarity.whitney_unique
#check Planarity.SphereEmbeddable.isPlanar
#check Planarity.fiveColorable_of_sphereEmbeddable
#check Planarity.isPeripheralWalk_iff_exists_region_of_embedding
#check Planarity.whitney_sphere_unique_of_embeddings
```
