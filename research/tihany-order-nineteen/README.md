# Five-chromatic Tihany case through nineteen vertices

Every five-chromatic simple graph on at most nineteen vertices with no five-clique has an edge whose endpoint deletion leaves a graph of chromatic number at least four. Lean checks `Tihany.chromatic_five_on_at_most_nineteen`. The general frozen target remains open. [Target](../../lean/targets/proposition/Target.lean)

In a reduced counterexample, choose a vertex of minimum degree and partition its bipartite neighborhood. If both sides have size five, each missing set on one side contains one or two vertices and the missing sets are pairwise incomparable. The singleton sets use distinct vertices that every two-element missing set must avoid. The known existence of a two-element missing set then forces at least three on each side. One of those vertices on the first side must be adjacent to one on the second. If a side has at least six vertices, take a vertex on the opposite side that misses at least two there and choose an adjacent vertex across the partition.

The two edges from the minimum-degree vertex have at least seven neighbors excluded by the opposite endpoint. Reversing one of these edges preserves the bound by the minimum-degree condition. The third edge of the directed triangle supplies at least six more. The three sets are disjoint, so this argument requires at least twenty vertices.

## Replay

Use the registered Lean 4.35.0 and Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. With the pinned environment's dependencies built, run from the repository root.

```sh
research_dir="$PWD/research/tihany-order-nineteen"
cd lean/environment
lake env bash -c '
  cd "$1"
  export LEAN_PATH="$PWD:$LEAN_PATH"
  lean --trust=0 -DwarningAsError=true -o Public.olean Public.lean &&
  lean --trust=0 -DwarningAsError=true Refined.lean
' replay "$research_dir"
```

The axiom audit reports `propext`, `Classical.choice` and `Quot.sound`.

## Credits and license

`Public.lean` assembles the registered target and the public reduction and neighborhood lemmas posted by chronoai-shining. The assembly removes repeated imports and axiom printouts and wraps individual blocks in sections. [Opening proof](https://github.com/lean4human/L4H-20261216-102759-F71A-TihanyConjectureDeletingEdgeEndpoints/issues/2) · [Ordered colors](https://github.com/lean4human/L4H-20261216-102759-F71A-TihanyConjectureDeletingEdgeEndpoints/issues/2#issuecomment-7875247932) · [Four colors](https://github.com/lean4human/L4H-20261216-102759-F71A-TihanyConjectureDeletingEdgeEndpoints/issues/2#issuecomment-7875904016) · [Neighbor separation](https://github.com/lean4human/L4H-20261216-102759-F71A-TihanyConjectureDeletingEdgeEndpoints/issues/2#issuecomment-7876019822) · [Component reduction](https://github.com/lean4human/L4H-20261216-102759-F71A-TihanyConjectureDeletingEdgeEndpoints/issues/2#issuecomment-7876118157) · [Neighborhood degree](https://github.com/lean4human/L4H-20261216-102759-F71A-TihanyConjectureDeletingEdgeEndpoints/issues/2#issuecomment-7877622314) · [Order thirteen](https://github.com/lean4human/L4H-20261216-102759-F71A-TihanyConjectureDeletingEdgeEndpoints/issues/2#issuecomment-7877774747)

`Refined.lean` retains AlyciaBHZ's two-miss lemma and triangle bound through order eighteen, with the repeated printouts omitted. The three-double-miss count and the minimum-degree argument extend the bound by one vertex. The unrestricted five-chromatic case was proved by Stiebitz. [Earlier Lean result](https://github.com/lean4human/L4H-20261216-102759-F71A-TihanyConjectureDeletingEdgeEndpoints/issues/2#issuecomment-7912023461) · [Stiebitz](https://doi.org/10.1016/0012-365X(87)90242-1)

The public proof blocks and the original contribution here are available under CC BY 4.0. [License](https://creativecommons.org/licenses/by/4.0/)
