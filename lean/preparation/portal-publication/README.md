# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The edge endpoint case of the Erdős–Lovász Tihany conjecture

## Original statement

    Does every such graph contain an edge $uv$ for which deleting both endpoints leaves an induced subgraph with chromatic number at least $k-1$?
    
    $$\chi\bigl(G[V(G)\setminus\{u,v\}]\bigr)\ge k-1.$$

## Source or original work

    László Lovász, as reported by Paul Erdős in Problem 2 of Theory of Graphs, Proceedings of the Tihany Colloquium (1968), printed page 361, final paragraph.

## Definitions and assumptions

    Let $k\ge 3$ be an integer and let $G$ be a finite simple graph with $\chi(G)=k$ and no clique on $k$ vertices, equivalently no subgraph isomorphic to $K_k$.

## Source attribution

Authors: László Lovász

Location: Paul Erdős, Problem 2, Theory of Graphs (1968), printed page 361, final paragraph beginning “Lovász further remarks”.

Lovász proposed this case in the account published by Erdős. Brown and Jung are credited for the case of chromatic number four and for the separate partition of five-chromatic graphs into two parts of chromatic number at least three. Mozhan and Stiebitz independently settled the edge endpoint case at chromatic number five. Balogh, Kostochka, Prince, and Stiebitz proved the partition conjecture for quasi-line graphs and for graphs with independence number two. Rolek and Song proved the double-critical conjecture through chromatic number eight for claw-free graphs. Song proved the partition conjecture under specified forbidden induced cycle conditions in 2019 and for even-hole-free graphs in a 2026 preprint.

Previous manuscript commit: `a69e8b0ef10c5a17a2c0041d5fd964a71fd80126`

## 中文题名

埃尔德什–洛瓦兹蒂豪尼猜想的删边端点特例

## 中文题面

每个满足假设的图是否都有一条边 $uv$，删去它的两个端点后，余下的诱导子图的色数至少为 $k-1$？

$$\chi\bigl(G[V(G)\setminus\{u,v\}]\bigr)\ge k-1.$$

## 中文假设

设整数 $k\ge 3$，$G$ 是有限简单图，满足 $\chi(G)=k$，且无 $k$ 个顶点构成的团，即无与 $K_k$ 同构的子图。
