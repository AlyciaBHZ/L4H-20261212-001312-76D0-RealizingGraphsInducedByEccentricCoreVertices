# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Realizing graphs on vertices of maximum eccentric subgraph number

## Original statement

    For a finite simple connected undirected graph $H$ and vertices $v,u\in V(H)$, let $f_H(v,u)$ be the number of connected subgraphs of $H$ containing both vertices. Distinct choices of edges count separately, and single-vertex subgraphs are included. Define the eccentric subgraph number and the set of core vertices by
    
    $$
    \varepsilon_H(v)=\min_{u\in V(H)} f_H(v,u),\qquad
    C(H)=\{v\in V(H)\mid \forall w\in V(H),\ \varepsilon_H(w)\le \varepsilon_H(v)\}.
    $$
    
    The minimum ranges over all vertices, including $u=v$. Given any finite simple connected undirected graph $G$, does there exist a finite simple connected undirected graph $H$ such that $H[C(H)]$, the subgraph induced by all its core vertices, is isomorphic to $G$?

## Source or original work

    Dinesh Pandey and Kamal Lochan Patra, Some new central parts of connected graphs, 2021 preprint, Question Three dot Three Seven on page eleven.

## Definitions and assumptions

    The given graph and the host graph are finite, simple, connected and undirected. Their orders are unrestricted.
