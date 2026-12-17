# The bipartite bound for plane thrackles

## Original statement

If a plane thrackle is bipartite and $n\ge10$, then $m\le\lfloor5(n-2)/4\rfloor$.

## Source or original work

Ivan Filković gives the strengthened bipartite inequality in the second clause of Theorem 1.2.

## Definitions and assumptions

Draw a finite simple graph with $n$ distinct vertices and $m$ edges in the real plane. Edges are regular smooth simple arcs avoiding vertices in their interiors. Each pair meets exactly once, with distinct tangent lines, including at shared endpoints. A two-coloring of the vertices separates the ends of every edge.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Thrackles

https://raw.githubusercontent.com/edemaine/topp/f351b28cdf824f3863ab526ae230303789cee27f/Problems/P.000030

File SHA-256: d539e9f16a3e7144886dc57e63292962d49ac8dfc55a76e7edc878fcfb80a630

Problem 30, Partial results, bipartite clause of Theorem 1.2

Filkovi\'c~\cite{f-ctcub-26} gave a computer-assisted proof (with
Lean-checked SAT certificates) verifying Conway's bound for all graphs
on at most $16$ vertices (Theorem~1.1) and deducing an upper bound of
$\lfloor 5(n-1)/4 \rfloor$ for $n \ge 5$, or $\lfloor 5(n-2)/4 \rfloor$
for bipartite graphs with $n \ge 10$ (Theorem~1.2).
