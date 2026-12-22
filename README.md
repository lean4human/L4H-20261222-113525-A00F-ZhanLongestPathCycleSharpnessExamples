# Sharpness examples for common vertices of a longest path and a longest cycle

## Original statement

For every integer $k\ge 2$, let $G$ be the complete bipartite graph $K_{k,2k+1}$ with parts $A$ of size $k$ and $B$ of size $2k+1$, and let $G'$ be obtained from $G$ by adding one edge between two vertices of $A$. Each of $G$ and $G'$ is $k$-connected but not $(k+1)$-connected; in each, every longest path and every longest cycle has exactly $2k$ edges and contains every vertex of $A$; in each, some longest path and some longest cycle have exactly the vertices of $A$ in common; and $G'$ is not bipartite.

## Source or original work

Xingzhi Zhan, Intersection of a longest path and a longest cycle in a k-connected graph, arXiv preprint 2612.14683, version 1, December 2026. Section 3, Sharpness of Conjecture 1, pages 7 and 8.

## Definitions and assumptions

Graphs are finite and simple. A graph is $k$-connected when it has more than $k$ vertices and deleting any set of fewer than $k$ vertices leaves a connected graph. A detour is a path whose length is maximum among all paths of the graph, and a cummerbund is a cycle whose length is maximum among all cycles of the graph. Common vertices are counted once each. The vertex set of $K_{k,2k+1}$ is the disjoint union of a set of size $k$ and a set of size $2k+1$. Bipartite means properly colourable with two colours.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Intersection of a longest path and a longest cycle in a k-connected graph

https://arxiv.org/pdf/2612.14683v1

File SHA-256: 5fe28b8577a7fba52a5ae5070ace55afef3a0cd71cd6857eb61c60e9961b62af

Section 3, sharpness examples, pages 7 and 8

Fix an integer $k \ge 2$. For the bipartite example, take the complete bipartite graph $G = K_{k,2k+1}$ with parts $A = \{a_1, \ldots, a_k\}$, $B = \{b_0, \ldots, b_k\} \cup \{d_1, \ldots, d_k\}$. For the nonbipartite example, add the single edge $a_1a_2$ to $G$. This creates the triangle $a_1a_2b_0a_1$. Both graphs have connectivity exactly $k$. Deleting fewer than $k$ vertices leaves a vertex in each part and all edges between the surviving parts, so the remaining graph is connected. Deleting $A$ leaves $2k+1$ isolated vertices. In both graphs $B$ is independent. Along a path $R$, each vertex of $B \cap V(R)$ except possibly the first vertex of the path has a distinct predecessor in $A$. Along a cycle $D$, every vertex of $B \cap V(D)$ has such a predecessor. Thus a path using $r$ vertices of $A$ has at most $2r+1$ vertices in total, and a cycle using $r$ vertices of $A$ has at most $2r$. Since $r \le k$, the resulting bounds are $2k+1$ and $2k$, respectively. In each graph they are attained by the pair $P = b_0a_1b_1 \cdots a_kb_k$, $C = a_1d_1 \cdots a_kd_ka_1$. Every detour and every cummerbund must therefore contain all of $A$. The displayed pair shares precisely these $k$ vertices, since $P$ uses only the $b_i$ from $B$ and $C$ uses only the $d_i$.
