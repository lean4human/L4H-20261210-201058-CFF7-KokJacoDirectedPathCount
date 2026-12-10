# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Adjacent outdegrees and shortest directed path counts in Jaco graphs

## Original statement

    Let $d^+(v_j)$ denote the outdegree of $v_j$ in the infinite Jaco digraph $J_\infty(1)$. Let $\psi(v_j)$ be the number of distinct shortest directed paths from $v_1$ to $v_j$ in $J_j(1)$. Is the following equivalence true for every natural number $k\ge 7$ and every nonnegative Fibonacci index $i$ satisfying $F_i<k\le F_{i+1}$?
    
    $$
    \bigl(d^+(v_{k-1})\ne d^+(v_k)\ \land\ d^+(v_k)\ne d^+(v_{k+1})\bigr)
    \quad\Longleftrightarrow\quad
    \bigl(\psi(v_{k-1})\ne\psi(v_k)\ \land\ \psi(v_k)\ne\psi(v_{k+1})\bigr).
    $$

## Source or original work

    Johan Kok, Paul Fisher, Bettina Wilkens, Mokhwetha Mabula, and Vivian Mukungunugwa. Characteristics of the Jaco Graph, J∞(a), a ∈ N. arXiv:1404.1714v1, 7 April 2014. §4, Proposition 4.4 and the following open-problem list, printed and PDF p. 12. The proof is marked “(Conjectured)”.

## Definitions and assumptions

    The vertices of $J_\infty(1)$ are $v_1,v_2,\ldots$. There is an arc $v_h\to v_j$ exactly when $h<j\le 2h-d^-(v_h)$, where $d^-(v_h)$ counts the arcs into $v_h$ from earlier labels. This rule determines the arcs recursively in increasing order of the tail label. The graph $J_j(1)$ is the induced directed subgraph on $v_1,\ldots,v_j$.
    
    Path length is the number of arcs. Paths are distinct when their ordered arc sequences differ. Each of $\psi(v_{k-1})$, $\psi(v_k)$ and $\psi(v_{k+1})$ uses the truncation ending at its own target vertex.
    
    The Fibonacci numbers have $F_0=0$, $F_1=1$ and $F_{i+2}=F_{i+1}+F_i$ for $i\ge 0$.
