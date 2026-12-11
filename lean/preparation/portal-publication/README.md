# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    A characteristic polynomial coefficient formula for the two-Steiner distance submatrix of a path

## Original statement

    The rows and columns of the two-Steiner distance matrix \(D_2(P_n)\) are indexed by unordered pairs of distinct vertices. The entry for two pairs is the minimum number of edges in a connected subtree of \(P_n\) containing their union.
    
    For \(1\le j\le n-2\), put \(f_j=\{j,j+2\}\). Use the ordered row-space basis
    \[
    B=(e_1,f_1,e_2,f_2,\ldots,e_{n-2},f_{n-2},e_{n-1})
    \]
    for both rows and columns of the principal submatrix \(D=D_2(P_n)[B,B]\). Write its monic characteristic polynomial as
    \[
    \det(xI-D)=\sum_{i=0}^{2n-3}a_i x^i.
    \]
    The conjecture asserts that for every such \(n\),
    \[
    a_{2n-5}=-\frac{(n-1)(n-2)(2n^2+6n-15)}{6}.
    \]

## Source or original work

    Rakesh Jana, Iswar Mahato, and Sivaramakrishnan Sivasubramanian. Unimodality and peak location of the characteristic polynomials of two distance matrices of trees. First arXiv version, 2024. Subsection Five dot Three, Conjecture Thirty on page Eighteen.

## Definitions and assumptions

    Let \(n\) be an integer with \(n>5\). Let \(P_n\) be the path with vertices \(1,\ldots,n\) and edges \(e_i=\{i,i+1\}\) for \(1\le i\le n-1\).
