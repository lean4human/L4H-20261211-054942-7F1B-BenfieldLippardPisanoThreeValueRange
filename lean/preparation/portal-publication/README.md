# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Benfield–Lippard Conjecture on the Three-Value Range of Pisano Zero Counts

## Original statement

    For each fixed pair of integers $a,b$ with $b\ne 1$, $b\ne -1$ and $|a|-|b|=1$, define the $(a,b)$-Fibonacci sequence by
    $$F_0=0,\qquad F_1=1,\qquad F_{n+2}=aF_{n+1}+bF_n\quad(n\ge 0).$$
    
    For every integer modulus $m>1$, write $p_m$ for the least positive integer $p$ for which there exists a nonnegative integer $s$ satisfying
    $$F_{n+p}\equiv F_n\pmod m\qquad\text{for every }n\ge s.$$
    For any such starting index $s$ for the least period, define the order
    $$\omega_{a,b}(m)=\#\{n\in\mathbb{Z}_{\ge 0}:s\le n<s+p_m,\ m\mid F_n\}.$$
    This count is independent of the valid starting index and equals zero if the periodic tail contains no multiples of $m$.
    
    Benfield and Lippard conjecture that for every fixed pair satisfying the stated hypotheses, the range over all moduli is exactly
    $$\{\omega_{a,b}(m):m\in\mathbb{Z},\ m>1\}=\{0,1,2\}.$$
    Thus every order would belong to this three-element set and each of the three values would be attained for some modulus for that same parameter pair.

## Source or original work

    Brennan Benfield and Oliver Lippard, Connecting Zeros in Pisano Periods to Prime Factors of K-Fibonacci Numbers, arXiv:2407.20048v2, 30 January 2025. Section Five, printed page fifteen, Conjecture Five dot Three, fifth clause. Definitions on printed pages one, fourteen and fifteen.

## Definitions and assumptions

    The parameters $a,b$ are integers with $b\ne 1$, $b\ne -1$ and $|a|-|b|=1$. The sequence indices are nonnegative integers. Each modulus $m$ is an integer greater than one. Eventual periodicity follows from the deterministic recurrence on the finite set of pairs of consecutive residues. Count zeros in one shortest eventual cycle, using the zero-count convention of the paper.
