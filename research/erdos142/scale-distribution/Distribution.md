# How an extremal set is distributed at most interval lengths

Write $R(n)=r_3(n)$ and $[n]=\{1,\ldots,n\}$. The same argument works for $r_k$ for fixed $k\ge3$, since a three-term-progression-free set is also $k$-term-progression-free. Deldor14 previously proved logarithmic-density-one distribution on every individual progression. The estimate below controls total variation on partitions with a growing number of progressions. [Earlier progression distribution and scale estimates](https://github.com/Deldor14/open-math-agents/blob/d5e70688f6b255f5b4a8c2560ba0198bd2c08f54/research/erdos142-parity/README.md)

This is an application of the block argument in Roth’s density-increment method and of the telescoping observation in team note 134263. Its conclusion concerns the positions of points in *every* maximizer at most lengths on a logarithmic scale. [Roth, *On certain sets of integers*](https://doi.org/10.1112/jlms/s1-28.1.104)

## A bound at a single length

Fix integers $N,L\ge1$, set $m=\lceil N/L\rceil$, and let $A\subseteq[N]$ be progression-free with $|A|>0$. Suppose

$$L R(m)\le(1+\varepsilon)|A|.$$

If $E$ is a disjoint union of $h$ finite arithmetic progressions of positive step, then

$$\frac{|A\cap E|}{|A|}\le (1+\varepsilon)\left(\frac{|E|}{N}+\frac hL\right)\qquad (E\subseteq[N]).$$

Indeed each progression of length $s$ splits into at most $s/m+1$ pieces of length at most $m$. Indexing the elements of each piece in order preserves arithmetic progressions. At most $R(m)$ of its elements can lie in $A$. Sum the resulting bound and use $Lm\ge N$. The finite inequality in this step is also checked in Lean.

For *any* partition of $[N]$ into at most $H$ arithmetic progressions, the total variation distance between the cell masses under the uniform law on $A$ and the uniform law on $[N]$ is at most

$$\varepsilon+(1+\varepsilon)H/L.$$

Use the first estimate on the union of the cells on which the first distribution exceeds the second. The partition can be chosen after seeing the set. In particular, a partition into $P$ intervals crossed with residues modulo $d$ has at most $Pd$ cells, so the conclusion applies simultaneously for every such partition. It also holds for every $(1-\eta)$-maximizer at the same good length upon replacing $1+\varepsilon$ by $(1+\varepsilon)/(1-\eta)$.

## How many lengths can violate the hypothesis?

Let $X\ge L\ge2$ be integers. For each $N\in\{L+1,\ldots,X\}$ give it weight $\log(N/(N-1))$, corresponding exactly to the measure $dx/x$ on $(N-1,N]$. Define a bad length by $L R(\lceil N/L\rceil)>(1+\varepsilon)R(N)$. For $\varepsilon>0$ its total weight satisfies

$$\sum_{N\ \mathrm{bad}}\log\frac{N}{N-1}\le\frac{\log L}{\log(1+\varepsilon)}\left(\log 2+4\sqrt{\log X}\right).$$

To verify this, put $H(t)=\log(R(\lceil e^t\rceil)/e^t)$, $a=\log L$ and $T=\log X$. For $0\le t\le T$ we have $-4\sqrt{\log X}\le H(t)\le\log 2$. The lower bound uses $R(n)\ge n\exp(-4\sqrt{\log n})$ and $\lceil e^t\rceil\le X$. For $a\le t\le T$, the difference $H(t-a)-H(t)$ is the logarithm of the ratio defining the bad lengths at $N=\lceil e^t\rceil$. Here $\lceil\lceil x\rceil/L\rceil=\lceil x/L\rceil$ since $L$ is an integer. Splitting an interval into $L$ blocks shows the difference is nonnegative. Finally

$$\int_a^T[H(t-a)-H(t)]\,dt=\int_0^a H(t)\,dt-\int_{T-a}^T H(t)\,dt.$$

Bound the right side using the two bounds on $H$ and the left side from below by the total bad weight times $\log(1+\varepsilon)$. This proof sums over all integer lengths, including those between successive powers of $L$. [Mathlib’s Behrend bound](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Combinatorics/Additive/AP/Three/Behrend.html)

## Consequence for increasing resolution

Write $t=\log X$. Take $L=\lceil\exp(t^{1/4})\rceil$ and $\varepsilon=t^{-1/8}$. On $[\sqrt X,X]$, the logarithmically weighted fraction of bad lengths is $O(t^{-1/8})$. At each other length, every extremizer places point mass within $O(t^{-1/8})$ in total variation of the ambient uniform law on every partition into at most $\sqrt L$ arithmetic progressions. The conclusion controls positional and congruence bias at growing resolutions.

It follows that extreme sets have small *relative* Fourier bias on corresponding major arcs. Write a frequency as $\alpha=a/d+\theta$ and split $[N]$ into $P$ consecutive intervals of lengths at most $\lceil N/P\rceil$ and their residue classes modulo $d$. On each cell, the character $e^{2\pi i\alpha x}$ differs from a constant of modulus one by at most $2\pi|\theta|\lceil N/P\rceil$. For a maximizer at a good length the difference of its average character and the ambient average is at most

$$2\varepsilon+2(1+\varepsilon)Pd/L+4\pi|\theta|\lceil N/P\rceil.$$

This estimate gives neither the density of the extremizers nor a pointwise asymptotic equivalent. In particular the error $O((\log X)^{-1/8})$ may exceed the size of a Fourier bias guaranteed by Roth's inverse argument for very sparse sets. A prize-level proof would have to resolve the remaining frequencies and derive an explicit density to relative error tending to zero.
