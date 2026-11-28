# Fourier-uniform progression-free sets on the same interval

For fixed $k\ge3$, let $r_k(N)$ be the largest size of a subset of $[N]$ containing no nonconstant $k$-term arithmetic progression. Write
$$
 L=L_k(N)=\log(N/r_k(N)),\qquad d=\lceil\log_2 k\rceil .
$$
Szemerédi's theorem gives $L\to\infty$. The Rankin–O'Bryant construction gives $L\ll_k(\log N)^{1/d}$. [Szemerédi's theorem](https://doi.org/10.4064/aa-27-1-199-245) · [O'Bryant, Corollary 1](https://arxiv.org/abs/0811.3057)

**Theorem.** For every sufficiently large $N$ there is a $k$-term-progression-free $A_N\subseteq[N]$ with
$$
 0\le \log\frac{r_k(N)}{|A_N|}\ll_k L^{1/d}.
$$
Put $\alpha_N=|A_N|/N$ and $f_N(x)=1_{A_N}(x)/\alpha_N-1$ on $[N]$. These sets can be chosen so that
$$
 \frac{1}{N^3}\sum_{\substack{x_1,x_2,x_3,x_4\in[N]\\x_1+x_2=x_3+x_4}}
     f_N(x_1)f_N(x_2)f_N(x_3)f_N(x_4)\longrightarrow0.             \tag{1}
$$
The expression is nonnegative since it is a sum of squares after grouping by $x_1+x_2$. It measures fourth-order Fourier mass after subtracting the uniform density on the interval. In particular $\log(N/|A_N|)/L_k(N)\to1$.

There is a sharper bound expressed in terms of the smaller-scale extremum. With $X=\lceil\sqrt{N/r_k(N)}\rceil$ and $u=L_k(X)$, we can obtain (1) and
$$
 \log\frac{r_k(N)}{|A_N|}\le u+O_k(u^{1/d}+1).                    \tag{2}
$$
The constructions produce a new set in the original interval. Their size estimate permits a factor tending to infinity between $|A_N|$ and $r_k(N)$.

## Random affine copies

For a nonempty set $D$ in a finite group use $\mu_D=1_D/\mathbb E1_D$, the normalized Fourier transform, and $J_j(D)=\sum_{\chi\ne1}|\widehat{\mu_D}(\chi)|^j$. Then $\|\mu_D-1\|_{U^2}^4=J_4(D)$, where $\|g\|_{U^2}=\|\widehat g\|_{\ell^4}$. Consider a $k$-free set $E$ of size $e$ in a cyclic group of order $Q$ whose prime factors exceed $k$. On each occupied row $x\in E$, place an independently and uniformly chosen affine copy of a $k$-free set $B\subseteq\mathbb Z/P$, where $P>k$ is prime and coprime to $Q$. The resulting set $D$ is $k$-free in the cyclic product of order $PQ$. Projecting a progression onto $E$ forces the outer difference to vanish, after which its points belong to one copy of $B$.

Write $\beta=|B|/P$ and $\theta=e/Q$. Independent random translations and dilations give
$$
 \mathbb E J_4(D)=J_4(E)+\frac{Q}{e^3}J_4(B)
             +\frac{2Q(e-1)}{e^3(P-1)}J_2(B)^2.
$$
Since $J_4(B)\le J_2(B)=\beta^{-1}-1$, some realization has
$$
 J_4(D)\le J_4(E)+\frac{\beta^{-1}}{Q^2\theta^3}
                +\frac{2\beta^{-2}}{(P-1)Q\theta^2}.                \tag{3}
$$
For arbitrarily prescribed large $T$ and excluded prime $P$, we may take a $k$-free $E$ with
$$
  T\le Q\le8T,\quad \theta\ge\exp[-C_k(\log T)^{1/d}],\quad J_4(E)=o(1).
$$
This follows by applying the same random construction first to a Bennett–Bohman three-term-progression-free set and an O'Bryant $k$-free set. The companion proof derives the exact expectation, verifies the prime sizes and gives a deterministic lower bound for the fourth mass. [Affine-fibre calculation and outer construction](UniformReduction.md) · [Bennett and Bohman, Corollary 2.1](https://arxiv.org/pdf/1308.3732) · [O'Bryant, Corollary 1](https://arxiv.org/abs/0811.3057)

## Matching the interval length

Let $n=r_k(N)$ and $\alpha=n/N=e^{-L}$. Partition $[N]$ into $\lceil N/n\rceil$ intervals of length at most $n$. Some interval contains at least $n/\lceil N/n\rceil\ge\alpha n/2$ elements of a maximizer. Translate that block into $[n]$ and embed it in a prime group of order $2n<P<4n$. Each second difference of integers in $[n]$ has absolute value less than $P$, so a modular $k$-term progression would give an integer one. This gives a $k$-free $B$ of density $\beta\ge\alpha/8$.

Use $T=2N/P\asymp e^L$. We obtain $2N\le M=PQ\le16N$, with every prime factor exceeding $k$ for large $N$. The extra terms in (3) are
$$
 O_k\!\left(e^{-L+O_k(L^{1/d})}
             +N^{-1}e^{2L+O_k(L^{1/d})}\right)=o(1).
$$
We have constructed a $k$-free set $D$ in $\mathbb Z/M$ with $J_4(D)=o(1)$ and density $\delta=\beta\theta\ge\alpha\exp[-O_k(L^{1/d})]$. This intermediate cyclic statement holds at every large input length $N$.

## Restriction to the interval

Here is an elementary restriction estimate that also applies when $\mu_D$ is unbounded as the modulus varies. Put $g=\mu_D-1$ and $v=\|g\|_{U^2}$. For an interval $I$ in $\mathbb Z/M$ and $1/M\le\eta<1/20$, let $S$ be the symmetric interval of radius $\lceil\eta M\rceil$ about zero. The smoothed indicator $w=1_I*\mu_S$ differs from $1_I$ only within this radius of an endpoint. Widen both endpoint neighborhoods by another radius, let $J$ be their union, and put $b=1_J*\mu_S$. Then $0\le w,b\le1$, $|1_I-w|\le b$, and $\mathbb E b=O(\eta)$. Parseval and Cauchy–Schwarz give
$$
 \|\widehat w\|_1\ll\eta^{-1/2},\qquad
 \|\widehat b\|_1\le\|1_J\|_2\|\mu_S\|_2\ll1.
$$
Multiplication by a function $h$ costs at most $\|\widehat h\|_1$ in $U^2$, by convolution on the dual group. The parallelogram formula for $U^2$ bounds the norm of a signed function by that of any nonnegative majorant of its absolute value. Because $b\le1$, dropping one factor from the fourfold parallelogram average gives $\|b\|_{U^2}\le(\mathbb E b)^{3/4}$. The three remaining vertices are independent and uniform. Consequently
$$
 \begin{aligned}
 \|g1_I\|_{U^2}
 &\le \|gw\|_{U^2}+\|(\mu_D+1)b\|_{U^2} \\
 &\le \|gw\|_{U^2}+\|gb\|_{U^2}+2\|b\|_{U^2}
 \ll v\eta^{-1/2}+v+\eta^{3/4}.
 \end{aligned}
$$
Taking $\eta=\max(M^{-1},v^{4/5})$ proves $\|g1_I\|_{U^2}=o(1)$ uniformly over $I$.

Take $I=[N]$ and $A_N=D\cap I$. Since $|\mathbb E(g1_I)|\le\|g1_I\|_{U^2}$ and $N/M\ge1/16$, its interval density is $\alpha_N=(1+o(1))\delta$. Extending $f_N$ by zero gives exactly
$$
 f_N=(\delta/\alpha_N)g1_I+(\delta/\alpha_N-1)1_I .
$$
Its $U^2$ norm tends to zero. Since $M\ge2N$, congruent sums of two elements of $I$ are equal as integers. The expression in (1) is therefore exactly $(M/N)^3\|f_N\|_{U^2}^4$. This proves the first bound.

## The smaller-scale correction

Set $X=\lceil e^{L/2}\rceil$, $u=L_k(X)$, and $Y=\lceil X e^{2u}\rceil$. Then $u\to\infty$ and $u\ll_k L^{1/d}$. A digit product gives
$$
 L_k(Y)\le u+O_k(u^{1/d}+1).
$$
Indeed take a maximizing low digit $a\in[0,X-1]$ and a $k$-free collection of high digits $c\in[0,\lfloor Y/(2X)\rfloor-1]$ of relative density at least $\exp[-O_k(u^{1/d})]$ by O'Bryant's estimate. The integers $a+2Xc$ are distinct and lie in $[0,Y-1]$. In an arithmetic progression each consecutive second difference of the low digits is a multiple of $2X$ and has modulus at most $2(X-1)$. Thus the low digits form a progression and must be constant. The high digits must then be constant too. The factor two of unused digit space costs $O(1)$ in logarithmic density. [O'Bryant's construction](https://arxiv.org/abs/0811.3057)

Apply the intermediate cyclic statement at input length $Y$. It gives $2Y\le Q\le16Y$, a cyclic $k$-free $E$ with $J_4(E)=o(1)$ and density $\theta\ge\exp[-u-O_k(u^{1/d}+1)]$. For the final step take $m=\lceil N/Q\rceil$. Partition an original maximizer into blocks of this length and embed a dense block in a prime group with $2m<P<4m$. Its density is $\beta\ge\alpha/8$. Since $\log Q=L/2+2u+O(1)=o(\log N)$, we have $P>Q$ eventually. Now $2N\le PQ\le5N$ eventually. In (3) the first extra term is $O(\exp[-u+O_k(u^{1/d})])$ and the second is $N^{-1}\exp[2L+O_k(u)]$, both tending to zero. Restriction to $[N]$ proves (2).

Shao recently constructed sets with small higher Gowers norms and very few three-term progressions. His Theorem 1.1 concerns a normalized count. Here the constructed sets avoid progressions of the specified length exactly, and (1) uses the fourth-power Fourier norm on the original interval. [Shao, Theorem 1.1 and §4](https://arxiv.org/html/2611.29676v1)

The proof gives a reduction for attempts to determine $L_k(N)$ to leading order. Any bound valid for all such relatively Fourier-uniform sets must account for examples with the same leading logarithmic loss as the unrestricted extremum. The formula for $r_k(N)$ requested by Erdős would need substantially finer control. [Erdős problem 142](https://www.erdosproblems.com/142)

Lean 4.33.1 verifies that affine copies on fibres preserve progression avoidance. It also verifies the independent complex fourth-moment identity and its specialization to random character phases. The analytic construction and localization arguments are given above. [Affine copies in Lean](AffineFibres.lean) · [Fourth moment in Lean](IndependentFourth.lean)

The exact finite checker evaluates the affine-fibre expectation and the two deterministic lower bounds on 18,164 labelled choices. It also checks that each resulting set is progression-free, including a four-term case. The asymptotic argument above has received independent internal checks and awaits external mathematical review. [Finite checker](verify_affine.py)
