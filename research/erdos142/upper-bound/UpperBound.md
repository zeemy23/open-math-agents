# A spectral refinement of the upper bound for three-term-progression-free sets

Research manuscript, 28 November 2026. Prepared with OpenAI Codex for the Left to Solve investigation of Erdős problem 142. The argument below uses the intermediate sifting estimates in version 3 of Rushil Raghavan’s preprint. It has received internal mathematical checks. External peer review and an end-to-end formalization are outstanding.

**Theorem.** There are absolute constants $c,C>0$ such that the largest size $r_3(N)$ of a subset of $[N]=\{1,\dots,N\}$ with no three distinct terms in arithmetic progression satisfies
$$
 r_3(N)\le C N\exp[-c(\log N)^{1/6}].
$$
More generally, every subset of an odd finite cyclic group of order $P$ with density $\alpha_0>0$ contains at least $P^2\exp[-C\log^6(2/\alpha_0)]$ ordered three-term progressions, including the constant ones. The same counting bound holds in $[N]$, replacing $P$ by $N$ and using the interval density.

Raghavan's Theorem 1.4 gives the exponent $-c(\log N/\log\log N)^{1/6}$. His proof finds a set of almost-periods and uses its large spectrum to obtain a density increment at a rank cost of order $L^4$, where $L$ is the initial logarithmic density loss. We also test the spectrum of one sifted set. When this test yields an increment, the rank cost is $O(L^3)$. In the other case, the original spectrum gives a density multiplier of order at least $\sqrt L$. The cumulative rank saving cancels the logarithm in the volume estimate. [Raghavan, Theorem 1.4 and §4, v3](https://arxiv.org/html/2603.27045v3#S4)

## Notation and inputs

Use normalized counting measure $\mu$ on the ambient group, $\mu_D=1_D/\mu(D)$ for a nonempty set, normalized convolution, and $\widehat f(\gamma)=\mathbb E_x f(x)\overline{\gamma(x)}$. Thus $|\widehat{\mu_D}|\le1$ and Parseval sums over characters with counting measure. Write $r_D=\mu_D*\mu_{-D}$, and write $\Delta_t(D)=\{\gamma:|\widehat{\mu_D}(\gamma)|\ge t\}$.

Fix $L=2+\log(2/\alpha_0)$ throughout the iteration. At a step take a regular Bohr set $B$ of rank $d\ge1$, radius $\rho$, and a subset $A\subset B$ of relative density $\alpha\ge\alpha_0$. Let $B^1,B^2$ be the two regular rank-preserving shrinks used in Raghavan's Proposition 4.2. Their radii decrease by factors comparable to $1/d$ at each shrink. Constants below are absolute.

We use the early alternatives in the *proof* of Proposition 4.2. They either give at least $\alpha^3 P^2\mu(B^1)\mu(B^2)/4$ progressions or a rank-preserving increment by a fixed factor greater than one, with radius loss polynomial in $2d$. In its remaining branch the proof through Lemma 4.5 supplies the following objects. [Raghavan, Lemmas 4.4–4.5 and proof of Proposition 4.2](https://arxiv.org/html/2603.27045v3#S4)

- A translate of $A$ restricted to $B^1$ gives $A'$ of relative density $\alpha'\ge(1-2^{-11})\alpha$. Put $\beta=\mu(B^1)$. There is $\sigma'\ge1+2^{-7}$, and put $H=\sigma'/\beta$.
- There are regular rank-$d$ Bohr sets $B^5,B^6,B^7$, sets $A_1\subset B^5$, $A_2\subset B^6+z$ for a translate $z$, and a set $S$ of differences. For independent uniform $u\in A_1,v\in A_2$, we have $\Pr(u-v\in S)\ge1-2^{-12}$, and $r_{A'}\ge(1-2^{-10})H$ on $S$. Reflection of the high-level set preserves this property because $r_{A'}$ is even.
- The sifted relative densities in their respective Bohr translates are at least $\exp(-O(L^2))$. For $i=1,2$, the self-energy bounds are $\langle r_{A'},r_{A_i}\rangle\le 2^8 H$. The radii of $B^5,B^7$ are at least $\rho(c/(2d))^{C(1+\log\sigma')}$. This uses the radius tracking through $B^3,B^5,B^6$ in that proof and the final regular shrink to $B^7$.

Intersect $S$ with $B^5+B^6-z$; this contains all possible differences. Regularity gives $|S|\le 2|B^5|$ and $|-A_2+B^7|\le2|B^6|$. Also $|S|\ge(1-2^{-12})|A_1|$, by averaging over $v$. These estimates will control both logarithms in almost-periodicity.

We use the local Chang–Sanders lemma at an adjustable threshold. For a subset $D$ of relative density $\xi$ in a regular rank-$d$ Bohr set of radius $r$, there is a regular Bohr set on which $|1-\gamma(x)|\le\nu$ for all $\gamma\in\Delta_t(D)$. Its rank is at most $d+O(t^{-2}\log(2/\xi))$. Its radius is at least an absolute constant times $r\nu t^2/(d^2\log(2/\xi))$. A further shrink by a factor in $[1/2,1]$ supplies regularity. [Schoen and Sisask, Proposition 5.3](https://doi.org/10.1017/fms.2016.2) · [Raghavan, Lemma A.3](https://arxiv.org/html/2603.27045v3#A1)

## The Fourier mass captured by almost-periodicity

Let $D_0=\mu_{A_1}*\mu_{-A_2}$ and $k=20$. Applying Schoen–Sisask Theorem 5.1 with translating set $B^7$ and error $2^{-12}$ gives $X\subset B^7$ of relative density at least $\exp[-O(L^4)]$. For every $y\in kX-kX$, the change under translation by $y$ of $D_0*1_{-S}$ has sup norm at most $2^{-12}$. Indeed one sumset logarithm is $O(L^2)$ by the bound on $|-A_2+B^7|/|A_2|$, and the other is $O(L^2)$ by the bounds on $|S|/|A_1|$. If $|S|<|A_1|$, interchange the two factors $\mu_{A_1}$ and $1_{-S}$ in the theorem's choice of normalized set and indicator. The original convolution is then $|S|/|A_1|$ times the new one. This factor is at most one and the new logarithm is bounded. [Schoen and Sisask, Theorem 5.1](https://doi.org/10.1017/fms.2016.2)

The value at zero before translation is at least $1-2^{-12}$. Average over the symmetric probability density $K=(\mu_X*\mu_{-X})^{*k}$, supported on $kX-kX$. Positivity and $r_{A'}\ge(1-2^{-10})H\,1_{-S}$ give
$$
 (K*D_0*r_{A'})(0)\ge(1-2^{-10})(1-2^{-11})H\ge(1-2^{-9})H.
$$
For every frequency put $a=|\widehat{\mu_{A'}}|$, $b_i=|\widehat{\mu_{A_i}}|$, and $w=a^2b_1b_2$. Fourier inversion and the triangle inequality give $\sum |\widehat{\mu_X}|^{2k} w\ge(1-2^{-9})H$. Cauchy–Schwarz and the two self-energy bounds give $\sum w\le2^8H$. Off $\Delta=\Delta_{1/2}(X)$ the multiplier is at most $2^{-2k}$. Consequently
$$
             \sum_{\Delta} w\ge(1-2^{-8})H. \tag{1}
$$
This argument includes the trivial character. It also keeps the set used for the local Chang lemma inside $B^7$.

## Two available density increments

If a Bohr set $T$ satisfies $|1-\gamma(x)|\le\nu$ for $x\in T$ on a set of frequencies $U$, then $|\widehat{\mu_T}(\gamma)|\ge1-\nu$ there. The function $\mu_{A'}*\mu_T$ is nonnegative of mean one. Its maximum is at least its second moment. Hence the maximum density of $A'$ on a translate of $T$ satisfies
$$
 \mu(A')\|\mu_{A'}*\mu_T\|_\infty
 \ \ge\ \alpha'\beta(1-\nu)^2\sum_{\gamma\in U}a(\gamma)^2. \tag{2}
$$
Take $u=\sqrt L$, $t=(8192u)^{-1}$, and $\nu=2^{-13}$. Since $b_1,b_2\le1$, we have
$$
 \sum_{\Delta}w\le
 \sum_{\Delta\cap\{b_1\ge t\}}a^2 + t\sum_{\Delta}a^2. \tag{3}
$$
Indeed every summand with $b_1<t$ is at most $t a^2$.

**Large increment.** If $\sum_{\Delta}a^2\ge4uH$, apply local Chang to $X\subset B^7$ at threshold $1/2$. The new Bohr set has rank at most $d+O(L^4)$. Equation (2), the bound on $\alpha'$, and $\beta H=\sigma'$ give a multiplier over $\alpha$ at least $s=2u\sigma'$.

**Lower rank.** Otherwise (1) and (3) give at least $(1-5/1024)H$ of unweighted $a^2$ mass on $\Delta_t(A_1)$. Apply local Chang to $A_1\subset B^5$. The rank is at most $d+O(t^{-2}L^2)=d+O(L^3)$. Equation (2) gives a multiplier over $\alpha$ of at least $s=(1-3/512)\sigma'$. Indeed
$$
 (1-2^{-11})(1-2^{-13})^2(1-5/1024)>1-3/512,
 \qquad (1-3/512)(1+2^{-7})>1+2^{-10}.
$$

In both cases the relative size of $A$ on some translate of the new regular Bohr set increases by at least $s$ because $A'$ was a restriction of a translate of $A$. The base radii and the explicit local Chang radius imply
$$
 \log(\rho/\rho_{\rm new})\ll (1+\log\sigma')\log(2dL)
                      \ll (\log s)\log(2dL). \tag{4}
$$
For the first case the extra radius denominator is $O(d^2L^4)$, and for the second it is $O(d^2L^3)$, with absolute factors absorbing $\nu$ and 8192. For the last inequality the smaller multiplier in either case is bounded above the constant 1 by an absolute amount, and it is at least a fixed positive multiple of $\sigma'$. The fixed-factor early increments satisfy (4) as well.

## Iteration and passage to the interval

Start on the entire group, which can be represented by the trivial character at radius one. After an increment restrict the translated current set to the next regular Bohr set. The resulting set is a subset of a translate of the original set, so its progression count is at most the original count. Relative densities increase at every such step. Since their upper bound is one,
$$
 \sum_j\log s_j\le\log(1/\alpha_0)<L.
$$
There are $O(L)$ total increment steps and $O(L/\log L)$ large-increment steps. The latter count follows from $s_j\ge2\sqrt L$. All encountered ranks, including the terminal rank, are therefore at most
$$
 1+O(L^3)L+O(L^4)L/\log L=O(L^5/\log L).
$$
Substituting this bound into (4) and summing gives $\log(1/\rho_{\rm terminal})=O(L\log L)$. Positive increments cannot continue indefinitely, so the terminal step gives many progressions. The two regular rank-preserving shrinks used in its count cost another $O(\log(2d))$ in the logarithm of inverse radius. A rank-$d$ Bohr set of radius $r\le1$ has measure at least $(c r)^d$. Both terminal measures are thus at least $\exp[-O(L^6)]$. The terminal relative density is at least $\alpha_0$, so its factor $\alpha^3/4$ is absorbed in the same estimate. This proves the cyclic counting bound. [Raghavan, proof of Theorem 1.4 and Appendix A](https://arxiv.org/html/2603.27045v3)

Embed $[N]$ in the odd cyclic group of order $P=2N+1$. Every midpoint defect has absolute value at most $2N-2<P$, so a cyclic progression in the embedded set is an ordinary one. The group density is within a constant factor of the interval density. If the set is progression-free, its only ordered progressions are the $|A|$ diagonal triples. Comparing $|A|\le N$ with the counting lower bound gives $\log N\ll\log^6(2N/|A|)$, proving the stated upper bound.

The argument leaves a gap in the principal power of $\log N$. The Behrend-type lower bounds give $\log(N/r_3(N))=O(\sqrt{\log N})$, whereas this upper bound gives $\log(N/r_3(N))\gg(\log N)^{1/6}$. Its application here is a partial upper estimate for Erdős problem 142. [Elsholtz, Hunter, Proske and Sauermann](https://arxiv.org/abs/2406.12290) · [Erdős problem 142](https://www.erdosproblems.com/142)

## Formal verification

The theorem `Erdos142.Fourier.increment_of_almost_periods` starts with the high-level set and its probability of containing a sampled difference, the two sifted energy bounds, the almost-period estimate on $20X-20X$, and the annihilation properties of the two candidate Bohr sets. Lean derives the smoothed peak, inequality (1), and both alternatives in (2)–(3). The conclusion exhibits a group element $z$ and bounds the actual cardinality of the intersection with $z+T$ or $z+W$. The formalization uses ordinary counting probability masses, so the group order appears explicitly in its peak and its energy hypotheses. Complex conjugation changes the Fourier convention but preserves all of the moduli used here. [Fourier proof in Lean](FourierIncrement.lean)

The separate scalar proof verifies the lower-rank multiplier and the final degree-six budget from the step counts. Both files compile under Lean 4.33.1 with the pinned Mathlib checkout. The construction of the sifted sets, existence and size of the almost-period set, quantitative Bohr ranks and radii, and the full interval iteration are proved in prose using the cited results. [Scalar estimates in Lean](SpectralSplit.lean)
