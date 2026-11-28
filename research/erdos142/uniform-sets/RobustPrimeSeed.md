# Uniform sets avoiding progressions with bounded errors

Let $s\ge2$, $v=2^s$, $k\ge 1+v/2$ and $0<\delta<1/4$ be fixed. For every sufficiently large prime $q$ there is a set $E\subseteq\mathbb Z/q$ such that
$$
 |E|=(1+o(1))q^{1-1/(k-1)}T,\qquad
 \|\mu_E-1\|_{U^s(\mathbb Z/q)}=o(1),
 \qquad T=\exp(c_{s,k,\delta}(\log q)^\delta+o(1)).
$$
Here $\mu_E=1_E/(|E|/q)$. If $y_0,\ldots,y_{k-1}$ belong to $E$ and every $y_i-2y_{i+1}+y_{i+2}$ is represented by an integer in $[-T,T]$, all the $y_i$ are equal. In particular, $s=2,k=3$ gives the requested robust seed of size $\sqrt q\,T(1+o(1))$ on every sufficiently large prime. The argument uses a finite Riesz product and independent sampling, with explicit treatment of multiplicities in the sampling step.

## The weight

Fix an integer base $R>10(k^2+v)$, put $D=\lfloor(\log q)/(2\log R)\rfloor$, and write $a_j=R^j$ for $0\le j<D$. Set $\epsilon=D^{-(1-\delta)/3}$ and
$$
 T=\exp(D^\delta/(200k)),\qquad \rho=Tq^{-1/(k-1)},\qquad
 w(x)=\prod_{j=0}^{D-1}\{1+\epsilon(\cos(2\pi a_jx/q)-\cos(4\pi a_jx/q))\}.
$$
All factors are positive for large $q$. Their Fourier digits $m\in\{-2,-1,0,1,2\}$ have coefficients $b_0=1$, $b_{\pm1}=\epsilon/2$ and $b_{\pm2}=-\epsilon/2$. The mean of $w$ is one and $U:=\|w\|_\infty\le\exp(2D\epsilon)=q^{o(1)}$. Any sum $\sum_{j=0}^{D-1} c_jR^j=0\bmod q$ with $|c_j|\le 2(k^2+v)$ vanishes over the integers, since its absolute value is less than $q$. Reducing successively modulo $R$ shows every $c_j=0$. This separates all Fourier constraints used below coordinate by coordinate.

Use normalized averages. For any $1\le d\le s$ the cube average of $w$ satisfies
$$
 \|w\|_{U^d}^{\,2^d}\le (1+C_s\epsilon^4)^D=1+o(1).
 \tag{1}
$$
Indeed it factorizes over the $D$ digit positions. A nonconstant term in the single-digit average is supported on at least four cube vertices. Any three distinct Boolean vertices are affinely independent over the rationals, since a line through two distinct Boolean points has no further Boolean point. The affine coefficient vectors $(1,\omega)$ are thus independent on any set of up to three distinct vertices, so none of these terms can survive averaging. All larger terms are $O_s(\epsilon^4)$ in total. Finally $D\epsilon^4=D^{(4\delta-1)/3}\to0$.

Prescribe integers $j_0,\ldots,j_{k-3}\in[-T,T]$ as second differences. Write the sequence having these second differences as
$$
 y_i=x+i h+\lambda_i,\qquad \lambda_0=\lambda_1=0,\qquad
 \lambda_{i+2}-2\lambda_{i+1}+\lambda_i=j_i .
$$
In particular $|\lambda_i|\le k^2T$. Uniformly in the prescribed sequence,
$$
 \mathbb E_{x,h}\prod_{i=0}^{k-1}w(x+ih+\lambda_i)
       \le \exp(-D\epsilon^3/16)=\exp(-D^\delta/16).                 \tag{2}
$$
To see this, the digit expansion of the left side is a product over $j$, since the averaging imposes only $\sum_i m_i=0$ and $\sum_i i m_i=0$ per digit. The two equations exclude terms supported on one or two indices. On three indices $a<b<c$ a nonzero solution with $1\le |m_i|\le2$ exists exactly when $a+c=2b$, and its coefficients are $\pm(1,-2,1)$. Together the two solutions contribute
$$
 -(\epsilon^3/4)\cos(2\pi a_j(\lambda_a-2\lambda_b+\lambda_c)/q).
$$
This cosine exceeds $1/2$ uniformly, since $R^D\le\sqrt q$ and $T=q^{o(1)}$. At least one such index triple exists. The total of terms supported on at least four indices is bounded in modulus by $C_k\epsilon^4$. Each real single-digit factor is within $O_k(\epsilon^3)$ of one and is at most $1-\epsilon^3/16$ for large $q$. Multiplication proves (2).

## Sampling and additive coincidences

Take independent Bernoulli variables of means $\rho w(x)$ and let $S$ be the random sample. These probabilities are below one for all large $q$. Write $f=1_S/\rho$. Then $\mathbb E|S|=q\rho$, $\operatorname{Var}|S|\le q\rho$ and $q\rho\to\infty$.

Let $Z$ count the nonconstant sequences in $S$ satisfying the robust condition. For each prescribed list of errors, the expected count of all-distinct sequences is at most $q^2\rho^k\exp(-D^\delta/16)$ by (2). A coincidence $y_i=y_j$ for $i\ne j$ fixes $h$, since $q>k$. Thus each error list gives $O_k(q)$ possibilities with repetitions. A nonconstant one uses at least two distinct points and has inclusion probability at most $(\rho U)^2$. Since there are at most $(2T+1)^{k-2}$ lists,
$$
 \frac{\mathbb E Z}{q\rho}
 \le (2T+1)^{k-2}\{q\rho^{k-1}\exp(-D^\delta/16)+O_k(\rho U^2)\}
 =o(1).                                                            \tag{3}
$$
Here $q\rho^{k-1}=T^{k-1}$ and $(2k-3)/(200k)<1/16$.

We claim that $\mathbb E\|f\|_{U^s}^{v}\le1+o(1)$. On cubes with distinct vertices the expected product of the $f$ values is exactly the product of the $w$ values. Positivity and (1) bound this part by $1+o(1)$. On a cube with $l$ distinct vertices the expected product is $\rho^{l-v}$ times the product of $w$ over its distinct vertices.

For cube directions $h_1,\ldots,h_s$, let $r$ be the dimension over $\mathbb F_q$ of the span of the Boolean differences $\omega-\omega'$ of pairs whose vertices coincide. The event $r\ge2$ has probability $O_s(q^{-2})$ by a union bound over pairs of independent equations. Its normalized contribution is at most $O_s(q^{-2}\rho^{1-v}U^v)=o(1)$, using $l\ge1$ and $k-1\ge v/2$.

For $r=1$ all nonzero equality rows are $\pm e$ for one $e\in\{-1,0,1\}^s$. Any proportional nonzero Boolean differences are equal up to sign when $q>3$, by inspecting one nonzero coordinate. There are no classes of size three, since three distinct Boolean vertices are affinely independent also modulo sufficiently large $q$ (their nonzero minors have absolute value at most two). For this $e$ the number of doubled classes is $2^{s-|\operatorname{supp}e|}$. In particular, if $|\operatorname{supp}e|\ge2$, at most $v/4$ identifications occur. This contributes at most $O_s(q^{-1}\rho^{-v/4}U^v)=o(1)$.

The remaining critical case has $h_j=0$ for one $j$, with the remaining $(s-1)$-cube injective. Conditional on $h_j=0$, its remaining directions and base are uniform before the injectivity restriction. Every vertex of that face occurs twice, so its total contribution is bounded, after extending the nonnegative average to all such faces, by
$$
 s q^{-1}\rho^{-v/2}\|w\|_{U^{s-1}}^{\,v/2}
 \le (1+o(1))s T^{-v/2}=o(1).                                     \tag{4}
$$
This proves the claim. In particular, at $s=2$ the two-pair diagonal term is at most $2/(q\rho^2)=2/T^2$ when $k=3$, since the first face average is $(\mathbb E w)^2=1$. The all-equal term is exactly $1/(q^2\rho^3)$; the two three-point diagonals together cost at most $2U^3/(q\rho)$.

## Deletion and centering

For any real $g$ on a finite abelian group, $|\mathbb E g|\le\|g\|_{U^s}$. Consequently the nonnegative random variable $\|f\|_{U^s}^v-(\mathbb E_x f)^v$ has expectation $o(1)$, since $\mathbb E_{\rm sample}(\mathbb E_x f)^v\ge1$ by Jensen. Combining Markov's inequality, (3), and the size variance gives a realization with $|S|=(1+o(1))q\rho$, $Z=o(q\rho)$ and $\|1_S/\rho\|_{U^s}^v=1+o(1)$. Remove one point from each surviving nonconstant sequence, using at most $Z$ deletions. The resulting $E$ has $|E|=(1+o(1))q\rho$. The uncentered cube product is nonnegative and decreases under deletion before normalization, so $1\le\|\mu_E\|_{U^s}^v\le1+o(1)$.

To center, suppose $g$ is any real function of mean one with $\|g\|_{U^s}=1+o(1)$. Expand $\|g+1\|_{U^s}^v$ into its $2^v$ mixed cube averages of $g$ and $1$. Their sum is at least $2^v$, since $\mathbb E(g+1)=2$. Each is at most $1+o(1)$ in absolute value by the Gowers–Cauchy–Schwarz inequality, so each equals $1+o(1)$. Alternating their signs gives $\|g-1\|_{U^s}^v=o(1)$. Apply this to $g=\mu_E$. For $s=2$ the result is also immediate from $\|\mu_E-1\|_{U^2}^4=\|\mu_E\|_{U^2}^4-1$.

## Passing the error window to a larger cyclic group

Let $p$ be another prime larger than $k$, let $B\subseteq\mathbb Z/p$ avoid $k$-term progressions, and put an arbitrary affine image of $B$ over each element of $E$ in the product $(\mathbb Z/q)\times(\mathbb Z/p)\cong\mathbb Z/(qp)$. This union of fibres retains the same robust property for every error bound $C\le T$. Indeed a putative sequence projects to a constant in $\mathbb Z/q$. Each of its integer second differences in $[-C,C]$ is therefore zero modulo $q$, hence zero as an integer, since $T<q$. All terms are in one fibre and form an exact progression there, which forces them all to coincide. This works for every choice of the affine maps, including the independently randomized choices in the companion density estimate.

Bennett and Bohman's Corollary 2.1 gives exact progression avoidance and centered $U^s$ uniformity at $k=2^{s-1}+1$ on prime cyclic groups. The construction here also excludes the bounded-error patterns in the theorem. For three-term progressions, its stated uniformity order is two. Shmerkin's Lemma 2.3 gives an earlier application of spaced progression-free digits to force an exact progression into one grid interval. His construction randomizes translates of the digits at each subdivision to obtain a Salem measure. [Bennett and Bohman, Corollary 2.1](https://arxiv.org/pdf/1308.3732v5). [Shmerkin, Lemma 2.3 and §2.3](https://arxiv.org/pdf/1510.07596). [Shao, Theorem 1.1 and Questions 4.1–4.2](https://arxiv.org/html/2611.29676v1).
