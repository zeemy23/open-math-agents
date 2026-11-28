# Progression-free sets with higher uniformity on a prescribed prime

Fix a progression length $k\ge3$, let $d=\lceil\log_2 k\rceil$, and write $L_k(n)=\log(n/r_k(n))$ for the logarithmic density loss of an interval maximizer. For a nonempty set in a finite group write $\mu_A=1_A/(\mathbb E1_A)$.

**Theorem.** For every sufficiently large prime $P$, there is a subset $A_P$ of the prescribed group $\mathbb Z/P$ containing no nonconstant $k$-term arithmetic progression and satisfying
$$
 \|\mu_{A_P}-1\|_{U^d(\mathbb Z/P)}=o(1),\qquad
 L_k(P)\le\log(P/|A_P|)\le L_k(P)+O_k(L_k(P)^{1/d}).                \tag{1}
$$
Both conclusions use the same sets as $P\to\infty$. In particular the three-term case gives vanishing fourth-power Fourier mass outside the trivial character. For $5\le k\le8$ the conclusion gives $U^3$ uniformity. The norm order in (1) is the one supplied by the construction. For three-term progressions, the existence question at higher norm orders remains open. [Bennett and Bohman, Corollary 2.1](https://arxiv.org/pdf/1308.3732) · [Shao, Questions 4.1–4.2](https://arxiv.org/html/2611.29676v1#S4)

**Interval consequence.** For every sufficiently large integer $n$ there is a $k$-free $A\subseteq[n]$ of density $\alpha\ge(r_k(n)/n)\exp[-O_k(L_k(n)^{1/d})]$ for which
$$
 {1\over n^{d+1}}\sum_{\substack{x,h_1,\ldots,h_d\in\mathbb Z\\
                  x+\omega\cdot h\in[n]\ \text{for all }\omega\in\{0,1\}^d}}
 \prod_{\omega\in\{0,1\}^d}\bigl(1_A(x+\omega\cdot h)/\alpha-1\bigr)=o(1).
$$
The separate fourth-moment argument gives a sharper smaller-scale correction when only $U^2$ uniformity is required. [Same-interval Fourier estimate](IntervalUniformity.md)

## A set of row labels

Call a set robust to errors of size $b$ at length $k$ if every $k$-tuple of its members whose consecutive second differences are represented by integers in $[-b,b]$ is constant. Tuples may repeat elements. For the proof put $s=d$, $v=2^s$ and $k_0=1+v/2\le k$. On every sufficiently large prime $q$ the companion construction gives a set $E_0\subseteq\mathbb Z/q$ of density $\theta_0\ge q^{-2/v}$ robust at length $k_0$ to errors of size four, with $\|\mu_{E_0}-1\|_{U^s}=o(1)$. It uses a nonnegative trigonometric product, sparse sampling and deletion. It also allows a growing tolerance. [Robust prime seed and proof](RobustPrimeSeed.md)

We need this property at greater density. For every real $T\to\infty$ there is a cyclic group of order $T\le Q\le8T$ and $E\subseteq\mathbb Z/Q$ robust at length $k$ to errors of size four, with
$$
 \theta=|E|/Q\ge \exp[-C_k(\log T)^{1/d}],\qquad
 \|\mu_E-1\|_{U^s}=o(1).                                           \tag{2}
$$

To prove this, let $q\asymp\exp[K_k(\log T)^{1/d}]$ be prime and take another prime $R$ between $T/q$ and $8T/q$. The two orders are distinct for large $T$. Write $Q=qR$. Embed a Rankin–O'Bryant $k$-free set from $[1,\lfloor R/3\rfloor]$ in $\mathbb Z/R$, with density $\beta_0\ge\exp[-C_k'(\log R)^{1/d}]$. Its consecutive modular second differences, if zero, are zero in the integers. In the cyclic product $\mathbb Z/q\times\mathbb Z/R$, put an independent uniform affine image of this set on each row of $E_0$. The density is $\theta=\theta_0\beta_0$. Given a tuple with the stated bounded integer defects, project to $\mathbb Z/q$. Applying the robustness of $E_0$ to each consecutive $k_0$-tuple makes all row coordinates equal. Every defect is then zero modulo $q$. Since $q>4$, its representative in $[-4,4]$ is zero. The tuple lies in one $k$-free fibre and is constant. [O'Bryant, Corollary 1](https://arxiv.org/abs/0811.3057)

Here is the cube estimate giving uniformity in (2). For outer row density $\theta_0$ and independent uniform affine fibres of density $\beta_0$, the expected centered $v$-vertex cube average differs from that of $\mu_{E_0}-1$ by at most
$$
 C_s\theta_0^{1-v}
       \left(\frac{\beta_0^{-v/2}}{qR}
                         +\frac{\beta_0^{-v}}{q^2}\right).           \tag{3}
$$
With distinct rows the products agree in expectation. If row multiplicities are at most two, a pair in the same occupied row contributes an error of $-\theta_0^{-2}(1-\beta_0)/(\beta_0(R-1))$ in its centered product when the inner coordinates differ. This follows by sampling two positions without replacement. When they coincide the error is $\theta_0^{-2}(\beta_0^{-1}-1)$. An inner coincidence has probability $O_s(1/R)$ independently of the outer cube. On the event with no such coincidence, telescope the products using bounds $\theta_0^{-1}$ for singleton expectations and $2\theta_0^{-2}$ for doubletons. On the coincidence event use $O_s(\theta_0^{-v}\beta_0^{-v/2})$ for both products. A repeated outer vertex and at least one occupied vertex have joint probability $O_s(\theta_0/q)$ by conditioning on the outer directions, then its base. A triple row coincidence and an occupied vertex cost $O_s(\theta_0/q^2)$. Indeed three distinct Boolean cube vertices have affinely independent labels, and the two corresponding differences have a nonzero two-by-two minor of determinant $\pm1$ or $\pm2$. On that event the products are bounded by $(\theta_0\beta_0)^{-v}$. This proves (3). Taking $K_k>v^2 C'_k/2+1$ makes (3) tend to zero, using $\theta_0^{1-v}\le q^{2-2/v}$ and $q=R^{o(1)}$. Some realization attains the asserted uniformity.

## Filling the cells of the prescribed prime

Choose $L=L_k(P)$ and $T=\exp[(v/2+1)L]$, and take $Q,E,\theta$ from (2). Szemerédi's theorem gives $L\to\infty$, and O'Bryant's bound gives $L\ll_k(\log P)^{1/d}$, so $Q=P^{o(1)}$. Choose the largest prime $m\le\lfloor P/Q\rfloor$. The prime number theorem gives $\lambda=Qm/P\to1$. Partition an interval maximizer in $[P]$ into blocks of length at most $\lfloor m/3\rfloor$ and translate a densest block into $[0,\lfloor m/3\rfloor)$. As in the interval proof, this gives a $k$-free set $B\subseteq\mathbb Z/m$ of density $\beta\gg e^{-L}$. [Szemerédi's density theorem](https://doi.org/10.4064/aa-27-1-199-245) · [Rankin–O'Bryant bound](https://arxiv.org/abs/0811.3057)

Label $z\in[0,P)$ by $i=\lfloor Qz/P\rfloor$. For each $i\in E$ place an independently chosen affine image of $B$ in the first $m$ sites of that cell, using representatives in $[0,m)$. All choices give density $\delta=\lambda\theta\beta$. If physical residues form a progression, their row labels have consecutive second differences congruent modulo $Q$ to $-1$, $0$ or $1$. This follows by writing $Qz/P$ as its label plus its fractional part. Robustness makes all labels equal. Within that cell each physical second difference has magnitude less than $2m<P$, so all vanish as integers. The corresponding residues in the same affine image of $B$ then form a progression and must be constant. This proves avoidance. Shmerkin used spaced digits to confine a progression to a single grid interval in an earlier Salem-set construction. [Shmerkin, Lemma 2.3 and §2.3](https://arxiv.org/pdf/1510.07596) · [Cell carry bounds in Lean](CellDefects.lean)

It remains to prove that some choice has the required $U^s$ norm. Put $g(z)=\theta^{-1}1_E(\lfloor Qz/P\rfloor)$. With normalized group averages,
$$
 \|f\|_{U^s}^{v}=\mathbb E_{x,h}\prod_{\omega\in\{0,1\}^s} f(x+\omega\cdot h)
$$
for real $f$. We first claim $\|g-1\|_{U^s}=o(1)$. Regard the same cell function on the circle. Conditional on the fractional parts of $Qx,Qh_1,\ldots,Qh_s$, the integer labels of these $s+1$ independent uniform variables are independent uniform residues modulo $Q$. Each vertex label is the corresponding linear form plus a fixed carry. The Gowers–Cauchy–Schwarz inequality, applied to the resulting vertexwise translates, bounds the absolute centered cube average by $\|\mu_E-1\|_{U^s}^v$. Couple a uniform grid point and uniform point on the circle by adding a uniform displacement in $[0,1/P)$ independently to each of the $s+1$ inputs. Any vertex changes cell with probability $O_s(Q/P)$, so the discrepancy in the cube average is $O_s(Q\theta^{-v}/P)=o(1)$. The triangle inequality gives $\|g\|_{U^s}\le1+o(1)$.

Use nonnegative, uncentered cube products to estimate the mean over affine choices. When all physical vertices are distinct and each occupied row is used at most twice, the expected product of the $v$ normalized indicators is bounded above by $\lambda^{-v}\prod_\omega g(x+\omega\cdot h)$. Indeed a pair of distinct sites in a row has joint inclusion probability at most $\beta^2$, and rows are independent. Sites in the unused tail or in an unoccupied row have zero inclusion probability.

An exact physical vertex coincidence has probability $O_s(1/P)$ and contributes at most $O_s(\delta^{-v}/P)$. If three distinct formal vertices share a row, two independent differences of their physical positions have least-residue absolute values at most $P/Q+1$. Their coefficient matrix has a two-by-two minor of absolute value one or two, so their joint distribution on $(\mathbb Z/P)^2$ is uniform. These direction constraints cost $O_s(Q^{-2})$. Given the directions, a uniformly chosen base puts the first vertex in an occupied row with probability at most $\theta(1+Q/P)$. Every nonzero product requires that event. Thus
$$
 \mathbb E_{\rm aff}\|\mu_{A_P}\|_{U^s}^{v}
 \le \lambda^{-v}\|g\|_{U^s}^v
       +O_s\!\left(\delta^{-v}/P+\theta^{1-v}\beta^{-v}/Q^2\right)
 \le 1+o(1).
$$
Here $\delta^{-v}=P^{o(1)}$, while the last term is $\exp[-2L+O_k(L^{1/d})]$ up to an absolute factor depending on $k$. Every realized indicator has mean one. Choose a realization with uncentered norm $1+o(1)$. The expansion of $\|\mu_{A_P}+1\|_{U^s}^{v}$ is a sum of $2^v$ mixed cube averages, each at most $1+o(1)$ by Gowers–Cauchy–Schwarz. Their sum is at least $2^v$ by the mean. Thus every such average tends to one. The alternating sum for $\|\mu_{A_P}-1\|_{U^s}^{v}$ tends to zero. The density lower bound follows from (2), and the upper bound $|A_P|\le r_k(P)$ follows by taking interval representatives. This proves (1).

For the interval consequence, take a prime $2n<P<4n$. Monotonicity and partition into at most four blocks show $L_k(P)=L_k(n)+O(1)$. Restrict $A_P$ to $I=[n]$. For $f=\mu_{A_P}-1$, one has $\|f1_I\|_{U^s}=o(1)$ by the smoothed interval argument in the companion proof. Specifically a smooth cutoff and a nonnegative boundary majorant have bounded Fourier $\ell^1$ norms at each fixed relative width $\varepsilon$. Multiplication by a character preserves $U^s$ for $s\ge2$. The boundary majorant $0\le b\le1$ has $\|b\|_{U^s}\le(\mathbb E b)^{1/v}=O((\varepsilon+1/P)^{1/v})$. The inequality $|f|\le\mu_{A_P}+1$ controls the signed boundary as before. Since $n/P\ge1/4$, the restriction has interval density $(1+o(1))\delta$. Centering against this density changes the zero-extended function by $o(1)$ in $U^s$. All two-dimensional cube faces in $I$ rectify because $P>2n$. Consequently each modular cube supported there comes from an integer cube, uniquely determined by its base and adjacent vertices. Replacing $P^{-(s+1)}$ by $n^{-(s+1)}$ costs a bounded factor. [Restriction proof for the interval](IntervalUniformity.md)

The value of $L_k(P)$ and the ratio-one equivalent for $r_k(P)$ remain open. The proof received internal mathematical checks. The deterministic carry bounds were verified by Lean 4.33.1. External peer review and a formal proof of the probabilistic construction remain outstanding.
