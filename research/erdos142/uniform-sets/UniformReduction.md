# Uniformizing progression-free sets by random affine copies

Let $k\ge3$ be fixed. A $k$-term progression means a sequence $x,x+d,\ldots,x+(k-1)d$ with $d\ne0$. The cyclic groups used below have all their prime factors greater than $k$ once the parameters are large. For a nonempty set $D$ in a finite abelian group $G$, write $\delta_D=|D|/|G|$ and $\mu_D=1_D/\delta_D$. Use uniform probability on $G$, with
$$
 \widehat f(\gamma)=\mathbb E_x f(x)\overline{\gamma(x)},\qquad
 (f\circ f)(h)=\mathbb E_x f(x+h)\overline{f(x)} .
$$
Put $J_j(D)=\sum_{\gamma\ne 0}|\widehat{\mu_D}(\gamma)|^j$, where $0$ denotes the trivial character. Thus
$$
 J_2(D)=\delta_D^{-1}-1,\qquad J_4(D)=\|\mu_D-1\|_{U^2}^4
        =\|\mu_D\circ\mu_D-1\|_2^2.
$$
In particular $J_4(D)=o(1)$ is equivalent to normalized additive energy $\|\mu_D\circ\mu_D\|_2^2=1+o(1)$.

**Theorem.** Let $B\subseteq\mathbb Z/P$ range over any sequence of nonempty $k$-term-progression-free sets with $P$ prime and $\beta=|B|/P\to0$. Write $L=\log(1/\beta)$ and $m=\lceil\log_2 k\rceil$. There are squarefree odd integers $N=PQ$, with $\gcd(P,Q)=1$, and $k$-term-progression-free sets $A\subseteq\mathbb Z/N$ of density $\alpha$, such that
$$
 \begin{aligned}
  L\ \le\ \log(1/\alpha)&\ \le\ L+O_k(L^{1/m}),\\
  \log Q&=\max\{L/2,\ 2L-\log P\}+O_k(L^{1/m}),\\
  J_4(A)&=o(1).
 \end{aligned}
$$
Under $\mathbb Z/N\simeq\mathbb Z/Q\times\mathbb Z/P$, each occupied fibre of $A$ is an affine image of $B$. The constants in the two error bounds may depend on $k$. If $L=o(\log P)$, the construction has $\log N/\log P\to1$ and $\log(1/\alpha)/L\to1$.

## Fourth moments of affine fibres

Let $H$ be a finite abelian group of odd order $Q$, $E\subseteq H$ nonempty of size $e$, and $B\subseteq\mathbb Z/P$ nonempty for an odd prime $P$. For each $x\in E$, choose $t_x$ uniformly in $(\mathbb Z/P)^\times$ and $b_x$ uniformly in $\mathbb Z/P$, independently over all choices. Define
$$
 A=\{(x,t_xy+b_x):x\in E,\ y\in B\},\qquad \alpha=e\beta/Q.
$$
Suppose $E$ and $B$ are $k$-term-progression-free, and every nonzero element of $H$ has order at least $k$. A $k$-term progression in $A$ with nonzero projected step would project to $k$ distinct elements of $E$ in progression. With zero projected step it lies in a single affine image of $B$, which excludes a nonzero inner step. One can also take a three-term-progression-free outer set for every $k\ge3$ by considering the first three projected terms.

The exact expectation is
$$
 \mathbb E J_4(A)
 =J_4(E)+\frac{Q}{e^3}J_4(B)
       +\frac{2Q(e-1)}{e^3(P-1)}J_2(B)^2.                       \tag{1}
$$
To prove it, write $\eta(z)=\exp(2\pi i\eta z/P)$ on $\mathbb Z/P$ and take an arbitrary character $\xi$ on $H$. Direct expansion gives
$$
 \widehat{\mu_A}(\xi,\eta)
 =e^{-1}\sum_{x\in E}\overline{\xi(x)}\,\overline{\eta(b_x)}
                      \widehat{\mu_B}(t_x\eta).
$$
When $\eta=0$ this coefficient is $\widehat{\mu_E}(\xi)$. When $\eta\ne0$ the summands before division by $e$ are independent complex random variables $Z_x$ with $\mathbb E Z_x=\mathbb E Z_x^2=0$. The latter identity uses $P$ odd. Their absolute second and fourth moments are $m_j=J_j(B)/(P-1)$, for $j=2,4$, because multiplication by $t_x$ makes $t_x\eta$ uniform over the nonzero frequencies. Expanding $\mathbb E|\sum_x Z_x|^4$ leaves $e m_4+2e(e-1)m_2^2$. Sum over all $Q(P-1)$ choices of $(\xi,\eta)$ with $\eta\ne0$ to obtain (1). Hence some choice of the fibres attains at most its right side.

These two extra costs are intrinsic to this model up to a factor three. For every choice of slopes and translations,
$$
 J_4(A)-J_4(E)\ \ge\
 \max\!\left\{\frac{Q}{e^3}J_4(B),\
              \frac{Q}{e^2(P-1)}J_2(B)^2\right\}.               \tag{2}
$$
Indeed for each fixed $\eta\ne0$, Parseval in $\xi$ followed by Cauchy–Schwarz bounds its fourth-power sum below by
$$
 \frac{Q}{e^4}\left(\sum_{x\in E}|\widehat{\mu_B}(t_x\eta)|^2\right)^2.
$$
Keeping individual fourth powers and summing over $\eta$ gives the first lower bound. Applying Cauchy–Schwarz in $\eta$ gives the second.

## A dense progression-free outer set of prescribed size

Bennett and Bohman's Corollary 2.1, with their $k=3,d=2$, gives a three-term-progression-free $E_0\subseteq\mathbb Z/q$ on every sufficiently large prime modulus, with
$$
 e_0=|E_0|\asymp\sqrt{q\log q},\qquad J_4(E_0)=o(1)
 \quad(q\to\infty).
$$
Their result concerns the random greedy process at the specified time $i_{\max}$, with probability tending to one. Their definition of $i_{\max}$ in §4.1 is a constant times $q(\log q/D)^{1/2}$ for the three-uniform hypergraph, whose degree $D$ is of order $q$. At this time the size is $i_{\max}$ up to integer rounding. Their normalized measure $\nu_{E_0}$ is $\mu_{E_0}$ here. The required output is an existence statement at that one time. [Bennett and Bohman, *Random Structures & Algorithms* **49** (2016), 479–502](https://doi.org/10.1002/rsa.20667). [Authors' text, Corollary 2.1 and §4.1](https://arxiv.org/pdf/1308.3732v5).

We need outer sets with greater density at a specified scale. The Rankin–O’Bryant bound in $[1,\lfloor R/3\rfloor]$ gives a $k$-term-progression-free $B_0$ of density at least $\exp(-C_k(\log R)^{1/m})$ when embedded in any sufficiently large prime modulus $R$. Every modular progression among these representatives has all its successive second differences equal to zero in the integers, since their absolute values are less than $R$. For $k=3$, Behrend's original construction suffices. [O’Bryant, Corollary 1](https://arxiv.org/pdf/0811.3057). [Behrend, *Proceedings of the National Academy of Sciences* **32** (1946), 331–332](https://doi.org/10.1073/pnas.32.12.331).

For any real $T\to\infty$ and any prescribed prime $P$, choose a prime $q\asymp\exp(4(C_k+1)(\log T)^{1/m})$ different from $P$. Next choose a prime $R\in[T/q,8T/q]$ different from $P,q$. Bertrand's postulate in consecutive dyadic intervals gives these choices. For sufficiently large $T$ we have $R<T$ and $\log R\sim\log T$. Take $B_0$ as above, of density $\beta_0\ge\exp(-C_k(\log R)^{1/m})$. Apply (1) with $E_0$ as outer set and $B_0$ as inner set. Since every Fourier coefficient of $\mu_{B_0}$ has modulus at most one, $J_4(B_0)\le J_2(B_0)\le\beta_0^{-1}$. The two additional terms are respectively
$$
 O\!\left(\frac{\beta_0^{-1}}{\sqrt q(\log q)^{3/2}}\right)=o(1),
 \qquad
 O\!\left(\frac{1}{R\beta_0^2\log q}\right)=o(1).
$$
The primes $q,R$ both tend to infinity, so all nonzero elements of their product group eventually have order at least $k$. We have obtained a $k$-term-progression-free set $E$ in the cyclic group of squarefree order $Q=Rq$ coprime to $P$. Its density $\theta$ and its energy satisfy
$$
  T\le Q\le 8T,\qquad
  \theta=\beta_0 e_0/q\ \ge\exp(-C_1(\log T)^{1/m}),\qquad
  J_4(E)=o(1).                                                   \tag{3}
$$
Here $C_1$ depends only on $k$. All estimates are uniform in the excluded prime $P$.

## Proof of the theorem

Set
$$
 U=\max\{\beta^{-1/2},\,1/(P\beta^2)\},
 \qquad T=U\exp(KL^{1/m})
$$
with a constant $K=K(k)$ chosen below. Since $1/P\le\beta<1$, one has $L/2\le\log U\le L$. In particular, for each fixed $K$ and all sufficiently large $L$, $\log T\le 2L$. Take $E,Q$ from (3), with $C_1$ independent of $K$. Thus $\theta\ge\exp(-2^{1/m} C_1 L^{1/m})$ and $Q\ge U\exp(KL^{1/m})$. Apply (1) to $E$ and the given $B$. With $e=Q\theta$, the two extra terms are at most
$$
 \frac{\beta^{-1}}{Q^2\theta^3},\qquad
 \frac{2\beta^{-2}}{(P-1)Q\theta^2}.
$$
The definition of $U$ gives $\beta^{-1}/U^2\le1$ and $\beta^{-2}/(PU)\le1$. Choosing $K>4\cdot2^{1/m} C_1+1$ makes both bounds $o(1)$, uniformly over all such inputs. Choose a realization with fourth mass at most its expectation. Its density is $\alpha=\beta\theta$ and its group order is $N=PQ$. Formula (3), the progressions argument and the distinctness of $P,R,q$ give all the conclusions. $\square$

For comparison, applying (1) only once with the published prime outer set already suffices for $\beta=P^{-o(1)}$. One may take $q\asymp\beta^{-2}/L^2$, giving output density $\asymp\beta^2 L^{3/2}$. More generally, $q\asymp\beta^{-2}\omega(L)/L^3$ with $\omega(L)\to\infty$ and $\log\omega(L)=o(\log L)$ gives density $\asymp\beta^2L^2/\sqrt{\omega(L)}$, with additional fourth mass $O(\omega(L)^{-1/2}+(P\beta^2 L)^{-1})$. Estimates (1)–(2) also allow the actual $J_4(B)$ to replace its universal upper bound in choosing $q$.

## The interval consequence and its scope

Let $B'\subseteq[n]$ avoid nontrivial $k$-term progressions and choose a prime $2n<P<4n$ for $n$ large. Each congruence $a_j+a_{j+2}=2a_{j+1}\pmod P$ for representatives in $[n]$ is then an integer equality, so a modular progression in its image would be an integer progression. Its new density differs from $|B'|/n$ by a bounded factor. For an extremizer $|B'|=r_k(n)$, the Rankin–O’Bryant bound gives $\log(P/|B'|)=O_k((\log n)^{1/m})$. The fixed-$k$ density theorem gives $r_k(n)/n\to0$. The theorem therefore produces a cyclic progression-free sequence with $J_4(A)=o(1)$ satisfying
$$
 \frac{\log N}{\log n}\longrightarrow1,\qquad
 \frac{\log(N/|A|)}{\log(n/r_k(n))}\longrightarrow1 .
$$
This transfers a stretched-exponential profile along the resulting sequence, including the leading coefficient in its logarithmic density whenever such a profile is given. A precise asymptotic for $r_k(n)$ itself is not required. The output group here is composite. [Szemerédi, *On sets of integers containing no $k$ elements in arithmetic progression* (1975)](https://doi.org/10.4064/aa-27-1-199-245).

For $k=3$, the normalized progression count in $A$ is exactly $1/(N\alpha^2)$, while its normalized additive energy tends to one. Qualitative $U^2$ uniformity by itself therefore leaves room for the full extremal logarithmic-density profile. Relative Szemerédi theorems prove counting results under hypotheses on a sparse majorant, such as the linear forms condition. Equations (1)–(3) establish a fourth-moment estimate for the indicator of the constructed set. They do not give those additional estimates or a rate for $J_4(E_0)\to0$ relative to the input density. [Conlon, Fox and Zhao, *A relative Szemerédi theorem*, Theorem 2.4](https://arxiv.org/abs/1305.5440).

Shao proves a normalized three-term counting result for sparse sets with small higher Gowers norms and discusses the separate existence question. The progression-avoidance used here comes from the affine fibres and their outer set. [Shao, §4](https://arxiv.org/html/2611.29676v1#S4)
