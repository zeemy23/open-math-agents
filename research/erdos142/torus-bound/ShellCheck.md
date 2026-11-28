# Independent check of the weighted-shell extraction

I checked the transfer from block geometry to an integer progression-free set in the fixed-profile manuscript and in the proposed dyadic modification. The stated logarithmic powers follow from the respective block-energy inequalities. The dyadic modification also attains the endpoint power as a written argument, provided the extra convex term is included in the base energy with the scaling specified below. The original paper gives the random-direction and random-translate transfer. The weighted ellipsoid and plateau estimates belong to the subsequent research notes. [Elsholtz, Hunter, Proske and Sauermann, end of §3](https://arxiv.org/html/2406.12290v1#S3) · [Earlier weighted-shell proof](https://github.com/eilamc14/open-math-agents/blob/c25c5b3b2f04a269b2923db6640f142e3170409f/research/erdos142/WeightedTorusShell.md)

## Area and active fraction

The lower fibre has length $\min(1/2,1/2-b(R-s))$, so its area is $1/4-bR^2/2$. The original upper fibre has width $2b(R-u)-g-2v-(f-v)_+$, with $(f-v)_+=(b/2)(J-u)_+$ on $[0,R]$. Its integral is $bR^2-bG^2/2-bV^2/2-bJ^2/4$. Summing the two gives $A=(17-6\sqrt2)/28$. On $[0,V]$ the width is $1/2-(b/2)(J-u)_+$, so the area of the exceptional strip is $B=V/2-bJ^2/4$. Above $J$ up to $V$, a plateau of length $\ell$ restores $\ell/2$ area to the active set. The endpoint perturbations preserve these widths pointwise. [Earlier starting polygon and area](https://github.com/eilamc14/open-math-agents/blob/c25c5b3b2f04a269b2923db6640f142e3170409f/research/erdos142/WeightedTorusShell.md)

I obtained $A=0.30409709377719\ldots$, $B=0.07683958187589\ldots$, the previous power $0.12365946033640\ldots$, the one-plateau power $0.14716797110000\ldots$, and the endpoint $0.17067648186361\ldots$. The exact one-plateau polygon checker also returned the asserted area and passed 162 primary and 52 equal-height secondary checks. Those computations concern the explicit finite polygon.

## Trim, tails and the shell

Let $\vartheta$ denote the target active fraction and let $T_m$ be the trimmed single-block polygon. Sufficient inputs are

$$
|T_m|=A+O(1/m),\qquad
\Pr_{T_m}(w>0)=\vartheta+O(1/m),\qquad
\Pr_{T_m}(0<w<t)\le C t^\nu
$$

with fixed $C,\nu>0$ and large $m$. The law in this display is normalized area measure on $T_m$. For a fixed profile use $\nu=1$. A bump on an interval of length $\ell$ is at least $\ell/2$ times the distance to the nearer endpoint. Its contribution to the tail length is at most $\min(\ell,4t/\ell)$. The two complementary distance-to-strip intervals cost $O(t)$. For a fixed profile the constants may depend on the chosen intervals. Removing angular strips of width $c/m$ costs $O(1/m)$, uniformly in the slopes, because each fibre has at most two components. Removing the seam strip costs another $O(1/m)$. Thus $|T_m|^m\gg A^m$, and area bounds for tails before trimming are uniform probability bounds after dividing by $|T_m|\ge A/2$.

For the $m$ independent blocks, let $k$ count active blocks. Assign an active block $j=\lceil\log_2(1/w)\rceil$ and assign zero to an inactive one. Here $w\le1$. Then $2^{-j}\le w$, and the positive-label expectation is bounded by summing $C2^{-\nu h}$ over nonnegative integers $h$. Consequently $\mathbb E\sum j=O(m)$. Also $\operatorname{Var}(k)\le m/4$ and $\operatorname{Var}(\sum F)\ll mK^2$ if the single-block energy has range $O(K)$. Markov and Chebyshev bounds, each with failure probability below $1/6$, give a simultaneous event of probability at least one half on which

$$
k\ge\vartheta m-O(\sqrt m),\qquad \sum j\le C_1m,\qquad
\left|\sum F-\mathbb E\sum F\right|\le C_2K\sqrt m.
$$

For $0<z\le K\sqrt m$, partition the central interval into at most $1+2C_2K\sqrt m/z$ subintervals of width at most $z$. Taking only typical points in the most populated subinterval produces a measurable shell $S$ with $|S|\gg A^m z/(K\sqrt m)$. No density bound or continuity assumption on the scalar energy distribution is required.

## Forbidden differences and finite extraction

For a progression in $S$, the sum over coordinates of $\Delta F=F(x)+F(z')-2F(y)$ is at most $2z$. Suppose $\Delta F\ge c(Kd^2+q^2+Kw(s_x)^2q^2)$ blockwise for $d=|s_x-s_{z'}|$ and $q=\|2(t_x-t_{z'})\|$. Label the first endpoint and use nearest representatives for its doubled-secondary difference from the other endpoint. The primary axis weight is $\sqrt K$. Secondary axes have weight $\max(1,\sqrt K\,2^{-j})$ when active and weight 1 otherwise. Their weighted squared sum is at most $2z/c$. The determinant is at least $K^{(m+k)/2}2^{-\sum j}$. Projection of a Euclidean set to the quotient torus can only lower its measure. The $2m$-ball formula and $m!\ge(m/e)^m$ therefore bound the forbidden measure for these labels by $(Cz/m)^mK^{-(m+k)/2}2^{\sum j}$.

At most $2^m\binom{\lfloor C_1m\rfloor+m}{m}=\exp(O(m))$ assignments occur. The factors $2^{\sum j}$ and $K^{O(\sqrt m)}$ also cost $\exp(O(m))$ for $K=C_0m^2$, since $\sqrt m\log m=O(m)$. The union of all ellipsoids is therefore bounded by $(C_3z/m)^mK^{-(1+\vartheta)m/2}$. With $z=c_3mK^{(1+\vartheta)/2}N^{-1/m}$ and $c_3\le1/(2C_3)$, it has measure at most $2^{-m}/N$.

Multiplication by any nonzero integer and secondary doubling preserve Haar probability on the torus. A union bound over the $N-1$ positive endpoint differences gives a direction avoiding this fixed union. A uniform translation of this direction places each index in $S$ with probability $|S|$. Linearity of expectation supplies a translate hitting at least $N|S|$ indices. An integer progression would take its two endpoints to a forbidden difference. This uses no mutual independence between integer indices or between different direction multiples. [Original transfer argument](https://arxiv.org/html/2406.12290v1#S3)

After substitution the cardinality is at least a constant times $NA^m N^{-1/m}\sqrt m\,K^{(\vartheta-1)/2}=NA^m N^{-1/m}m^{\vartheta-1/2}$ up to a fixed factor. Put $a=\log(1/A)$ and take $m$ nearest to $\sqrt{\log N/a}$. Then $z/(K\sqrt m)\ll m^{\vartheta-1/2}e^{-am+O(1)}$, so this choice obeys the shell-width restriction. The exact rounding cost in $am+\log N/m$ is $a(m-\sqrt{\log N/a})^2/m=O(1/m)$. Converting $m^{\vartheta-1/2}$ gives $(\log N)^{\vartheta/2-1/4}$ times a positive fixed factor.

## Check of the proposed endpoint construction

Set $L_i=V-(V-J)2^{-i}$ and choose $n\asymp\log m$ with $V-L_n\le1/m$. Use $\delta=b(u-L_i)$ on each retained interval $(L_i,L_{i+1})$, where $0\le i<n$. Since $L_{i+1}=(L_i+V)/2$, this respects both pointwise envelope constraints. Its derivative is $b$ and $g+\delta$ is constant on the interval. Discard $(L_n,V)$ and collars of half-width $\gamma=1/[m(1+\log m)]$ around retained breakpoints, including $J$ and $V$. These horizontal deletions have area $O(2^{-n}+n\gamma)=O(1/m)$. They leave the active probability $\vartheta_*+O(1/m)$, where $\vartheta_*=1-B/A+(V-J)/(2A)$. The finitely many jumps need no assigned fibre on the removed lines.

For the dyadic lengths $\ell_i=(V-J)2^{-i-1}$, the tail sum $\sum_i\min(\ell_i,4t/\ell_i)$ is $O(\sqrt t)$ uniformly in $n$, on splitting at $\ell_i\asymp\sqrt t$. This gives $\nu=1/2$ uniformly and leaves the label argument unchanged. The glued quadratic bumps have uniformly bounded slopes. Adding $s^2$ makes their sum with the base weight convex because the derivative jumps upward at every adjacent pair of endpoints.

In the base energy add the term $H_m(s)=(C/\gamma)\sum_c |s-c|$, with $c$ the actual heights of the removed jump lines. Its range is $O(n/\gamma)=O(m\log^2 m)$. At an ordinary midpoint crossing a jump $c$, $\Delta|s-c|=2\min(c-s_x,s_{z'}-c)\ge2\gamma$ after ordering the endpoints. Hence $\Delta H_m\ge2C$, enough to pay the bounded secondary loss even if the endpoint separation is tiny. With no crossing the side slopes are uniformly bounded, so the usual trimmed transfer applies for $d\ll1/m$. For $d\gg1/m$, the $Ks^2$ term covers that loss. At a downward carry $\Delta s^2=d^2/2+2s_y+1/2$. The possible $O(m\log^2m)$ loss of the cusp can be absorbed by this fixed positive multiple of $K=C_0m^2$ for sufficiently large $m$. The cusp enters the base energy without multiplication by $K$. The full energy still has range $O(K)$ and a uniform lower bound of the required shape. In the nonordered perspective case an endpoint outside the middle plateau puts its boundary within $d/2$, so $w(s_y)\ll d$ uniformly. This verifies the additional energy conditions of the extraction.

The fixed-profile manuscript establishes every exponent strictly below the endpoint. Its constants can depend on the chosen fixed profile. Claiming the endpoint itself requires the separate uniform construction above. These lower bounds leave the asymptotic-equivalent and prize questions unresolved.
