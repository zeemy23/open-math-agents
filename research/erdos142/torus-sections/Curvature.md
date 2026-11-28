# An angular curvature bound for the early upper fibres

This result concerns the fixed geometric envelope in the signed torus construction. The constants and the reflection minimum are derived in the accompanying calculation. [Exact reflection profile](Reflection.md) Let $W_u$ be the union of the two allowed open angular arcs at height $0<u<J$. Write their lower endpoints in physical coordinates as $p(u)=r(u)$ and $n(u)=r(u)-1/2+g(u)$, respectively. Both arcs have fixed positive length. The speed of $p$ exceeds that of $n$ by $b>0$. The minimum of the reflection convolution $C_u(t)=\int 1_{W_u}(x)1_{W_u}(t-x)\,dx$ is $2v(u)$ and occurs uniquely at $t_0(u)=p(u)+n(u)$ on the circle. Of the two preimages of $t_0(u)$ under doubling, only $h(u)=(p(u)+n(u))/2$ is in $\overline{W_u}$ in the signed coordinates. On every compact subinterval of $(0,J)$ this preimage is uniformly separated from the other branch. At $t_0$ the overlap of the two open sets in the integral lies in the negative lobe, away from both lower edges. Closed intervals can also meet at the two lower endpoints, which make no contribution to the integral.

Fix a nonzero integer $M$. Choose an open interval $I$ compactly contained in $(0,J)$ on which $\|M(p(u)-n(u))\|_{\mathbb R/\mathbb Z}$ is bounded below by some $\eta>0$. Such intervals exist because $p-n=1/2-g$ is affine with nonzero slope. Let $E$ be Borel with slices $E_u\subset W_u$ and let $F:E\to[-1,1]$ be Borel. Assume the following for every angular torus progression whose primary coordinates in $I$ form an ordinary progression:
$$
 F(x)+F(z)-2F(y)\ge
 \kappa\|M(t_x-t_z)\|_{\mathbb R/\mathbb Z}^2-C|s_x-s_z|^2 ,
$$
where $C\ge0$ is fixed and $\kappa>0$. Write
$$
 D(u)=|W_u|-v(u)-|E_u|,\qquad \delta=\int_I D(u)\,du .
$$
Then $D(u)\ge0$ for all $u$, and for sufficiently small $\delta$ one has $\kappa=O_{I,M,C}(\delta^{2/3})$. In particular, with fixed $I,M,C$, a sequence losing only $O(1/m)$ of the optimal fibre area cannot sustain a uniform angular coefficient bounded below independently of $m$. This estimate is about a uniform coefficient throughout a full interval of heights and all its angular points. A weight supported on part of a fibre is a separate problem.

**One fibre.** For nonempty positive-measure $E_u$, put $m(u)=\operatorname{ess\,sup}_{t\in E_u}F(u,t)$. Choose points approaching that supremum in value while avoiding the null sets on which the essential upper bound could fail. For any such middle point $y$, almost every pair of admissible endpoints on this fibre has squared angular displacement at most $2(m(u)-F(y))/\kappa$ in the stated metric. As the right side tends to zero, the measure of endpoint choices tends to zero since $M\ne0$. Passing to a convergent subsequence of the middle angles gives $y_*$ in the closed envelope with $(1_{E_u}*1_{E_u})(2y_*)=0$. Here convolution on the circle is continuous, by translation continuity in $L^2$. Removing $d$ units of measure from $W_u$ decreases its convolution by at most $2d$ at any point. Hence
$$
2v(u)\le C_u(2y_*)\le 2v(u)+2D(u).
$$
For empty or null sections the asserted nonnegativity follows from the explicit widths.

For $u$ in a closed subinterval of $I$, and $D(u)$ sufficiently small, it follows that $|y_*-h(u)|\le K D(u)$ for a fixed $K$. Indeed $C_u(t)-2v(u)$ is a nonnegative piecewise-affine function of $(u,t)$ on a finite polyhedral partition with zero set exactly $t=t_0(u)$ modulo one. On a compact strip it bounds a positive constant times $\|t-t_0(u)\|$. One verification is to cut at the zero set and the half-turns, triangulate the resulting finitely many polygons, and compare the two affine functions at every vertex. Any vertex where the first vanishes has zero distance. The other doubling preimage is outside $\overline{W_u}$ with uniform clearance.

Let $H_*=W_u\cap(2y_*-W_u)$. The removed set $W_u\setminus E_u$ contains at least half of $H_*$ in measure, by the zero convolution at $2y_*$. Since $|H_*|\ge2v(u)$, at most $D(u)$ of the removed set lies outside $H_*$. The symmetric difference between $H_*$ and $W_u\cap(t_0(u)-W_u)$ has measure $O(D(u))$ by translating a union of two intervals. Thus in fixed one-sided neighborhoods of $p(u)$ and $n(u)$, chosen uniformly small on the compact subinterval, the measure absent from $E_u$ is $O(D(u))$.

**Two nearby fibres.** Fix a nonnegative smooth function $\phi$ compactly supported in $I$ with integral one, and extend $m$ by zero outside $I$ and on zero-measure sections. This is a bounded measurable function. For sufficiently small $e>0$, call $u$ good if
$$D(u-e)+D(u)+D(u+e)\le c e,$$
with a fixed small $c>0$, and restrict to the support of $\phi$. The complement has measure at most $3\delta/(ce)$. All three fibres of a good $u$ have small deficit and positive measure. The sum of the positive lower edge at $u-e$ and the negative lower edge at $u+e$ is exactly $2h(u)-be$.

Choose a near-supremum middle angle on the subsequence tending to $y_*$. To realize it as a midpoint, offsets measured into the two endpoint arcs must sum to $s=be+2(y-y_*)+2(y_*-h(u))$. Taking the subsequence sufficiently far and $c$ sufficiently small gives $3be/4<s<5be/4$. The first offset can range, for example, in $[be/4,be/2]$, leaving the second strictly positive and at most $be$. Both are within the one-sided neighborhoods for small $e$. The sets of offset choices spoiled by missing endpoint points have total length $O(D(u-e)+D(u+e))$. Choosing $c$ small leaves a positive-measure set of choices. Endpoint angles at which $F$ exceeds its fibre essential supremum remove only null sets. For all remaining pairs the angular distance in the metric is at least $\eta/2$ by continuity and the choice of $I$. The assumed midpoint inequality and passage to the near-supremum limit give
$$m(u-e)+m(u+e)-2m(u)\ge\kappa\eta^2/4-4Ce^2.$$

**Integration.** On the exceptional set the same second difference is at least $-4$. Its integral against $\phi$ is $O(e^2)$ over the full domain, by transferring both translations to $\phi$ and using $\|m\|_\infty\le1$. The good set has $\phi$-mass at least $1-O(\delta/e)$. Consequently $\kappa\ll e^2+\delta/e$ when that mass is at least $1/2$. For $\delta>0$ take $e=\delta^{1/3}$. If $\delta=0$, send $e$ to zero.


**Dependence on the angular multiplier.** The constant-coefficient conclusion can also be made uniform over nonzero integer $M$. Take a compact interval of positive length inside $(0,J)$ without excluding the exceptional angles, and take $\phi=1$ on a smaller interval $I'$. As the first endpoint offset $w$ varies in $(0,s)$, the angular difference is
$$
\theta_e(u)+2w-s,\qquad \theta_e(u)=p(u-e)-n(u+e).
$$
The slope of $\theta_e(u)$ is $b$. Fix sufficiently small $\gamma>0$ depending only on $b|I'|$. At least half of $I'$ satisfies $\|M\theta_e(u)\|\ge\gamma$. Indeed the phase spans an interval of length $T=|M|b|I'|\ge b|I'|$, where the excluded fraction is at most $2\gamma(T+2)/T$.

On these heights at least a fraction $\gamma/4$ of the offset interval has angular distance at least $\gamma/2$. When $|M|s\le2$, use the intersection with $|w-s/2|\le\gamma/(4|M|)$. Otherwise the phase crosses a real interval of length $2|M|s>4$, and whole periods cover at least half that length. The small-deficit condition leaves positive measure of valid endpoint pairs after both missing sets are removed. At the other good heights there are valid pairs and the second difference is bounded below by $-4Ce^2$. The test-function integral thus captures a fixed positive multiple of $\kappa$, uniformly in $M$. The normalization $\|F\|_\infty\le1$ and a fixed bound on $C$ remain essential.

For a measurable coefficient $0\le\kappa(u)\le1$ depending on the middle height, fix $M$ and assume the same potential also has a strictly positive equal-height angular bound on every positive-measure section under consideration. This additional coefficient may depend on the section and guarantees the same localization of its near-supremum points. Choose a compact interval $K$ avoiding the finitely many kernel heights, and take $\phi=1$ there with support inside a slightly larger interval that still avoids them. The proof of the fixed-$M$ estimate now bounds $\int_K\kappa(u)\,du$ by $O_{I,K,M,C}(\delta^{2/3})$. The exceptional centers contribute at most their measure to the missing integral.
