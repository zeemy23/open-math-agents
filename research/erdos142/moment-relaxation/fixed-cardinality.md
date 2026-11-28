# The degree-four barrier persists at an exact cardinality

For all sufficiently large primes $n$, the degree-four Boolean moment system for avoiding three-term progressions on $\mathbb F_n$ is feasible with *every* admissible multiple of the exact identity
$$
 \sum_i X_i=D,\qquad D=\lfloor n/10000\rfloor .
$$
This is a pseudoexpectation statement. It excludes a degree-four proof of the true density decay using this system. The degree-four moments on an interval of length $N$ can be made feasible at an exact density bounded away from zero by putting a prime-sized cyclic instance on a subinterval and setting all remaining variables to zero. This construction can also prescribe $D=\lfloor N/20000\rfloor$ for every sufficiently large $N$, as detailed below.

The pair notation, formal counts $P,R$ and their Gram matrices are as in [the unrestricted degree-four proof](degree-four.md). Put $p=10^{-4}$, and write
$$
 a=D/n,\quad b=a(D-1)/(n-1),\quad c=b(D-2)/(n-5),\quad
 w=2c^2/(a-b),\quad e=((D-3)c-18w)/(n-12).
$$
Use moments $a,b$ on one and two points, $c$ on independent triples and zero on all sets containing a progression. Start the moment of an independent four-set $S$ at $e+w(2P(S)+R(S))$. The cardinality identities $\sum_i y_{T\cup\{i\}}=D y_T$ hold for $|T|\le2$; a pair has three forbidden completions. They hold trivially when $T$ is a dependent triple. We next correct every remaining identity.

## The residual on each triple

For an independent triple $T$, subtract the sum of the provisional moments on independent four-sets containing $T$ from $(D-3)c$, calling the result $r_T$. Ordinarily $T$ has nine distinct forbidden completions: the three possible completions of each of its three pairs. If all are distinct there are $n-12$ independent extensions. Also, on fixing $T$, each of the three formal parallelogram or twelve ratio equations uniquely determines the fourth position. If each of the resulting positions is distinct from $T$ and gives an independent four-set, the weighted total over the extensions is $2\cdot3+12=18$, even when two different formal relations give the same fourth point. In the ordinary case $r_T=0$.

For any fixed pair $i,j$, at most $216$ points $k$ give nonzero $r_{\{i,j,k\}}$. A collision between two of the nine completions imposes two independent progression equations in $k$ and the proposed completion, with at most $\binom92=36$ possibilities. For one of the 15 formal four-point equations to hit one of the original triple, there are at most $15\cdot3$ possibilities; substitution gives at most one $k$ for each fixed $i\ne j$. Indeed if the coefficient of $k$ cancels, the remaining equation is a nonzero multiple of $i-j=0$. For a four-point relation to coincide with a forbidden completion there are at most $15\cdot9$ possibilities. A three-site progression equation and a four-site relation with nonzero coefficients are independent. As in the unrestricted proof, two independent equations have at most one pair of new coordinates once $i\ne j$ are fixed.

Extend $r$ by zero on dependent triples. For every affine-invariant function $f$ on triples use the norm
$$
 L(f)=\max_{\{i,j\}}\sum_{T\supset\{i,j\}}|f_T|.
$$
All pair sums in this display are identical by pair transitivity, hence $L(f)=3\|f\|_1/\binom n2$. A triple loses at most nine forbidden points and 18 weighted four-point occurrences from the ordinary counts. Therefore $L(r)\le216(9e+18w)$ for all sufficiently large $n$, when $e>0$.

## Filling independent four-sets

Let $W$ be the zero-one incidence matrix with rows indexed by independent triples and columns by independent four-sets. We solve $WW^\mathsf{T}g=r$ with
$$
 L(g)\le28L(r)/n .
$$
The correction to an independent four-set will be $(W^\mathsf T g)_S=\sum_{T\subset S,\ |T|=3}g_T$. Thus solving the system enforces exactly the required extension identities.

On all triples and four-sets let $H_0$ be the incidence Gram, and let $U$ be triple-to-pair incidence. Then $H_0=(n-6)I+UU^{\mathsf T}$, by counting the diagonal and the shared-pair entries. Restrict to independent triples by extending functions by zero on dependent triples and projecting back by $\Pi$. For an affine-invariant input, the signed sum $m(f)$ over triples through a fixed pair is independent of that pair. Thus $A=\Pi H_0\Pi$ acts on this space by
$$
 Af=(n-6)f+3m(f)\,\mathbf1.
$$
Here $\mathbf1$ is the indicator of independent triples. Each pair belongs to $n-5$ independent triples, so $m(\mathbf1)=n-5$ and
$$
 A^{-1}f=\frac1{n-6}\left(f-\frac{3m(f)}{4n-21}\mathbf1\right).
$$
Because $|m(f)|\le L(f)$, this gives $\|A^{-1}\|_{L\to L}\le 2/(n-6)$.

Deleting the forbidden four-set columns gives $H=WW^{\mathsf T}=A-K$. An independent triple belongs to at most nine forbidden four-sets, and each removed column involves at most four triples. Thus $K$ is symmetric, nonnegative entrywise, and has column sums at most 36. It preserves affine invariance. The identity between $L$ and a multiple of the global $\ell^1$ norm gives $\|K\|_{L\to L}\le36$. For $n\ge150$, $\|A^{-1}K\|\le1/2$. A Neumann series gives $\|H^{-1}\|_{L\to L}\le4/(n-6)\le28/n$. Taking $g=H^{-1}r$ solves the equations for every independent triple.

Write $\gamma_S=(W^\mathsf T g)_S$ on the independent four-sets and zero on the others. For a fixed pair $\{a,b\}$, summing $|\gamma_{\{a,b,i,j\}}|$ over all disjoint pairs $\{i,j\}$ costs at most $2n L(g)$. The terms $g_{abi},g_{abj}$ together cost at most $n L(g)$; the terms $g_{aij}$ cost at most $nL(g)/2$, as do the terms $g_{bij}$. Thus the absolute row sum of the correction on the pair moment matrix is at most $56L(r)$.

## Positivity after imposing the identities

Every quadratic polynomial, modulo the exact cardinality identity and the Boolean rules, can be represented by a constant, singleton coefficients $f_i$ with $\sum_i f_i=0$, and unordered pair coefficients $h_{ij}$ with $\sum_{j\ne i}h_{ij}=0$ for each $i$. Indeed the vertex stars span the orthogonal complement of these pair arrays, and each star monomial sum equals $(D-1)X_i$ modulo the cardinality identity. The singleton sum equals $D$. All multiples of these linear relations needed to evaluate a square have zero expectation by the extension equations just proved. It suffices to test the quadratic form on this representation. The constant decouples, since both coefficient arrays have sum zero.

The singleton quadratic form is $(a-b)\sum_i f_i^2$. Its cross block against pairs, evaluated on $f,h$, is $-c\langle f,(M+E)h\rangle$, where $M,E$ are respectively the point-versus-pair incidence matrices for the midpoint and the two extrapolants of a pair. The constant background vanishes, as do the two endpoint terms by the star equations. Define a provisional pair matrix
$$
 B_{S,T}=e+(c-e)|S\cap T|-e\,c(S,T)+w(2P_{S,T}+R_{S,T})
$$
using the pair counts of the unrestricted proof. On star-balanced $h$ only the last term contributes, because the crossing matrix is the sum of endpoint-incidence times completion-incidence and its transpose. The last term is a Gram and dominates $w(\|Mh\|^2+\|Eh\|^2)$. This follows from the midpoint, extrapolant, weighted-mean and signed-difference feature decomposition in the unrestricted proof. Since $w=2c^2/(a-b)$, completing the square with the singleton block proves positivity before the residual pair correction.

The residual on the pair block has diagonal $b-2c+e-8w$. Before the extension correction $\gamma$, the same 36 shared and 312 disjoint positions per row account for all its off-diagonal terms. A shared exception has magnitude at most $c+2e+10w$, and a disjoint exception at most $3e+18w$. For sufficiently large primes,
$$
 b\ge 0.9p^2,\quad c\le2p^3,\quad 0<e\le2p^4,\quad w\le10p^5,\quad
 L(r)\le4000p^4,
$$
by the parameter limits. The diagonal exceeds $0.8p^2$, and the full off-diagonal row sum, including $\gamma$, is bounded by
$$
 36(3p^3)+312(7p^4)+56(4000p^4)<0.014p^2 .
$$
Thus the final residual pair matrix is positive definite, which proves the assertion.

## Edge inequalities and intervals

For a progression edge $E_0$, the exact-cardinality localizer for $g=2-\sum_{k\in E_0}X_k$ is also positive on affine squares. Represent the affine input using a constant and zero-sum singletons $f$. Its constant entry is $2-3a$, and the cross term before polarization is $-(a-b)\sum_{k\in E_0}f_k$. For a fixed $k$ the cubic term is
$$
 \mathcal L[X_k(\textstyle\sum_i f_iX_i)^2]
 =(b-c)\|f\|^2+(a-3b+2c) f_k^2-c f^\mathsf{T}G_k f,
$$
where $G_k$ is the progression link graph at $k$, with maximum degree three and zero row on $k$. Summing over the three edge points gives an upper bound $(a+8c)\|f\|^2$ for sufficiently large $n$, since $a-3b+2c>0$. The singleton part of the $g$ localizer is at least $(a-2b-8c)\|f\|^2$. Its Schur loss is at most $3(a-b)^2\|f\|^2/(2-3a)$, leaving a positive margin. Nonnegative four-site pattern probabilities also hold for large $n$: $|\gamma_S|\le4L(g)=O(p^4/n)$, so all independent four-site moments lie between two positive constants times $p^4$, and the inclusion–exclusion argument applies as in the unrestricted proof.

For all large $N$, choose a prime $N/2<n\le N$ and put its pseudo-instance on the first $n$ interval sites. Set all other variables identically zero. Each integer progression wholly within the supported segment maps to a nonconstant cyclic progression; all other edge monomials contain a zero. For exiting edges the linear edge localizer reduces to a sum of one or two localizers $1-X_i$ and possibly a nonnegative constant. Hence a fixed-density witness on the prime segment gives one on the full interval with the same total size. To prescribe $D=\lfloor N/20000\rfloor$, repeat the prime proof using $\delta=D/n$ instead of the fixed target $p$. For large $N$, $\delta$ stays in a compact subinterval of $(0,10^{-4}]$, for example $[1/25000,1/10000]$. All bounds in the proof, stated with $p=\delta$, hold uniformly there: $b/\delta^2,c/\delta^3,e/\delta^4$ tend uniformly to 1, and $w/\delta^5$ to $2/(1-\delta)$, by the displayed rational formulas. This gives exact-cardinality feasible moments for every sufficiently large interval at the stated $D$.

The finite checker [fixed_cardinality.py](fixed_cardinality.py) solves the independent triple extension equations using exact fractions after quotienting by affine triple shapes. It verifies the pair-row diagonal dominance using actual final four-set moments. The ordinary degree-four maximization result requires none of these extra cardinality arguments.
