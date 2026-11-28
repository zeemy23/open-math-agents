# A constant-density barrier for the degree-four moment relaxation of progression avoidance

Let $n\ge7$ be prime and $G=\mathbb F_n$. Write $X_i$ for Boolean occupation variables. The standard degree-four (level-two) moment upper bound on the largest progression-free set maximizes $\sum_i\mathcal L(X_i)$ subject to $\mathcal L(1)=1$, the Boolean relations, $\mathcal L(f^2)\ge0$ for every polynomial $f$ of degree at most two, and zero on every monomial of degree at most four that contains a nonconstant three-term arithmetic progression. Equivalently the matrix $(\mathcal L(X_{S\cup T}))_{|S|,|T|\le2}$ is positive semidefinite after reducing squares. The relaxation permits dense, unrestricted coefficients in every $f$.

**Proposition.** This upper-bound relaxation has value at least $n/1000$. Restricting the same moments to any integer interval $[N]$ gives a feasible point of objective $N/1000$. This includes the linear edge inequalities $2-\sum_{i\in E}X_i\ge0$ localized against every square of degree-one polynomials. In particular this relaxation cannot certify the qualitative Roth bound $r_3(N)=o(N)$.

The result concerns this maximization relaxation. Adding a prescribed-cardinality polynomial identity and all its admissible multiples changes the SDP; the moments below have positive variance for the total occupancy. A separate incidence argument gives feasible moments at exact cardinality $\lfloor N/20000\rfloor$ on every sufficiently large interval. [Fixed-cardinality proof](fixed-cardinality.md). These arguments supply no higher-level barrier and no improved upper bound for the actual progression-free maximum. Related prior work by Sjöland studied fixed-density semidefinite bounds for progression counts in prime cyclic groups. Its Corollary 2.4 gives a linear-density barrier for a specified degree-three certificate. [Sjöland, Theorem 2.3 and Corollary 2.4](https://arxiv.org/abs/1408.1063) · [Roth upper bounds and the interval extremum](https://arxiv.org/abs/2302.05537)

## Prescribe the moments

Use $p=1/1000$, $w=2p^5/(1-p)$. Put $y_\varnothing=1$, $y_{\{i\}}=p$, $y_{\{i,j\}}=p^2$ for $i\ne j$. For three distinct points give a progression value zero and every other triple $p^3$. Four distinct points containing a progression have value zero. For an independent four-set put
$$
 y_S=p^4+w(2P(S)+R(S)).
$$
Here $P$ counts the three formal partitions into two pairs whose sums agree. In $R$, choose the two points assigned coefficients $2,-2$, and assign the other two $1,-1$. Count the zero linear equations modulo simultaneous reversal of all four signs. There are 12 formal choices. All equations are modulo $n$. The definition is invariant under the full affine group of the prime field.

## A positive Gram matrix before exceptional corrections

For a pair $S=\{a,b\}$, define
$$
 m_S=(a+b)/2,\quad E_S=\{2a-b,2b-a\},\quad
 W_S=\{(2a+b)/3,(a+2b)/3\},\quad D_S=\{\pm(a-b)\}.
$$
The three possible completions of $S$ to a progression are precisely $m_S$ and $E_S$. Write $D=2D'$ for equality of signed difference classes after dilation. Use mutually orthogonal unit-vector families $e_0,M_i,H_i,M'_i,W'_i,V_D$. Put
$$
 L_i=(M_i+H_i)/\sqrt2,\quad \sigma=\sqrt{p(1-p)},\quad
 u=p^{3/2}\sqrt{1-p},\quad v=p^{5/2}/\sqrt{1-p}.
$$
Take the following vectors:
$$
\begin{split}
 z_\varnothing={}&e_0,\qquad z_i=p e_0+\sigma L_i,\\
 z_S={}&p^2e_0+u\sum_{i\in S}L_i
 -\sqrt2\,v\big(M_{m_S}+\sum_{i\in E_S}H_i\big)\\
 &+\sqrt w\big(M'_{m_S}+\sum_{i\in W_S}W'_i+V_{D_S}+V_{2D_S}\big).
\end{split}
$$
Their Gram matrix $K$ is positive semidefinite. Every entry involving an index $\varnothing$ or singleton has the required moment. Indeed $\sigma u=p^2-p^3$ and $\sigma v=p^3$. For a pair $S,T$, let $c(S,T)$ count incidences of a point of either pair with one of the three completions of the other, in both orders. Direct expansion using $uv=p^4$ and $2v^2=w$ gives
$$
 K_{S,T}=p^4+u^2|S\cap T|-p^4c(S,T)+w\bigl(2P_{S,T}+R_{S,T}\bigr),
$$
where
$$
\begin{split}
 P_{S,T}&=[m_S=m_T]+[D_S=D_T],\\
 R_{S,T}&=|E_S\cap E_T|+|W_S\cap W_T|+[D_S=2D_T]+[2D_S=D_T].
\end{split}
$$
For disjoint pairs $S,T$, the two quantities are exactly the symmetric counts $P(S\cup T),R(S\cup T)$. For $P$, pairing the two endpoints of $S$ together gives the midpoint equality, and the other pairings express equality of the signed differences. For $R$, if both coefficients of magnitude 2 lie on one pair, the equation tests the two difference classes against the factor 2. Otherwise each pair contains one coefficient of magnitude 2 and one of magnitude 1. Opposite signs within a pair give equality of extrapolants in $E$, and equal signs within a pair give equality of weighted means in $W$. Each equation up to sign occurs once. Finally $c(S,T)$ counts the progression triples in the four-set: each triple contains exactly one of $S,T$ as a full pair, and for $n>3$ a progression triple has only one middle.

Thus the Gram has the correct disjoint-pair entry for every progression-free four-set, and also for a four-set containing exactly one progression and no $P$ or $R$ relation. The extra direction coordinates $V_D+V_{2D}$ are essential here. Their positive Gram realizes the off-diagonal ratio-two relation in both directions and simultaneously supplies the diagonal difference-class term needed by the parallelogram symmetry.

## Bound the residual using its row support

Let $F_{S,T}=y_{S\cup T}-K_{S,T}$ on the pair-by-pair block. Its diagonal is constant,
$$
 F_{S,S}=p^2-p^4-2u^2-8w>0.99p^2.
$$
For every fixed $S=\{a,b\}$ there are at most 36 shared-index exceptions and 312 disjoint-index exceptions off the diagonal.

For a shared index, view $(a,b,c,d)$ as a four-position list in which one cross-pair position repeats. A nonzero residual requires either a progression on the three distinct labels or at least one of the 3 parallelogram and 12 ratio relations among the four positions. Otherwise $c=0$ and the entry is $p^4+u^2=p^3$. For each of the two possible shared vertices there are at most three completions for a progression. Each four-position relation determines the remaining new vertex uniquely because it occurs once, with nonzero coefficient. This gives at most $2(3+3+12)=36$ exceptions. The relation-based upper count still applies with a repeated position: each term in $P_{S,T},R_{S,T}$ is one of the displayed formal relations. Here $c(S,T)\le2$, $P_{S,T}\le2$, $R_{S,T}\le6$, and consequently the magnitude of the residual is at most $2p^3$. For a dependent triple the base term $p^4+u^2$ is $p^3$; for an independent triple it cancels its prescribed third moment.

For disjoint pairs an exception requires one progression equation and a second independent equation, which is either another progression, a parallelogram, or a ratio relation. There are 12 formal progression equations on four distinct positions (choose three and mark their middle), at most 11 other progression choices, and $3+12$ possible four-position relations. Two different progression equations are independent over $\mathbb F_n$ since $n>3$. A four-position relation has all four coefficients nonzero, so is independent of any three-position progression equation. With distinct $a,b$ fixed, two independent affine-invariant homogeneous equations permit at most one ordered pair $c,d$. In fact if the coefficient matrix in $c,d$ is singular, an independent linear combination eliminates those variables and reduces to a nonzero multiple of $a-b=0$, a contradiction. Thus at most $12(11+3+12)=312$ choices occur; using ordered $c,d$ only enlarges this bound. The magnitude of each such residual is at most $3p^4+18w<4p^4$, since $c\le4,\ P\le3,\ R\le12$.

The off-diagonal absolute row sum is at most $72p^3+1248p^4<0.074p^2$. The real symmetric matrix $F$ is positive definite by diagonal dominance. Embedding $F$ in the pair block and adding it to $K$ proves that the entire moment matrix is positive semidefinite. Its affine invariance includes translation invariance, so translation averaging or Fourier diagonalization supplies no missing constraint at this degree.

To pass to the interval, choose a prime $n>\max(2N,7)$ and use the principal moment matrix indexed by its $N$ initial sites. Every integer progression is a progression of this prime field. Restriction preserves positivity and the objective is $pN$.

## Linear edge localizers and local probabilities

For an edge $E$, set $g=2-\sum_{i\in E}X_i$. In the basis $1,Z_i=(X_i-p)/\sigma$, the matrix $\mathcal L(gZ_iZ_j)$ (with $Z_\varnothing=1$) has top entry $2-3p$, top-to-index entries $-\sigma[i\in E]$, and index-diagonal entries $2-3p-(1-2p)[i\in E]$. For two distinct indices the off-diagonal entry is $p^2/(1-p)$ times the number of $k\in E\setminus\{i,j\}$ making an arithmetic progression with them. Each fixed $k$ has at most three possible neighbors $j$ for a given $i\ne k$; hence these entries have absolute row sum at most $9p^2/(1-p)$. At $p=1/1000$ all rows are strictly diagonally dominant. The constraints localized by $X_i,1-X_i$ against affine squares also follow from quadratic-square positivity and Boolean reduction.

The same moments also pass the density assumption $\sum_{i\in[N]}X_i\ge D$, localized by every affine square, whenever $D\le pN/2$ and $N\ge10000$. For $g=\sum X_i-D$, the same centered basis gives top entry $pN-D\ge pN/2$, constant-to-index entries $\sigma$, index diagonals $pN-D+1-2p$, and off-diagonals $-kp^2/(1-p)$ for $0\le k\le3$, the number of available completions of the index pair within the interval. Gershgorin gives a lower bound $pN/3$ on the singleton block. Eliminating the constant coordinate subtracts a rank-one matrix of operator norm at most $N\sigma^2/(pN/2)<2$, establishing positivity. Thus the degree-four system with the natural density *inequality* remains feasible even at the constant lower density $1/2000$.

All bit patterns on at most four coordinates have nonnegative inclusion–exclusion probabilities. For a specified set of ones of size $k\le3$, an AP already among these ones gives zero for all extensions. Otherwise its base moment is $p^k$, and any strict extension on a given set of at most four sites has moment at most $2p^{k+1}$, using $p^4+18w<2p^4$ and $0<p<1$. Subtracting at most seven negative terms for $k\ge1$, or eight for $k=0$, leaves a positive result. Four specified ones have nonnegative assigned moment directly. Thus adding these local event probabilities keeps the same feasible point.

## Independent small checks

[cyclic_gram.py](cyclic_gram.py) computes all moments and Gram residuals in the row $\{0,1\}$ using rational arithmetic, with the four-point target evaluated from the permutation-symmetric equations. Field affine symmetry proves all rows equivalent. On primes $7,11,17,29,43,97$ it verified diagonal dominance. From $17$ onward among these primes, nonzero entries in this row occurred at ten shared-index and 42 disjoint-index positions, below the uniform row-count bounds proved above. [dense_audit.py](dense_audit.py) independently builds every entry from the defining moments. Fraction-free elimination proves that all leading principal minors are strictly positive at moduli 7 and 11 (orders 29 and 67). An optional NumPy calculation tests larger primes. The uniform result follows from the written Gram and diagonal-dominance argument.
