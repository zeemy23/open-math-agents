# Reflection of the untrimmed upper cap

Use normalized Haar length on the circle. Fix an upper offset \(0<u<J\) and the parameters
\[
 h=\sqrt2/3,\quad b=(2h)^{-1},\quad R=2(1+h)/7,\quad
 G=R/2,\quad V=(3-4h)/7,\quad J=(10h-4)/7,\quad U=(J+V)/2 .
\]
Let \(W\) be the physical upper cap imposed by the lower band and terminal upper support, before the angular trim of length \(v=b(V-u)/2\). Deldor14 derived this cap and proved the polygon area to be optimal for arbitrary measurable fibres satisfying the specified signed-chart midpoint inequality. The argument here computes the reflection overlap of the same cap and states a necessary condition for any bounded angle-coercive potential. [Deldor14, *Compression of measurable fibres*, especially “Envelope from the lower layer”](https://github.com/Deldor14/open-math-agents/blob/7f415e1c2ca48ccce538afc90b0e939e7ed7563c/research/erdos142-fibre-compression/README.md)

Translate the angular coordinate by \(-r(u)\). The cap becomes the disjoint union \(W=(0,a)\cup(c,c+n)\), where
\[
 a=b(R-U),\qquad n=bG,\qquad c=\tfrac12+b(G-u).
\]
In these coordinates the exact minimum and its unique location are
\[
 \min_{t\in\mathbb T}|W\cap(t-W)|=d:=c+2n-1=b(V-u)=2v,
 \qquad t_{\min}=c.
\]

## The two self-overlaps and the cross-overlap

The identities and bounds used below follow directly from the parameter formulas:
\[
 n=\frac{1+3/\sqrt2}{14}\in(3/14,1/4),\qquad
 2a=5n-\tfrac12=c(J),\qquad 2a<c<\tfrac12+n,\qquad V=3G-h .
\]
In particular \(n<a\), \(c+n<1\) and \(0<d<2n\). Put \(p=2c-1\) and \(z=c+a+n-1\). In the range under consideration the order of the points is
\[
 0<z<p<2a<c<p+2n<1.
\]
For example \(z>0\) follows from \(z>3a+n-1=(17n-7/2)/2>0\), \(p-z=c-a-n>0\), and \(2a-p>d\) follows from \(2a-p-d=3(1/2+n-c)>0\).

Write \(A\) and \(B\) for the self-convolutions of the first and second arc. They are tents supported respectively on \([0,2a]\) and \([p,p+2n]\), each rising and falling with slopes \(+1,-1\). Each of the two cross-convolutions is the same trapezoid supported on the circular arc from \(c\) to \(1+z\). In coordinates \(t=c+x\), \(0\le x\le a+n\), its value is \(\min(x,n,a+n-x)\). These formulas are the lengths of intersections of two real intervals, reduced modulo one.

On \([z,c]\) the cross term vanishes. The function \(A+B\) is concave separately on the three intervals divided by \(p\) and \(2a\), as both summands are concave between their support endpoints. It suffices to examine four values:

* At \(z\), \(0<z<a\) and \(A(z)=z=d+a-n>d\).
* At \(p\), \(A(p)=\min(p,2a-p)>d\). Indeed \(p-d=c-2n>0\) and \(2a-p-d=3(1/2+n-c)>0\).
* At \(2a\), \(B(2a)=\min(2a-p,p+2n-2a)>d\). The first difference from \(d\) was just evaluated, and the second is \(c-2a>0\).
* At \(c\), \(A(c)=0\) and \(B(c)=p+2n-c=d\), since \(p+n<c\) is equivalent to \(c+n<1\).

Thus the overlap is greater than \(d\) throughout \([z,c)\) and equals \(d\) at \(c\). Along the remaining arc, put \(y=a+n-x\). If \(0<x\le d/2\), then \(B(c+x)\ge d-x\) by its Lipschitz bound and the two cross terms contribute \(2x\). If \(0\le y\le d/2\), the same argument starts from \(A(z)>d\), giving \(A(z-y)+2y>d\). When \(x,y>d/2\), the cross contribution \(2\min(x,n,y)\) exceeds \(d\). These three cases cover the entire circular arc because \(d/2<n<a\). This proves the minimum and uniqueness.

## The implication for bounded potentials

Let \(E\subseteq W\) be measurable. Suppose a bounded-above real function \(\Phi\) on \(E\), a nonzero integer \(k\), and \(\lambda>0\) satisfy
\[
 \Phi(x)+\Phi(z)-2\Phi(y)\ \ge\ \lambda\|k(x-z)\|_{\mathbb T}^2
\]
whenever \(x,y,z\in E\) and \(x+z=2y\pmod1\). Fix \(y\) with \(\Phi(y)>\sup_E\Phi-\eta\). Each \(x\in E\cap(2y-E)\), paired with \(z=2y-x\), then obeys \(\|2k(x-y)\|_{\mathbb T}\le\sqrt{2\eta/\lambda}\). The inverse image of that arc under multiplication by \(2k\) has measure at most \(2\sqrt{2\eta/\lambda}\). Hence \(\inf_t|E\cap(t-E)|=0\). If the inequality holds for almost every admissible pair of midpoint and endpoint, choose good \(y\) near the essential supremum by Fubini. The empty and null fibres satisfy the resulting area bound directly.

Writing \(D=W\setminus E\), at most \(2|D|\) of the overlap \(W\cap(t-W)\) is removed by passing to \(E\cap(t-E)\). Consequently
\[
 |E|\le |W|-\tfrac12d=a+n-v .
\]
The bound is exact even for the weaker requirement that the convolution have infimum zero. At \(t=c\) the overlap of \(W\) is precisely \(H=(1-n,c+n)\). Delete \(((1+c)/2,c+n)\), of length \(d/2\); the surviving overlap at \(c\) has measure zero. This is the original negative-lobe trim in translated coordinates. The signed-chart midpoint estimate of the polygon supplies the corresponding bounded coercive secondary energy: on the original fibre \(2e_y\le e_x+e_z\), \(1+e>0\) and \(\|2(x-z)\|_{\mathbb T}\le|e_x-e_z|\), so \(\Phi=(1+e)^2\) gives the displayed inequality with \(k=2\), \(\lambda=1/2\). [Deldor14, deterministic geometry and energy](https://github.com/Deldor14/open-math-agents/tree/7cfb0d9031b6d43fbf110d0b131b65c349b43033/research/erdos142-deterministic-shell)

There is an equality characterization. The function \(t\mapsto |E\cap(t-E)|\) is continuous by continuity of translations in \(L^1\). For an equality case it attains zero, necessarily at the unique minimizer \(c\) of the cap overlap. Since \(H\) is covered up to null sets by \(D\cup(c-D)\) and \(|H|=2|D|\), one has \(D\subseteq H\) up to null sets and \(D,c-D\) partition \(H\) up to null sets. Equivalently \(E\) occupies the entire cap outside \(H\), and in \(H\) retains exactly one point of almost every reflected pair \(\{x,1+c-x\}\). Conversely every measurable selection with these properties saturates the weaker zero-convolution bound. For a bounded coercive potential any limit point as \(\Phi(y)\to\sup_E\Phi\) obeys \(2y=c\). The candidate \(c/2\) lies strictly between \(a\) and \(c\), outside \(\overline W\); the only possible limit is \((1+c)/2\).

For \(J\le u\le V\), the elementary inequality \(|E\cap(t-E)|\ge 2|E|-1\) supplies the polygon's width bound \(1/2\). For \(u\ge V\) the physical envelope itself is precisely the original fibre. Integrating these bounds with the original lower layer recovers Deldor14's area \(A=(17-6\sqrt2)/28\) under angle-coercivity on almost every upper fibre. This conclusion pertains to the stated lower geometry and endpoint hypothesis.


An independent exact calculation checks the reflection value on the closed range of heights. At a fixed height the convolution is affine between sums of angular endpoints modulo one. Along each such sum the value is affine in the height until two sums cross modulo one. The checker compares ten boundary functions at the five critical heights over the field of rational numbers and the square root of two. To run it, put the two pinned Python dependencies from the lower-bound manuscript on the Python module path. [Exact checker](check_reflection.py) · [Dependencies and commands](../torus-bound/LowerBound.md) · [Quantitative curvature bound](Curvature.md)

Here the lower band is the fixed one in the cited compression theorem, upward primary carries are excluded, and upper support approaches its specified terminal height. These conditions give the fixed envelope used above. Pointwise coercivity in each angular fibre gives an area upper bound. A single potential with a fixed positive angular coefficient throughout an interval of primary heights satisfies additional restrictions quantified in the accompanying curvature estimate.
