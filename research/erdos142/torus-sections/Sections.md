# How much volume can coupled torus blocks retain?

The signed planar block used for the interval lower bound has area $A=(17-6\sqrt2)/28$. A three-dimensional block would improve its leading exponential coefficient if its volume exceeded $A^{3/2}$. Two results restrict constructions based on the same type of midpoint inequality. These are bounds on torus constructions. The upper bound on the integer extremum remains open. [Lower-bound manuscript](../torus-bound/LowerBound.md) · [Torus construction of Elsholtz, Hunter, Proske and Sauermann](https://arxiv.org/abs/2406.12290)

## Intersections of planar blocks

Suppose a torus block $E$ has a bounded real energy $F$ such that for every progression $y-h,y,y+h$ in $E$,

$$F(y-h)+F(y+h)-2F(y)\ge\Psi(2h),$$

where $\Psi$ is measurable, nonnegative, and positive outside a finite subgroup. We use pointwise inequalities and Borel blocks so the assertion also applies on specified subtorus sections.

Every coset of a positive-dimensional connected subtorus contains at most half its Haar measure in $E$. In fact, if a section has density $\alpha>1/2$, then for each $y$ in it at least a fraction $2\alpha-1$ of directions $h$ have both endpoints in it. Choose $\eta>0$ so the measure of directions with $\Psi(2h)<\eta$ is less than $2\alpha-1$. This is possible because doubling preserves Haar measure and the zero set in that subtorus has measure zero. At a point $y$ within $\eta/3$ of the section supremum of $F$, at least one direction gives a gap of $\eta$. One of its endpoints would exceed the supremum. The finite-grid counterpart of the half-density conclusion appears in Pollak's Lemma 5.2. [Pollak's thesis](https://repository.tugraz.at/publications/kcc2w-qsc64)

Now take affine maps from the $d$-torus to the two-torus with integer linear parts. Suppose their combined rows have rank $d$, and that one restricts every image to a block satisfying the preceding hypotheses of area at most $A$, where $A\ge 1/4$. The solution volume is at most $A^{d/2}$.

To prove this, expose the maps successively. Let $W$ be the rational row span of the earlier maps. The saturated lattice $W\cap\mathbb Z^d$ admits a basis extending to an integral basis of $\mathbb Z^d$. Condition on the torus coordinates corresponding to that lattice basis. Earlier restrictions are fixed, and the other coordinates remain uniform. Conditional on the revealed coordinates, the new image is uniform on a translated connected subtorus of dimension equal to the rank increment. Increments of two, one and zero cost at most $A$, $1/2$ and one respectively. With $t$ increments of two and $s$ of one, $2t+s=d$ and the volume is at most $A^t2^{-s}\le A^{d/2}$. In dimension three this gives at most $A/2$. If the original planar energy is valid on a trimmed set, apply the result at each trimming scale. For surjective planar maps a vanishing planar trim also has vanishing measure in the full preimage.

## An exact finite restriction at seven

A subset of a finite odd-order group is *non-mid-point reducible* when every nonempty subset has a point that is not the midpoint of two distinct members. Elsholtz, Proske and Sauermann used this property to obtain progression-free sets in arbitrarily high dimensions. For an admissible torus block, intersect with a translated $p$-torsion grid. If $\Psi$ is positive on every nonzero grid difference, the restriction has this property since a maximum of $F$ in any nonempty subset is exposed. [Definition, type classes and grid averaging](https://arxiv.org/html/2401.12802)

The maximum size of a non-mid-point reducible subset of $\mathbb F_7^2$ is **19**. Pollak had already constructed a 19-point set and computed upper bounds under additional restrictions on the patterns present. The accompanying exhaustive calculation excludes 20 globally for this criterion. Averaging over translated 7-torsion grids therefore bounds the area of a planar block satisfying the stated grid inequality by $19/49$. [Pollak, §§5.2 and 7.1.4](https://repository.tugraz.at/publications/kcc2w-qsc64) · [Exact verifier](check_seven.cpp)

To verify the upper bound, translate one exposed point to the origin. Each of the 24 pairs $\{v,-v\}$ supplies at most one further point. A size-20 candidate omits five pairs and picks a sign for each of the other 19. The $42{,}504$ possible sets of omitted pairs have 56 orbits under the 2,016 invertible linear maps. The program checks all $56\cdot2^{19}=29{,}360{,}128$ sign assignments. It removes the origin and repeatedly deletes points with no midpoint witness in the remaining set. Every size-20 candidate leaves a nonempty remainder. The same program verifies Pollak's 19-point witness by peeling it to the empty set. A second enumeration normalized the first three exposed points and checked the independent subsets of the graph of their reflected pairs. It agreed on both cardinalities. [Recorded output](check_seven.txt)

Pollak also permits deleting a digit that occurs in no endpoint position. For this single symmetric equation the two removal tests agree on which sets can be completely deleted. Indeed, in a nonempty core where every digit is a midpoint, deleting an endpoint-free digit destroys no other digit's pair of witnesses. At least the two distinct endpoints witnessing the removed midpoint remain. Repeating gives a nonempty subcore in which every digit occurs as both an endpoint and a midpoint. This subcore obstructs both deletion rules.

For the single three-term equation in odd order, the property also describes which digit sets can generate progression-free words with equal multiplicities at every length divisible by the alphabet size. To see the converse to the type-class construction, suppose $C$ is a nonempty remainder after peeling. For each $y\in C$ choose distinct endpoints $x_y,z_y\in C$ with $x_y+z_y=2y$. The finite Markov chain from $y$ to each endpoint with probability $1/2$ has a rational stationary distribution on a closed communicating class. Give both orientations of each triple half its stationary weight. The digit distribution is now the same in all three positions. Clear denominators, then pad with constant triples until each digit of the entire alphabet occurs the same number of times in each position. The three resulting words are a nonconstant progression in one equal-multiplicity class. This argument specializes the marginal-equation method for digit sets. [Lipnik, chapter 5](https://repository.tugraz.at/publications/s837t-7bq41) · [Elsholtz, Klahn and Lipnik](https://doi.org/10.1007/s10623-022-01145-w)

To reproduce the exhaustive check from this directory, compile and run the standalone C++17 file.

```sh
c++ -O3 -std=c++17 check_seven.cpp -o check_seven
./check_seven
```
