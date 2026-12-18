# A direct proof for independent categorical inputs

This note accompanies SidonEntropy.lean. Sections 1–5 discuss finite orders above one, weak comparison at infinity and the common-law optimum. Sections 6–9 give a direct proof of the localized bound and all its equality cases at infinity. The formalization works with count vectors throughout. Its proof uses contractions of arrays and does not assume a polynomial stability or coefficient theorem.

## 1. Observation

Use $d$ for the number of draws and $I$ for the finite alphabet. A probability vector $p$ acts on functions of the count vector by
$$D_p f(z)=\sum_{i\in I}p_i f(z+e_i).$$
The operators commute. A list of rows gives a product of such operators evaluated at zero. Applied to the indicator of one count vector, this is its probability under independent sampling. The theorem iidMass proves the multinomial formula for identical rows. The lemma collect expands a tilted expectation over all outcomes. The identity unitMass checks normalization.

## 2. Contractions

Fix $\beta>0$ and start with $f(z)=(\prod_i z_i!)^{-\beta}$. At each $z$ form the symmetric matrix $H_{ij}=f(z+e_i+e_j)$. Dividing by $f(z)$ gives a rank-one matrix $tt^\top$, $t_i=(z_i+1)^{-\beta}$, minus a strictly positive diagonal matrix. The quadratic form is strictly negative on $t^\perp$. Subtracting a multiple of a positive direction shows the same on $\{v:v^\top Hx=0\}$ for every nonzero nonnegative $x$.

The key step is preservation under contraction. Suppose the symmetric tensor $T$ has order three, all entries are positive, and each matrix slice has this property. Let $A=\sum_i x_i T_i$, where $x\ge0$ is nonzero. Define
$$
 B(v,w)=v^\top A w,\qquad (Pw)_i=x_i(Aw)_i/(Ax)_i .
$$
The reverse Cauchy inequality for each slice gives $B(w,w)< B(Pw,w)$ unless $w$ is proportional to $x$. Symmetry gives $B(Pw,x)=B(w,x)$. With $t_i=(Aw)_i/(Ax)_i$, summing $x_i x_j A_{ij}(t_i-t_j)^2\ge0$ gives $B(Pw,Pw)\le B(Pw,w)$.

The linear map $w\mapsto w-Pw+B(w,x)x$ is injective. A kernel vector has $B(w,x)=0$ and $w=Pw$, so strictness makes it a multiple of $x$ and hence zero. Surjectivity follows in finite dimension. Every nonzero $v$ with $B(v,x)=0$ therefore has the form $w-Pw$ for a nonproportional $w$, which gives $B(v,v)<0$ by expansion. This is the content of transfer and mixStrict. Repeated application preserves the inequality for all the shifted kernels.

## 3. A diagonal estimate and a coefficient bound

Write $F(y)=D_y^d f(0)$. Successive mixed evaluations are log-concave by the preceding quadratic estimate. Multiplying the resulting ratio bounds gives
$$F(x)\le c^d F(y)\quad\text{if}\quad D_xD_y^{d-1}f(0)\le cF(y).$$
Lean proves this as tangent, with an arbitrary initial count and nonzero nonnegative directions.

Suppose for a list of $d$ nonzero nonnegative rows $x_j$ one has
$$F(\sum b_jx_j)\ \ge C d^d\prod b_j\qquad (b_j>0).$$
Then $D_{x_1}\cdots D_{x_d}f(0)\ge C$. To remove the first row, set $n=d-1$, $y=\sum_{j>1} b_jx_j$, $B=F(y)$, $A=D_{x_1}D_y^nf(0)$. Evaluate the hypothesis at $Bx_1+nAy$. The diagonal estimate bounds the result above by $(dA)^dB$. Cancellation gives $A\ge C n^n\prod_{j>1}b_j$. The single-row case is immediate. The induction is peel and coefficient.

## 4. Choosing the comparison law

First assume $\mu_i=\sum_j p_{ji}>0$. Maximize $\prod_i a_i^{\mu_i}/F(a)$ on the simplex. Homogeneity extends the extremal inequality to the positive orthant. The maximizer is interior. Set $g_i=D_a^{d-1} f(e_i)$ and $v=F(a)$. For $y_i=\mu_i v/(dg_i)$ one has $\sum_i y_i g_i=v$, so $F(y)\le v$. The extremal inequality and strict weighted arithmetic–geometric mean applied to $a_i/y_i$ give $a=y$. This proves the fitting equations without differentiation.

Set $t_i=a_i/\mu_i$ and write products of vectors coordinatewise. Arithmetic–geometric mean applied in each column gives
$$
 \prod_i\left(\sum_j b_j p_{ji}/\mu_i\right)^{\mu_i}\ge \prod_j b_j.
$$
The preceding coefficient bound gives $D_{tp_1}\cdots D_{tp_d}f(0)\ge F(a)/d^d$. For any law $r$ the fitting equations and tangent give $F(tr)\le F(a)/d^d$. These are combined in separation.

Choose $r_i$ proportional to $t_i^{1/\beta}$. For counts of total $d$, $t^z f(z)$ is now proportional to $M_r(z)^\beta$, where $M_r$ is the multinomial mass. With $\alpha=1+\beta$, this proves
$$
 \sum_z M_r(z)^{\alpha-1}(P(z)-M_r(z))\ge0 .
$$
To include unused symbols, maximize the left side over $r$. Mix the first input with a fully supported law by an amount $\epsilon$. The expression for each fixed $r$ is affine in that input. Consequently the maximum for the mixture is bounded above by the mixture of the two maxima. Letting $\epsilon$ decrease to zero proves the assertion at the boundary. This is supportAll.

Strict convexity now compares the power sums. Equality forces $P=M_r$. For any original row $p$ and coordinate $i$, substitute $t_j=\mathbf1_{j=i}-p_i$ into the generating functions. The product for the original rows vanishes, and that for the common law is $(r_i-p_i)^d$. Hence all rows equal $r$. The equality proof is identify.

## 5. Infinity and the integer optimization

Minimize the peak mass over common laws by compactness. At each integer $k>1$, the $k$th power of this peak is no greater than the sum of the $k$th powers for the given independent inputs, hence no greater than the number of count vectors times the $k$th power of their peak. If the common minimum were larger, the ratio bound would fail for some $k$. The argument proves the weak comparison even on the boundary. Strictness at finite orders alone cannot justify strictness after this limit.

Every minimizing common law has full support. Moving a small mass to an unused symbol lowers all previously positive masses and keeps the remaining masses below the old maximum. Common-law rounding then produces integer weights $\ell_i>0$ with $d\le s=\sum\ell_i\le d+|I|$ and minimum peak $d!\prod_i b(\ell_i)/s^d$, where $b(j)=j^j/j!$. Balancing two entries differing by at least two strictly decreases the score. The theorem globalFormula also bounds the score by every positive-total integer candidate, including candidates outside this interval.

For uniqueness of the minimizing integer total, suppose two optimal weights have sums $s<t$. Some coordinate increases from $j$ to $k+1$ with $k\ge j$. Comparing costs after adding one unit to the first vector and removing one from the second forces
$$
 (1+1/s)^d\le(1+1/j)^j\le(1+1/k)^k\le(1+1/(t-1))^d\le(1+1/s)^d .
$$
But $j<s$ and $j\le d$ on an alphabet of size at least two, so the first two rational numbers have unequal reduced denominators. This proves uniqueDenominator for the bounded balanced representations of best common laws. It does not assert that every representation of a rational law has a unique denominator.

## 6. Localizing the comparison at infinity

Write $P$ for the count law and $\mu=\sum_j p_j$. Put $\ell_i=\lceil\mu_i\rceil$, $s=\sum_i\ell_i$, $q=\ell/s$ and
$$
 {\cal B}=\{z\in\mathbb N^I:\ \sum_i z_i=d,\ \lfloor\mu_i\rfloor\le z_i\le\ell_i\}.
$$
For $d\ge2$, roundedMaximum proves
$$
 \max_{z\in{\cal B}}P(z)\ \ge\ \max_z M_q(z)
 = C = \frac{d!}{s^d}\prod_i\frac{\ell_i^{\ell_i}}{\ell_i!},
 \qquad 0^0=1,
$$
with equality exactly when every $p_j=q$. Each point in the box has multinomial mass $C$ since decreasing a positive $\ell_i$ by one does not change $\ell_i^{z_i}/z_i!$. The individual factors are maximal there.

Work first on the active alphabet, so $\mu_i>0$. Take positive integer exponents $k$ tending to infinity in Section 4. Absorb the tilt and normalization into the array
$$
 g_k(z)=c_k t_k^z\Big(\prod_i z_i!\Big)^{-k},\qquad F_g(y)=D_y^d g(0).
$$
The fitting equations give $F_{g_k}(\mu)=d^d$ and $D_\mu^{d-1}g_k(e_i)=d^{d-1}$. For nonnegative $y$, the diagonal bound is $F_{g_k}(y)\le(\sum_i y_i)^d$. For positive row weights the lower bound is $F_{g_k}(\sum_j a_jp_j)\ge d^d\prod_j a_j$. Consequently $\mathbb E_P g_k\ge1$.

The normalization at $\mu$ bounds each entry at total $d$. Take a converging subsequence with limit $L$ on this finite set. All the preceding bounds persist. For $u,v$ of total $d-1$, the exchange identity before passing to the limit is
$$
 g_k(u+e_i)g_k(v+e_j)=
 \left(\frac{(u_j+1)(v_i+1)}{(u_i+1)(v_j+1)}\right)^k
 g_k(u+e_j)g_k(v+e_i).
$$
A gap of at least two in one coordinate of two positive limit entries, paired with an opposite surplus in another coordinate, would make the factor tend to zero. Thus the support has width at most one in each coordinate. The law with weights $L(z)M_{\mu/d}(z)$ has mean $\mu$ by the fitting equations. The support is therefore nonempty and contained in the box.

If $P(z)\le C$ throughout the box, then
$$1\le\mathbb E_P L\le F_L(q)\le1.$$
It remains to recover the input laws from these equalities.

## 7. Equality in the diagonal bound

Call $v$ null if $D_v L(w)=0$ for every $w$ of total $d-1$. The lemma Limit.flat proves that if $y\ge0$ has sum $d$ and $F_L(y)=d^d$, then $v=y-\mu$ is null. In particular $dq-\mu$ is null under the equality hypothesis.

Here are the steps behind the implication. For $H(a,b)=D_aD_bD_\mu^{d-2}L(0)$ the fitting equations give $H(v,\mu)=0$. The mixed diagonal inequalities from Section 3, retained through the second term and passed to the limit, force $H(v,v)=0$ at equality. On the hyperplane orthogonal to $\mu$ for this form, the quadratic form is nonpositive. Polarizing there gives $H(v,\cdot)=0$. At each subsequent stage the conditional quadratic forms have vanishing mixed term with $\mu$ and a nonpositive value on $v$. A zero form causes no difficulty because entries are nonnegative and $\mu$ is positive. The values on $v$ have zero sum with strictly positive weights $\mu_i$, so each vanishes. Repeating this step down to individual entries proves nullity.

## 8. Rigidity for the ceiling law

Limit.rigid proves that if $dq-\mu$ is null, the only null direction of sum zero is zero. Suppose otherwise and take such a nonzero $v$. Positivity of the marginals and nullity give a count $w$ of total $d-1$ and indices $i,j$ with
$$
 v_i>0>v_j,\qquad L(w+e_i)L(w+e_j)>0.
$$
Any coordinate with $v_i\ne0$ occurs at most once in a positive entry. Otherwise two successive applications of the null equation could each replace one occurrence by a different symbol, violating the width bound. Hence $w_i=w_j=0$.

For $w=b+e_k$, one has $L(b+e_i+e_j)=0$. To see this, multiply the null equations at $b+e_i$ and $b+e_j$ by $L(w+e_j)$ and $L(w+e_i)$ respectively. The terms with indices outside $\{i,j\}$ match by exchange. Repeated $i$ or $j$ terms vanish. The remaining terms have opposite signs unless the claimed entry vanishes. Now each positive count $z$ dominates $w$. Indeed, if $z_k<w_k$, trade a surplus coordinate of $z$ against $k$ in $w+e_i$ by exchange. Trading that coordinate against $j$ using $w+e_j$ would give the forbidden entry. These are the lemmas Limit.lone, Limit.sqFree and Limit.base.

It follows that $\mu\ge w$. The $i$th count assumes both zero and one, so $0<\mu_i<1$ and $s>d$. Wherever $w_k>0$, the two positive entries displayed above and nullity of $dq-\mu$ force $\mu_k=d\ell_k/s$. Otherwise a replacement could drop that count below $w_k$. Hence $\ell_k>\mu_k\ge w_k$, and box membership gives $\ell_k=w_k+1$ and $\mu_k>w_k$. All remaining ceilings are at least one. With $m$ active letters, $s\ge d-1+m$, implying $(m-1)w_k<d$ for each positive $w_k$. But $D=\max_k w_k\ge1$ and $d=1+\sum_k w_k\le1+(m-2)D\le(m-1)D$, a contradiction. Applying rigidity first to $dq-\mu$ gives $\mu=dq$.

## 9. Recovering every row

Fix a row $x$ and set $Y=\mu-x$, $n=d-1$, $H=d^d$, $T=F_g(Y)$ for a fitted array $g=g_k$. The key quantitative bound, tailIneq, holds for every $t>1$:
$$
 tH+(t-1)n^d-t(t-1)T\le tH\,\mathbb E_P g.
$$
For the derivation, scale the rows by positive numbers with product $p$, writing $U$ for their scaled sum and $V$ for the scaled sum omitting $x$. Write $W$ for the sum using square roots of the scales. The lower bound gives $F_g(W)\ge\sqrt p H$. Expand the diagonal into terms using the first row and terms omitting it. Twice the geometric mean is at most the sum for each pair of matching terms. Use weights $p,1$ for the first group and $tp,1/t$ for the second. This gives
$$
 2pH\le 2\sqrt p F_g(W)\le
 p(H-T)+F_g(U)-F_g(V)+tpT+F_g(V)/t.
$$
Thus if $F_g(V)\ge p n^d$, the left side of the claimed bound times $p$ is at most $tF_g(U)$.

Now use the peeling step of Section 3 with tail weights of product $b$, weighted tail sum $y$, $B=F_g(y)$, $A=D_xD_y^n g(0)$ and $r=nA$. Choose $U=Bx+ry$, $V=ry$, $p=Br^n b$. Peeling gives $A\ge n^n b$, so $F_g(V)=r^dB\ge p n^d$. The tangent estimate gives $F_g(U)\le(dA)^dB$. Cancel positive factors and apply the coefficient bound to the tail to obtain tailIneq.

Pass to $L$ and use $\mathbb E_P L=1$. Then $n^d\le tF_L(Y)$ for all $t>1$. Letting $t$ decrease to one forces equality in the diagonal bound at $dY/n$. Sections 7–8 give $dY/n=\mu$. Thus $x=\mu/d=q$. Permuting the list proves this for every row. Conversely identical rows equal to $q$ attain the boxed bound.

Restricting to the active alphabet and extending counts by zeros preserve the relevant masses and the box constraints. This removes the positivity assumption in tied and hasNear. Finally strictRounding and noHeterogeneousTie express the strict improvement in bits. The theorem allMaximizers classifies global optimizers by minimizing peak probability, which is equivalent to maximizing min-entropy.


## 10. A comparison law shared by a whole class

The theorem supportingSameMean fixes the order and the expected count vector before quantifying over input tuples. The tilt and normalization are chosen before introducing the tuple. The comparison law therefore works for every tuple in the class. The strict tangent inequality for powers and identification from the observation law give finiteSameMean. The restriction to the active alphabet and extension by zero give finiteSameMeanWithZeros, including the equality criterion. The common comparison law can have a different mean from the original rows.

## 11. Finite-order extrema

For a fixed positive sample size and a finite order above one, minimizing the power sum is equivalent to maximizing the entropy. The declaration finiteAttained establishes attainment for common laws. If a common law misses a letter, add a small amount of that letter to just the first row. The two output supports are disjoint. Their combined power sum is strictly smaller since the new term is of higher than first order in the mixing probability. The weak comparison with a common law would then contradict optimality. This proves finiteBestFull. Theorem allFiniteMaximizers is an equivalence for arbitrary lists of independent rows. Together these results cover existence, reduction and full support. Section 13 below derives the quantitative bound by an alternative argument.

## 12. Four draws, five symbols

FourFive.witnessCrossing compares the two actual input lists at all orders at least 13. The rational witness is fixed. FourFive.globalUpper bounds the infimum of losing orders above three even when the four input laws may differ. The midpoint and weighted arithmetic–geometric mean arguments in Cell are general rules. Cell.localized is conditional on a certified tree.

FourFive.gapIntegers and FourFive.gradientIntegers check integer endpoint inequalities on the grouped masses and heavy-count first moment using kernel reduction. The Python files independently group the 625 words, using a different precision. FourFive.quadraticExclusion and FourFive.crossingSeparation are scalar implications with hypotheses. Section 22 assembles the global lower bound in Lean from explicit local and subdivision hypotheses. Sections 23–25 discharge the local hypotheses and geometry. Weighted leaves still use external checks. A successful Lean replay alone does not establish Theorem B.1.

## 13. All inequalities in Proposition 3

Write $M$ for the optimal multinomial law, $Q=\sum_z M(z)^a$ and $D$ for the count law obtained by forcing the first draw to be symbol $i$. Change that row to a mixture with weight $t$ on the forced symbol. The resulting count law is $Y_t=(1-t)M+tD$. The tangent inequality at $Y_t$ and optimality give
$$
0 \le \sum_z Y_t(z)^a-Q \le at\sum_z Y_t(z)^{a-1}(D(z)-M(z)).
$$
Continuity at zero and $a>1$ yield $\sum_z D(z)M(z)^{a-1}\ge Q$. This is an instance of oneRowSupport. Since $D$ is a probability law, one of its positive atoms has $M(z)^{a-1}\ge Q$. Such an atom contains $i$. Conversely every observation containing $i$ has mass at most $h q_i$ by the multinomial formula. The separate tangent bound at a constant probability gives the cardinality lower bound. The equivalence in outcomeCard identifies the count vectors with multisets of cardinality $h$.

The declaration quantitativeInterior combines these facts for the actual maximum restricted to counts containing $i$. It includes full support, the conversion to bits, and the binomial coefficient counting all observations.

## 14. An alternative proof at order two

Let $X$ denote the remaining rows, with count law $P$. Write $C(r,s,X)$ for the collision probability after prepending rows $r,s$. For an integer vector $b$ define
$$
 G_r(b)=\sum_{z,i,j\,:\,z+e_i-e_j=b}P(z)r_i r_j.
$$
Expanding two independent copies of the count law, the collision condition $z+e_i+e_k=w+e_j+e_l$ says exactly $z+e_i-e_j=w+e_l-e_k$. Regrouping the finite sums gives $C(r,s,X)=\sum_b G_s(b)G_r(b)$. Thus
$$
 C(r,r,X)+C(s,s,X)-2C(r,s,X)=\sum_b(G_r(b)-G_s(b))^2\ge 0.
$$
The Lean declarations collisionExp and collisionConvex perform this regrouping without any Fourier integrals.

Fix an optimal common law $r$ and a different law $s$. For each $k$ from zero to $h$, let $F(k)$ be the collision probability with $k$ copies of $s$ and $h-k$ copies of $r$. The displayed inequality gives nondecreasing successive differences. At $k=0$, oneRowSupport and strict convexity give $F(1)>F(0)$, even for one draw. Hence $F(h)>F(0)$. This proves uniqueness of the optimal common law. Permuting the alphabet preserves the objective, so the optimizer must be uniform. The reduction to common laws rules out heterogeneous ties. The final statement collisionBits is expressed in bits as a bound and an equality equivalence for every nonempty list of input laws on every finite nonempty alphabet.

This verifies the order-two point of Theorem 8. The next section handles order three separately.

## 15. A stationarity identity and the order-three maximum

Theorem tiltedCenter applies to every finite order $a>1$. Let $M$ be the multinomial count law at an optimum $q$ for $H$ draws. Force the first draw to be symbol $i$ and call the resulting count law $D_i$. Counting occurrences gives $Hq_iD_i(z)=z_i M(z)$, including when $z_i=0$. By oneRowSupport the expression
$$
F_i=\sum_z M(z)^a (z_i-Hq_i)
$$
is nonnegative. Summing over all symbols gives zero because every count vector has total $H$. Thus all $F_i$ vanish. This proves the stationary identity without differentiating on the simplex.

For $a=3$ and a pair with $x=q_i>q_j=y>0$, fix all outside counts and write $h$ for the number of draws in the pair. The contribution to $yF_i-xF_j$ is a positive factor times
$$
\sum_{k=0}^h \binom hk^3 x^{3k}y^{3(h-k)}[yk-x(h-k)].
$$
Cube.binomialSign proves that this expression is strictly positive whenever $h>0$. Cube.groupPair is an explicit bijection for the grouping, and Cube.strictPair sums the contributions. The group with all draws in the pair makes the full sum positive, contradicting stationarity. Full support ensures the argument applies to every unequal pair.

Here is the finite calculation behind the sign test. Put $T=x^3+y^3$, $U=x^3 y^3$, $C=x^2+xy+y^2$, $B=hxy$ and $D=(x^3-y^3)^2$. Two Vandermonde sums give Cube.cubeIdentity. With
$$
W_j=\frac{(h+j)!}{(h-2j)!(j!)^3} U^j T^{h-2j},\qquad 0\le j\le\lfloor h/2\rfloor,
$$
multiplying the preceding binomial sum by $T$ gives $(x^2-y^2)\sum_j W_j(B-Cj)$. Cube.lossZero uses adjacent weights to show that the weighted sum of
$$
L_j=T^2j^3-U(h-2j)(h-2j-1)(h+j+1)
$$
vanishes. Cube.square proves the polynomial identity
$$
C^3L_j+(3DB^2+3Uh^2 C^2)(B-Cj)
=D(B-Cj)^2(Cj+2B)+C^3 U(h-2j)(3j+1).
$$
The right side is nonnegative and strictly positive at $j=0$ for $h>0$. Summation proves the required sign. This route avoids differentiation and Jensen's inequality.

Direct.thirdOptimalLaw characterizes the common minimizer. Direct.thirdBits combines it with the strict reduction for general inputs and states the upper bound and equality criterion in bits.

## 16. One neighborhood for all finite alphabets

Fix a sample size $H>0$. As in Section 15, group the count vectors by their counts outside a chosen pair. Divide the two unequal positive probabilities by the larger one, giving $1,t$ with $0<t<1$. The scaling factor in each group is positive. For each possible positive number $h\le H$ of draws in the pair, the sign to check is that of Window.bias,
$$
F_a(t)=\sum_{k=0}^h w_k b_k,\qquad
w_k=\left(\binom hk t^{h-k}\right)^a,\qquad b_k=tk-(h-k).
$$
Both endpoints are zeros of $F_a$. At zero, isolate $k=h$ and divide by $t$. The other terms all contain $t^{a-1}$ after factoring. Window.edge extends this quotient continuously to the value $h$ for $a>1$.

At the other endpoint Window.slope extends $F_a(t)/(1-t)$. The sum at $t=1$ vanishes by symmetry. Subtracting that sum reduces the quotient to geometric sums and secants $(1-u^a)/(1-u)$ with $u=t^{h-k}$. For $0<u<1$ the secant lies between $au^{a-1}$ and $a$, so its extension at $u=1$ is jointly continuous in the order and the argument.

At $a=2$, shifting adjacent binomial coefficients gives
$$
2th\,\mathrm{Window.slope}(h,(2,t))=\sum_{k=0}^h w_k b_k^2.
$$
For $0<t\le1$ the term at $k=h$ is positive. At $a=3$, the identity in Section 15 with $x=1$ and $y=t$ gives
$$
(1+t^3)\,\mathrm{Window.slope}(h,(3,t))=(1+t)\sum_j W_j(B-Cj).
$$
Both identities extend to $t=1$ by continuity. Cube.gain makes the last sum strictly positive even there.

Window.binomialWindow applies compactness of $[0,1]$ to the local sign conditions. Window.commonWindow intersects the resulting neighborhoods for $1\le h\le H$. This step involves only $H$ and the center order. Window.pairSign and Direct.windowOptimalLaw use stationarity to exclude every unequal pair. Direct.windowBits recovers the entropy comparison for arbitrary independent draws. Direct.uniformNeighborhood chooses the radius before quantifying over the alphabet and the input laws. The proof gives existence without a numerical radius.

## 17. Log peak error and convergence to the optimal orbit

Let $p$ minimize the largest count mass $P$ and let $q$ minimize the power sum at real order $a>1$. For $T$ the set of count vectors, Direct.realPeakPower bounds each power sum between the largest summand and $|T|$ times that summand. Comparing at $p$ and $q$ gives Direct.logPeakGap,
$$
0 \le \log P(q)-\log P(p) \le \frac{\log |T|}{a}.
$$
Direct.bestOrbit uses the uniqueness of the integer total. Among permutations of one balanced integer vector, maximize its scalar product with the other. A mismatch in one direction would force a mismatch in the opposite direction. Balance makes both gaps one, so a swap increases the scalar product by one.

Outside the union of open balls of any fixed positive radius around the permutations of $p$, the compact remainder of the simplex is either empty or has a strictly larger minimum peak. The displayed bound excludes that remainder at all sufficiently large orders. Direct.orbitLocalization is uniform over all minimizing laws at a given order. Section 19 gives the rate and uniqueness using a comparison between stationary points.

## 18. A separated tie at the actual first loss

FourFive.firstLossBoundary uses the neighborhood of order three and the rational witness to bound the infimum of losing orders strictly between three and the upper endpoint. FourFive.uniformThroughFirstLoss uses continuity for each fixed input tuple. A strict improvement at the infimum would persist immediately to its left.

For the first two symbols with probabilities $x,y>0$, combine the two equations in Direct.tiltedCenter with coefficients $y,-x$. Grouping by all outside counts factors the result as $(x-y)$ times a continuous sum of the slopes from Section 16. At uniformity the factor multiplying $x-y$ is
$$
(a-4)w_1+(21a-24)w_2+(12a-8)w_4+(34a-16)w_6+(16a-4)w_{24},
\qquad w_m=\left(\frac{24}{625m}\right)^a.
$$
FourFive.pairHistogram checks the grouping of the 70 outcomes. For $3\le a\le4$ we have $w_1\le16w_2$ and $21a-24\ge39$. For $a\ge4$ all terms are nonnegative and the last is positive. Continuity in both arguments and permutation symmetry give FourFive.isolatedFair. Around any fixed order at least three, no nonuniform global optimizer can enter a fixed ball about uniformity.

For orders arbitrarily close above the first loss where uniformity loses, a minimizing common law exists and lies outside this ball. The remaining part of the simplex is compact. If none of it were optimal at the critical order, each point would have a fixed strictly better competitor throughout some neighborhood in order and law. Compactness would give a common interval of exclusion, a contradiction. FourFive.discontinuousLoss therefore yields a full-support nonuniform optimizer at positive distance and equality in bits against the uniform benchmark, with all independent tuples allowed. FourFive.atLeastSix rotates one such law through the five symbols. Equality of two different rotations would make it invariant under a nonzero shift. Every nonzero shift modulo five visits all five symbols, contradicting nonuniformity. This gives five biased optimizers and the uniform one.

This proof requires no lower subdivision tree. It does not exclude further optimizers, certify the sharp lower endpoint, or establish the local maximum criterion at every order above one.

## 19. Eventual uniqueness by comparing stationary points

Write $M_z(r)$ for a count probability with $h$ independent draws of law $r$. Let $p$ minimize the peak $P$ and let $A$ be the counts attaining $P(p)$. By Section 17 and full support, $p$ is an isolated interior minimizer. Use the maximum norm and consider a unit vector $w$ of coordinate sum zero. High.rising proves
$$
\max_{z\in A}\sum_i z_i w_i/p_i > 0.
$$
Otherwise $\log(1+x)\le x$ shows that no active mass increases on the ray $p+tw$ for small positive $t$. The other masses remain strictly below $P(p)$ by continuity. This contradicts isolation.

By compactness of the unit sphere in the zero-sum subspace, the same expression with denominator $r_i$ is bounded below by a common $c>0$ for $r$ near $p$. Apply this to $w=(r-s)/\|r-s\|_\infty$ and use $\log x-\log y\ge(x-y)/x$. For any distinct full-support laws $r,s$ with $r$ near $p$, High.cone gives an active $z$ with
$$
D_z=\log M_z(r)-\log M_z(s)\ \ge\ c\|r-s\|_\infty .
$$
Putting $s=p$ and using Direct.logPeakGap shows that any nearby optimizer at order $a$ satisfies $a\|r-p\|_\infty\le L$ for a constant $L$ independent of $a$.

Suppose $r,s$ are both optimizers in this neighborhood. Shrink it so that every coordinate is at least $b>0$. Write $Q$ for their common power sum. For every active count, High.weight gives
$$
Q\le |T|\exp(hL/b) M_z(s)^a .
$$
Indeed $Q$ is at most the power sum at $p$, and $\log M_z(p)-\log M_z(s)\le hL/(ab)$. Now subtract the two tilted moment equations. With $d=\|r-s\|_\infty$, High.energyUpper bounds the resulting sum by
$$
\sum_z (M_z(r)^a-M_z(s)^a)D_z
= hQ\sum_i(r_i-s_i)(\log r_i-\log s_i)
\le hQ |I|d^2/b.
$$
Every summand on the left is nonnegative. If $d>0$, choose the active count supplied by High.cone. Its contribution alone is at least $M_z(s)^a a c^2d^2$ by $e^x-1\ge x$. The two estimates are incompatible for sufficiently large $a$. This proves High.localRegime.

High.eventualOrbit aligns each optimizer by a permutation using Direct.orbitLocalization. Local uniqueness forces the aligned laws to coincide. Swapping equal coordinates of $p$ therefore fixes the representative, and convergence preserves different levels. This proves the first part of Theorem 9 and an inverse-order error bound. Section 21 proves the expansion with a uniform second-order remainder.

## 20. The fixed witness crossing is strictly later

Use the notation of Section B.8 of the paper. FourFive.exactMoment weights the histogram by its first coordinate and identifies the resulting score with the tilted first moment after scaling. FourFive.bracketBounds combines the integer enclosures at $A,B$ using monotonicity of each summand. This gives FourFive.residualBounds throughout the closed interval,
$$
10^{-19}<J_a(v)/S_a(v)-4v_1<2\cdot10^{-19}.
$$
The lower bound violates the exact moment equation Direct.tiltedCenter for an optimal common law. Hence FourFive.neverOptimal excludes $v$ throughout this interval. If the witness crossing were at or before the first loss, FourFive.uniformThroughFirstLoss and equality of the two entropies there would make $v$ optimal. FourFive.strictlyEarlier rules this out without using the interval trees.

FourFive.witnessLogGap bounds the actual log power difference at $A$ below by $10^{-31}$. FourFive.gradientBound checks the scalar estimate $(5/4)(a\,\mathrm{residual}(a))^2<10^{-35}$. FourFive.excludeAtLeft uses both estimates but still requires the connection to the gradient norm and a quadratic support inequality. These estimates alone cannot exclude a different law beating uniformity at or below $A$. The sharp global lower bound and the exclusion of a seventh optimizer still require the remaining analysis and the subdivision certificates.

## 21. Coefficients and second-order remainders in Theorem 9

Fix a peak minimizer $p$. Write $V$ for the zero-sum subspace and $A$ for the active counts. For $d_z=z-hp$ define
$$
Z(x)=\sum_{z\in A}\exp(d_z\cdot x),\qquad
G(x)=\sum_{z\in A}\exp(d_z\cdot x)d_z.
$$
Expansion.phi is $\log Z$. Expansion.grad is the gradient of $Z$, so its zeros are the stationary points of $\log Z$ as well.

**Uniqueness and stability.** For $v\in V$ nonzero, apply High.rising to the normalized vector with components $p_i(v_i-p\cdot v)$. This gives an active $z$ with $d_z\cdot v>0$. Strictness of the exponential tangent on this summand shows that a zero of $G$ in $V$ uniquely minimizes $\log Z$ there. On any compact ball in $V$, Expansion.curvatureLower gives a positive lower bound for
$$
\sum_{z\in A}\min\{\exp(d_z\cdot x),\exp(d_z\cdot y)\}(d_z\cdot v)^2
$$
over points $x,y$ in the ball and unit vectors $v\in V$. The inequality
$(e^s-e^t)(s-t)\ge\min(e^s,e^t)(s-t)^2$ then gives
$\|x-y\|_\infty\le K\|G(x)\|_\infty$ if $G(y)=0$. This is Expansion.inverseBound.

**Residual and existence.** Let $q$ be the aligned optimum at order $a$ and $x=a(\theta(q)-\theta(p))$. The inverse-order estimate from Section 19 and full support place $x$ in a fixed compact ball. Set $g_z=\log P(p)-\log M_z(p)$. The tilted weights at $q$ are proportional to
$\exp(d_z\cdot x)\exp(-a g_z)$, exactly. Subtracting the stationary moment equation for these weights from $G(x)$ produces a term controlled by $h\|q-p\|_\infty$ and a sum over inactive counts. For each inactive count $a\exp(-a g_z)\le 1/g_z$. The remaining factors have continuous upper bounds on the ball. Expansion.residual and Expansion.controlled give $a\|G(x)\|_\infty\le C$. The minimum of $\|G\|_\infty$ on that ball must therefore be zero. Expansion.root obtains the minimizer $y$ without selecting a convergent sequence of optimizers.

**Return to probabilities.** The inverse estimate gives $a\|x-y\|_\infty\le KC$. In each coordinate, if $p_i,q_i\ge b>0$, the two logarithm inequalities give
$$
0\le q_i-p_i-p_i\log(q_i/p_i)\le (q_i-p_i)^2/b.
$$
After subtracting the weighted mean, the first correction is $p_i(y_i-p\cdot y)$. Expansion.expansion gives both coordinate errors at most $M/a^2$ with the same finite $M$ for all sufficiently large real orders. The threshold and $M$ may depend on the sample size, alphabet and chosen representative.

## 22. Explicit coefficient for four draws and five symbols

Example45.optimum uses the balanced integer characterization. Each numerator is one or two, with $k$ twos and $0\le k\le4$. The five possible scores are $24\cdot 2^k/(5+k)^4$. The minimum is $1/27$ at $k=1$.

Choose the heavy symbol first. Equality of the four light probabilities at every sufficiently large order forces equality of their log correction coefficients. Write $d$ for the heavy coefficient minus a light coefficient. Example45.grouped filters the full count histogram to the active set. There are four active counts with one heavy draw and six with two. The heavy coordinate of $G(y)=0$ reduces to
$$
4(-1/3)e^{-d/3}+6(2/3)e^{2d/3}=0.
$$
Thus $e^d=1/3$, and the probability correction is $2d/9=-2\log(3)/9$. Example45.heavyExpansion retains the remainder bound and the classification of all optimizers up to permutation.

## 22. Theorem B.1

All declarations in this section are in Transition. The order is the infimum FourFive.firstLoss over arbitrary independent input lists. Optimal compares Rényi entropies in bits. The common-law reduction uses Direct.allFiniteMaximizers, including its equality case.

### Results proved without a partition hypothesis

For four letters the balanced integer candidates give a peak of at least $2/27$. If one letter in a five-letter law has probability at most $1/32$, conditioning on its absence produces an atom of probability at least $(31/32)^4(2/27)$. With $m=24/625$ this exceeds $5m/3$. The uniform power sum divided by $m^a$ is less than $(5/3)^a$ for $a\ge4$. This proves cutoff. The proof of locate sorts by minimizing a weighted sum over permutations and invokes Cell.localized on the ordered simplex given a tree.

For $v$ the fixed rational witness, broadGradient proves $|a\,\mathrm{residual}(a)|\le1/50000$ for the entire decimal window. It uses two additional dyadic endpoints with denominator $2^{96}$, enclosing the window from outside. The integer comparisons use kernel reduction. Separately, persists proves that a common law whose peak is at most $499m/500$ and whose power sum is at most the uniform one at order $a\ge13$ strictly beats uniformity at every higher order.

### Inputs to the first reduction

| Lean input | Mathematical obligation | Original argument or certificate |
| --- | --- | --- |
| Regions.smoothing | Every nonuniform full-support law on the lower interval from 3 to 4.45 admits a strict improvement. | Proposition on low orders and verify_lower.py |
| Regions.lower | A Cell.Certified tree for the ordered simplex from 4.45 to the window | partition_lower.txt and verify_global.py |
| Regions.window | A Cell.Certified tree allowing both neighborhoods in the window | partition_window.txt and verify_global.py |
| Regions.flatSide | Strict supporting tangents for the log power sum on the uniform neighborhood | Uniform covariance estimate and verify_global.py |
| Regions.heavySide | Strict supporting tangents on the biased neighborhood | Biased covariance estimate and verify_global.py |
| Support | Quadratic support along the line with four equal light coordinates | Biased Hessian lower bound, the witness membership test in check_bracket.py and the log-coordinate calculation |

These hypotheses are parameters of the declarations. They are absent from the list printed by the Lean command for axiom dependencies because that command reports foundational dependencies of a proof, including a proof of an implication. Sections 23–25 prove the local statements independently and reduce the remaining obligations to weighted leaves.

### Six tuples and the lower endpoint

The first five inputs suffice for exactlySix. At a minimizing common law every tilted first moment is stationary. Strict supporting tangents therefore exclude two different minima in one neighborhood. Transpositions preserve the uniform neighborhood. In the biased neighborhood the transpositions fixing the heavy letter force equality of the four light probabilities. Coexistence at the infimum supplies a biased minimizer. The list of all optimal tuples is indexed injectively by Option (Fin 5), with the extra index reserved for uniformity.

For the lower bound let $D=\log(q_0/v_0)-\log(q_1/v_1)$ and write $F_a$ for the natural logarithm of the power sum. On the symmetric line the centered log displacement is $(4D,-D,-D,-D,-D)/5$. Its squared Euclidean norm is $4D^2/5$. The sixth input is precisely
$$
F_a(v)+a\,\mathrm{residual}(a)D+\frac25 D^2\le F_a(q).
$$
At an optimum, comparison with $v$ and broadGradient give $|D|\le 10^{-4}$. The coordinate ratios are then at most $5001/5000$. A kernel check of the count types gives enough slack that every atom is at most $499m/500$ after multiplication by $(5001/5000)^4$. At the left dyadic endpoint $A$, the sharper witness estimates and a completed square give $F_A(q)>F_A(u)$ throughout this symmetric part of the biased neighborhood. If the critical order were at or below $A$, the biased law at the critical order would instead have $F_A(q)\le F_A(u)$ by persists or by equality. This proves the strict global lower bound under the six stated inputs.

The declarations before and after classify all optimal lists on the two sides up to the right edge of the decimal window. For uniqueContact the equations are expressed as equality of log power sums and vanishing heavy score. The sum of all scores is zero. Along the symmetric line this makes the full tangent term vanish. Localization of a global minimizer then forces any such contact to be globally optimal. This argument proves uniqueness of the pair of order and oriented law. The separate conversion to the printed grouped formulas in the parameter $t$ and the all-orders strict local assertion are outside these declarations.

## 23. Five-letter lower interval

LowFive.uniqueLists proves uniform uniqueness for four independent inputs on five letters for $3\le a\le4.45$. This suffices for the overlap with the lower tree. The paper also treats arbitrary finite alphabets up to $285/64$. Those extra quantifiers and the additional interval are outside the new proof.

Select a least likely letter and compare it with any strictly more likely letter. Write $t$ for their ratio, smaller over larger, and $s_j$ for Window.slope with $j$ trials. Put $x=t^{a/2}$, $R=(t-t^a)/(1-t)$, $A=2^a$ and $B=3^a$. The inequality $R\ge(a-1)x$ follows by comparing $\sinh((a-1)z)$ to $(a-1)\sinh(z)$ at $z=-\log(t)/2$. The Lean argument excludes a positive interior maximum of the difference from a chord using symmetric second differences. Weighted arithmetic and geometric means reduce three bounds on the order to endpoint powers. In particular, $A\le(13/2)(a-1)$ and $B\le(45/4)(a-1)^2$.

Writing $c=a-1$, $z=cx/(1+x^2)$ and $j=(B-3)/c^2$ gives a lower bound for the three-trial slope proportional to $3+j(z^2-z)$. The joint three- and four-trial estimate follows from positivity of
$$
1/25+z(2z-1-z^2)+3z^2(3+j(z^2-z)).
$$
LowFive.quartic uses a completed square on $[0,1]$ and a direct estimate on $[1,2]$. The resulting inequalities in LowFive.fourSlopes are
$$
s_1>0,\quad s_2+(A/3)t^a s_1\ge0,\quad s_3>0,\quad s_4+3A^2t^a s_3>0.
$$
All three outside probabilities are at least the smaller probability. This choice supplies the compensating terms in LowFive.combinedPos. The 70 count vectors are grouped by a list equality proved by kernel reduction. A positive sum contradicts the stationary identity FourFive.pairedZero. The arbitrary list result then uses Transition.common. In particular, LowFive.firstLossLower gives the unconditional bound $4.45<a_c$.

## 24. Concrete partitions

Replay.Lower.root and Replay.Window.root are finite trees. Repeated subtrees share definitions. The audit script expands every occurrence in preorder and compares the resulting streams byte for byte with the two ASCII inputs after stripping exterior whitespace. The Lean proofs Lower.shape and Window.shape count the nodes and each leaf type directly. The initial integer matrix uses denominator 1920. A spatial split adds the two endpoint numerators for the replacement row and doubles every other row, doubling the common denominator. Time splits preserve the matrix.

Replay.lowerFits and Replay.windowFits check all 2,075 neighborhood leaves using integer cross products. Replay.assemble proves that this test implies the required real inequalities and that the geometry agrees with the subdivision rules in Cell.Certified. The two tree counts are 76,319 and 2,509. The exact midpoint in the order variable is used in Replay.Prices. At a weighted leaf, geometry returns true and Prices requests a proof of the real inequalities at the two endpoints and five vertices. This separation matters. A successful geometry check does not verify any weighted leaf.

## 25. Quadratic support and strict tangents

Support45.quadratic proves Transition.Support without a Hessian hypothesis. On the oriented symmetric line the log likelihood ratio of an atom with heavy count $j$ is $4L+jD$, where $L$ is the light-coordinate log change and $D$ is the change of log odds. Let $\mu$ be the tilted heavy-count mean at the rational witness. The wide dyadic bound implies $1.22\le\mu\le1.24$. Integrality gives $(j-1)(j-2)\ge0$ and thus a variance of at least $(\mu-1)(2-\mu)\ge0.17$. For $|D|\le1/50$, squaring the exponential tangent at half the centered argument gives
$$
\log\mathbb E\exp(aD(j-\mu))\ge\log(1+31D^2/4)\ge15D^2/2.
$$
Normalization costs at most $4aD^2/8$ after subtracting the linear term. This leaves enough for the required $2D^2/5$.

Collar.uniform and Collar.biased prove the two strict supporting tangent inequalities in centered log coordinates. The proof uses the scalar bound
$$
e^x-1-x\ge(49/100)\min(1,e^x)x^2.
$$
Repeated bisection increases the coefficient by the recursion $c\mapsto c/2+1/4$. Apply this bound to the log ratio of the two tilted count laws. For the input contribution, centered log differences have magnitude at most $1/50$, where the exponential remainder is bounded by $(11/20)x^2$. The resulting comparison reduces to a finite quadratic form with one arbitrary scalar shift.

The transfer from either point to the center costs at most $\sigma^{4a}$ in the count probabilities. For uniformity, the five collision-free counts and the 30 counts with a single double give a quadratic coefficient $1+21\,2^{-a}$ before normalization. For the biased center, retain the four counts with a single heavy symbol and three distinct light symbols and the six with a double heavy symbol and two distinct light symbols. Their individual scaled weights are at least $19/20$ and $9/50$, respectively. The two quadratic identities are checked by kernel enumeration and ring arithmetic. Strictness follows because two distinct normalized positive laws have nonzero centered log difference.

**Remaining input.** Replay.fromPrices proves the strict global bracket, exact six-list classification, the two adjacent regimes and the unique count-form contact from Replay.Weighted alone. This proposition requires weighted inequalities on 36,112 lower leaves and 1,228 window leaves. The external interval verifier checks them. Section 26 gives a sufficient integer condition for Replay.Weighted. The separate all-order strict local assertion and conversion to the displayed grouped equations are also outside this implication.

## 26. From integer witnesses to real weighted prices

The single-file count proof now includes the arithmetic lemmas used in the standalone integer tests. Its additional declarations give a sufficient condition involving only natural numbers for the remaining weighted inputs. In particular, no assertion about transcendental functions is left as a parameter of Replay.fromIntegers.

Let $K=2^{64}/\log 2$. PriceBounds.lower and PriceBounds.upper verify the normalization and rounding directions for a positive natural argument. PriceBounds.upperU applies the rounded square-root recursion to the four nonconstant terms of the uniform score. It proves an upper bound for $K\log U(a)$ at $a=n/t$, where $U$ is the uniform score divided by the common peak factor $(24/625)^a$.

At a vertex with coordinates $x_i/D$, the integer lower bound on the scaled log mass after dividing by $24/625$ is
$$
  G(z)-B(z)=\operatorname{low}(625)-\operatorname{high}\Big(\prod_i z_i!\Big)
     +\sum_i z_i\big(\operatorname{low}(x_i)-\operatorname{high}(D)\big).
$$
The two parts are kept on opposite sides of the natural-number comparison to avoid truncating a negative logarithm. This bound uses separate enclosures for the numerator and denominator of the factorial term. The earlier diagnostic samples in HardCases.lean instead use a direct enclosure of their ratio.

With $W=\sum_z w_z$, PriceBounds.test checks
$$
 t\sum_z w_z\operatorname{high}(w_z)+n\sum_z w_z B(z)+Wt\operatorname{top}(n,t)
 <
 Wt\operatorname{low}(W)+n\sum_z w_z G(z).
$$
Zero weights make zero contributions. PriceBounds.payout clears the denominators and cancels the common peak factor. PriceBounds.paidPrice uses the same integer weights for all five vertices and both orders. The proof sums over the complete list of 70 outcomes and invokes the exact multinomial and uniform power identities.

PriceBounds.checkAt locates a weighted rank by counting weighted leaves in the left subtree. Only a time cut changes the order, and only a spatial cut changes the common coordinate denominator. PriceBounds.bills_sound is an induction over the actual split constructors. The packing function extracts 50 bits per address. A collision of addresses could restrict the possible weights, but could never produce an incorrect positive result because the normalized weight is evaluated separately on every count.

The kernel evaluates windowAt 782 and lowerAt 34424 directly on the concrete trees. PriceBounds.toWeighted inserts these results and requires integer witnesses at the other 37,338 ranks. Replay.fromIntegers then gives the same conclusions as Replay.fromPrices under this reduced condition. The archived external codebook includes every rank. Running the Python verifier does not discharge the Lean hypothesis.
