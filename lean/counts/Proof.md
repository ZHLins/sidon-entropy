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
