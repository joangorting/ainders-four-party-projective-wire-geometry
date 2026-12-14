# The Projective Geometry of Four-Party Wire Prices and Exact Tensor Restriction Rates

**Ainders Math Lab (`ainders.dk`)**  
**Date:** December 14, 2026  
**Version:** `1.0.0` (Lean `v4.34.1` + Exact Arithmetic Verification Suite)

---

## Abstract

We characterize the six pairwise wire prices of Strassen spectral points on four labeled parties over an arbitrary field $k$ up to a single common nonnegative scalar, and apply this projective geometry to determine exact limiting asymptotic restriction rates between coherent direct sums of four-party wire-multigraph tensors.

1. **Complete projective four-party wire geometry (Theorem 1).** Over every field $k$, the cone of nonnegative scalar multiples $s\,d_F \in \mathbb{R}_{\ge 0}^6$ of the pairwise wire-distance vectors $d_F(i,j) = \log_2 F(E_{ij}(2))$ of Strassen spectral points $F$ coincides with the cone $\mathcal{C}_4$ of four-point $\mathrm{CAT}(0)$ pseudometrics (Gromov's weighted quadrilateral / $\boxtimes$-condition), and equivalently with the cone of arrays realizable as pairwise Euclidean distances of four planar sites plus at most one singleton-cut term $L\chi_v$ ($L \ge 0$). Moreover, for any prescribed pair of distinct labels, the pendant party $v$ may be chosen among the two endpoints of that pair.
2. **Arbitrary-characteristic singleton spectral interpolation (Theorem 2).** To establish sufficiency in Theorem 1 directly in Lean `v4.34.1` over every field $k$ (including $\operatorname{char}(k) = 2$), we prove in the finite-array restriction semiring that for any finite nonempty party set $J$, any additional party $v \notin J$, any spectral point $F$, and any $t \in [0,1]$, there exists a single spectral point $G$ satisfying $G(T) \le F(T)^{1-t} R_v(T)^t$ on *every* tensor $T$, with equality on all tensors trivial at $v$ and on all binary wires incident to $v$. Universal equality fails over every field: a two-tensor counterexample (Proposition 2.1) rules out global equality on $E_{vi}(2)$ and $\mathbf{1} \oplus E_{vi}(2)$.
3. **Exact operational restriction rates and two separating wire-multigraph examples (Theorems 3–5).** For fixed finite coherent lists $S, T$ of four-party wire-multigraph rows ($|S|, |T| \ge 2$) with connected target union and integer $q \ge 2$, the limiting asymptotic restriction rate as $q \to \infty$ equals the minimum ratio of peak linear costs over $\mathcal{C}_4 \setminus \{0\}$, with explicit finite-$q$ logarithmic windows. Two explicit pairs show why arbitrary edge multigraphs go beyond perfect-matching sums:
   - a pair whose unique projective optimizer is the strictly non-Euclidean, strictly non-tree array $(2,2,2,4,3,3)$ ($4\det(\mathrm{Gram}) = -16 < 0$), with exact rational limiting rate $3/4$; and
   - a planar-witness pair (four scaled single-edge source flags versus the path $C-A-B-D$ and empty flag) whose exact limiting rate $2/(1+M) = 0.397011040747530685\dots$ is an irreducible degree-$8$ algebraic number ($M^8 - 50M^6 + 1017M^4 - 7720M^2 + 1568 = 0$, $M = 4.037643276202614\dots$).
4. **Perfect-matching projection, exact quadratic-radical evaluation, and cubic non-attainment (Theorems 6–8).** Projecting $\mathcal{C}_4$ onto the three perfect-matching sums yields the acute-triangle cone $K = \{d \in \mathbb{R}_{\ge 0}^3 : 2\max_i d_i^2 \le \sum_i d_i^2\}$. For every fixed finite matching-tensor pair $(S, T)$ whose target occupies at least two matching columns (a substantive condition: uncovered pairs can have transcendental limit $\log 2 / \log 3$), the exact limiting rate is attained at one of at most $3 + \binom{|S|}{3} + 6\binom{|S|}{2}$ explicit candidate rays of algebraic degree at most $2$, implemented in a zero-dependency quadratic-radical solver (`python/exact.py`). Over balanced (equal-marginal, equal-height) pairs with at least two occupied target columns, the family infimum of fixed-pair limiting rates is the unique real root $r_* = 0.887177773041099337\dots$ of the irreducible cubic $53r^3 - 95r^2 + 73r - 27 = 0$, approached strictly from above by an explicit equal-marginal ladder ($r_{3,1} = 13/14$, $r_{4,1} = (99+8\sqrt{6})/129$, $r_{5,2} = 21/23$, $r_{10,4} \approx 0.899423$, $r_{28,12} \approx 0.891616$, plus a finite $29$-flag marked certificate strictly below $0.90$ at $q=128$), yet **never attained by any fixed finite covered matching pair** because $\deg_{\mathbb{Q}}(r_*) = 3 > 2$.

All core geometric, interpolation, operational-rate, algebraic-degree, non-attainment, and octic convergence theorems are machine-checked in a single collision-free $45$-module Lean `v4.34.1` formalization (`lean/`, `-DwarningAsError=true`, zero `sorry`, exclusively `[propext, Classical.choice, Quot.sound]`), accompanied by three zero-dependency Python verification suites.

---

## 1. Model, Conventions, and Quantifiers

Throughout this paper, $k$ is an arbitrary field (no characteristic or cardinality assumption), and we work in the finite-array tensor restriction semiring of OpenAI's pinned `openai/math` formalization (commit `0a7d702ba75db81ba09de7600adeefcd637588c1`, Lean `v4.34.1`, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`).

### 1.1 Parties, wires, and spectral distances
- For four fixed labeled parties $A, B, C, D$ (indexed `0, 1, 2, 3` in Lean), we fix the six-edge order
  $$(e_1, e_2, e_3, e_4, e_5, e_6) = (AB,\ AC,\ AD,\ BC,\ BD,\ CD).$$
- For distinct parties $i,j$ and an integer $q \ge 2$, $E_{ij}(q)$ denotes the $q$-level identity wire between parties $i$ and $j$, trivial at all other parties.
- A **Strassen spectral point** $F$ on a finite party set $I$ over $k$ is a restriction-monotone, additive ($\oplus$), multiplicative ($\otimes$) map $F : \mathrm{Tens}_k(I) \to \mathbb{R}_{\ge 0}$ with $F(\mathbf{1}) = 1$ and $F(0) = 0$.
- The **pairwise wire distance** of $F$ is
  $$d_F(i,j) := \log_2 F(E_{ij}(2)) \in [0, 1] \quad (i \ne j), \qquad d_F(i,i) := 0.$$
  Absolute wire distances satisfy $d_F(i,j) \le 1$, whereas projective wire-price arrays $s\,d_F$ ($s \ge 0$) allow a single common nonnegative scalar $s$. Note that the zero array $0 \in \mathbb{R}_{\ge 0}^6$ belongs to the projective cone (via $s = 0$), whereas every actual Strassen spectral point on four parties satisfies $\sum_{i<j} d_F(i,j) > 0$ only when non-trivial (indeed flattening-rank points have $\sum d = 3$, and for connected target unions we control the uniform spectral floor directly below).
- For any party $v \in \{A,B,C,D\}$, the **singleton-cut distance** $\chi_v \in \{0,1\}^6$ equals $1$ on the three edges incident to $v$ and $0$ on the three edges opposite to $v$. It is the wire distance of the flattening-rank spectral point $R_v(T) := \operatorname{rank}_v(T)$.

### 1.2 Coherent direct sums and exact asymptotic restriction rates
- A **wire-multigraph row** on $\{A,B,C,D\}$ is $w \in \mathbb{Z}_{\ge 0}^6$. For an integer $q \ge 2$, $M_q(w) := \bigotimes_{r=1}^6 E_{e_r}(q)^{\otimes w_r}$.
- Given a finite list $S = (w^{(1)}, \dots, w^{(m)})$ of rows with fixed party labels (repeated rows are counted with their list multiplicity at every finite $q$), its **coherent direct sum** at integer $q \ge 2$ is
  $$S_q := \bigoplus_{\alpha=1}^m M_q(w^{(\alpha)}).$$
  For the operational rate theorems we assume fixed finite lists with $m = |S| \ge 2$ and $n = |T| \ge 2$ flags on each side, together with the relevant **coverage hypothesis**:
  - for general six-edge lists $T$, the union of edges appearing with positive multiplicity in $T$ is **connected** on $\{A,B,C,D\}$;
  - for matching lists $T \subset \mathbb{Z}_{\ge 0}^3$, **at least two** of the three matching columns are occupied by positive entries in $T$ (`MatchPrice.cover T`). Note that for matching tensors, occupying at least two columns is *strictly weaker* than occupying all three columns (e.g., $\{(1,0,0), (0,1,0)\}$ has a connected edge union on $\{A,B,C,D\}$ while leaving column $3$ absent) and is the exact necessary and sufficient condition for $H_T(d) > 0$ on $K \setminus \{0\}$.
- For tensors $X, Y \in \mathrm{Tens}_k(I)$, we write $Y \le X$ (or $X \ge Y$) when $Y$ is a restriction of $X$. The **exact asymptotic restriction rate** is the copy supremum
  $$R(X \to Y) := \sup\left\{ \frac{j}{\ell} \;\middle|\; j \in \mathbb{Z}_{\ge 0},\; \ell \in \mathbb{Z}_{>0},\; X^{\otimes \ell} \ge Y^{\otimes j} \right\},$$
  using the $j/\ell$ convention ($\ell$ copies of $X$ restrict to $j$ copies of $Y$). Under our coverage hypotheses, the set of feasible ratios $j/\ell$ is nonempty and uniformly bounded above (so $R_q(S_q \to T_q) \in [0, \infty)$ is well-defined and finite in $\mathbb{R}$, and the $j \ge 0$ and $j > 0$ suprema coincide whenever $R_q > 0$).
- We keep strictly distinct: (i) the finite-$q$ rate $R_q(S_q \to T_q)$, (ii) the **fixed-pair limit** $\Lambda(S, T) := \lim_{q \to \infty} R_q(S_q \to T_q)$, and (iii) the **family infimum** $\inf_{(S,T) \in \mathcal{F}} \Lambda(S, T)$.
- For $d \in \mathbb{R}_{\ge 0}^6$ and list $S$, the **peak linear cost** is $H_S(d) := \max_{w \in S} \langle w, d \rangle$. Whenever $H_T(d) > 0$ on $\mathcal{C} \setminus \{0\}$, we set $\Phi_{\mathcal{C}}(S, T) := \inf_{d \in \mathcal{C} \setminus \{0\}} H_S(d)/H_T(d)$.

---

## 2. Complete Projective Geometry of Four-Party Wire Distances

Let $\mathcal{C}_4 \subseteq \mathbb{R}_{\ge 0}^6$ denote the set of four-point pseudometrics $d$ on $\{A,B,C,D\}$ satisfying the **weighted quadrilateral ($\boxtimes$) inequality**: for all (not necessarily distinct; repeated labels involve at most three points and follow automatically from the triangle inequality) labels $(i,j,k,l)$ and all $a,b,c,e \ge 0$ with $a+b = c+e$,
$$ab\,d_{ij}^2 + ce\,d_{kl}^2 \;\le\; ac\,d_{ik}^2 + ae\,d_{il}^2 + bc\,d_{jk}^2 + be\,d_{jl}^2. \tag{1}$$
By Gromov's four-point criterion (Toyoda, *An intrinsic characterization of five points in a CAT(0) space*, Theorems 1.5 and 1.7, `arXiv:1907.09074`), (1) characterizes precisely the four-point pseudometrics embedding isometrically into a $\mathrm{CAT}(0)$ space (passing to the metric quotient when zero distances occur).

### Theorem 1 (Projective Equivalence of Four-Party Wire Prices; `lean/Target.lean`–`lean/Wire.lean`, `lean/Discharge.lean`)
*Over every field $k$, the following three subsets of $\mathbb{R}_{\ge 0}^6$ are equal:*
1. *(Projective spectral wire prices)* $\bigl\{ s\,d_F \;\big|\; s \ge 0,\; F \text{ is a Strassen spectral point on } \{A,B,C,D\} \text{ over } k \bigr\}$;
2. *(Four-point $\mathrm{CAT}(0)$ cone)* $\mathcal{C}_4$, the set of pseudometrics satisfying (1);
3. *(Planar plus one singleton cut)* $\bigl\{ d_{\mathrm{Euc}}(P) + L\chi_v \;\big|\; P : \{A,B,C,D\} \to \mathbb{R}^2,\; L \ge 0,\; v \in \{A,B,C,D\} \bigr\}$.

*Moreover, for any $d \in \mathcal{C}_4$ and any prescribed pair of distinct labels $\{u,w\} \subset \{A,B,C,D\}$, there exists a representation (3) with $v \in \{u,w\}$. Thus at least three of the four labels can serve as the pendant label $v$ (allowing $L = 0$).*

### Proof of $(1) \Rightarrow (2)$
By `OAI.Computability.VPVNP.WireTensor.SpectralPoint.catZero_embedding` (pinned commit `0a7d702ba75d`), every spectral point $F$ realizes its wire pseudometric $d_F$ in a $\mathrm{CAT}(0)$ space. For $a+b=c+e>0$, normalize to $a+b=c+e=1$, place $p$ at parameter $b$ on a geodesic $ij$ and $q$ at parameter $e$ on a geodesic $kl$, and apply squared-distance comparison along $kl$ and then $ij$:
$$0 \le d(p,q)^2 \le c\,d(p,k)^2 + e\,d(p,l)^2 - ce\,d_{kl}^2 \le ac\,d_{ik}^2 + bc\,d_{jk}^2 + ae\,d_{il}^2 + be\,d_{jl}^2 - ab\,d_{ij}^2 - ce\,d_{kl}^2.$$
Scaling by $s^2 \ge 0$ preserves (1) for all $s\,d_F$, and $a+b=c+e=0$ gives $0 \le 0$. $\square$

### Proof of $(2) \Rightarrow (3)$ (Checked crossing argument; `lean/Angles.lean`, `lean/Flatten.lean`, `lean/Plane.lean`, `lean/Split.lean`)
Let $d \in \mathcal{C}_4$. For $a \in \mathbb{R}^4$ with $\sum_i a_i = 0$, set $E(a) := \sum_{i<j} a_i a_j d_{ij}^2$. Inequality (1) forces $E(a) \le 0$ whenever $a$ has two positive and two negative entries (and by continuity whenever at most two entries have each sign). Hence if $E$ takes any positive value on $\{\sum a_i = 0\}$, after negation if needed there is a positive-energy vector with **one** negative entry at a single label $O$ and three positive entries elsewhere. If $E \le 0$ everywhere, pick any label $O$.

Given any prescribed pair $\{u, w\}$, pick $B \in \{u, w\} \setminus \{O\}$ as our pendant label $v = B$, and let $C, D$ be the other two labels. Write
$$r = d_{OB},\quad s = d_{OC},\quad t = d_{OD},\qquad u = d_{BC},\quad v = d_{BD},\quad w = d_{CD}.$$
- **Zero radius ($r = 0$, $s = 0$, or $t = 0$):** Two labels coincide in the metric quotient and the remaining three distances obey the triangle inequality, so $d$ embeds directly in $\mathbb{R}^2$ with $L = 0$.
- **Positive radii ($r, s, t > 0$):** Define the comparison cosines at $O$:
  $$x = \frac{r^2 + s^2 - u^2}{2rs},\qquad y = \frac{r^2 + t^2 - v^2}{2rt},\qquad z = \frac{s^2 + t^2 - w^2}{2st} \in [-1, 1],$$
  and put
  $$D := 1 + 2xyz - x^2 - y^2 - z^2, \qquad Q(a,b,c) := a^2 + b^2 + c^2 + 2xab + 2yac + 2zbc,$$
  so $E(-a-b-c, a, b, c) = -Q(ra, sb, tc)$.
  - **Planar case ($D = 0$):** Choose signed sines $p, q \in [-1, 1]$ with $p^2 = 1-x^2$, $q^2 = 1-y^2$, and $pq = z - xy$. The four planar points $(0,0)$, $(r,0)$, $(sx, sp)$, $(ty, tq)$ realize $d$ with $L = 0$.
  - **Nonzero determinant ($D \ne 0$):** First note that both $x < 1$ and $y < 1$ (if $x = 1$ then $D = -(y-z)^2 \le 0$, and in fact if $D < 0$ we also rule out $x = 1$ below). If $D < 0$, then $Q$ takes a negative value on a nonnegative vector by our choice of $O$. Completing the square (`Six.opposite`),
    $$Q(a,b,c) = \bigl(a + x(b-c)\bigr)^2 + (1-x^2)(b-c)^2 + 2(x+y)ac + 2(1+z)bc,$$
    shows that $x + y \ge 0$ would force $Q \ge 0$ on $\mathbb{R}_{\ge 0}^3$; by symmetry, **all three pair sums** $x+y$, $x+z$, $y+z$ are strictly negative (hence $x, y, z < 1$). Now parameterize the shortening of $(r, u, v)$ by $\eta \ge 0$ via
    $$L(\eta) := r - \frac{r}{1 + \eta} \in [0, r), \qquad x'(\eta) = x + X\eta, \qquad y'(\eta) = y + Y\eta,$$
    where the two slopes
    $$X := \frac{(s+u-r)(s-u+r)}{2rs} \ge 0, \qquad Y := \frac{(t+v-r)(t-v+r)}{2rt} \ge 0$$
    are nonnegative by the triangle inequalities (`Six.adjust` verifies nonnegativity of the shortened lengths $r-L, u-L, v-L$ and exact cosine identities at every $\eta$).
    - **Both-zero-slope branch ($X = Y = 0$):** Since $r, s, t > 0$ and the triangle inequalities hold, $X = Y = 0$ forces $u = r + s$ and $v = r + t$ (since $D \ne 0$ excludes $u = s - r$ and $v = t - r$ if $r$ could vanish, and collapsing $B$ onto $O$ with $L = r$ gives shortened distances $(0, s, t, s, t, w)$, a planar triangle with repeated vertex $B = O$).
    - **Negative-$D$ crossing ($D < 0$, $\max(X, Y) > 0$):** Stop at the first $\eta_1 > 0$ where $\max(x' + y',\, x' + z,\, y' + z) = 0$. On $[0, \eta_1]$, all cosines remain in $[-1, 1]$. At $\eta_1$, if $x' + y' = 0$ then $z \le -|x'|$, giving $D(\eta_1) = (1 + z)(1 - z - 2(x')^2) \ge 0$ (and symmetrically if $x' + z = 0$ or $y' + z = 0$).
    - **Positive-$D$ crossing ($D > 0$, $\max(X, Y) > 0$):** Stop at the first $\eta_1 > 0$ where $\max(x'(\eta_1), y'(\eta_1)) = 1$. At $\eta_1$, $D(\eta_1)$ reduces to minus a square ($\le 0$).
    - In both nonzero-$D$ cases, continuity of $D(\eta)$ on $[0, \eta_1]$ gives a root $\eta_* \in (0, \eta_1]$ with $D(\eta_*) = 0$ (`Six.hit`, `Six.flatten`, `Six.realize`), yielding a planar realization of $d - L(\eta_*)\chi_B$. $\square$

### Proof of $(3) \Rightarrow (1)$
Given $d = d_{\mathrm{Euc}}(P) + L\chi_v$ with $P : \{A,B,C,D\} \to \mathbb{R}^2$ and $L \ge 0$:
- If $P$ is constant ($d_{\mathrm{Euc}}(P) = 0$), then $d = L\chi_v = L\,d_{R_v}$ (including $s = 0$ when $L = 0$).
- If $P$ is nonconstant, group coincident labels onto the occupied planar sites (`lean/SiteBridge.lean`). By `OAI.Hierarchy.HasSpectralFlat.plane k` (`OAI/Hierarchy/Flat.lean`, line 34, in pinned commit `0a7d702ba75d`), there exist $s > 0$ and a Strassen spectral point $F$ over $k$ with $s\,d_F = d_{\mathrm{Euc}}(P)$.
- Applying **Theorem 2** below at $\theta = \frac{L}{s + L} \in [0, 1]$ yields a single Strassen spectral point $G$ over $k$ with $d_G = (1-\theta)d_F + \theta\chi_v$, hence $(s+L)d_G = d$. $\square$

---

## 3. Arbitrary-Characteristic Singleton Spectral Interpolation

### Theorem 2 (Singleton Interpolation with a Global Bound; `lean/Strong.lean`, `lean/Interpolate.lean`, `lean/Discharge.lean`)
*Fix an arbitrary field $k$, a finite nonempty set $J$ of parties, and an additional party $v \notin J$. Let $F$ be a Strassen spectral point on $J \cup \{v\}$ over $k$, let $R_v$ be the flattening-rank spectral point at $v$, and fix $t \in [0,1]$. Define $w(T) := F(T)^{1-t} R_v(T)^t$ (with $w(0) = 0$). Then there exists a single Strassen spectral point $G$ on $J \cup \{v\}$ over $k$ such that:*
1. $G(T) \le w(T)$ *for **every** tensor $T$ on $J \cup \{v\}$;*
2. $G(T) = w(T)$ *for every tensor $T$ with a trivial factor at $v$ (every embedded $J$-party tensor $\overline{D}$; on a nonzero such tensor, $w(\overline{D}) = F(\overline{D})^{1-t}$, and on $0$ both sides vanish);*
3. $G(E_{vi}(2)) = w(E_{vi}(2)) = F(E_{vi}(2))^{1-t} \cdot 2^t$ *for every $i \in J$. In particular,*
   $$d_G(i,j) = (1-t)d_F(i,j) + t\,\mathbf{1}_{v \in \{i,j\}} \qquad (\forall\, i \ne j).$$

*(Note: `Interpolate.simultaneous` proves all three clauses for the same spectral point $G$; `Discharge.interpolate` exports the relabeled wire-distance law, and `Discharge.anchor` proves `TestSix.Anchor k` unconditionally over every field $k$. No continuous selection in $t$ or uniqueness of $G$ is asserted.)*

### Proposition 2.1 (Failure of Universal Equality; `lean/Boundary.lean`)
*Over every field $k$ and any three distinct parties $v, i, j$, take $F = R_j$, $t = 1/2$, and $E = E_{vi}(2)$. No Strassen spectral point $G$ satisfies $G(T) = F(T)^{1/2} R_v(T)^{1/2}$ simultaneously on $E$ and $\mathbf{1} \oplus E$.*

*Proof (`AnchorProof.obstruction`).* Equality on $E$ gives $G(E)^2 = 1 \cdot 2 = 2$, while equality on $\mathbf{1} \oplus E$ gives $(1 + G(E))^2 = 2 \cdot 3 = 6$, forcing $G(E) = 3/2$ and contradicting $G(E)^2 = 2$. $\square$

### Proof of Theorem 2 (`lean/Average.lean` through `lean/Discharge.lean`)
Define the star hub $H := \bigotimes_{i \in J} E_{vi}(2)$.
1. **Small-rank summand removal (`Balanced.lean`).** Let $A = L \cdot H^{\otimes e} \otimes \overline{D}$ for $L \in \mathbb{N}_{>0}$, $e \in \mathbb{N}_{>0}$, and any embedded old tensor $\overline{D}$. Its central leg at $v$ has dimension $N = L \cdot 2^{e|J|}$ (indexed by $L$ selector tags and an alphabet of size $2^e$ per leaf $i \in J$). If $A \le X \oplus Y$ and $2 R_v(Y) \le N$, then $A \le (n+1) \cdot X$ whenever $2^n > N$:
   - Write the flattened array of $A$ (in its fixed format) as an image of $X$ plus an error whose columns lie in a subspace $W \subseteq k^N$ with $\dim W \le N/2$. Given two approximations with error subspaces $U, W$, choosing a projection $P$ onto $W$ killing a complement of $U \cap W$ inside $U$ and combining $P$ on the first with $I - P$ on the second (`Columns.joinCan`) produces an error in $U \cap W$ while adding costs (`Cover.repair` iterates this step).
   - Let $\mathcal{S}$ be the finite family of attainable safe images of $W$ under linear automorphisms of $k^N$ preserving the ternary cube $\{0, 1, -1\}^N$ with cost-$1$ approximations. Tag permutations (acting identically across all leaves) and independently controlled leaf-coordinate automorphisms (canceled at the corresponding leaf by the inverse transpose) permute $\mathcal{S}$ (`Columns.lean`, `Transfer.lean`).
   - **Arbitrary-characteristic irreducibility (`Moves.lean`, `Simple.lean`).** These cube-preserving automorphisms have no nontrivial common invariant subspace over *any* field $k$: in $\operatorname{char}(k) \ne 2$, subtracting a sign flip and dividing by $2$ isolates a coordinate; in $\operatorname{char}(k) = 2$, the shear involution $S_{ab}$ sending $x_a \mapsto x_b - x_a$ ($b \ne a$, fixing other coordinates) satisfies $S_{ab} - I = E_{ba}$ (off-diagonal matrix unit), and the explicit product
     $$(S_{ad} - I)(S_{da} - I) = E_{aa}$$
     gives diagonal matrix units (`Moves.units`, `Simple.simple`). Independent $\mathbb{F}_2$ controls in `python/verify_finite_controls.py` check $6,834$ subspace averages across $67$ subspaces and confirm that swap-only actions fail while shears succeed.
   - **Supermodular subspace halving (`Average.splitter`).** The integer function $\Psi(U) := \sum_{W' \in \mathcal{S}} (2\dim(U \cap W') - \dim U)$ is supermodular by $\dim(U+V) + \dim(U \cap V) = \dim U + \dim V$ and $(U \cap W') + (V \cap W') \subseteq (U+V) \cap W'$. A maximizer of greatest dimension is invariant under every generator permuting $\mathcal{S}$, hence equals $\{0\}$ or $k^N$, both giving $\Psi \le 0$. Thus some $W' \in \mathcal{S}$ halves $\dim U$; iterating $n$ steps with $2^n > N$ reduces the error dimension to $0$.
2. **Compactness and two-pile amplification (`Weight.lean`–`Interpolate.lean`).** It suffices to find $g$ in the compact Strassen spectrum satisfying $g(z)\,w(H\overline{D}) \le g(H\overline{D})\,w(z)$ for all nonzero $z$ and all nonzero old $\overline{D}$. If none existed, compactness supplies finitely many violating pairs $(z_i, \overline{D}_i)$ ($i = 1, \dots, m$) and $\delta > 0$. Clearing old denominators to $A = H\prod_i \overline{D}_i$ and $x_i = z_i \prod_{j \ne i} \overline{D}_j$, raising to $e$ with $(1+\delta)^e > 8m$, and applying pinned `ExtensionAmplification.amplificationWeights` (`OAI/Computability/VPVNP/ExtensionAmplification.lean`, line 70) yields $Z = L A^{\otimes e}$ and $y_i = c_i x_i^{\otimes e}$ strictly dominating $Z$ at every spectral point while $r := \sum_i w(y_i)/w(Z) < 1$. By `SpectralStrictComparison.tensor_strict_spectral_comparison`, $Z^{\otimes n} \le K(\bigoplus_i y_i)^{\otimes n}$ for a fixed $K$ and all $n$. Splitting the expanded terms into two piles $X, Y$ by the smaller of $F(\cdot)/F(Z^n)$ and $R_v(\cdot)/R_v(Z^n)$ gives $F(X)/F(Z^n) + R_v(Y)/R_v(Z^n) \le K r^n$ (summed over the expanded terms). Since the center dimension of $Z^{\otimes n}$ is $N_n = L^n 2^{ne|J|}$ and $R_v(Z^{\otimes n}) = N_n < 2^{Bn}$ for $B = L + e|J| + 2$, taking $n$ large enough gives $2 R_v(Y) \le N_n < 2^{Bn}$ and $(Bn+1)Kr^n < 1$. The removal lemma yields $Z^{\otimes n} \le (Bn+1) X$, contradicting $F(X)/F(Z^{\otimes n}) \le Kr^n < 1/(Bn+1)$. $\square$

---

## 4. Exact Operational Restriction Rates for Wire-Multigraph Tensors

### Theorem 3 (Exact Operational Rate Formula and Finite-$q$ Windows; `lean/LimitTarget.lean`, `lean/Graphs.lean`, `lean/Limit.lean`)
*Fix a field $k$ and two finite lists $S = (w^{(1)}, \dots, w^{(m)})$ ($m \ge 2$) and $T = (u^{(1)}, \dots, u^{(n)})$ ($n \ge 2$) of wire-multigraph rows in $\mathbb{Z}_{\ge 0}^6$ on $\{A,B,C,D\}$ such that the union of edges with positive multiplicity in $T$ is connected on $\{A,B,C,D\}$. Let $\Lambda(S, T) := \inf_{d \in \mathcal{C}_4 \setminus \{0\}} H_S(d)/H_T(d)$.*
1. *(Uniform target floor; `Six.floor`)* *Connectedness of the target edge union on $4$ vertices implies that every Strassen spectral point $F$ satisfies $\sum_{i<j} d_F(i,j) \ge 1$. On normalized nonzero pseudometrics $d \in \mathcal{C}_4$, $H_T(d) \ge \frac{1}{9}\sum_{r=1}^6 d_r$ (and for every actual spectral point $F$ over $k$, `Six.floor` proves $H_T(d_F) \ge \frac{1}{9}$, because every spectral point on four parties satisfies $\sum_{i<j} d_F(i,j) \ge 1$ by `OAI` wire normalization / flattening rank!).*
2. *(Explicit finite-$q$ lower window — unconditional over every field $k$; `Six.lower_window`)* *For every integer $q \ge 2$,*
   $$R_q(S_q \to T_q) \;\ge\; \frac{\Lambda(S, T)}{1 + 9 \frac{\log_2 n}{\log_2 q}} \;\ge\; \Lambda(S, T) - 9\,\Lambda(S, T)\,\frac{\log_2 n}{\log_2 q}$$
   *(handling the selector-overhead regime directly via `ExactRate.lower` and `Six.floor`).*
3. *(Explicit finite-$q$ upper window; `Six.upper_window`)* *For every integer $q \ge 2$ and every $d \in \mathcal{C}_4 \setminus \{0\}$ realized as $s\,d_F = d$ ($s > 0$),*
   $$R_q(S_q \to T_q) \;\le\; \frac{H_S(d) + s \frac{\log_2 m}{\log_2 q}}{H_T(d)}.$$
   *Hence $\lim_{q \to \infty} R_q(S_q \to T_q) = \Lambda(S, T)$ (`Six.convergence`, `Six.check_limit`).*

*Proof.* For any Strassen spectral point $F$ over $k$, additivity and monotonicity give
$$H_S(d_F) \;\le\; \log_q F(S_q) \;\le\; H_S(d_F) + \frac{\log_2 m}{\log_2 q}, \qquad H_T(d_F) \;\le\; \log_q F(T_q) \;\le\; H_T(d_F) + \frac{\log_2 n}{\log_2 q}.$$
Every actual spectral point $F$ on four parties satisfies $F(T_q) > 1$ (since $n \ge 2$, `ExactRate.value_gt_one`) and $H_T(d_F) \ge \frac{1}{9}$ (`Six.floor`: any spanning tree of the connected target union has $3$ edges, and triangle inequalities bound all $6$ pairwise distances in terms of the maximum edge weight on that spanning tree while $\sum d_F \ge 1$). Thus `ExactRate.prop_5_2` (from `tensor_strict_spectral_comparison`) immediately yields the explicit lower window (2). For the upper bound (3), Theorem 1 realizes every nonzero ray $[d] \in \mathcal{C}_4 \setminus \{0\}$ as $s\,d_F$ with $s > 0$, and $S_q^{\otimes \ell} \ge T_q^{\otimes j} \implies j/\ell \le \log_q F(S_q)/\log_q F(T_q) \le (H_S(d_F) + \log_q m)/H_T(d_F)$. Letting $q \to \infty$ gives $\lim_{q \to \infty} R_q(S_q \to T_q) = \Lambda(S, T)$. $\square$

---

## 5. Two Separating Wire-Multigraph Examples

### Theorem 4 (Example 1 — Unique Non-Euclidean, Non-Tree Optimizer of Exact Rate $3/4$; paper proof + `python/verify_six_wire.py`)
*In the six-edge order $(AB, AC, AD, BC, BD, CD)$, let*
$$S^{(1)} = \{6\cdot AB,\; 6\cdot AC,\; 6\cdot AD,\; 3\cdot BC,\; 4\cdot BD,\; 4\cdot CD\}, \qquad T^{(1)} = \{AB + AC + AD + BC + BD + CD,\; \emptyset\}.$$
*Then $\Lambda(S^{(1)}, T^{(1)}) = 3/4$, attained uniquely (up to positive scaling) on $\mathcal{C}_4 \setminus \{0\}$ at*
$$d^* = (2, 2, 2, 4, 3, 3).$$
*Moreover, $d^*$ is strictly non-Euclidean (the squared-distance Gram determinant based at $A$ is $-4$, i.e., $4\det(\mathrm{Gram}) = -16 < 0$) and strictly non-tree, and minimizing over either Euclidean metrics or metric trees gives a strictly larger rate than $3/4$.*

*Proof.* For any $d \in \mathcal{C}_4 \setminus \{0\}$ with source peak $P = H_{S^{(1)}}(d)$, the six source rows enforce the coordinate caps $d \le P\cdot(\frac{1}{6}, \frac{1}{6}, \frac{1}{6}, \frac{1}{3}, \frac{1}{4}, \frac{1}{4})$. Summing gives $H_{T^{(1)}}(d) = \sum_r d_r \le \frac{4}{3}P$, so $H_{S^{(1)}}(d)/H_{T^{(1)}}(d) \ge \frac{3}{4}$, with equality **if and only if** all six caps are tight simultaneously, i.e., $d = \frac{P}{12}(2,2,2,4,3,3)$! Feasibility of $d^* = (2,2,2,4,3,3) \in \mathcal{C}_4$ follows directly from the planar sites $A = (0,0)$, $B = (\frac{6}{5}, 0)$, $C = (-2, 0)$, $D = (\frac{1}{4}, \frac{\sqrt{63}}{4})$ (which have pairwise distances $(\frac{6}{5}, 2, 2, \frac{16}{5}, \frac{11}{5}, 3)$) plus singleton cut $L = \frac{4}{5}$ at party $B$. The Gram determinant based at $A$ is $-4 < 0$, and the three opposite-edge sums are $(5, 5, 6)$, violating Buneman's four-point condition. On the compact section $\{\sum d_r = 1\} \cap \mathcal{C}_4$, both the Euclidean subset (positive semidefinite Gram matrix) and the tree subset (Buneman four-point condition) are closed and exclude the unique minimizer $d^*/16$, so both restricted minima are strictly greater than $3/4$. $\square$

*(In `python/verify_six_wire.py`, an exhaustive check over $\{0,\dots,6\}^6$ — $117{,}649$ sextuples — identifies $17{,}245$ pseudometrics and $10{,}201$ satisfying (1), split $2{,}688$ with $3$ valid pendant labels and $7{,}513$ with $4$, and exhibits $(1,1,2,1,2,3)$ as an explicit witness in $\{0,\dots,6\}^6$ passing the triangle, unweighted quadrilateral, Ptolemy, and matching tests while failing (1). Note: `lean/Wire.lean` proves Theorem 1 in general; the specific $(2,2,2,4,3,3)$ example, determinant, and strict gaps are proved analytically above and verified in `python/verify_six_wire.py`.)*

### Theorem 5 (Example 2 — Planar Path-versus-Edges Pair with Irreducible Degree-$8$ Octic Rate; `lean/Octic.lean`, `lean/KiteTarget.lean`, `lean/Kite.lean`, `python/verify_six_wire.py`)
*Consider the four-party wire-multigraph pair formalized in `lean/KiteTarget.lean` and `lean/Kite.lean` (source: four scaled single-edge flags; target: the path $C-A-B-D$ together with the empty flag):*
$$S^{(2)} = \{2\cdot AB,\; 2\cdot AD,\; BC,\; CD\}, \qquad T^{(2)} = \{AC + BD + AB,\; \emptyset\}.$$
1. *(Exact octic limit; formalized in `Kite.result`)* *Over every field $k$ (under `HasSpectralFlat k 2`, discharged via `--plane`),*
   $$\lim_{q \to \infty} R_q\bigl(S^{(2)}_q \to T^{(2)}_q\bigr) = \frac{2}{1 + M} = 0.397011040747530685\dots,$$
   *where $M > 0$ satisfies $P_8(M) := M^8 - 50 M^6 + 1017 M^4 - 7720 M^2 + 1568 = 0$, realized by an explicit planar configuration ($L = 0$).*
2. *(Exact isolation and irreducibility over $\mathbb{Q}$; paper proof + `python/verify_six_wire.py`)* *Explicitly,*
   $$4.037643276202614090\dots < M < 4.037643276202614091\dots, \qquad 0.397011040747530 < \frac{2}{1+M} < 0.397011040747531.$$
   *The polynomial $P_8(M)$ is irreducible over $\mathbb{Q}$ of exact degree $8$, so $\deg_{\mathbb{Q}}(2/(1+M)) = 8$.*

*Proof of optimization, isolation, and irreducibility.* Write $L = H_{S^{(2)}}(d)/2$, so the four source caps are $d_{AB} \le L$, $d_{AD} \le L$, $d_{BC} \le 2L$, $d_{CD} \le 2L$. For any $u, v > 0$ with $u + v = 2$, applying the weighted quadrilateral inequality (1) with weights $(u, v, 1, 1)$ gives
$$uv\,d_{AC}^2 + d_{BD}^2 \;\le\; (2u + 8v)L^2.$$
By weighted Cauchy–Schwarz, $d_{AC} + d_{BD} \le \sqrt{(1 + \frac{1}{uv})(2u + 8v)}\,L = \sqrt{(1 + \frac{1}{uv})(16 - 6u)}\,L$. Minimizing $(1 + \frac{1}{u(2-u)})(16 - 6u)$ over $u \in (0, 2)$ sets its derivative numerator $g(u) := 3u^4 - 12u^3 + 15u^2 - 16u + 16 = 0$, whose unique root in $(1.53, 1.54)$ gives $M = \sqrt{(1 + \frac{1}{uv})(16 - 6u)}$ (`Octic.lean` proves $P_8(M) = 0$), hence $H_{T^{(2)}}(d) = d_{AB} + d_{AC} + d_{BD} \le (1 + M)L$ and $H_{S^{(2)}}/H_{T^{(2)}} \ge 2/(1+M)$. Equality at $L=1$ is attained by the planar sites $A = (-x, 0)$, $B = (0, t)$, $C = (y, 0)$, $D = (0, -t)$ where $x = 1/\sqrt{1+u^2}$, $t = ux$, $y = t/(2-u)$, giving $M = x + y + 2t$ (`Kite.witness`). On $[l, h] = [4.03764, 4.03765]$, $P_8$ changes sign while $P_8'(m) \ge 8l^7 - 300h^5 + 4068l^3 - 15440h > 23{,}450 > 0$, proving unique root isolation (and injectivity of $2/(1+m)$). Modulo $5$, $P_8(X) \equiv X^8 + 2X^4 + 3 \pmod{5}$; repeated squaring in $\mathbb{F}_5[X]/(P_8)$ yields $X^{25} \equiv 3X \pmod{5, P_8}$ (`verify_six_wire.py`), so every root $\alpha$ in $\overline{\mathbb{F}}_5$ is nonzero with $\alpha^{5^4} = -\alpha \ne \alpha$ and $\alpha^{5^8} = \alpha$, proving its Frobenius orbit has length $8$ and hence $P_8$ is irreducible over $\mathbb{F}_5$ and $\mathbb{Q}$. $\square$

---

## 6. Projection to Perfect-Matching Sums and Exact Quadratic-Radical Evaluation

Restrict to **perfect-matching rows** $(a_1, a_2, a_3) \in \mathbb{Z}_{\ge 0}^3$. Under the fixed six-edge order $(AB, AC, AD, BC, BD, CD)$, a matching row embeds as
$$\iota(a_1, a_2, a_3) := (a_1,\ a_2,\ a_3,\ a_3,\ a_2,\ a_1) \in \mathbb{Z}_{\ge 0}^6,$$
corresponding to $E_{AB}(q^{a_1}) E_{CD}(q^{a_1}) \otimes E_{AC}(q^{a_2}) E_{BD}(q^{a_2}) \otimes E_{AD}(q^{a_3}) E_{BC}(q^{a_3})$. (In `MatchTarget.lean`, the three matching coordinates are labeled $(x, y, z) = (d_{AB}+d_{CD},\, d_{AD}+d_{BC},\, d_{AC}+d_{BD})$, differing from $(d_1, d_2, d_3)$ only by swapping the second and third coordinates; by $S_3$-symmetry of $K$ the cone and rates are invariant, and we note this coordinate dictionary explicitly whenever comparing with Lean.)

The singleton-cut $\chi_v$ projects to $(1,1,1)$ for every $v$, whereas the three balanced bipartition cuts $\{AB|CD\}$, $\{AC|BD\}$, $\{AD|BC\}$ project to $(0,2,2)$, $(2,0,2)$, $(2,2,0)$.

### Theorem 6 (Exact Projection Cone; `lean/MatchTarget.lean`, `lean/Rays.lean`, `lean/Check.lean`)
*The image $\pi(\mathcal{C}_4) \subset \mathbb{R}_{\ge 0}^3$ is the **acute-triangle cone***
$$K := \bigl\{ (d_1, d_2, d_3) \in \mathbb{R}_{\ge 0}^3 \;\big|\; d_1^2 \le d_2^2 + d_3^2,\; d_2^2 \le d_1^2 + d_3^2,\; d_3^2 \le d_1^2 + d_2^2 \bigr\} = \bigl\{ d \in \mathbb{R}_{\ge 0}^3 \;\big|\; 2\max_i d_i^2 \le d_1^2 + d_2^2 + d_3^2 \bigr\}.$$
*For every matching list $T \subset \mathbb{Z}_{\ge 0}^3$ with **at least two occupied columns** (`MatchPrice.cover T`), every $d \in K \setminus \{0\}$ satisfies*
$$H_T(d) \;\ge\; \frac{d_1 + d_2 + d_3}{4} \;>\; 0$$
*(since at most one coordinate can vanish in $K \setminus \{0\}$, the two largest coordinates satisfy $\max(d_i, d_j)$ for any occupied pair $\{i, j\}$ is at least $\frac{1}{4}(d_1 + d_2 + d_3)$, verified in `Envelope.lean`; note that the stronger inequality $H_T(d) \ge \max_i d_i$ fails when only two columns are occupied, e.g. $T = \{(1,0,0),(0,1,0)\}$ at $d = (1,1,\sqrt{2})$).*

### Theorem 7 (Finite-Candidate Evaluation and Quadratic-Degree Bound; `lean/Paper3NonAttainment.lean`, `python/exact.py`)
*Let $S = (s^{(1)}, \dots, s^{(m)})$ and $T = (t^{(1)}, \dots, t^{(n)})$ be finite nonempty lists in $\mathbb{Z}_{\ge 0}^3$ such that $T$ occupies at least two columns (`MatchPrice.cover T`). Let $\Lambda(S, T) := \min_{d \in K \setminus \{0\}} H_S(d)/H_T(d)$.*
1. *(Finite-candidate attainment with peak maximality; `Paper3NonAttainment.finite_candidate_attainment`)* *There exist a ray $d^* \in K \setminus \{0\}$ and active indices $p^* \in \{1,\dots,m\}$, $t^* \in \{1,\dots,n\}$ satisfying $H_S(d^*) = \langle s^{(p^*)}, d^* \rangle$, $H_T(d^*) = \langle t^{(t^*)}, d^* \rangle$, and $\Lambda(S, T) = \langle s^{(p^*)}, d^* \rangle / \langle t^{(t^*)}, d^* \rangle$, where $d^*$ belongs to one of **three** explicit finite candidate classes (at most $3 + \binom{m}{3} + 6\binom{m}{2}$ rays before deduplication):*
   - *(a) Balanced-cut rays:* $(0,1,1)$, $(1,0,1)$, $(1,1,0)$;
   - *(b) Triple-source interior ties:* nonzero cross products $(s^{(i)} - s^{(j)}) \times (s^{(i)} - s^{(k)}) \in K \setminus \{0\}$ of two linearly independent source differences from a common row;
   - *(c) Pair-source arc intersections:* intersections of a nonzero source difference $\langle s^{(i)} - s^{(j)}, d \rangle = 0$ with one of the three circular boundary arcs $d_a^2 + d_b^2 = d_c^2$ (giving at most two quadratic-radical rays per pair per arc, with linear and empty branches handled separately).
2. *(Algebraic degree $\le 2$; `Paper3NonAttainment.limit_satisfies_nonzero_quadratic`)* *There exist integers $A, B, C \in \mathbb{Z}$, not all zero, such that $A\,\Lambda(S, T)^2 + B\,\Lambda(S, T) + C = 0$. Hence $[\mathbb{Q}(\Lambda(S, T)) : \mathbb{Q}] \le 2$.*
3. *(Sharpness of degree $2$ and necessity of coverage)* *Quadratic irrational limits occur (e.g., $r_{4,1} = (99 + 8\sqrt{6})/129$, minimal polynomial $129r^2 - 198r + 73 = 0$), and interior rational ties occur (e.g., $S = \{(4,0,0),(0,3,0),(0,0,3)\}$, $T = \{(1,1,1),(1,1,1)\}$ at ray $(3,4,4)$ with forward rate $12/11$ and reverse rate $1/2$). Moreover, **coverage is essential**: taking two zero matching rows versus three zero matching rows gives pure selectors of sizes $2$ and $3$ independent of $q$, whose exact operational rate and limit equal $\log 2 / \log 3$, which is **transcendental** by the Gelfond–Schneider theorem!*

*Proof of (1) and (2) (matching `Paper3NonAttainment.lean:336–347` and `python/exact.py`).*
Normalize $K \setminus \{0\}$ by the compact (note: nonconvex!) section $\Sigma := \{x \in K : x_1 + x_2 + x_3 = 1\}$, on which $H_T(x) \ge 1/4 > 0$ by Theorem 6. By continuity on compact $\Sigma$, choose a minimizer of $H_S(x)/H_T(x)$ with value $\rho = \Lambda(S, T)$, active source row $p \in S$, and active target row $t \in T$. On the closed source cell $C_p := \{x \in \Sigma : H_S(x) = \langle p, x \rangle\}$, the linear slack $(p - \rho t) \cdot x \ge 0$ holds everywhere and vanishes at the minimizer.

Now **maximize the strictly convex Euclidean norm squared $\|x\|^2$** over the compact nonempty zero-slack subset $Z := \{x \in C_p : (p - \rho t) \cdot x = 0\}$. Let $x^* \in Z$ achieve the maximum of $\|x\|^2$. No nonzero symmetric perturbation $x^* \pm \varepsilon w \in C_p$ ($\varepsilon > 0$) can exist: linearity of $(p - \rho t)\cdot x \ge 0$ forces $(p - \rho t) \cdot w = 0$ (so $x^* \pm \varepsilon w \in Z$), while $\frac{1}{2}(\|x^* + \varepsilon w\|^2 + \|x^* - \varepsilon w\|^2) = \|x^*\|^2 + \varepsilon^2 \|w\|^2 > \|x^*\|^2$, contradicting maximality of $\|x^*\|^2$! When $\rho > 0$, $(p - \rho t)\cdot x^* = 0$ and $H_S(x^*) = p \cdot x^* \ge \rho H_T(x^*) \ge \rho (t \cdot x^*) = p \cdot x^*$ force $H_T(x^*) = t \cdot x^*$ as well; when $\rho = 0$, simply pick any target maximizer $t^*$ at $x^*$ afresh.

This rules out all non-candidate points in three cases:
- **Zero coordinate:** If $x^*_i = 0$ for some $i$, the acute inequalities force the remaining two coordinates equal, giving one of the three **balanced-cut rays (a)**.
- **Strict interior ($x^*_i > 0$ and $2(x^*_i)^2 < \|x^*\|^2$ for all $i$):** If the active source differences $\{p - q : q \in S,\; (p-q)\cdot x^* = 0\}$ span a space of dimension at most $1$ in the plane $\{\sum w_i = 0\}$, there exists a nonzero $w$ with $\sum w_i = 0$ annihilating every active source difference; sufficiently small perturbations $x^* \pm \varepsilon w$ preserve all inactive strict inequalities and stay in $C_p$, a contradiction. Thus two linearly independent active source differences vanish at $x^*$, giving a **triple-source rational ray (b)**.
- **Tight boundary arc ($x^*_i > 0$ and e.g. $c^2 = a^2 + b^2$ with $(a,b,c) = x^*$):** If there is no active source tie orthogonal to the tangent direction, consider the straight tangent vector $w = (b+c,\, -a-c,\, a-b)$. Direct algebra gives $\sum w_i = 0$, $a w_1 + b w_2 - c w_3 = 0$, and $w_1^2 + w_2^2 - w_3^2 = 2(a+c)(b+c) > 0$! Hence for all small $\varepsilon$, both $x^* + \varepsilon w$ and $x^* - \varepsilon w$ satisfy $(c \pm \varepsilon w_3)^2 < (a \pm \varepsilon w_1)^2 + (b \pm \varepsilon w_2)^2$, staying strictly inside $K$ on **both** sides — contradicting maximality of $\|x^*\|^2$! Therefore a nontrivial source tie $\langle p - q, x^* \rangle = 0$ holds on the arc, giving a **pair-source arc intersection (c)**.

Evaluating the rational arc parameterization $(2u, 1-u^2, 1+u^2)$ ($u \in [0,1]$) in $\langle p - q, d \rangle = 0$ yields a polynomial of degree at most $2$ in $u$, so every candidate ray lies in $\mathbb{Q}(\sqrt{\Delta})^3$ for some integer $\Delta \ge 0$, and since $H_T(d^*) > 0$ the quotient $\Lambda(S, T) = \langle p^*, d^* \rangle / \langle t^*, d^* \rangle$ lies in $\mathbb{Q}(\sqrt{\Delta})$, hence satisfies a nonzero integer quadratic.

The zero-dependency solver `python/exact.py` enumerates these exact candidates in pure `Fraction` + exact signed-radical arithmetic (not formally extracted from Lean). `python/verify_matching_rates.py` cross-checks `exact.py` against an independent chamber optimizer across $53{,}726$ equal-marginal multisets and $2{,}230$ ordered pairs, $30{,}625$ signed-radical decimal regression comparisons, $10$ negative/edge controls, and $192$ mixed-height pairs ($3{,}023$ ray checks and $96{,}192$ integer-grid inequalities). $\square$

---

## 7. Equal-Marginal Ladder, Universal Cubic Infimum, and Non-Attainment Obstruction

Specialize to **balanced matching-tensor pairs** of common height $h \ge 1$: finite multisets $S, T \subset \mathbb{Z}_{\ge 0}^3$ of equal cardinality whose rows all have coordinate sum $a_1 + a_2 + a_3 = h$, and which share identical coordinate multisets (with multiplicity) $\{s_i : s \in S\} = \{t_i : t \in T\}$ for each $i \in \{1,2,3\}$ (hence indistinguishable under every bipartition and every two-party merger).

### Theorem 8 (Universal Cubic Floor, Sharp Ladder, and Non-Attainment; `lean/Universal.lean`, `lean/BalancedTarget.lean`, `lean/BalancedCheck.lean`, `lean/Sharp.lean`, `lean/Discrete.lean`, `lean/Paper3NonAttainment.lean`)
*Let $r_* = 0.887177773041099337\dots$ be the unique real root of the cubic polynomial*
$$P_3(r) := 53 r^3 - 95 r^2 + 73 r - 27 = 0.$$
1. *(Universal lower bound for all equal-marginal pairs; `Universal.lean`, `BalancedCheck.lean`)* *For every finite balanced matching-tensor pair $(S, T)$ with $T$ occupying at least two columns,*
   $$\Lambda(S, T) \;\ge\; r_*.$$
2. *(Sharpness and strict height monotonicity via the equal-marginal ladder; paper proof + `Sharp.lean`, `Discrete.lean`, `verify_matching_rates.py`)* *For every height $h \ge 3$ and $1 \le k \le h - 2$, let $P_{h,k} := \{(0,k,h-k)\} \cup \{(i,h-i,0),(h-i,i-1,1) : 1 \le i \le k\}$ ($2k+1$ rows) and let $Q_{h,k} := \{(y,x,z) : (x,y,z) \in P_{h,k}\}$. With $n = h-1$ and $l = h-k$, the exact bidirectional limiting rate equals*
   $$r_{h,k} = 1 - D_k, \qquad D_k := \frac{k(l-1)}{hn + kl + h\sqrt{2kn}}.$$
   *Moreover, $\min_{1 \le k \le h-2} r_{h,k}$ decreases strictly with $h$ and converges down to $r_*$ as $h \to \infty$. Exact fixed-height values include:*
   - $h = 3,\ k = 1$: $r_{3,1} = \frac{13}{14} \approx 0.9285714285714286$;
   - $h = 4,\ k = 1$: $r_{4,1} = \frac{99 + 8\sqrt{6}}{129} \approx 0.9193482011028328$ *(minimal polynomial $129r^2 - 198r + 73 = 0$);*
   - $h = 5,\ k = 2$: $r_{5,2} = \frac{21}{23} \approx 0.9130434782608696$;
   - $h = 10,\ k = 4$: $r_{10,4} \approx 0.8994230977998126 < 0.90$;
   - $h = 28$: minimum at $k = 12$ ($r_{28,12} \approx 0.8916161239568927$), while $k = 13$ gives $r_{28,13} \approx 0.8924901354518368$.
   *In addition, at finite $q = 128$, adding two common star flags ($AB^{49}AD^7$ and $AB^{14}AD^{42}$) to the $27$ matching flags of $(P_{28,13}, Q_{28,13})$ yields an explicit $29$-flag marked/common-summand pair whose exact integer certificates (`Discrete.rectangle_certificate`, `Discrete.ranks_certificate`) certify a finite-$q$ rate strictly below $0.90$.*
3. *(Irreducibility and Algebraic Non-Attainment Obstruction; `Paper3NonAttainment.lean`)* *Modulo $5$, $P_3(r)$ takes nonzero values $[3, 4, 3, 3, 2]$ on $\mathbb{F}_5$, so $P_3$ has no rational root (`cubic_no_rat_root`), is irreducible over $\mathbb{Q}$ of exact degree $3$, and satisfies no nonzero integer quadratic (`cubic_not_quadratic`). By Theorem 7(2), **no finite covered matching-tensor pair $(S, T)$** has limiting rate equal to $r_*$:*
   $$\Lambda(S, T) \ne r_* \qquad \text{(`cubic_infimum_never_attained`)}.$$
   *Combined with Theorem 3, over every field $k$, no fixed finite covered matching-tensor pair $(S, T)$ ($|S|, |T| \ge 2$) satisfies $\lim_{q \to \infty} R_q(S_q \to T_q) = r_*$ (`Paper3NonAttainment.operational_exclusion`).*

*(Scope note: Theorem 8(3) excludes attainment of $r_*$ by the **fixed-pair limit** $\lim_{q \to \infty} R_q(S_q \to T_q)$ across covered finite matching pairs; it makes no assertion about individual finite-$q$ rates $R_q$ or uncovered pairs.)*

*Proof of (1) and (2).*
- **Universal cubic lower bound (`Sharp.lean`, `Universal.lean`, `BalancedCheck.lean`):** Sort the three prices as $a \le b \le c$ ($c \le \sqrt{a^2 + b^2}$ in $K$). Choose weights $1-\lambda, \lambda \in [0,1]$ satisfying $rb \le (1-\lambda)b + \lambda a$ and $rc \le (1-\lambda)b + \lambda c$, and match the first and last coordinates of $S$ and $T$ by two bijections (using identical coordinate multisets). Constant height $h$ bounds each scaled target row cost by the weighted source costs, and `Sharp.log_sum` transfers this to coherent sums. In the nontrivial case, the scalar optimization reduces to maximizing $(b-a)(c-b)/(b(c-a))$, which increases with $c$ and therefore attains its maximum on the arc $c = \sqrt{a^2 + b^2}$. Writing $s = a/(b+c)$ yields $N/D$ with $N = 2s^2(1 - 2s - s^2)$ and $D = (1-s)^3(1+s)$; setting the derivative to zero yields the critical cubic $1 - 2s - 3s^2 - 2s^3 = 0$, and eliminating $s$ from $r_* = D/(D+N)$ yields $53r_*^3 - 95r_*^2 + 73r_* - 27 = 0$.
- **Exact ladder formula and strict decrease in $h$ (paper proof):** Fix $1 \le k \le h-2$, $n = h-1$, $l = h-k$, and normalize nonconstant prices to sorted values $p,\, 1+p-w,\, 1+p$ with $0 \le w \le 1$ and $p \ge w + \sqrt{2w}$ (`Discrete.acute`). Put $C = h(1+p)$ so each row has cost $C$ minus its loss (cheapest-coordinate count plus $w$ times middle-coordinate count).
  - When $Z$ is dearest and $Y$ is middle, $P_{h,k}$ has least loss $kw$ (at $(0,k,h-k)$, while $(i,h-i,0)$ loses $\ge hw$ and $(h-i,i-1,1)$ loses $\ge nw$), while $Q_{h,k}$ has least loss at most $\min(k, nw)$. Taking $p = w + \sqrt{2w}$ maximizes $(\min(k,nw) - kw)/(C - kw)$ at $w = k/n$, where $Q_{h,k}$'s least loss is exactly $k$ (the remaining swapped rows lose $\ge h-k+wk \ge k$), yielding $D_k$. When $X$ is middle, both lists lose $kw$.
  - When $X$ or $Y$ is dearest, neither list exceeds $n$ in the dearest coordinate; for orders $(X,Y)$ and $(Y,Z)$, $Q_{h,k}$ attains $C - w$; for orders $(X,Z)$ and $(Y,X)$, $P_{h,k}$ attains $C - w$ while $Q_{h,k}$ loses at most $\min(1, lw)$, giving relative gap at most $(l-1)/(h(l+1+\sqrt{2l}) - 1) \le D_k$ (since clearing denominators leaves $nl(k-1) + h(k\sqrt{2l} - \sqrt{2kn}) \ge 0$ using $kl \ge n$).
  - Hence $\Lambda(P_{h,k}, Q_{h,k}) = 1 - D_k$ in both directions. Taking $k/(h-1) \to 2s^2/(1-s)^2$ at the critical $s$ drives $1 - D_k \to r_*$. Finally, writing $D_k = A/(A+B)$ with $A = k(n-k)$ and $B = (n+1)(n + \sqrt{2kn}) + k$, randomly replacing $(n, k)$ by $(n+1, k+1)$ with probability $k/n$ and $(n+1, k)$ otherwise gives $\mathbb{E}A' = (1+2/n)A$ and (by concavity of $\sqrt{\cdot}$) $\mathbb{E}B' < (1+2/n)B$, so at least one choice strictly increases $D_k$, proving strict monotonicity of $\min_k r_{h,k}$ in $h$. $\square$

---

## 8. Positioning and Related Literature

We position our results accurately against existing and concurrent work without unsupported priority claims:

- **OpenAI `openai/math` (pinned commit `0a7d702ba75db81ba09de7600adeefcd637588c1`):** Supplies the finite-array tensor restriction semiring, `SpectralStrictComparison.tensor_strict_spectral_comparison`, `ExtensionAmplification.amplificationWeights`, `WireTensor.SpectralPoint.catZero_embedding`, and `OAI.Hierarchy.HasSpectralFlat.plane` (`OAI/Hierarchy/Flat.lean:34–35`, backed by `EveryField.lean:67–70`). Our formalization depends directly on these pinned upstream modules.
- **Gromov's four-point criterion / Toyoda (2020, `arXiv:1907.09074`, Theorems 1.5 & 1.7):** Characterizes four-point $\mathrm{CAT}(0)$ spaces via the weighted quadrilateral ($\boxtimes$) condition. Theorem 1 contributes the constructive planar-plus-pendant normal form with prescribed-pair endpoint freedom and its projective equivalence with four-party tensor wire distances over every field.
- **Wigderson–Zuiddam (2025, §12.7, Theorem 12.23) & Vrana–Zuiddam (2026, `arXiv:2611.34664`, Theorems 2.4, 2.10, 4.1, 4.12; Lemmas 2.9, 3.6–3.8, 4.4–4.5):** Establish graph log-star-convexity over arbitrary fields (Theorem 4.12, which already implies the wire-interpolation corollary needed for Theorem 1). Moreover, over $\mathbb{C}$, Vrana–Zuiddam's Theorems 2.4 and 2.10 already give a dominating spectral point with global all-tensor upper bound and equality on distinguished irreducibles (including continuity properties under their hypotheses); over arbitrary fields, Theorem 4.1 applies to any finite family of old tensors and spokes, and Lemmas 2.9, 3.6–3.8, 4.4–4.5 motivate the two-pile, averaging, and cover methods. Our Theorem 2 is **not** claimed as wholly new in the complex case; its contribution is a direct, kernel-verified Lean `v4.34.1` proof over **every** field $k$ (including $\operatorname{char}(k) = 2$ via ternary-cube shear irreducibility) imposing the simultaneous upper bound on all test tensors, discharging `TestSix.Anchor k` without external axioms, together with the global-equality counterexample (`Boundary.obstruction`).
- **Zhou (`arXiv:2611.38525`, §4, Propositions 4.22–4.23):** Treats nonconvexity of *absolute* edge-weight regions and an indefinite matrix $J - 2P$, distinct from the *projective* squared-distance Gram determinant and $\mathrm{CAT}(0)$ cone studied here.
- **Hexagon (`2612.01168v1`, Proposition 2.8):** Rules out a positive pendant contribution for the square configuration, compatible with our planar $L = 0$ case in Theorem 1.

---

## 9. Formal Verification Inventory, Evidence Boundary, and Reproducibility

The release tree contains **45 collision-free Lean `v4.34.1` modules** (`lean/`) plus optional `lean/UnconditionalClose.lean` (`--plane`), and **3 zero-dependency Python 3 verification suites** (`python/`), verified from a clean environment by `scripts/verify_all.sh` (`-DwarningAsError=true`, zero warnings, zero `sorry`, exclusively `[propext, Classical.choice, Quot.sound]`):

| Layer | Modules (`lean/`) | Exactly what Lean `v4.34.1` proves | Paper / Python only |
|---|---|---|---|
| **Foundation & ladder** | `CrownJewel1`, `CrownJewel1OAIBridge`, `Rate`, `CJ1Rate`, `Sharp`, `Bridge`, `Discrete`, `SiteBridge` | Acute-triangle $\mathrm{CAT}(0)$ bridge, operational rate primitives, `Sharp.log_sum`, $q=128$ $29$-flag integer certificates (`Discrete.rectangle_certificate`, `Discrete.ranks_certificate`), occupied-site bridge | Exact 6-ordering proof of $1 - D_k$ for all $1 \le k \le h-2$ & strict height monotonicity |
| **Matching cone, cubic & non-attainment** | `MatchTarget`, `Rays`, `Flags`, `Envelope`, `Check`, `Universal`, `BalancedTarget`, `BalancedCheck`, `Paper3NonAttainment` | Exact acute-triangle cone, operational matching limit, universal cubic floor $53r^3-95r^2+73r-27=0$, `finite_candidate_attainment` (with explicit peak maximality), degree $\le 2$, cubic irreducibility, `cubic_infimum_never_attained`, `operational_exclusion` | Uncovered transcendental $\log 2/\log 3$ remark; `exact.py` solver & regression suite |
| **Six-wire geometry & separating examples** | `Target`, `Angles`, `Flatten`, `Plane`, `Split`, `Wire`, `LimitTarget`, `Graphs`, `Limit`, `Octic`, `KiteTarget`, `Kite` | Theorem 1 ($(1)\Leftrightarrow(2)\Leftrightarrow(3)$ + endpoint freedom), Theorem 3 (6-wire operational limit & windows), `Kite.result` ($\exists M > 0,\ P_8(M)=0 \wedge R_q \to 2/(1+M)$ with planar witness) | Theorem 4 $(2,2,2,4,3,3)$ witness/determinant/strict gaps; $P_8$ mod-$5$ irreducibility & isolating interval (verified in `verify_six_wire.py`) |
| **Singleton interpolation** | `Goal`, `Strong`, `Average`, `Cover`, `Moves`, `Simple`, `Columns`, `Transfer`, `Balanced`, `Weight`, `Boundary`, `Obstruction`, `Amplify`, `Select`, `Interpolate`, `Discharge` | Unconditional `StrongLaw` (`simultaneous`), `Boundary.obstruction`, `AnchorProof.anchor : TestSix.Anchor k` over every field $k$; `AnchorProof.six` & `AnchorProof.limit` parameterized only on `HasSpectralFlat k 2` | $\mathbb{F}_2$ subspace-averaging & swap-only negative controls (`verify_finite_controls.py`, 6,834 averages) |

### Exact evidence boundary
- **Unconditional in Lean `v4.34.1` (zero geometric hypotheses):** All of Theorem 2 (`StrongLaw`), Proposition 2.1 (`Boundary.obstruction`), `TestSix.Anchor k` (`AnchorProof.anchor`), Theorem 1 $(2) \Leftrightarrow (3)$ and $(1) \Rightarrow (2)$ (via pinned `catZero_embedding`), all lower operational windows, the universal cubic floor, `finite_candidate_attainment`, degree $\le 2$, cubic irreducibility, and `cubic_infimum_never_attained`.
- **Parameterized on `OAI.Hierarchy.HasSpectralFlat k 2` (closed unconditionally with `--plane`):** Theorem 1 $(3) \Rightarrow (1)$ (`AnchorProof.six`), exact upper windows and operational limits (`AnchorProof.limit`, `matching_geometry`, `matching_limit`, `Kite.result`, `Paper3NonAttainment.operational_exclusion`). Running `scripts/verify_all.sh --plane` against the pinned `OAI.Hierarchy.Flat` harness (`0a7d702ba75d`) compiles `lean/UnconditionalClose.lean`, plugging `OAI.Hierarchy.HasSpectralFlat.plane k` directly and discharging all six top-level parameterized theorems unconditionally: **227/227 axiom receipts** verified in `receipts/lean_unconditional_close.stdout` (including `OAI.Hierarchy.HasSpectralFlat.plane` itself and all six `UnifiedPaper3.closed_*` endpoints), exclusively `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero warnings.

### Reproducing all results
Requires Lean `v4.34.1`, Python `3.9+` (tested on Python `3.9`–`3.13`), and a Lean harness containing pinned `openai/math` (`0a7d702ba75db81ba09de7600adeefcd637588c1`) and Mathlib (`d13f23b723b8a846827a245b89c10fc7d3f11612`):
```bash
OAI_HARNESS=/path/to/oai_v4341_harness bash scripts/verify_all.sh
# Unconditional plane closure (requires prebuilt OAI.Hierarchy.Flat in OAI_HARNESS):
OAI_HARNESS=/path/to/oai_v4341_harness bash scripts/verify_all.sh --plane
```
