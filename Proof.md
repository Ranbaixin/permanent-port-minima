# Minimum support and equality cases for two-port permanent junctions

**Review draft · version 2.** The accompanying Lean proofs certify existence, the minimum support in each order and the simultaneous minimum number of large entries in order four with unrestricted support. The structural classification, orbit counts and fixed-arc variant are separate arguments. Codex GPT-6 and its research agents developed this note and the Lean proofs. Human peer review is outstanding.

## Abstract

An integer matrix with two marked ports is required to have zero permanent before either port is used, equal nonzero completion weights \(c\) for the two crossed traversals, and zero weight for all other port configurations. For each order \(n\ge4\) and each nonzero even \(c\), the minimum number of nonzero entries is \(n+6\). These are exactly the feasible parameters. We classify the minimizers under independent permutations of internal rows and columns and under simultaneous relabelling of internal vertices. In the first description a four-by-four matrix carries all the interaction between the ports. In the second, two directed paths and a multiset of directed cycles record the additional structure. We give an exact labelled count for each \(n,c\) and determine how many entries must have magnitude greater than one at order four, including the case of Valiant's original arc set.

## 1. The problem and a known example

Write
\[
 \operatorname{per}X=\sum_{\sigma\in S_n}\prod_{i=1}^n X_{i,\sigma(i)}
\]
for an integer matrix \(X\) of order \(n\). Let \(p(I,J)\) be the permanent after deleting rows \(I\) and columns \(J\), with \(|I|=|J|\). Braces are optional for single indices. The empty permanent is one. Write \(\nu(X)\) for the number of nonzero entries. The support is the set of their positions.

Fix two distinct ports \(a,b\), and let \(U=\{a,b\}\). A junction of weight \(c\in\mathbb Z\setminus\{0\}\) satisfies
\[
 \begin{aligned}
 \operatorname{per}X&=0,& p(U,U)&=0,\\
 p(a,a)&=p(b,b)=0,& p(a,b)&=p(b,a)=c.
 \end{aligned}                                                     \tag{1}
\]
In a directed cycle cover each row chooses one head, and each column receives one tail. An external exit uses up a port row, and an entrance uses up a port column. The remaining submatrix counts internal completions with their signs. Unequal numbers of entrances and exits are impossible. The six other cases are precisely (1). A vanishing sum can result from cancellation.

These are Valiant's conditions (i)–(v) on [p. 196 of *The complexity of computing the permanent*](https://www.cs.bu.edu/faculty/gacs/courses/cs535/papers/Valiant_permanent.pdf#page=8). His displayed junction has \(a=1,b=4,c=4\). The note immediately following the conditions allows any common nonzero value in (v). Assertion (c) of the note then claims that every order-four solution has at least two entries of magnitude greater than one.

A signed example already appears in [akiezun's public Atlas Lean contribution, commit b96b4e4d, Xor.lean, lines 25–55](https://github.com/facebookresearch/atlas-lean/blob/b96b4e4dad0aacb90dcae7db48fa199d0cb3ebb2/CSLibExt/Complexity/KeyTheorems/PermanentSharpPComplete/Gadgets/Xor.lean#L25-L55). With indices starting at one, its ports are \(1,4\) and its matrix is
\[
 Y=\begin{pmatrix}
 0&0&1&0\\
 1&1&1&-1\\
 1&-1&1&1\\
 0&1&0&0
 \end{pmatrix}.                                                    \tag{2}
\]
The [source definition of the permanent](https://github.com/facebookresearch/atlas-lean/blob/282bd77f1386c12bbb24e69c369bc91c774120a8/library/CSLibExt/Complexity/KeyTheorems/PermanentSharpPComplete/Gadgets/Toolkit.lean#L47-L56) sums over permutations. The identities replace a deleted row by a unit row pointing at the deleted column. Expansion along that row gives exactly the corresponding minor permanent. For a direct check of (2), rows 1 and 4, when present, force columns 3 and 2 respectively. The full permanent, double deletion and two same-port deletions each leave a two-by-two permanent with terms \(1,-1\). The two crossed deletions leave two terms of value one apiece. Thus \(c=2\), with ten nonzero entries, all units. This gives an exception to assertion (c) under its stated qualification.

We will also use the form
\[
 X_*=\begin{pmatrix}
 0&1&-1&0\\
 1&-1&1&0\\
 0&1&1&1\\
 0&1&1&0
 \end{pmatrix}
 =\bigl(Y[(4,3,2,1),(4,2,3,1)]\bigr)^{\mathsf T},                \tag{3}
\]
where square brackets select rows and columns in the displayed orders. This operation transposes the matrix, exchanges both port labels and independently reorders one internal axis. It preserves all the values in (1). A permutation of the port columns alone would change the crossed pairing to the diagonal pairing. In particular, (3) is a form of the known example. The weighted digraphs in (2) and (3) have different loop signs.

We use two equivalence relations, both fixing the ports individually and preserving entries, including signs.

* Under **independent permutations**, internal rows and internal columns may be permuted separately.
* Under **simultaneous relabelling**, the same permutation acts on both internal axes. This is isomorphism of the weighted digraph with marked vertices.

Neither relation includes transposition or changing signs. Transposition will allow us to describe one of two orientations by means of the other. We also specify the effect of allowing the ports to be exchanged simultaneously.

## 2. Minimum support

**Theorem 1.** A junction of order \(n\) and weight \(c\ne0\) exists precisely when \(n\ge4\) and \(c\) is even. In every feasible case
\[
                          \min_X \nu(X)=n+6.
\]
Put \(t=n-4\). Equality holds precisely when independent internal permutations give
\[
 X_0\oplus\operatorname{diag}(\lambda_1,\ldots,\lambda_t),
 \qquad X_0=\begin{pmatrix}0&B_0\\ C_0&D_0\end{pmatrix},           \tag{4}
\]
with the ports first, the \(\lambda_i\) nonzero integers and \(X_0\) an order-four junction with ten nonzeros and weight \(c_0=c/\prod_i\lambda_i\). In (4), \(D_0\) is full, one of \(B_0,C_0\) is full and the other is monomial. A full block has no zero entries. A monomial block has exactly one nonzero entry in each row and column.

### 2.1. Port expansion and a matching

Write \(s=n-2\), put the ports first and set
\[
 X=\begin{pmatrix}A&B\\ C&D\end{pmatrix},\qquad
 J=\begin{pmatrix}0&1\\1&0\end{pmatrix}.
\]
The block \(D\) has order \(s\). For \(s=0\) its permanent is one, contrary to (1). For \(s\ge1\) let \(P_{ji}\) denote the permanent of \(D\) after deleting row \(i\) and column \(j\). If just port row \(u\) and port column \(v\) are retained, their contribution is
\[
 A_{uv}\operatorname{per}D+(BPC)_{uv}.
\]
Indeed, when the row uses an internal column \(j\), an internal row \(i\) must use the retained port column. The remaining sum is \(P_{ji}\). Passing from retained to deleted indices reverses both port orders, preserving \(J\). Consequently (1), apart from the full permanent, is equivalent to
\[
                   \operatorname{per}D=0,\qquad BPC=cJ.             \tag{5}
\]
Over the rationals each factor in the product has rank at least two. In particular \(s\ge2\) and \(\nu(B),\nu(C)\ge2\).

Modulo two the full determinant equals the full permanent, hence vanishes. The adjugate of a singular matrix over a field has rank at most one. At rank below \(n-1\) all its entries vanish, and at rank \(n-1\) its columns belong to the one-dimensional kernel. The port submatrix of this adjugate is \(cJ\) modulo two by (1). It follows that \(c\) is even.

The support of \(D\) contains a perfect matching between its rows and columns. Otherwise there is a set \(T\) of rows with a smaller set \(W\) of neighbouring columns. For instance, alternating search from an unmatched row in a maximum matching gives such a set, since a reached unmatched column would yield an augmenting path. If \(|T|-|W|\ge2\), all entries of \(P\) vanish. In deficiency one, a nonzero term of \(P_{ji}\) requires \(i\in T,\ j\notin W\). The remaining rows of \(T\) must use all of \(W\), so
\[
 P_{ji}=\operatorname{per}D[T\setminus\{i\},W]\,
        \operatorname{per}D[T^c,W^c\setminus\{j\}].
\]
The factors depend separately on \(i\) and \(j\). Extending each by zero outside its allowed indices gives an outer product, again impossible by (5).

### 2.2. The component with zero permanent

To prove both the lower bound and necessity in the equality case, suppose that
\(\nu(X)\le s+8\). Move a matching of \(D\) to its diagonal by independent permutations. For this support argument divide each entire internal row of \(X\), including its entries in \(C\), by the corresponding diagonal element of \(D\). Every tested permanent is multiplied by the same nonzero rational number, since each retains every internal row. We write \(\gamma\ne0\) for the rescaled crossed weight. All support sizes are unchanged.

The diagonal of \(D\) now consists of ones. Its off-diagonal nonzero positions give a loopless digraph with at most four arcs, since \(B,C\) use at least four positions between them. In every permutation term, each nontrivial cycle stays in one strongly connected component. Thus the permanent of \(D\) factors over the principal blocks of those components. Choose one component \(K\) whose block has zero permanent. If \(k=|K|\) and \(r\) is the number of arcs inside \(K\), then \(2\le k\le r\le4\).

**Claim 1.** The matrix \(P_K\) of single deletions of \(D[K,K]\), with the same index convention as \(P\), is full.

If \(r=k\), strong connectivity gives one directed cycle. Deleting row \(i\) and column \(j\) forces the simple path from \(j\) to \(i\) along this cycle, trivial when \(i=j\). All remaining vertices use their diagonals. Otherwise \(k=3,r=4\), since two vertices allow only two arcs. The three-by-three block lacks exactly two positions in distinct rows and distinct columns, because every vertex has positive indegree and outdegree off the diagonal. It has \(6-2-2+1=3\) nonzero permutation terms. Each two-by-two submatrix has at least one such term of its own. If it has two, the deleted row and column cover the two missing positions, and the intersection of the deleted row and column is nonzero. Cancellation in the submatrix would then cancel two of the three full terms, leaving a nonzero permanent. This proves the claim.

**Claim 2.** If \(Q\) is full and \(LQR=\gamma J\) with \(\gamma\ne0\), then \(\nu(L)+\nu(R)\ge6\).

Both outside factors have rank at least two. If \(L\) has just two entries, it selects and rescales two distinct rows. A column of \(R\) with only one entry would then give two nonzeros in the corresponding output column. Each column of \(R\) must therefore have at least two entries. Transposition covers the case \(\nu(R)=2\). In all other cases the bound is immediate.

If a second component has more than one vertex, there must be two disjoint two-cycles with no other off-diagonal arcs. Deletions from different diagonal blocks leave unmatched block sizes. If both two-cycle blocks have zero permanent, this gives \(P=0\). Otherwise \(P\) is supported on \(K\times K\) and is a nonzero multiple of \(P_K\) there. Applying Claim 2 to the corresponding restrictions of \(B,C\) requires at least \(s+4+6\) entries in \(X\). Both alternatives contradict our assumptions. Thus \(K\) is the only nontrivial component.

### 2.3. Counting the arcs outside the component

For an internal vertex \(j\) and \(u\in K\), let \(E_{ju}\) sum the weights of directed paths from \(j\) to their first vertex \(u\) in \(K\). Define \(T_{vi}\) for \(v\in K\) by paths from \(v\) to \(i\) having \(v\) as their last vertex in \(K\). On \(K\) itself both arrays restrict to the identity. Path weight is the product of arc weights, with empty product one. We have
\[
                             P=E P_K T.                            \tag{6}
\]

To see this, a term surviving deletion of row \(i\) and column \(j\) consists of an open path from \(j\) to \(i\) and a permutation on its complement. For \(i=j\) use a trivial path at the deleted vertex. For each path missing \(K\), the complementary sum has a factor \(\operatorname{per}D[K,K]=0\). A path hitting \(K\) cannot leave and re-enter it. Moreover, any entry and exit paths are disjoint outside \(K\), since every shared exterior vertex could both reach and be reached from \(K\). Thus they combine freely with the terms of the appropriate minor on \(K\). Off the path, all exterior vertices must use their unit diagonals. This proves (6), including the possibility of cancellations.

Let \(p,q\) count the distinct off-diagonal arcs used on the entry and exit paths, respectively, including the arcs crossing the boundary of \(K\). These arc sets are disjoint. Put \(\beta=\nu(B)\) and \(\delta=\nu(C)\). Then
\[
 r+\beta+\delta+p+q\le8,\qquad \beta+p\le4,\quad \delta+q\le4.    \tag{7}
\]
In particular \(p,q\le2\).

We have \(\nu(BE)\le\beta+p\), strictly if \(p>0\). For \(p=0\) the product simply restricts \(B\) to the columns of \(K\). For \(p=1\) each row of \(E\) contains at most one nonzero, so \(\nu(BE)\le\beta\). For \(p=2\) we have \(\beta=2\). The two nonzeros select distinct rows of \(E\). With two arcs, reaching two distinct first vertices in \(K\) from a common exterior start requires both arcs to run directly from that start into \(K\). Hence at most one row of \(E\) can have two nonzeros and none can have more. This gives \(\nu(BE)\le3<\beta+p\). The reversed graph gives \(\nu(TC)\le\delta+q\), strictly if \(q>0\).

Applying Claims 1 and 2 to \((BE)P_K(TC)=\gamma J\) now gives
\[
  6\le \nu(BE)+\nu(TC)\le \beta+p+\delta+q\le8-r\le6.
\]
Equality throughout forces \(r=2,\ p=q=0,\ \beta+\delta=6\). There is no room for an entry in \(A\) or an unused off-diagonal arc. Equality in the restrictions of \(B,C\) puts all their entries on the active columns and rows of \(K\). Thus \(\nu(X)=s+8=n+6\), and undoing the row divisions leaves the four-by-four block and the \(t\) single entries of (4).

Every permanent in (1) contains the factor \(\mu=\prod_i\lambda_i\), taken as one for \(t=0\). Hence \(X_0\) satisfies (1) with \(c_0=c/\mu\), a nonzero even integer. Its internal block \(D_0\) is full, and \(B_0,C_0\) are invertible with six nonzero entries between them. Since the port block vanishes, the full permanent of \(X_0\) equals \(\operatorname{per}B_0\operatorname{per}C_0\). An invertible two-by-two matrix with two or three nonzeros has just one nonzero permutation term. Consequently the split \(3+3\) is impossible. One block is monomial and the other full.

Conversely, the direct sum in (4) has exactly the indicated response by multiplication of permanents. To realize any \(c=2k\ne0\), multiply columns 1 and 4 of (3) by \(k\). Each crossed deletion retains one of these columns. Every zero remains zero, and the support is unchanged. Appending \(I_t\) gives all orders \(n\ge4\). This completes the proof of Theorem 1. \(\square\)

## 3. The two classifications

### 3.1. Independent permutations and the integer parameters

Call the orientation in which \(B_0\) is monomial the first orientation. The other is obtained by transposition. They are distinct under both equivalences, since the port rows have one outgoing arc each in the first orientation and two each in the second.

In the first orientation order the two active columns by the ports that point to them. Write
\[
 B_0=\operatorname{diag}(b_1,b_2),\qquad
 D_0=\begin{pmatrix}x&y\\ z&-w\end{pmatrix},\qquad xw=yz\ne0.
\]
All parameters are nonzero integers. With \(P_0=JD_0^{\mathsf T}J\), the equation \(B_0P_0C_0=c_0J\) uniquely gives
\[
 C_0=c_0 P_0^{-1} B_0^{-1}J
     =\frac{c}{2\mu}
      \begin{pmatrix}
         1/(zb_2)&-1/(wb_1)\\
         1/(xb_2)& 1/(yb_1)
      \end{pmatrix}.                                              \tag{8}
\]
This follows by inverting \(P_0=\left(\begin{smallmatrix}-w&y\\z&x\end{smallmatrix}\right)\), whose determinant is \(-2xw\). The exact divisibility condition is
\[
 2|\mu|\operatorname{lcm}(|zb_2|,|wb_1|,|xb_2|,|yb_1|)\mid |c|.
                                                                    \tag{9}
\]
Conversely, (9) makes (8) integral, and \(xw=yz\) makes \(\operatorname{per}C_0=0\). The full permanent and the other five values now follow from the block identities. In particular for minimum support,
\[
      |c|=2\quad\Longleftrightarrow\quad
      \text{all nonzero entries have magnitude one}.              \tag{10}
\]
Indeed (9) forces all free parameters to be units when \(|c|=2\), and (8) gives the converse.

For fixed ports, the complete data up to independent permutations are the orientation, the multiset of the \(\lambda_i\), the ordered \(b_1,b_2\) and the table \(D_0\) up to exchange of its two rows. To justify uniqueness, the active internal rows and columns are distinguished by having two internal entries each. All other internal entries form a matching. Its rows and columns may be ordered by matched pairs, leaving only the multiset of weights. The port arcs order the active columns, and permuting the active rows just permutes the rows of \(D_0,C_0\) together. Equation (8) recovers the latter block in that same order. Ignoring weights leaves one support class in each orientation.

### 3.2. Simultaneous relabelling

Keep the original internal index set \(S\) on both axes, still in the first orientation. Let \(R\) and \(T'\) be the two active rows and two active columns, viewed as subsets of \(S\). The nonzero positions of \(D\) are the rectangle \(R\times T'\) and a bijection
\[
                       f:S\setminus R\longrightarrow S\setminus T'.
\]
Draw just the arcs of \(f\). Precisely the points of \(T'\) have indegree zero and precisely the points of \(R\) have outdegree zero. All remaining corresponding degrees are one. Label \(t_1,t_2\in T'\) by the incoming port arcs. Starting at each \(t_i\) gives two disjoint directed paths ending at \(r_1,r_2\in R\), with a zero-length path at each common start and end. The other components of \(f\) are directed cycles, including possible loops.

Thus a support is specified, up to simultaneous relabelling, by its orientation, the two ordered path lengths \((\ell_1,\ell_2)\) and a multiset of cycle lengths \(\{\delta_j\}\) satisfying
\[
               \ell_1+\ell_2+\sum_j\delta_j=t,\qquad
                 \ell_i\ge0,\quad \delta_j\ge1.                   \tag{11}
\]
Indeed, these paths and cycles occupy \(t+2=s\) vertices. Adding the port arcs, the full rectangle \(R\times T'\) and all arcs from \(R\) to the ports recovers the support. Matching paths in order and cycles by length gives the desired isomorphism. Conversely, the active sets and the two starts can be read from the support, so the data are necessary. All such supports work for every feasible \(c\), by independent permutations and the construction in Theorem 1.

For weighted isomorphism, retain the two ordered port weights, the sequences of weights along the two paths and the multiset of cyclic weight sequences up to rotation. Retain also \(D_0\) in row order \(r_1,r_2\) and column order \(t_1,t_2\). Here \(\mu\) is the product of all arc weights of \(f\). These data are admissible exactly under (8)–(9) and the stated condition on \(D_0\), since one may temporarily align the pairs of \(f\) on a diagonal. They recover the missing weights uniquely and give the full weighted classification. For the second orientation apply this description to the reversed digraph. If the ports may be exchanged, exchange the two paths and port weights together and replace \(D_0\) by \(JD_0J\). For independent permutations an exchange of the ports exchanges the ordered port weights and the active columns of \(D_0\), with the active rows still unordered.

A four-vertex block together with isolated loops is possible under simultaneous relabelling exactly when both paths have length zero and every cycle has length one. For example, interchange columns 2 and 5 of \(X_*\oplus[1]\), leaving the rows fixed. This preserves (1) at ports 1 and 4 and gives
\[
 \begin{pmatrix}
 0&0&-1&0&1\\
 1&0&1&0&-1\\
 0&0&1&1&1\\
 0&0&1&0&1\\
 0&1&0&0&0
 \end{pmatrix}.
\]
Its only loop lies at a vertex of outdegree three. No simultaneous relabelling can exhibit an isolated loop.

## 4. Counting minimizers at fixed weight

**Corollary 2.** Let \(n\ge4\) and let \(c\) be a fixed signed nonzero even integer. Put \(m=|c|/2\). For a labelled index set with two specified ports, the number of matrices satisfying (1) with \(n+6\) nonzeros is
\[
 \frac{2^{n+1}((n-2)!)^2}{(n-4)!}
 \prod_{p^e\parallel m}
 \left([u^e]\,\frac{1+5u+5u^2+u^3}{(1-u)^{n+2}}\right).           \tag{12}
\]
The product ranges over the distinct prime divisors of \(m\) with their exact exponents. The empty product is one.

**Proof.** The orientation gives two choices. Choose the active row and column pairs independently, one of two monomial patterns and a matching on the remaining indices. This gives
\[
             4\binom{s}{2}^{\!2}t!=\frac{(s!)^2}{t!}
\]
supports. For each labelled support use a fixed order for the active axis that the ports do not order. There are eight sign choices for the four entries of \(D_0\), since their product is negative, four for the monomial block and \(2^t\) for the extra matching. The assigned sign of \(c\) determines all remaining signs by (8).

For magnitudes write uniquely
\[
 (|x|,|y|,|z|,|w|)=(\xi a,\xi b,\eta a,\eta b),
 \qquad a,b,\xi,\eta>0,\quad \gcd(a,b)=1.
\]
Indeed, divide the first row of magnitudes by its greatest common divisor and use \(|xw|=|yz|\) for the second. With \(L=\operatorname{lcm}(\xi,\eta)\), condition (9) requires both \(|b_1|bL\) and \(|b_2|aL\) to divide \(m/|\mu|\), which must be integral.

Consider a prime with exponent \(e\) in \(m\). Each extra matching weight contributes a freely chosen nonnegative exponent toward the total. If the exponent of \(L\) is \(j\), the two exponents of \(\xi,\eta\) have maximum \(j\), giving \(2j+1\) choices. After subtracting the matching exponents and \(j\), let the remaining allowance be \(r\). The exponents of \(a,b\) have minimum zero. Counting first with one of them zero, then the other, and subtracting the double count gives
\[
             2(r+1)\sum_{i=0}^{r}(r-i+1)-(r+1)^2=(r+1)^3
\]
choices including the two exponents of \(|b_1|,|b_2|\). Thus the local factor is the coefficient of \(u^e\) in
\[
 \frac1{(1-u)^t}\sum_{j\ge0}(2j+1)u^j\sum_{r\ge0}(r+1)^3u^r
 =\frac{(1+u)(1+4u+u^2)}{(1-u)^{t+6}}.
\]
The series identities follow by differentiating the geometric series. Since \(t+6=n+2\), independent prime choices and the support and sign factors give (12). \(\square\)

For instance \(n=4,c=2\) gives 128 labelled minimizers. For \(n=5\) the counts at \(c=2,4\) are respectively \(2304\) and \(27648\).

**Support classes.** Under independent permutations there are two support classes even if the ports may be exchanged. Under simultaneous relabelling put \(Q(z)=\prod_{d\ge1}(1-z^d)^{-1}\), which records the multiplicities of cycle lengths in (11). The counts with the ports fixed and with the ports exchangeable are respectively
\[
             2[z^t]\frac{Q(z)}{(1-z)^2},\qquad
             2[z^t]\frac{Q(z)}{(1-z)(1-z^2)} .
\]
The two orientations account for the factor two. Fixed ports give ordered path lengths. With exchangeable ports the lengths have the form \(i,i+j\) with \(i,j\ge0\), contributing \(z^{2i+j}\).

**Classes for unit weights.** For fixed \(c=2\) or fixed \(c=-2\), the two classifications also give short counts of weighted isomorphism classes. First fix the ports individually. Under independent permutations there are \(32(t+1)\) classes. There are two orientations, four sign choices on the sparse port block and eight choices on \(D_0\), divided by two since the active row swap acts freely. Indeed, equal rows would make the product of the four signs positive. The extra matching contributes just the number of negative entries, from zero through \(t\).

For simultaneous relabelling let
\[
 N_d=\frac1d\sum_{j=0}^{d-1}2^{\gcd(d,j)},\qquad
 W(z)=\prod_{d\ge1}(1-z^d)^{-N_d}.
\]
A rotation by \(j\) on \(d\) positions fixes \(2^{\gcd(d,j)}\) binary words. Averaging over rotations gives the number \(N_d\) of cyclic sign sequences, since the size of each orbit times the number of rotations fixing each of its members is \(d\). Hence \(W\) counts multisets of signed cycles by total length. Each path has \(2^\ell\) sequences of length \(\ell\). The path ends now order both active axes. Including the two orientations, the four port sign choices and all eight tables gives
\[
                    64[z^t]\frac{W(z)}{(1-2z)^2}
\]
classes. If the two ports may be exchanged, both unit-weight class counts in this paragraph are halved. A column exchange of a sign table, even if accompanied by a row exchange, cannot fix it since its four signs have negative product. No quotient by transposition is taken.

## 5. Large entries and the original arc set

Call an entry large when its magnitude exceeds one. This section first fixes the order at four. In the index order \(1,2,3,4\) with ports \(1,4\), [Valiant's matrix on p. 195](https://www.cs.bu.edu/faculty/gacs/courses/cs535/papers/Valiant_permanent.pdf#page=7) is
\[
 V=\begin{pmatrix}
 0&1&-1&-1\\
 1&-1&1&1\\
 0&1&1&2\\
 0&1&3&0
 \end{pmatrix}.
\]
Its arc set \(\mathcal A\) consists of its twelve nonzero positions, including the loops. Requiring exactly this arc set means that every position of \(\mathcal A\) must carry a nonzero integer.

**Theorem 3.** Among order-four junctions the minimum number of large entries is given by the table. The first two rows coincide even if minimum support is required in addition.

| Support condition | \(c=\pm2\) | \(c=\pm4\) | Other nonzero even \(c\) |
|---|---:|---:|---:|
| Unrestricted | 0 | 2 | 2 |
| Contained in \(\mathcal A\) | 0 | 2 | 2 |
| Equal to \(\mathcal A\) | 3 | 2 | 3 |

**Proof.** Work in port-first order \(1,4,2,3\) and write
\[
 D=\begin{pmatrix}a&b\\d&e\end{pmatrix},\qquad
 P=\begin{pmatrix}e&b\\d&a\end{pmatrix}.
\]
The letters used for entries in this proof are local to their block displays. Write \(c=2k\ne0\). By (5), \(B,P,C\) are invertible and \(ae=-bd\ne0\), since \(\operatorname{per}D=ae+bd=0\) while \(\det P=ae-bd\ne0\). Under (5) the remaining condition \(\operatorname{per}X=0\) is
\[
              c(A_{12}+A_{21})+\operatorname{per}B\operatorname{per}C=0.
                                                                    \tag{13}
\]
Terms using both port rows in \(A\) cancel by \(\operatorname{per}D=0\). Those using one entry of \(A\) take the complementary entry of \(BPC\) as their remaining weight, and those avoiding \(A\) contribute the product in (13).

Suppose there is at most one large entry. Since \(ae=-bd\ne0\), all entries of \(D\) must be units. The rows of \(P\) are orthogonal sign vectors. After transposing if needed, \(C\) and at least one row \(u=(x,y)\) of \(B\) have all entries of magnitude at most one. Then
\[
             \|uP\|_1=|x+y|+|x-y|=2\max(|x|,|y|)\le2.
\]
Each entry of \(uPC\) has magnitude at most two. By (5) and parity, \(|c|=2\). Conversely, for \(c=2k\ne0\) the scaling of the two single-entry columns of (3) has zero large entries when \(|k|=1\) and two otherwise. It omits just the arcs \(1\to4\) and \(2\to4\) of \(\mathcal A\). This proves both of the first two rows.

For exact support \(\mathcal A\), write
\[
 A=\begin{pmatrix}0&h\\0&0\end{pmatrix},\qquad
 B=\begin{pmatrix}u&v\\w&t\end{pmatrix},\qquad
 C=\begin{pmatrix}x&y\\0&z\end{pmatrix},
\]
where all letters denote nonzero integers. From
\(P^{-1}=\tfrac12\left(\begin{smallmatrix}1/e&1/d\\1/b&1/a\end{smallmatrix}\right)\)
and \(B=2kJC^{-1}P^{-1}\) we obtain
\[
 u=\frac{k}{bz},\quad v=\frac{k}{az},\quad
 w=\frac{k}{x}\left(\frac1e-\frac{y}{bz}\right),\quad
 t=\frac{k}{x}\left(\frac1d-\frac{y}{az}\right).                  \tag{14}
\]
In \(ut+vw\) the terms involving \(1/(bd)+1/(ae)\) cancel. It follows from (13) that
\[
        \operatorname{per}B=-\frac{2k^2y}{abxz^2},\qquad
        h=\frac{ky}{abz}.                                        \tag{15}
\]

Assume at most two entries are large. If one occurs in \(D\), at least two occur there, so all other nonzero entries are units. Equations (14)–(15) give \(|a|=|b|=|k|\) and \(1=|h|=1/|k|\). Now \(1/e=xw/k+y/(bz)\) is integral, making \(e\) and then \(d\) units as well, a contradiction.

Thus \(D\) consists of units. The number \(k/z=bu\) is a nonzero integer. If its magnitude exceeds one, \(u,v,h\) are all large. Hence \(|k|=|z|\) and \(|h|=|y|\). Since \(e/b\) and \(d/a\) are opposite signs, (14) gives
\[
 \{|w|,|t|\}=
 \left\{\frac{\bigl||k|-|y|\bigr|}{|x|},
                    \frac{|k|+|y|}{|x|}\right\}.
\]
These two distinct positive integers include a large one. Therefore \(|y|=|h|=1\). Nonvanishing forces \(|k|>1\), so \(z\) is large. This leaves \(x\) a unit and the smaller of \(|w|,|t|\) equal to one. In particular \(|k|=2\), and exactly two entries are large.

For attainment, in the original index order take
\[
 V(k,y)=\begin{pmatrix}
 0&1&-1&-y\\
 1&-1&1&y\\
 0&1&1&k\\
 0&k-y&k+y&0
 \end{pmatrix}.
\]
Here \(BP=\left(\begin{smallmatrix}0&2\\2k&-2y\end{smallmatrix}\right)\) and \(C=\left(\begin{smallmatrix}1&y\\0&k\end{smallmatrix}\right)\). Thus \(BPC=2kJ\) and (13) reads \(-2ky+2yk=0\). For \(|k|=1\) take \(y=2\), giving three large entries. For \(|k|\ge2\) take \(y=1\). The only candidates have magnitudes \(|k|,|k|-1,|k|+1\). These choices preserve every arc of \(\mathcal A\), and \(V(2,1)=V\). This proves the last row. \(\square\)

For each fixed \(c=4\) or \(c=-4\), the exact-support case has 64 labelled minimizers. Indeed the proof forces \(a,b,d,x,y\) to be units, \(e=-bd/a\) and \(z=\pm2\). The five unit signs and the sign of \(z\) can be chosen independently. Equations (14)–(15) then give units \(u,v,h\) and \(\{|w|,|t|\}=\{1,3\}\), verifying the converse.

**Higher orders at minimum support.** For \(n\ge5\) among the junctions with exactly \(n+6\) nonzeros the minimum number of large entries is zero if \(|c|=2\) and one otherwise. This follows from (10) and the construction using the signed block (2), one extra entry \(c/2\) and all other extra entries one. If there is just one large entry for \(|c|>2\), it must be in the extra matching. Otherwise the four-by-four block would violate Theorem 3. The unique large entry consequently has magnitude \(|c|/2\). This last assertion concerns the minimum-support class only.

## 6. Scope and sources

The specific matrix \(V\) satisfies (1) with weight four. In [Valiant's proof on p. 196](https://www.cs.bu.edu/faculty/gacs/courses/cs535/papers/Valiant_permanent.pdf#page=8), the vanishing identities cancel unwanted routes and each permitted traversal contributes four. The proposed necessity of large entries plays no role in the proof. The factor \(4^{t(F)}\) of [Lemma 3.1, p. 193](https://www.cs.bu.edu/faculty/gacs/courses/cs535/papers/Valiant_permanent.pdf#page=5) and the completeness theorem remain unchanged. The exception to assertion (c) arises precisely at weights \(2,-2\) when the support may vary. We make no priority claim for the example or for recognizing its implication for the note.

* L. G. Valiant, [The complexity of computing the permanent](https://doi.org/10.1016/0304-3975(79)90044-6), *Theoretical Computer Science* **8** (1979), 189–201.
* akiezun, [Atlas Lean contribution #31351](https://github.com/facebookresearch/atlas-lean/pull/31351), superseded by [#61635](https://github.com/facebookresearch/atlas-lean/pull/61635). The [local identities in the replacement version](https://github.com/facebookresearch/atlas-lean/blob/282bd77f1386c12bbb24e69c369bc91c774120a8/library/CSLibExt/Complexity/KeyTheorems/PermanentSharpPComplete/Gadgets/Xor.lean#L25-L57) concern a factor of two. The [description of the full reduction](https://github.com/facebookresearch/atlas-lean/blob/282bd77f1386c12bbb24e69c369bc91c774120a8/library/CSLibExt/Complexity/KeyTheorems/PermanentSharpPComplete/Gadgets/Main.lean#L57-L71) identifies a separate all-ones block of order two contributing another factor of two per literal slot.
* A. Sinclair and P. Srivastava, [Lee–Yang theorems and the complexity of computing averages, Fig. 3 and §5.2](https://arxiv.org/pdf/1211.2376#page=17). This earlier weight-two junction uses larger entries and retains the original arc set, as explained [after Observation 5.4](https://arxiv.org/pdf/1211.2376#page=18).
* C. Schridde, [arXiv 1205.4124, Fig. 3 and equation (3)](https://arxiv.org/pdf/1205.4124#page=6). [Proposition 2.2](https://arxiv.org/pdf/1205.4124#page=7) gives the parity obstruction by the Desnanot–Jacobi identity.
