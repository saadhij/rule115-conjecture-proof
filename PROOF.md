# The even periods of second-order Rule 115

**Theorem.** Start the second-order automaton with a single memory bit at the origin and the centered current word `1(01)^(2i)`, with zeros elsewhere. For each integer $i \ge 0$, its least positive return time, including the return of the memory row, is

$$
P(2i)=\frac{2\cdot 4^{2i+2}-7\cdot 4^{i+1}+5}{3}.
$$

This is Conjecture 3 of Enrico Formenti and Supreeti Kamilya. In their family the exponent is the radius of the initial word, hence the even case occupies sites from −2i through 2i. [Original paper, §§2 and 6.3](https://arxiv.org/html/2606.13159v1#S6.SS3)

## The local rule in rotating coordinates

Number a cell with previous bit $m$ and current bit $c$ by $2m+c$. On current neighbors $(l,c,r)$, the new current bit is $m\mathbin{\mathrm{XOR}}\delta(l,c,r)$. Bit $4l+2c+r$ of 115 is set exactly when $c=0$ or when $l=1,r=0$. The default cell permutation is therefore the cycle $\rho=(0\,1\,2)$, fixing 3. The exceptional update exchanges its outputs on 1 and 3 when the center and left current bits are 1 and the right current bit is 0.

At time $t$, encode the cell by applying $\rho^{-t}$ to its physical symbol. The uniform background becomes constant 0. At the three successive phases the preimage of physical symbol 1 is $a=1,0,2$, respectively. In these coordinates the update $T_a$ exchanges $a$ and 3 at a site exactly when its left neighbor and the site itself belong to $\{a,3\}$, and its right neighbor lies outside that pair. All eligible sites update simultaneously. This identity of local rules proves equivalence on the whole integer lattice at every step.

## A tree inside a finite interval

Give a width-$w$ interval a ghost symbol 0 at either end. Its legal words consist of the all-3 word and the words $3^s v$ with these properties.

- The suffix $v$ is nonempty, uses only 0, 1 and 2, and has unequal adjacent letters.
- Its last letter is nonzero.
- If there are no leading 3s, its first letter is 0.

Width zero has just the empty word. Join each nonroot word to the word obtained by erasing its first suffix letter, replacing that cell by 3. Color the edge by the erased letter. This preserves legality. The suffix length strictly decreases to zero along parent edges, so this is a rooted tree. At a vertex, a given color identifies at most one incident edge. A child of that color must prepend that letter, and the first suffix letter cannot be repeated.

Fix a color $a$. A suffix cell after the first has a different preceding letter, so it stays fixed. If the first suffix cell is $a$, its left neighbor is 3, or is the left ghost and $a=0$. Its right neighbor differs from $a$, including when that neighbor is the right ghost. The cell becomes 3 and the word moves to its parent. Otherwise only the last leading 3 can change. Its right neighbor must differ from $a$. At the right boundary this requires $a\ne 0$. At the left boundary the ghost permits the change only if $a=0$. These are precisely the conditions for prepending $a$ legally. Thus $T_a$ acts by the disjoint edge transpositions of color $a$.

**Tree lemma.** In any order, the product of the edge transpositions of a finite tree is one cycle on its vertices. The identity counts as a cycle on a singleton.

Here is the leaf argument used by the formalization. For a labeling fixed by the whole product, choose a leaf of maximal distance from the root, with parent $p$. Factor the product as $A(v\,p)D$. Both $A$ and $D$ fix the leaf $v$. Invariance at $v$ gives $f(Ap)=f(v)=f(Av)$. Thus $f\circ A$ assigns the same label to the two endpoints, and removing the transposition leaves $f$ invariant under $AD$. Induction on the number of remaining edges makes $f$ constant across each of them. In particular $f\circ A=f$, giving $f(p)=f(v)$ on the removed edge too. This argument applies to a forest as well. For a tree take $f$ to indicate membership in the orbit of the root under the entire product. Invariance forces this label to be constant throughout the tree. The orbit contains the root, so it contains every vertex.

One round of three updates uses the colors 1, 0 and 2 exactly once. Its least return time on any legal word, measured in rounds, is therefore the number of vertices.

## Counting the words

For $w\ge 1$, the root contributes one. A suffix of length $1\le d<w$ contributes $2^d$ words. There are two choices for the nonzero final letter, then two choices distinct from the next letter at each preceding position. A full-length suffix must start at 0 and end elsewhere. Write $E_w$ for the number of such suffixes. Of the $2^{w-1}$ proper length-$w$ strings starting at 0, each ending at 0 has two extensions ending elsewhere, and each ending elsewhere has one. Hence $E_1=0$ and $E_{w+1}=2^w-E_w$. Solving this recurrence and summing the shorter suffixes gives

$$
E_w=\frac{2^w+2(-1)^w}{3},\qquad
|W_w|=\frac{2^{w+2}+2(-1)^w-3}{3}.
$$

The second formula also gives 1 at $w=0$. Lean counts the same words by removing the rightmost letter. With right ghost $r$, any nonempty suffix ends in one of the two colors $c\ne r$. Removing that letter leaves a word with right ghost $c$. At width one only the real letter 0 is allowed. These disjoint classes give the recurrence in `Words.lean` and its two parity formulas.

## Splitting the infinite tape and recovering physical time

Set $k=2i$. The interval from $-k-1$ to $-2$ contains the legal word $(01)^i$. Site $-1$ holds 0. The interval from 0 to $k$ contains the legal word $3(01)^i$. The two words have widths $k$ and $k+1$. Decoding them gives current ones at the even sites of $[-k,k]$ and a memory bit only at 0. At $i=0$ the left interval is empty.

The first symbol of a nonempty legal word is 0 or 3. The separator can change only at phase $a=0$, when either possible right neighbor blocks the change. The same argument fixes the first exterior site to the left, including the empty-left-word case. Every exterior site on the right has right neighbor 0 and stays fixed. Thus both intervals see zero ghosts after every update. Each evolves by the tree rule already proved, independently of the other.

Put $q=4^{i+1}$. The two round periods are

$$
A=|W_{2i}|=(q-1)/3,\qquad B=|W_{2i+1}|=(2q-5)/3=2A-1.
$$

Every common divisor of $A$ and $B$ divides $2A-B=1$. Both words return after $n$ rounds exactly when $AB$ divides $n$. At times between completed rounds an exterior physical cell differs from its initial state, since its physical states cycle through 0, 1 and 2. At completed rounds the decoding is the initial decoding and is injective. Consequently the full configuration returns exactly at the multiples of $3AB$. Its first positive return is

$$
3AB=\frac{(q-1)(2q-5)}{3}=\frac{2\cdot4^{2i+2}-7\cdot4^{i+1}+5}{3}.
$$

In particular the boundary case $i=0$ has period 3.
