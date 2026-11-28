# Original conjecture

Enrico Formenti and Supreeti Kamilya, *The Curious Case of Reversible Elementary Second Order Cellular Automaton 115*, arXiv:2606.13159v1 (11 June 2026), §6.3, Conjecture 3. [arXiv record](https://arxiv.org/abs/2606.13159v1) · [Conjecture in the paper](https://arxiv.org/html/2606.13159v1#S6.SS3)

The paper states Conjecture 3 as follows.

> The period function $P(k)$ of the family $1(01)^{k}$ is such that $P(2i)=\frac{2\cdot 4^{2i+2}-7\cdot 4^{i+1}+5}{3}$ for $i\in\mathbb{N}$.

Here the memory row is one at the origin and zero elsewhere. The current row is the centered word $1(01)^k$ on sites $-k$ through $k$, with zeros beyond those sites. Rule 115 updates the current row using the elementary Wolfram rule and the previous row via XOR. The return is for the ordered pair of rows, with equality at every integer site. The Lean theorem `Rule115.conjecture3_least` in [Conjecture.lean](Conjecture.lean) specifies the least positive return, including the case $i=0$. [Paper definitions, §2](https://arxiv.org/html/2606.13159v1#S2) · [Initial family, §6](https://arxiv.org/html/2606.13159v1#S6)

ConjectureBench indexes the statement as `cb-0105`. [Pinned benchmark entry](https://github.com/bespokelabsai/conjecture-bench/blob/8d494791ace5894b860585d67ba8e69dbfed6376/problems/conjectures/cb-0105.json)
