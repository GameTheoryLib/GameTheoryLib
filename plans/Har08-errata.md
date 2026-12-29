# Har08 · Errata and proof notes

These are GameTheoryLib's working notes from the Lean formalization ([1D](1D.md), [1F](1F.md)) of Sergiu Hart, *Discrete
Colonel Blotto and General Lotto games*, International Journal of Game Theory 36, 441–460 (2008). “Proved” refers to the Lean
statement or counterexample. Numbers and pages follow the published paper.

Theorems 1 to 4 (values and optimal strategies) and 7, and Propositions 6, 8 and 9 stand. Proposition 10 needs one more
condition.

| Finding | Published paper | Status |
|---|---|---|
| [One battlefield is not enough](#one-battlefield-is-not-enough) | Proposition 10, p. 457 | Condition missing, counterexample and repair proved |
| [Misprints](#misprints) | pp. 449, 455 and 457 | No effect on the results |

## One battlefield is not enough

Player $A$ has the larger budget. Proposition 10 bounds what they can win if $B/K\le m\le A/K<m+1$, the budget $B$ is even, and
$K'=B/m$ is an integer. In the proof, player $B$ divides the budget among $K'$ battlefields with uniform even numbers from
$0$ to $2m$, by Proposition 6 (ii). But Proposition 6 needs at least two battlefields. For $K'=1$ all $B=m$ soldiers go to
one battlefield, and their number cannot be random.

The bound is then false. Let $A=7$, $B=2$ and $K=3$, so $m=2$ and $\alpha=1/3$. The bound is $19/27$, or $19/9$ without the
division by $K$. Let player $A$ send three soldiers to a random battlefield and two to each of the others. This wins at least
$7/3>19/9$ (`SevenAgainstTwo.not_exists_bound`).

The statement holds with the condition $K'\ge2$ (`exists_forall_expectedCost_le`). The proof there does not need $m\le A/K<m+1$.

## Misprints

- Page 449, proof of Theorem 3: the value is $(\alpha-\beta)/(m+1)$, not $(a-\beta)/(m+1)$.
- Page 455, Case 2.2: the text has $k$ increasing and $k-1$ decreasing columns. Fig. 4 has $k-1$ and $k$, and only this
  gives constant row sums.
- Page 457, proof of Proposition 9: the value is $(a-b)/a=(A-B)/A$, not $(a-b)/b=(A-B)/B$. The statement is correct.
