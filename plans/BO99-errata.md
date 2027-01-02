# BO99 · Errata and proof notes

These notes use Başar & Olsder, *Dynamic Noncooperative Game Theory*,
second edition, SIAM, 1999. Pages refer to the printed book.

## Proposition 3.16

In the proof on p. 135, the displayed type of the reaction map in the
sentence following (i) has the two strategy spaces reversed. As in
Remark 3.18 on p. 134, the follower reacts to a leader strategy, so read
$T^2:\Gamma^1\to\Gamma^2$. The substitution in the next line already
uses this direction. The proposition stands.

For the comparison with a particular Nash pair, uniqueness of the
follower's best reply at the Nash commitment suffices. See the
[normal-form proof](../GameTheoryLib/NormalForm/Stackelberg.lean).
In the [policy game](../GameTheoryLib/Information/Communication/Commitment.lean),
it even suffices for all best actions at each reached posterior to
give the same sender payoff. Unused labels need no uniqueness.

## Secured and realized payoffs

Definitions 3.26–3.28 and Remark 3.19 (pp. 133–134) distinguish the
leader's secured cost from the cost actually realized if the follower
selects a different best response. The library maximizes payoffs.
Its pessimistic equilibrium pair includes a minimizing best reply
for the sender payoff. Definition 3.28 allows any follower best reply
at the leader's chosen strategy.

Definition 4.6, equation (4.13), Definition 4.7 and Property 4.2
(pp. 179–180) explain why a finite bound and arbitrarily accurate
guarantees can exist without a maximizing policy. [11H](11H.md)
proves the strict target criterion and tests exact attainment separately
in the [prosecutor game](../GameTheoryLib/Examples/Information/ProsecutorCommitment.lean).
