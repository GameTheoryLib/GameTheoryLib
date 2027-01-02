# YB24 · Errata and proof notes

These are GameTheoryLib's working notes on Yüksel & Başar, *Stochastic Teams,
Games, and Control under Information Constraints* (Birkhäuser, 2024). Page
numbers refer to the printed book. [11A](11A.md) and [11B](11B.md) use the
noiseless policy game of §18.1 with finitely supported laws and negated costs.
[11E](11E.md), [11F](11F.md) and [11J](11J.md) check the quadratic case in §18.2. Links identify the results
proved in Lean. Throughout these notes $b$ denotes the book's bias.

## Integration variables

On p. 668 the formula for the common cost integrates over the state, signal
and action. The sentence below names just the signal and source spaces.
For a randomized decoder the joint law is on
$\mathbb{M}\times\mathbb{X}\times\mathbb{M}$, since §18.1 takes actions
in the source space. An integral over just the signal and source requires
averaging the cost over the decoder's action law first. The
[policy game](../GameTheoryLib/Information/Communication/PolicyGame.lean)
uses the composed channel and allows a separate action type.

## Finite losses at equilibrium

The cost map in §9.2, equation (9.2), p. 337, is real-valued. Compare
Definition 9.2.3 on p. 340 and the signaling policies in (18.1), p. 669.
The [kernel model](../GameTheoryLib/Information/Communication/KernelCheapTalk.lean)
keeps finite expected losses at the proposed equilibrium and allows
infinite losses for deviations. This extension is a library convention.
For each payoff the bound must hold simultaneously for all actions at
almost every state, so that a state-dependent action cannot select an
exception to the bound.

The [infinite-loss example](../GameTheoryLib/Examples/Information/InfiniteLoss.lean)
explains why this matters. Even with a zero-loss separating equilibrium,
pooling can give infinite expected loss against every receiver deviation.
Comparisons in the extended order alone then accept a strictly dominated
action. Finiteness of some other policy pair would not exclude it.

## Babbling needs a prior best action

Proposition 18.1.1 (p. 669) needs an attainment hypothesis in the general
model of pp. 666–669. Take a source concentrated at zero, a single message,
real actions, zero sender cost and receiver cost $1/(1+u^2)$. Every randomized
reply has strictly positive expected cost. Some sufficiently large constant
action costs less, so the receiver has no best response.

Given a prior best action and any message law,
[`IsBestResponse.isCheapTalkEquilibrium`](../GameTheoryLib/Information/Communication/CheapTalkEquilibrium.lean)
proves the construction. Finite nonempty actions suffice for attainment.
Theorem `exists_isCheapTalkEquilibrium` uses that condition and a nonempty
message space. Theorem `isCheapTalkEquilibrium_const_iff` also allows
randomization over prior best actions.

## Average over the posterior

Remark 18.1.1 (p. 670) introduces the observed message as $x$ and then
conditions on $\gamma^e(m)=y$. Read $y$ as the same $x$ in this noiseless
model. The displayed objective leaves the state $m$ free.
For a selected receiver reply $a(q)$ at each posterior $q$, the sender minimizes

```math
\int \left(\int c^e(m,a(q))\,q(dm)\right)\eta(dq),
\qquad \int q\,\eta(dq)=P_0.
```

The inner integral averages over the state given the signal. For randomized
replies also average over the action law. [Posterior.lean](../GameTheoryLib/Information/Experiments/Posterior.lean)
proves the finite-support averaging identity and realizes a prescribed law
of labels. With a fixed message alphabet, the labels must fit that alphabet.
The [cheap-talk representation](../GameTheoryLib/Information/Communication/CheapTalkSplitting.lean)
retains a reply lottery at each label and checks sender incentives separately.
For commitment, [11G](11G.md) obtains the corrected objective under
sender-favorable tie breaking. The average of the best sender payoffs at the
posteriors bounds the payoff under an arbitrary receiver best reply. Equality
holds exactly when each action used at a reached label is sender-favorable.
The [Lean result](../GameTheoryLib/Information/Communication/Persuasion.lean)
uses finite nonempty actions and finitely supported laws. The
[signal bound](../GameTheoryLib/Information/Communication/PersuasionSupport.lean)
counts positive-prior states, so it remains useful on an infinite state space.

## Selection in the policy game

The Stackelberg display on p. 670 points to Remark 9.2.4 (p. 342).
Definition 9.2.5 assumes a unique follower reaction. The remark
discusses security and cooperation when reactions are not unique.
The same qualification appears in the footnote to (10.3) on p. 356.
These distinctions matter even for binary messages and actions.

In [11H](11H.md) the two rules minimize or maximize the sender payoff
over receiver best actions at every reached posterior. This yields a
best reply to each experiment. An optimal experiment is a further
requirement. For the [prosecutor](../GameTheoryLib/Examples/Information/ProsecutorCommitment.lean)
with prior guilt probability $0<p\le 1/2$ and at least two messages,
both values are $2p$. Only favorable selection attains the supremum.
This qualifies the optimization interpretation of Remark 18.1.1.
It does not contradict the definition of a Stackelberg pair.

## Ties and atoms in scalar cheap talk

Equation (18.2) on p. 671 gives the sender ideal action $m-b$. Use
[`quadratic x (-b)`](../GameTheoryLib/Information/Communication/Quadratic.lean)
to represent it.
[BiasedAdvice](../GameTheoryLib/Examples/Information/BiasedAdvice.lean) uses
$m+3/5$, so its bias in the book's convention is $-3/5$.

The proof of Theorem 18.2.2 (p. 672) uses strict sender preferences.
Nash optimality gives weak inequalities. For two distinct reached actions
$u<v$, the threshold $t=(u+v)/2+b$ separates their source values up to ties.
Taking conditional means gives $u\le t\le v$, hence $v-u\ge 2|b|$.
This agrees with (18.9) on p. 682. The
[scalar proofs](../GameTheoryLib/Information/Communication/ScalarCheapTalk.lean)
give the interval conclusion relative to the source support. At equality,
`quadratic_eq_of_tight_spacing` forces every source value inducing the upper
action to equal that action if the book's bias is positive. For negative
bias it is the lower action. This conclusion concerns source values,
so multiple states can still induce the action.

Equality can matter. Give 0 and 1 equal probability, set $b=1/2$ and let
the receiver use real actions. Truthful messages followed by actions 0 and 1
are an equilibrium. Type 0 strictly prefers 0 and type 1 is indifferent.
Dropping the singleton bin at 1 as suggested in Remark 18.2.6 (p. 682)
leaves a single message. The receiver's optimal action becomes $1/2$ and
the loss rises from 0 to $1/4$. The two equilibria have different payoffs.
[ThresholdAdvice](../GameTheoryLib/Examples/Information/ThresholdAdvice.lean)
proves both equilibria and the comparison in `receiverPayoffs_binary`.

## Randomization at a threshold

For Theorem 18.2.3 (p. 673), interpreting equivalence as matching the payoffs
of a **deterministic** quantizer fails for sources with atoms. A quantizer
that permits splitting an atom at a threshold avoids this objection.

Give 0, 1 and 2 equal probability and take $b=3/40$. Types 0 and 2 send low
and high respectively. Type 1 sends low with probability $1/3$. The posterior
means are $1/4$ and $8/5$. Their midpoint is $37/40$, the ideal action of
type 1. Thus the split is optimal and both extreme types strictly prefer
their assigned reply. The receiver's mean squared loss is
$(1/4+2/5)/3=13/60$. A deterministic partition gives loss 0 with three
singletons, $1/6$ when pooling a neighboring pair, and $2/3$ when pooling
the extremes or pooling all three. No deterministic partition matches $13/60$.
The [Lean example](../GameTheoryLib/Examples/Information/ThresholdAdvice.lean)
proves the equilibrium and classifies **all** deterministic reports against
arbitrary receiver best replies by the equality pattern of the three labels.
The [consumer](../tests/Examples/InformationConsumer.lean) also checks the
sender payoff obstruction on a countably infinite alphabet.

## Bin edges and separating hyperplanes

- Equations (18.4)–(18.5) on p. 674 use half-open bins. At a threshold
  with positive mass, this assigns the entire atom to the upper bin.
  The [three-state equilibrium](../GameTheoryLib/Examples/Information/ThresholdAdvice.lean)
  needs the low and high posteriors to include different fractions of
  the same atom. Condition on the actual message as in
  [`isReceiverBestResponse_quadratic_iff`](../GameTheoryLib/Information/Communication/Quadratic.lean)
  or use the weighted mean equation `isOptimalRule_quadratic_iff`.
  The midpoint in (18.5) locates indifference. It leaves the allocation
  of a tied atom to the policy, subject to the mean equations.
- On p. 675, the fixed-point equation following (18.4)–(18.5) should use the
  next edge $m_{k+1}$ in the second conditional mean, in place of $m_k+1$.
  The interior edge indices run from 1 through $N-1$. The endpoints are fixed.
- In Lemma 18.2.1(ii) on p. 682 the two inequalities are reversed for $h$
  as defined in (18.10). Expanding the squares gives
  $c^e(m,u^\alpha)-c^e(m,u^\beta)=2h(m)$.
  Thus $h(m)\le 0$ in the first bin and $h(m)\ge 0$ in the second.
  [`quadratic_halfspace`](../GameTheoryLib/Information/Communication/Quadratic.lean)
  proves the first inequality after multiplying by two and shifting the
  origin to the first action. Swapping the actions gives the second.
  Averaging both gives (18.9) with its printed weak inequality.

## Uniform intervals and uniqueness

Theorem 18.2.13 (pp. 680–681), attributed by the book to Crawford and
Sobel (1982), reference 189, uses the nonzero bias convention stated
on p. 671. The printed ceiling is correct. For uniform bins of positive
length the conditional mean in (18.4) is the midpoint. With the **book's**
bias, (18.5) gives $\ell_{i+1}=\ell_i-4b$. Summing the widths to one
gives $\ell_i=1/n+2b(n+1-2i)$ for $1\le i\le n$. The shortest width is
$1/n-2|b|(n-1)$, so equality in $2|b|n(n-1)\le 1$ loses a bin.
For instance $|b|=1/4$ permits one bin. For $b=0$ every finite positive
count works and the displayed ceiling formula is undefined.

Read uniqueness for a fixed count as uniqueness of the **ordered cuts
and induced actions**. Exchanging labels and changing the reply rule
accordingly gives another policy pair. A cutoff type is indifferent and
has probability zero. Assigning it to the other bin leaves both players'
incentives unchanged. This is a scope qualification for the term
“unique equilibrium” in the text.

The [interval characterization](../GameTheoryLib/Information/Communication/UniformCheapTalk.lean)
uses the opposite bias sign and right-closed bins. The
[maximum and loss comparison](../GameTheoryLib/Information/Communication/UniformBinCount.lean)
concern these interval encoders with arbitrary Markov receivers. Matching
the midpoint loss forces each receiver law to put unit mass at the
midpoint. Both players may deviate to any Markov policy. Classification
of arbitrary measurable encoders remains open here.

## What full revelation identifies

The proof of Theorem 18.2.16 (pp. 683–684) identifies an optimal outcome.
With finite second moments, unrestricted Euclidean receiver actions and
enough signals to reveal the state, the posterior mean minimizes receiver
loss. Orthogonality makes sender loss equal to receiver loss plus the squared
norm of the bias. The minimum forces the receiver to recover the state almost
surely. Distinct policy pairs can implement this outcome, for example by
permuting two message labels and changing the decoder accordingly. The
uniqueness claim needs this distinction. The argument also requires the
posterior mean to be feasible, which is an additional condition for a
discrete action set.

[`IsReceiverBestResponse.quadratic_payoff_eq_iff`](../GameTheoryLib/Information/Communication/Quadratic.lean)
identifies attainment with recovering the source on the prior support
under finitely supported laws. For a state-dependent source, recovery
can leave the state ambiguous. The [menu test](../tests/InformationConsumer.lean)
uses a singleton action set containing only the sender's ideal point.
It gives sender loss zero even at nonzero bias. For a restricted menu the
general conclusion is nearest-point optimality.

The [five-action example](../GameTheoryLib/Examples/Information/BiasedAdvicePersuasion.lean)
shows why feasibility matters **even when every state is an available action**.
Take states 0, 1 and 2 equally likely, actions spaced by $1/2$ from 0 to 2,
and $b=-3/5$ in (18.2). Every fully revealing experiment gives the sender
$-9/25$. Now let type 1 report 0 with probability $2/5$ and otherwise
report truthfully. The other types tell the truth. The posterior mean
at report 0 is $2/7$, so the unique nearest action is $1/2$. The other two
reports identify their states. The sender gets $-107/300$, a strict gain
of $1/300$ independent of tie breaking. This limits the extension of
Theorem 18.2.16 to discrete menus. Its unrestricted mean calculation still applies
when the posterior means are feasible.
