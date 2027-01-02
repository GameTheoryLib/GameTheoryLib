module

public import GameTheoryLib.Repeated.Stochastic.AdaptiveRate
public import GameTheoryLib.Repeated.Stochastic.Asymptotic
public import GameTheoryLib.Repeated.Stochastic.Defs
public import GameTheoryLib.Repeated.Stochastic.Determinant
public import GameTheoryLib.Repeated.Stochastic.Discounted
public import GameTheoryLib.Repeated.Stochastic.NPlayer
public import GameTheoryLib.Repeated.Stochastic.Optimality
public import GameTheoryLib.Repeated.Stochastic.Shapley
public import GameTheoryLib.Repeated.Stochastic.Undiscounted

/-!
# Stochastic games

Statewise auxiliary games, Shapley's Bellman contraction, discounted path
costs, and stationary mixed saddle optimality against behavioral strategies
for zero-sum games, and values, best responses, Markov potentials and gradient
play for any number of players. Zero-sum games without discounting have a
uniform value, the limit of the normalized discounted values.
-/
