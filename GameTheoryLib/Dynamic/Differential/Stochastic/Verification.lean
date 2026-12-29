module

public import GameTheoryLib.Dynamic.Differential.FeedbackNash
public import GameTheoryLib.Dynamic.Differential.Stochastic.Basic
public import GameTheoryLib.NormalForm.TwoPlayer

/-!
# Verification theorems for stochastic differential games

As without noise, a function of time and state gives a static game at each time and state. If the
feedback actions are a saddle point of value zero, then they are optimal for the mean cost. With
many players, the feedback actions have to be a Nash equilibrium of the static games. The equations
now contain the second derivatives of the value.
-/

namespace GameTheoryLib.StochasticDifferentialGame

@[expose] public section

open Set MeasureTheory OrderDual

variable {X ι Ω : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype ι] [MeasurableSpace Ω]
  {P : Measure Ω} {s : ℝ} {x : ℝ → Ω → X}

section ZeroSum

variable {U W : Type*} (G : StochasticDifferentialGame X (U × W) ℝ ι) (V : ℝ × X → ℝ)

/-- The static game at time `t` and state `x`, with the cost rate of `V`. -/
noncomputable def isaacsGame (t : ℝ) (x : X) : ZeroSumGame U W ℝ where
  cost u w := G.costRate V t x (u, w)

/-- The Hamilton–Jacobi–Isaacs equation with noise: at each interior time and each state, the
feedback actions are a saddle point of value zero, and `V` agrees with the terminal cost at the end.
The derivatives in the equation have to exist, and `V` is continuous until the end.

Reference: Fleming & Soner, *Controlled Markov Processes and Viscosity Solutions* (2nd ed., 2006),
ch. XI. -/
structure SolvesIsaacs (p : ℝ → X → U) (q : ℝ → X → W) : Prop extends G.IsTwiceRegular V where
  /-- The value at the end is the terminal cost. -/
  terminal : ∀ y, V (G.horizon, y) = G.terminalCost y
  /-- The feedback actions are a saddle point. -/
  isSaddlePoint : ∀ t ∈ Ioo 0 G.horizon, ∀ y, (G.isaacsGame V t y).IsSaddlePoint (p t y) (q t y)
  /-- The value of the static game is zero. -/
  cost_eq_zero : ∀ t ∈ Ioo 0 G.horizon, ∀ y, (G.isaacsGame V t y).cost (p t y) (q t y) = 0

namespace SolvesIsaacs

variable {G V} {p : ℝ → X → U} {q : ℝ → X → W}

/-- The rule `p` secures the mean of `V` against every disturbance, which may also be random. -/
theorem expectedCost_le (h : G.SolvesIsaacs V p q) (hs : s ∈ Icc 0 G.horizon) {w : ℝ → Ω → W}
    (hx : G.IsPlay P V s x fun t ω => (p t (x t ω), w t ω)) :
    G.expectedCost P s x (fun t ω => (p t (x t ω), w t ω)) ≤ ∫ ω, V (s, x s ω) ∂P :=
  hx.expectedCost_le hs.2 (fun y => (h.terminal y).ge) fun t ht ω =>
    have ht' : t ∈ Ioo 0 G.horizon := ⟨hs.1.trans_lt ht.1, ht.2⟩
    (h.isSaddlePoint t ht' _ (p t (x t ω)) (w t ω)).trans_eq (h.cost_eq_zero t ht' _)

/-- The rule `q` secures the mean of `V` against every controller, who may also randomize. -/
theorem le_expectedCost (h : G.SolvesIsaacs V p q) (hs : s ∈ Icc 0 G.horizon) {u : ℝ → Ω → U}
    (hx : G.IsPlay P V s x fun t ω => (u t ω, q t (x t ω))) :
    ∫ ω, V (s, x s ω) ∂P ≤ G.expectedCost P s x fun t ω => (u t ω, q t (x t ω)) :=
  hx.le_expectedCost hs.2 (fun y => (h.terminal y).le) fun t ht ω =>
    have ht' : t ∈ Ioo 0 G.horizon := ⟨hs.1.trans_lt ht.1, ht.2⟩
    (h.cost_eq_zero t ht' _).symm.trans_le (h.isSaddlePoint t ht' _ (u t ω) (q t (x t ω)))

/-- **Verification theorem.** If both players use their rules, then the mean cost is the mean of `V`
at the start. By the two bounds before, neither player can do better alone.

Reference: Fleming & Soner, *Controlled Markov Processes and Viscosity Solutions* (2nd ed., 2006),
chs. IV and XI. -/
theorem expectedCost_eq (h : G.SolvesIsaacs V p q) (hs : s ∈ Icc 0 G.horizon)
    (hx : G.IsPlay P V s x fun t ω => (p t (x t ω), q t (x t ω))) :
    G.expectedCost P s x (fun t ω => (p t (x t ω), q t (x t ω))) = ∫ ω, V (s, x s ω) ∂P :=
  le_antisymm (h.expectedCost_le hs hx) (h.le_expectedCost hs hx)

end SolvesIsaacs

end ZeroSum

section FeedbackNash

variable {N : Type*} {A : N → Type*} (G : StochasticDifferentialGame X (∀ i, A i) (N → ℝ) ι)

/-- The same game with the cost of a single player. -/
def playerGame {A : Type*} (G : StochasticDifferentialGame X A (N → ℝ) ι) (i : N) :
    StochasticDifferentialGame X A ℝ ι where
  toDifferentialGame := G.toDifferentialGame.playerGame i
  diffusion := G.diffusion

/-- The static game at time `t` and state `x`, in which player `i` pays the cost rate of `V i`. It
uses the dual order, so that a larger payoff is a smaller cost. -/
noncomputable def stageGame (V : N → ℝ × X → ℝ) (t : ℝ) (x : X) : StrategicGame N ℝᵒᵈ where
  strategy := A
  payoff a i := toDual ((G.playerGame i).costRate (V i) t x a)

variable {G} [DecidableEq N] {V : N → ℝ × X → ℝ} {p : ℝ → X → ∀ i, A i} {i : N}
  (hT : ∀ y, V i (G.horizon, y) = G.terminalCost y i)
  (h₀ : ∀ t ∈ Ioo 0 G.horizon, ∀ y, (G.playerGame i).costRate (V i) t y (p t y) = 0)
include hT h₀

omit [DecidableEq N] in
/-- If the cost rate of a player is zero under the feedback rules, then their mean cost is the mean
of `V` at the start. -/
theorem expectedCost_eq_of_costRate_eq_zero (hs : s ∈ Icc 0 G.horizon)
    (hx : (G.playerGame i).IsPlay P (V i) s x fun t ω => p t (x t ω)) :
    (G.playerGame i).expectedCost P s x (fun t ω => p t (x t ω)) = ∫ ω, V i (s, x s ω) ∂P :=
  le_antisymm
    (hx.expectedCost_le hs.2 (fun y => (hT y).ge) fun t ht _ =>
      (h₀ t ⟨hs.1.trans_lt ht.1, ht.2⟩ _).le)
    (hx.le_expectedCost hs.2 (fun y => (hT y).le) fun t ht _ =>
      (h₀ t ⟨hs.1.trans_lt ht.1, ht.2⟩ _).ge)

/-- **Verification of feedback Nash equilibria.** If the feedback actions are a Nash equilibrium of
each static game, then a player who changes their own actions has a mean cost of at least the mean
of `V`. The hypothesis that the deviation is a play for `V i` contains the formula of Dynkin, so no
smoothness of `V i` is assumed separately.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.), §6.7,
Theorem 6.27. -/
theorem le_expectedCost_of_stageNash
    (hp : ∀ t ∈ Ioo 0 G.horizon, ∀ y, (G.stageGame V t y).IsNashEquilibrium (p t y))
    (hs : s ∈ Icc 0 G.horizon) {d : ℝ → Ω → A i}
    (hx : (G.playerGame i).IsPlay P (V i) s x
      fun t ω => Function.update (p t (x t ω)) i (d t ω)) :
    ∫ ω, V i (s, x s ω) ∂P ≤ (G.playerGame i).expectedCost P s x
      fun t ω => Function.update (p t (x t ω)) i (d t ω) :=
  hx.le_expectedCost hs.2 (fun y => (hT y).le) fun t ht ω =>
    have ht' : t ∈ Ioo 0 G.horizon := ⟨hs.1.trans_lt ht.1, ht.2⟩
    (h₀ t ht' _).symm.trans_le (hp t ht' (x t ω) i (d t ω))

end FeedbackNash

end

end GameTheoryLib.StochasticDifferentialGame
