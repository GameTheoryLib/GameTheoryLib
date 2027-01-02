module

public import GameTheoryLib.Information.Bayesian.Defs
public import GameTheoryLib.NormalForm.TwoPlayer

import GameTheoryLib.MathlibExtras.StdSimplex
import GameTheoryLib.NormalForm.MixedStrategy

/-!
# Two-player games with private information on one side

The row player learns a state `s`, and the column player only knows the law of `s`. A Bayesian
equilibrium is then a mixture `x s` for every state and one mixture `y` of the column player. The
mixture `x s` is a best response to `y` in the state `s`, and `y` is a best response on average.
-/

namespace GameTheoryLib.BayesianGame

public section

open Convexity Function MathlibExtras

universe u

variable {S A B : Type u}

/-- The row player has one type for every state. The column player has only one type. -/
@[expose]
def OneSidedType (S : Type u) : TwoPlayer → Type u
  | .row => S
  | .col => PUnit

instance [DecidableEq S] : ∀ i, DecidableEq (OneSidedType S i)
  | .row => inferInstanceAs (DecidableEq S)
  | .col => inferInstanceAs (DecidableEq PUnit)

/-- The types in the state `s`. -/
@[expose]
def oneSidedTypes (s : S) : ∀ i, OneSidedType S i
  | .row => s
  | .col => ⟨⟩

/-- The state is drawn from `p` and only the row player learns it. The game `G s` is played in the
state `s`. -/
@[expose]
noncomputable def oneSided (p : StdSimplex ℝ S) (G : S → TwoPlayerGame A B ℝ) :
    BayesianGame TwoPlayer (OneSidedType S) where
  action i _ := TwoPlayerGame.action A B i
  prior := p.map oneSidedTypes
  payoff t := (G (t .row)).toStrategicGame.payoff

variable {p : StdSimplex ℝ S} {G : S → TwoPlayerGame A B ℝ}

/-- The mixtures `x s` of the row player and the mixture `y` of the column player. Every profile
has this form. -/
@[expose]
def oneSidedProfile (x : S → MixedStrategy A) (y : MixedStrategy B) : (oneSided p G).Profile
  | .row => x
  | .col => fun _ => y

/-- Every profile is given by its mixtures. -/
theorem exists_eq_oneSidedProfile (σ : (oneSided p G).Profile) :
    ∃ x y, σ = oneSidedProfile x y :=
  ⟨σ .row, σ .col ⟨⟩, funext fun i => by cases i <;> rfl⟩

private theorem statePayoff_oneSidedProfile (x : S → MixedStrategy A) (y : MixedStrategy B)
    (i : TwoPlayer) (s : S) :
    (oneSided p G).statePayoff (oneSidedProfile x y) i (oneSidedTypes s) =
      (x s).iConvexComb fun a => y.iConvexComb fun b =>
        (G s).toStrategicGame.payoff ((G s).profile a b) i :=
  (G s).expectedPayoff_eq_iConvexComb
    (fun j => (oneSidedProfile x y : (oneSided p G).Profile) j (oneSidedTypes s j)) i

/-- The expected payoff of the informed player. -/
theorem exAntePayoff_oneSided_row (x : S → MixedStrategy A) (y : MixedStrategy B) :
    (oneSided p G).exAntePayoff (oneSidedProfile x y) .row =
      p.iConvexComb fun s => (x s).iConvexComb fun a => y.iConvexComb ((G s).payoff₁ a) :=
  (iConvexComb_map ..).trans
    (iConvexComb_congr fun s _ => statePayoff_oneSidedProfile x y .row s)

/-- The expected payoff of the uninformed player. -/
theorem exAntePayoff_oneSided_col (x : S → MixedStrategy A) (y : MixedStrategy B) :
    (oneSided p G).exAntePayoff (oneSidedProfile x y) .col =
      p.iConvexComb fun s => (x s).iConvexComb fun a => y.iConvexComb ((G s).payoff₂ a) :=
  (iConvexComb_map ..).trans
    (iConvexComb_congr fun s _ => statePayoff_oneSidedProfile x y .col s)

private theorem average_row (x : S → MixedStrategy A) (y : MixedStrategy B) (s : S) :
    (oneSided p G).prior.iConvexComb ({t | t .row = s}.indicator
        ((oneSided p G).statePayoff (oneSidedProfile x y) .row)) =
      p.weights s * (x s).iConvexComb fun a => y.iConvexComb ((G s).payoff₁ a) := by
  classical
  refine (iConvexComb_map ..).trans ((iConvexComb_congr fun r _ => ?_).trans
    (iConvexComb_ite p s _))
  by_cases h : r = s
  · subst h
    exact (Set.indicator_of_mem (show oneSidedTypes r .row = r from rfl) _).trans
      ((statePayoff_oneSidedProfile x y .row r).trans (ite_eq_left rfl).symm)
  · exact (Set.indicator_of_notMem (show ¬ oneSidedTypes r .row = s from h) _).trans
      (ite_eq_right h).symm

private theorem average_col (x : S → MixedStrategy A) (y : MixedStrategy B) :
    (oneSided p G).prior.iConvexComb ({t | t .col = ⟨⟩}.indicator
        ((oneSided p G).statePayoff (oneSidedProfile x y) .col)) =
      p.iConvexComb fun s => (x s).iConvexComb fun a => y.iConvexComb ((G s).payoff₂ a) :=
  (iConvexComb_congr fun t _ => Set.indicator_of_mem (show t .col = ⟨⟩ from rfl) _).trans
    (exAntePayoff_oneSided_col x y)

variable [DecidableEq S]

private theorem deviateAt_row (x : S → MixedStrategy A) (y : MixedStrategy B) (s : S)
    (q : MixedStrategy A) : (oneSided p G).deviateAt (oneSidedProfile x y) .row s q =
      oneSidedProfile (update x s q) y := by
  funext i
  cases i
  · exact update_self ..
  · exact update_of_ne (by simp) ..

private theorem deviateAt_col (x : S → MixedStrategy A) (y q : MixedStrategy B) :
    (oneSided p G).deviateAt (oneSidedProfile x y) .col ⟨⟩ q = oneSidedProfile x q := by
  funext i
  cases i
  · exact update_of_ne (by simp) ..
  · exact (update_self ..).trans (funext fun _ => update_self ..)

private theorem deviation_row_iff (x : S → MixedStrategy A) (y : MixedStrategy B) (s : S) (a : A) :
    (oneSided p G).interimPayoff
      ((oneSided p G).deviateAt (oneSidedProfile x y) .row s (.single a)) .row s ≤
        (oneSided p G).interimPayoff (oneSidedProfile x y) .row s ↔
      (p.weights s ≠ 0 → y.iConvexComb ((G s).payoff₁ a) ≤
        (x s).iConvexComb fun a => y.iConvexComb ((G s).payoff₁ a)) := by
  refine (iff_of_eq (congrArg (fun σ => (oneSided p G).interimPayoff σ .row s ≤ _)
    (deviateAt_row x y s (.single a)))).trans ((oneSided p G).interimPayoff_le_iff.trans
      ((iff_of_eq (congrArg₂ (· ≤ ·) (average_row _ y s) (average_row x y s))).trans ?_))
  rw [update_self, iConvexComb_single]
  rcases (p.weights_nonneg s).eq_or_lt with h | h
  · simp [← h]
  · simp [mul_le_mul_iff_right₀ h, h.ne']

private theorem deviation_col_iff (x : S → MixedStrategy A) (y : MixedStrategy B) (b : B) :
    (oneSided p G).interimPayoff
      ((oneSided p G).deviateAt (oneSidedProfile x y) .col ⟨⟩ (.single b)) .col ⟨⟩ ≤
        (oneSided p G).interimPayoff (oneSidedProfile x y) .col ⟨⟩ ↔
      (p.iConvexComb fun s => (x s).iConvexComb fun a => (G s).payoff₂ a b) ≤
        p.iConvexComb fun s => (x s).iConvexComb fun a => y.iConvexComb ((G s).payoff₂ a) := by
  refine (iff_of_eq (congrArg (fun σ => (oneSided p G).interimPayoff σ .col ⟨⟩ ≤ _)
    (deviateAt_col x y (.single b)))).trans ((oneSided p G).interimPayoff_le_iff.trans
      ((iff_of_eq (congrArg₂ (· ≤ ·) (average_col x _) (average_col x y))).trans ?_))
  simp only [iConvexComb_single]

/-- **Equilibria with private information on one side.** In every state of positive probability,
the informed player has a best response to `y`. The other player has a best response on
average. -/
theorem isBayesianEquilibrium_oneSided_iff {x : S → MixedStrategy A} {y : MixedStrategy B} :
    (oneSided p G).IsBayesianEquilibrium (oneSidedProfile x y) ↔
      (∀ s, p.weights s ≠ 0 → ∀ a, y.iConvexComb ((G s).payoff₁ a) ≤
        (x s).iConvexComb fun a => y.iConvexComb ((G s).payoff₁ a)) ∧
      ∀ b, (p.iConvexComb fun s => (x s).iConvexComb fun a => (G s).payoff₂ a b) ≤
        p.iConvexComb fun s => (x s).iConvexComb fun a => y.iConvexComb ((G s).payoff₂ a) := by
  exact ⟨fun h => ⟨fun s hs a => (deviation_row_iff x y s a).mp (h .row s a) hs,
    fun b => (deviation_col_iff x y b).mp (h .col ⟨⟩ b)⟩, fun h i => match i with
      | .row => fun s a => (deviation_row_iff x y s a).mpr fun hs => h.1 s hs a
      | .col => fun _ b => (deviation_col_iff x y b).mpr (h.2 b)⟩

end

end GameTheoryLib.BayesianGame
