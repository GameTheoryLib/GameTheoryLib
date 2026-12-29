module

public import GameTheoryLib.NormalForm.TwoPlayer
public import Mathlib.Order.CompleteLattice.Basic

/-!
# Equilibria against an opponent with an unknown goal

A leader fixes the goal of a first player, but does not know the goal of the second player. For
example, a principal hires an agent, and somebody else hires a hacker. The leader fears the worst
over all goals of the second player and over all Nash equilibria.

If the second player may also be indifferent between all actions, then this problem is simpler: the
second player chooses any action, and the first player answers with a best reply. No goal of the
second player has to be constructed for this. In particular, it is not necessary that a worst goal
exists.
-/

namespace GameTheoryLib.TwoPlayerGame

public section

variable {A B : Type*} {C U L : Type*}

/-- The best replies of the first player to an action of the second player. -/
@[expose] def bestReplies [LE U] (u : A → B → U) (b : B) : Set A := {a | ∀ a', u a' b ≤ u a b}

end

public section

universe u

variable {A B : Type u} {C U L : Type*} [Preorder U] {u : A → B → U} {v : C → A → B → U}

/-- A pair of actions is a Nash equilibrium for some goal of the second player if and only if the
first player gives a best reply. One of the goals has to be indifference. -/
theorem exists_isNashEquilibrium_iff (hv : ∃ c, ∀ a b b', v c a b ≤ v c a b') (a : A) (b : B) :
    (∃ c, (mk u (v c)).toStrategicGame.IsNashEquilibrium ((mk u (v c)).profile a b)) ↔
      a ∈ bestReplies u b := by
  simp only [isNashEquilibrium_iff]
  obtain ⟨c, hc⟩ := hv
  exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨c, h, fun b' => hc a b' b⟩⟩

/-- **The worst case over unknown goals.** The worst case over all goals of the second player and
all Nash equilibria is the worst case over all actions of the second player and all best replies of
the first player. One of the goals has to be indifference.

Reference: Hazzami, thesis (2026), Proposition 3.4.6. There, the assumption is that a worst goal
exists. This is not needed if a constant contract is allowed. -/
theorem iInf_isNashEquilibrium_eq [CompleteLattice L] (hv : ∃ c, ∀ a b b', v c a b ≤ v c a b')
    (J : A → B → L) :
    ⨅ (c) (a) (b) (_ : (mk u (v c)).toStrategicGame.IsNashEquilibrium ((mk u (v c)).profile a b)),
      J a b = ⨅ (b) (a) (_ : a ∈ bestReplies u b), J a b := by
  refine le_antisymm (le_iInf₂ fun b a => le_iInf fun ha => ?_)
    (le_iInf₂ fun c a => le_iInf₂ fun b hab => ?_)
  · obtain ⟨c, hc⟩ := (exists_isNashEquilibrium_iff hv a b).mpr ha
    exact iInf₂_le_of_le c a (iInf₂_le b hc)
  · exact iInf₂_le_of_le b a (iInf_le _ ((exists_isNashEquilibrium_iff hv a b).mp ⟨c, hab⟩))

end

end GameTheoryLib.TwoPlayerGame
