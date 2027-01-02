module

public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Set.Defs

import Mathlib.Data.Finset.Max

/-!
# Counting separated points in an interval

Sum a lower bound for successive gaps to bound the number of points in a finite set.
-/

namespace GameTheoryLib.MathlibExtras

public section

/-- A nonempty finite set of points in an interval has room for one fewer gaps
than points, each of size at least `d`. -/
theorem card_sub_one_nsmul_le_sub {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] {s : Finset G} {l u d : G} (hne : s.Nonempty)
    (hmem : ∀ a ∈ s, a ∈ Set.Icc l u)
    (hgap : ∀ a ∈ s, ∀ b ∈ s, a < b → d ≤ b - a) :
    (s.card - 1) • d ≤ u - l := by
  induction s using Finset.induction_on_max generalizing u with
  | empty => simp at hne
  | insert a s hlt ih =>
    have ha := hmem a (Finset.mem_insert_self a s)
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa using ha.1.trans ha.2
    have hsub : s ⊆ insert a s := Finset.subset_insert a s
    have hbound := ih (u := a - d) hs (fun b hb =>
      ⟨(hmem b (hsub hb)).1, le_sub_comm.mp
        (hgap b (hsub hb) a (Finset.mem_insert_self a s) (hlt b hb))⟩)
      fun b hb c hc => hgap b (hsub hb) c (hsub hc)
    rw [Finset.card_insert_of_notMem (fun h => lt_irrefl a (hlt a h)), Nat.add_sub_cancel]
    calc
      s.card • d = (s.card - 1) • d + d := by
        rw [← succ_nsmul, Nat.sub_add_cancel hs.card_pos]
      _ ≤ a - d - l + d := add_le_add_left hbound _
      _ = a - l := by rw [sub_right_comm, sub_add_cancel]
      _ ≤ u - l := sub_le_sub_right ha.2 l

end

end GameTheoryLib.MathlibExtras
