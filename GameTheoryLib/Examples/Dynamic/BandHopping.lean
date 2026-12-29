module

public import GameTheoryLib.Dynamic.Differential.Stochastic.Drift
public import GameTheoryLib.Dynamic.Differential.Stochastic.StepIntegral

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Example: a transmitter and a jammer on two bands

A transmitter sends on one of two frequency bands, and a jammer blocks one of them. The signal gets
through if the bands are different. The receiver observes the signal of each band with the noise of
a Brownian motion, and adds the two observations up with weights. A good band has the weight `a` and
a bad band the weight `b`. At each time of a grid, the bands may switch between good and bad, and
this may depend on everything that was observed before.

Both players randomize between the bands. Their best probabilities change with the weights: the
jammer blocks the good band more often, so the transmitter uses it less often. The value is the time
times `a * b / (a + b)`.

The actions change the law of the noise, and the weights depend on the noise. So the mean payoff
cannot be computed band by band. The proof uses a backward equation whose solution is the process of
weights, and the theorem of Girsanov for the stochastic integral.
-/

namespace GameTheoryLib.Examples.BandHopping

@[expose] public section

open ControlledLawGame MathlibExtras Matrix MeasureTheory ProbabilityTheory Set
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {T a b : ℝ}

/-- The strength of the signal in each band. The jammer blocks band `0` with probability `u`, and
the transmitter uses band `0` with probability `w`. -/
def signal (u w : Icc (0 : ℝ) 1) : Fin 2 → ℝ := ![w * (1 - u), (1 - w) * u]

/-- The jammer minimizes and the transmitter maximizes the mean of the weighted observations. The
process `z` gives the weights of the bands. -/
noncomputable def game (I : StochasticIntegral P T (Fin 2)) (z : ℝ → Ω → Fin 2 → ℝ) :
    ControlledLawGame Ω (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) :=
  driftGame I (fun _ _ u w => signal u w) (fun _ _ _ _ => 0) (I.integral z)

/-- At every time, one band is good and the other one is bad. -/
def IsWeights (a b : ℝ) (z : ℝ → Ω → Fin 2 → ℝ) : Prop := ∀ t ω, z t ω = ![a, b] ∨ z t ω = ![b, a]

/-- The jammer blocks band `0` with a probability that is proportional to its weight. -/
noncomputable def jam (ha : 0 < a) (hb : 0 < b) (x : Fin 2 → ℝ) : Icc (0 : ℝ) 1 :=
  if x 0 = a then ⟨a / (a + b), by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
  else ⟨b / (a + b), by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩

/-- The transmitter uses band `0` with a probability that is proportional to the weight of the other
band. -/
noncomputable def send (ha : 0 < a) (hb : 0 < b) (x : Fin 2 → ℝ) : Icc (0 : ℝ) 1 :=
  if x 0 = a then ⟨b / (a + b), by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
  else ⟨a / (a + b), by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩

private theorem weights_dotProduct (x : Fin 2 → ℝ) (u w : Icc (0 : ℝ) 1) :
    x ⬝ᵥ signal u w = x 0 * (w * (1 - u)) + x 1 * ((1 - w) * u) := by
  simp [signal, dotProduct, Fin.sum_univ_two]

/-- If the jammer blocks each band in proportion to its weight, the band of the transmitter does not
matter. -/
theorem dotProduct_signal_jam (ha : 0 < a) (hb : 0 < b) {x : Fin 2 → ℝ}
    (hx : x = ![a, b] ∨ x = ![b, a]) (w : Icc (0 : ℝ) 1) :
    x ⬝ᵥ signal (jam ha hb x) w = a * b / (a + b) := by
  have hab : a + b ≠ 0 := (add_pos ha hb).ne'
  rw [weights_dotProduct]
  rcases hx with rfl | rfl
  · simp only [jam, cons_val_zero, cons_val_one, ite_true]
    field_simp
    ring
  · by_cases h : b = a
    · subst h
      simp only [jam, cons_val_zero, cons_val_one, ite_true]
      field_simp
      ring
    · simp only [jam, cons_val_zero, cons_val_one, h, ite_false]
      field_simp
      ring

/-- If the transmitter uses `send`, the band of the jammer does not matter. -/
theorem dotProduct_signal_send (ha : 0 < a) (hb : 0 < b) {x : Fin 2 → ℝ}
    (hx : x = ![a, b] ∨ x = ![b, a]) (u : Icc (0 : ℝ) 1) :
    x ⬝ᵥ signal u (send ha hb x) = a * b / (a + b) := by
  have hab : a + b ≠ 0 := (add_pos ha hb).ne'
  rw [weights_dotProduct]
  rcases hx with rfl | rfl
  · simp only [send, cons_val_zero, cons_val_one, ite_true]
    field_simp
    ring
  · by_cases h : b = a
    · subst h
      simp only [send, cons_val_zero, cons_val_one, ite_true]
      field_simp
      ring
    · simp only [send, cons_val_zero, cons_val_one, h, ite_false]
      field_simp
      ring

private theorem backwardEquation (I : StochasticIntegral P T (Fin 2)) {z : ℝ → Ω → Fin 2 → ℝ}
    (hz : z ∈ I.integrands) (v : ℝ) :
    BackwardEquation I (I.integral z) (fun _ _ => v) (T * v) z where
  mem_integrands := hz
  ae_intervalIntegrable := ae_of_all _ fun _ => intervalIntegrable_const
  aemeasurable := aemeasurable_const
  exists_abs_le := ⟨_, ae_of_all _ fun _ => le_rfl⟩
  terminal_eq := ae_of_all _ fun ω => by simp

private theorem isAdmissible {I : StochasticIntegral P T (Fin 2)} {u w : ℝ → Ω → Icc (0 : ℝ) 1}
    (h : (fun t ω => signal (u t ω) (w t ω)) ∈ I.integrands) :
    IsAdmissible I (fun _ _ u w => signal u w) (fun _ _ _ _ => 0) u w where
  drift_mem := h
  ae_runningCost := ae_of_all _ fun _ => intervalIntegrable_const
  integrable_runningCost := by simp

/-- **The jammer can enforce the value.** They look at the current weights and randomize. No
transmitter gets more, even if they know the whole past. -/
theorem expectedCost_jam (I : StochasticIntegral P T (Fin 2)) (ha : 0 < a) (hb : 0 < b)
    {z : ℝ → Ω → Fin 2 → ℝ} (hz : z ∈ I.integrands) (hw : IsWeights a b z)
    {w : ℝ → Ω → Icc (0 : ℝ) 1}
    (h : (fun t ω => signal (jam ha hb (z t ω)) (w t ω)) ∈ I.integrands) :
    (game I z).expectedCost (fun t ω => jam ha hb (z t ω)) w = T * (a * b / (a + b)) :=
  expectedCost_eq_of_backwardEquation (backwardEquation I hz _)
    (fun t _ ω => (zero_add _).trans (dotProduct_signal_jam ha hb (hw t ω) _)) (isAdmissible h)

/-- **The transmitter can enforce the value.** No jammer can reduce it, even if they know the whole
past. -/
theorem expectedCost_send (I : StochasticIntegral P T (Fin 2)) (ha : 0 < a) (hb : 0 < b)
    {z : ℝ → Ω → Fin 2 → ℝ} (hz : z ∈ I.integrands) (hw : IsWeights a b z)
    {u : ℝ → Ω → Icc (0 : ℝ) 1}
    (h : (fun t ω => signal (u t ω) (send ha hb (z t ω))) ∈ I.integrands) :
    (game I z).expectedCost u (fun t ω => send ha hb (z t ω)) = T * (a * b / (a + b)) :=
  expectedCost_eq_of_backwardEquation (backwardEquation I hz _)
    (fun t _ ω => (zero_add _).trans (dotProduct_signal_send ha hb (hw t ω) _)) (isAdmissible h)

section Plans

variable {τ : ℕ → ℝ} {𝒢 : Filtration ℕ mΩ} {n : ℕ}

/-- The probability changes only at the times of the grid, and depends on the past. -/
def IsPlan (τ : ℕ → ℝ) (𝒢 : Filtration ℕ mΩ) (n : ℕ) (u : ℝ → Ω → Icc (0 : ℝ) 1) : Prop :=
  ∀ k < n, Measurable[𝒢 k] (u (τ k)) ∧ ∀ t ∈ Ico (τ k) (τ (k + 1)), u t = u (τ k)

/-- Two plans give an admissible drift. -/
theorem IsPlan.signal_mem {u w : ℝ → Ω → Icc (0 : ℝ) 1} (hu : IsPlan τ 𝒢 n u)
    (hw : IsPlan τ 𝒢 n w) : (fun t ω => signal (u t ω) (w t ω)) ∈ stepIntegrands τ 𝒢 n (Fin 2) := by
  intro k hk
  obtain ⟨hu, hu'⟩ := hu k hk
  obtain ⟨hw, hw'⟩ := hw k hk
  have hu := measurable_subtype_coe.comp hu
  have hw := measurable_subtype_coe.comp hw
  refine ⟨(@measurable_pi_iff _ _ _ (_) _ _).mpr fun i => ?_, ⟨1, fun ω i => ?_⟩, fun t ht => ?_⟩
  · fin_cases i
    · exact hw.mul (measurable_const.sub hu)
    · exact (measurable_const.sub hw).mul hu
  · obtain ⟨h₁, h₂⟩ := (u (τ k) ω).2
    obtain ⟨h₃, h₄⟩ := (w (τ k) ω).2
    fin_cases i <;> rw [abs_le] <;> simp only [signal] <;> constructor <;> simp <;> nlinarith
  · simp only [hu' t ht, hw' t ht]

/-- A measurable function of the weights is a plan. -/
theorem isPlan_comp {z : ℝ → Ω → Fin 2 → ℝ} (hz : z ∈ stepIntegrands τ 𝒢 n (Fin 2))
    {φ : (Fin 2 → ℝ) → Icc (0 : ℝ) 1} (hφ : Measurable φ) : IsPlan τ 𝒢 n fun t ω => φ (z t ω) :=
  fun k hk => ⟨hφ.comp (hz k hk).1, fun t ht => by simp only [(hz k hk).2.2 t ht]⟩

/-- The rule of the jammer is measurable. -/
theorem measurable_jam (ha : 0 < a) (hb : 0 < b) : Measurable (jam ha hb) :=
  Measurable.ite (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const) measurable_const
    measurable_const

/-- The rule of the transmitter is measurable. -/
theorem measurable_send (ha : 0 < a) (hb : 0 < b) : Measurable (send ha hb) :=
  Measurable.ite (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const) measurable_const
    measurable_const

end Plans

section Brownian

variable [IsProbabilityMeasure P] {B : Fin 2 → ℝ≥0 → Ω → ℝ} {n : ℕ}

/-- The band with the larger observation so far is good. This is checked at the times
`0, 1, 2, …`. -/
noncomputable def leader (B : Fin 2 → ℝ≥0 → Ω → ℝ) (a b : ℝ) (t : ℝ) (ω : Ω) : Fin 2 → ℝ :=
  if B 1 ⌊t⌋₊ ω ≤ B 0 ⌊t⌋₊ ω then ![a, b] else ![b, a]

/-- The stochastic integral for two Brownian motions and `n` rounds of length one. -/
noncomputable abbrev rounds (hB : ∀ i, IsPreBrownianReal (B i) P)
    (hmeas : ∀ i t, Measurable (B i t)) (hind : iIndepFun (fun i ω t => B i t ω) P) (n : ℕ) :
    StochasticIntegral P ((n : ℝ≥0) : ℝ) (Fin 2) :=
  (gaussianSteps_brownian hB hmeas hind (τ := fun k => (k : ℝ≥0)) Nat.mono_cast
    Nat.cast_zero).stochasticIntegral n

omit [IsProbabilityMeasure P] in
private theorem leader_mem (hmeas : ∀ i t, Measurable (B i t)) (a b : ℝ) (n : ℕ) :
    leader B a b ∈ stepIntegrands (fun k => ((k : ℝ≥0) : ℝ))
      (pastFiltration hmeas (τ := fun k => (k : ℝ≥0)) Nat.mono_cast) n (Fin 2) := by
  intro k _
  have hB (i : Fin 2) := measurable_pastFiltration hmeas (τ := fun k => (k : ℝ≥0)) Nat.mono_cast i
    (k := k) le_rfl
  refine ⟨?_, ⟨|a| + |b|, fun ω i => ?_⟩, fun t ht => ?_⟩
  · have h : leader B a b ((k : ℝ≥0) : ℝ) =
        fun ω => if B 1 k ω ≤ B 0 k ω then ![a, b] else ![b, a] := by
      funext ω
      simp [leader]
    rw [h]
    exact Measurable.ite (measurableSet_le (hB 1) (hB 0)) measurable_const measurable_const
  · have ha := abs_nonneg a
    have hb := abs_nonneg b
    simp only [leader]
    split_ifs <;> fin_cases i <;> simp [ha, hb]
  · have h : ⌊t⌋₊ = k := Nat.floor_eq_on_Ico k t (by simpa using ht)
    funext ω
    simp [leader, h]

private theorem isWeights_leader : IsWeights a b (leader B a b) := fun t ω => by
  rw [leader]
  split_ifs
  · exact .inl rfl
  · exact .inr rfl

/-- **A band that is ahead stays good, for the jammer.** The noise is given by two independent
Brownian motions. The band that is ahead at the start of a round is good in this round. The jammer
looks at the good band, and enforces `n * (a * b / (a + b))` after `n` rounds against every plan of
the transmitter. There is no hypothesis about stochastic calculus. -/
theorem expectedCost_leader_jam (hB : ∀ i, IsPreBrownianReal (B i) P)
    (hmeas : ∀ i t, Measurable (B i t)) (hind : iIndepFun (fun i ω t => B i t ω) P)
    (ha : 0 < a) (hb : 0 < b) {w : ℝ → Ω → Icc (0 : ℝ) 1}
    (hw : IsPlan (fun k => ((k : ℝ≥0) : ℝ)) (pastFiltration hmeas Nat.mono_cast) n w) :
    (game (rounds hB hmeas hind n) (leader B a b)).expectedCost
      (fun t ω => jam ha hb (leader B a b t ω)) w = n * (a * b / (a + b)) :=
  expectedCost_jam (rounds hB hmeas hind n) ha hb (leader_mem hmeas a b n) isWeights_leader
    ((isPlan_comp (leader_mem hmeas a b n) (measurable_jam ha hb)).signal_mem hw)

/-- **A band that is ahead stays good, for the transmitter.** The transmitter enforces the same
value against every plan of the jammer. So the two plans are a saddle point. -/
theorem expectedCost_leader_send (hB : ∀ i, IsPreBrownianReal (B i) P)
    (hmeas : ∀ i t, Measurable (B i t)) (hind : iIndepFun (fun i ω t => B i t ω) P)
    (ha : 0 < a) (hb : 0 < b) {u : ℝ → Ω → Icc (0 : ℝ) 1}
    (hu : IsPlan (fun k => ((k : ℝ≥0) : ℝ)) (pastFiltration hmeas Nat.mono_cast) n u) :
    (game (rounds hB hmeas hind n) (leader B a b)).expectedCost u
      (fun t ω => send ha hb (leader B a b t ω)) = n * (a * b / (a + b)) :=
  expectedCost_send (rounds hB hmeas hind n) ha hb (leader_mem hmeas a b n) isWeights_leader
    (hu.signal_mem (isPlan_comp (leader_mem hmeas a b n) (measurable_send ha hb)))

end Brownian

end

end GameTheoryLib.Examples.BandHopping
