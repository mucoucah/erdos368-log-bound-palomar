module

public import Mathlib.Data.Nat.MaxPrimeFac
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Erdős Problem 368: the largest prime factor of n(n+1) is at least c log n

Challenge statements. The deliberate sorry marks the statement to be proved.
-/

@[expose] public section

namespace Erdos368

open Filter

/-- (Verbatim from google-deepmind/formal-conjectures: FormalConjectures/ErdosProblems/368.lean) -/
def F (n : ℕ) : ℕ := (n * (n + 1)).maxPrimeFac

/-- Partial result for Erdős #368: P(n(n+1)) ≥ c * log n eventually. -/
theorem erdos_368_log_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c * Real.log n ≤ (F n : ℝ) := by
  sorry

/-- Uniform-in-n version: ∃ c > 0, ∀ n ≥ 1, c * log n ≤ F n (matching erdos_368.lower_bound shape). -/
theorem erdos_368_log_lower_bound_all :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → c * Real.log n ≤ (F n : ℝ) := by
  sorry

/-- Pólya (1918), deduced here from abc (verbatim from formal-conjectures). -/
theorem erdos_368.variants.tendsto : Tendsto F atTop atTop := by
  sorry

end Erdos368
