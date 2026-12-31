/-
AbcSweep/Erdos368.lean

Partial result for Erdős Problem #368: P(n(n+1)) ≥ c * log n for all n ≥ 1
(beating Pasten's 2024 unconditional (log log n)^2 / log log log n bound),
and P(n(n+1)) → ∞ (verbatim erdos_368.variants.tendsto), from OpenAI's Lean 4 abc theorem.

Credits:
- abc theorem: openai/math (Apache-2.0), v4.35.0-rc2 port via steven-khimba/palomar936.
- F definition and erdos_368.variants.tendsto copied verbatim from google-deepmind/formal-conjectures
  (FormalConjectures/ErdosProblems/368.lean, Apache-2.0).
-/

module

public import Erdos368Proof.Abc

@[expose] public section

open Filter ABC

namespace Erdos368

/-- (Verbatim from google-deepmind/formal-conjectures: FormalConjectures/ErdosProblems/368.lean) -/
def F (n : ℕ) : ℕ := (n * (n + 1)).maxPrimeFac

/-- Partial result for Erdős #368: P(n(n+1)) ≥ c * log n eventually. -/
theorem erdos_368_log_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c * Real.log n ≤ (F n : ℝ) := by
  obtain ⟨K, hKpos, hK⟩ := abc_lt_const_pos 1 (by norm_num)
  let c : ℝ := 1 / (2 * Real.log 16)
  have hlog16 : 0 < Real.log 16 := Real.log_pos (by norm_num)
  refine ⟨c, by positivity, ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (K ^ 2 + 2)
  filter_upwards [eventually_ge_atTop (max 2 N)] with n hn
  have hn2 : 2 ≤ n := (le_max_left 2 N).trans hn
  have hnN : N ≤ n := (le_max_right 2 N).trans hn
  have habc := hK 1 n (n + 1) one_pos (by omega) (by omega) (Nat.coprime_one_left _) (by omega)
  rw [one_mul] at habc
  have hrad_le : (radical (n * (n + 1)) : ℝ) ≤ (4 : ℝ) ^ (F n) := by
    exact_mod_cast radical_le_four_pow_maxPrimeFac (n * (n + 1))
  have hpow : (radical (n * (n + 1)) : ℝ) ^ ((1 : ℝ) + 1) ≤ (16 : ℝ) ^ (F n) := by
    have h1 : (radical (n * (n + 1)) : ℝ) ^ ((1 : ℝ) + 1) = (radical (n * (n + 1)) : ℝ) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast]; norm_num
    rw [h1]
    calc (radical (n * (n + 1)) : ℝ) ^ (2 : ℕ)
        ≤ ((4 : ℝ) ^ (F n)) ^ (2 : ℕ) := pow_le_pow_left₀ (Nat.cast_nonneg _) hrad_le 2
      _ = ((4 : ℝ) ^ 2) ^ (F n) := by rw [← pow_mul, mul_comm, pow_mul]
      _ = (16 : ℝ) ^ (F n) := by norm_num
  have hstep : (n : ℝ) < K * (16 : ℝ) ^ (F n) := by
    have h1 : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
    have h2 := mul_le_mul_of_nonneg_left hpow hKpos.le
    linarith
  have hlog : Real.log (n : ℝ) ≤ Real.log K + (F n : ℝ) * Real.log 16 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have h16_pos : (0 : ℝ) < (16 : ℝ) ^ (F n) := by positivity
    have hlt := Real.log_lt_log hn_pos hstep
    rw [Real.log_mul hKpos.ne' h16_pos.ne', Real.log_pow] at hlt
    linarith
  have hK_le : Real.log K ≤ Real.log (n : ℝ) / 2 := by
    have hK2 : K ^ 2 < (n : ℝ) := by
      have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnN
      linarith
    have hlt := Real.log_lt_log (by positivity) hK2
    rw [Real.log_pow] at hlt
    push_cast at hlt
    linarith
  have hFn : Real.log (n : ℝ) / 2 ≤ (F n : ℝ) * Real.log 16 := by linarith
  dsimp only [c]
  rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
  linarith

/-- Uniform-in-n version: ∃ c > 0, ∀ n ≥ 1, c * log n ≤ F n (matching erdos_368.lower_bound shape). -/
theorem erdos_368_log_lower_bound_all :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → c * Real.log n ≤ (F n : ℝ) := by
  obtain ⟨c₀, hc₀, hev⟩ := erdos_368_log_lower_bound
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  let c : ℝ := min c₀ (2 / (Real.log (max 2 N : ℕ) + 1))
  have hlogN : 0 ≤ Real.log (max 2 N : ℕ) :=
    Real.log_nonneg (by exact_mod_cast (le_max_left 2 N : 2 ≤ max 2 N) |>.trans' (by norm_num))
  have hc_pos : 0 < c := lt_min hc₀ (by positivity)
  refine ⟨c, hc_pos, ?_⟩
  intro n hn
  by_cases hge : N ≤ n
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (Real.log_nonneg (by exact_mod_cast hn))).trans (hN n hge)
  · have hF2 : 2 ≤ F n := by
      unfold F
      have hge2 : 2 ≤ n * (n + 1) := by nlinarith
      obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : n * (n + 1) ≠ 1)
      have hpmem : p ∈ (n * (n + 1)).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd, by positivity⟩
      exact hp_prime.two_le.trans (Nat.le_maxPrimeFac (by positivity) hp_prime hp_dvd)
    have hlog_le : Real.log (n : ℝ) ≤ Real.log (max 2 N : ℕ) + 1 := by
      have : (n : ℝ) ≤ (max 2 N : ℕ) := by exact_mod_cast (show n ≤ max 2 N by omega)
      linarith [Real.log_le_log (by positivity) this]
    have hc_le : c ≤ 2 / (Real.log (max 2 N : ℕ) + 1) := min_le_right _ _
    have hprod : c * Real.log (n : ℝ) ≤ 2 := by
      calc c * Real.log (n : ℝ)
          ≤ (2 / (Real.log (max 2 N : ℕ) + 1)) * (Real.log (max 2 N : ℕ) + 1) :=
            mul_le_mul hc_le hlog_le (Real.log_nonneg (by exact_mod_cast hn)) (by positivity)
        _ = 2 := by field_simp
    exact hprod.trans (by exact_mod_cast hF2)

/-- Pólya (1918), deduced here from abc (verbatim from formal-conjectures). -/
theorem erdos_368.variants.tendsto : Tendsto F atTop atTop := by
  obtain ⟨c, hc, hev⟩ := erdos_368_log_lower_bound
  rw [tendsto_atTop_atTop]
  intro B
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  obtain ⟨M, hM⟩ := exists_nat_gt (Real.exp ((B : ℝ) / c))
  refine ⟨max N (max 1 M), ?_⟩
  intro n hn
  have h1 := hN n ((le_max_left _ _).trans hn)
  have hMn : M ≤ n := ((le_max_right 1 M).trans (le_max_right N _)).trans hn
  have hexp : Real.exp ((B : ℝ) / c) < (n : ℝ) := lt_of_lt_of_le hM (by exact_mod_cast hMn)
  have hlog : (B : ℝ) / c < Real.log (n : ℝ) := by
    rw [← Real.log_exp ((B : ℝ) / c)]
    exact Real.log_lt_log (Real.exp_pos _) hexp
  have hB : (B : ℝ) < c * Real.log (n : ℝ) := by linarith [(div_lt_iff₀ hc).mp hlog]
  have hBF : (B : ℝ) ≤ (F n : ℝ) := by linarith
  exact_mod_cast hBF

end Erdos368

/-!
# Solution

The compared declarations are stated and proved below. The abc input is OpenAI's Lean abc theorem (openai/math, Lean v4.35.0-rc2 port by steven-khimba/palomar936).
-/
