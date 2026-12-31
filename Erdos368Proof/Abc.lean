/-
AbcSweep/Abc.lean

Bridge from OpenAI's Lean 4 formalization of the abc conjecture
(OAI.NumberTheory.ABC.Rational.reduction, ported to Lean v4.35.0-rc2)
to the ABC.radical, Nat.Full, and Nat.Powerful definitions from
google-deepmind/formal-conjectures, plus elementary radical lemmas.

Credits:
- abc theorem: openai/math (Apache-2.0), commit 0a7d702ba75db81ba09de7600adeefcd637588c1,
  with v4.35.0-rc2 compatibility edits from steven-khimba/palomar936 (Apache-2.0).
- Nat.Full, Nat.Powerful, ABC.radical definitions from google-deepmind/formal-conjectures (Apache-2.0).
-/

module

public import OAI.NumberTheory.ABC.FiniteObstruction
public import OAI.NumberTheory.ABC.Rational.Reduction
public import OAI.NumberTheory.ABC.Rational.Deduction
public import Mathlib.Data.Nat.MaxPrimeFac
public import Mathlib.NumberTheory.Primorial
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

open scoped Nat

namespace Nat

/--
A natural number n is k-full (or k-powerful) if for every prime factor p of n,
the k-th power p^k also divides n.
(Verbatim from google-deepmind/formal-conjectures: FormalConjecturesForMathlib/Data/Nat/Full.lean)
-/
def Full (k : ℕ) (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p ^ k ∣ n

/--
A Powerful number is a natural number n where for every prime divisor p, p^2 divides n.
(Verbatim from google-deepmind/formal-conjectures: FormalConjecturesForMathlib/Data/Nat/Full.lean)
-/
abbrev Powerful : ℕ → Prop := (2).Full

end Nat

namespace ABC

/--
The radical of n is the product of the distinct prime factors of n.
(Verbatim from google-deepmind/formal-conjectures: FormalConjectures/Wikipedia/ABC.lean)
-/
def radical (n : ℕ) : ℕ := n.primeFactors.prod id

theorem radical_eq_oai (n : ℕ) : radical n = OAI.NumberTheory.ABC.radical n := rfl

theorem radical_pos (n : ℕ) : 0 < radical n := by
  unfold radical
  exact Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun p hp =>
    (Nat.prime_of_mem_primeFactors hp).ne_zero)

theorem one_le_radical_real (n : ℕ) : (1 : ℝ) ≤ (radical n : ℝ) := by
  exact_mod_cast radical_pos n

theorem radical_le_self {n : ℕ} (hn : n ≠ 0) : radical n ≤ n := by
  unfold radical
  have hdvd : n.primeFactors.prod id ∣ n := by
    apply Finset.prod_primes_dvd
    · intro p hp; exact (Nat.prime_of_mem_primeFactors hp).prime
    · intro p hp; exact Nat.dvd_of_mem_primeFactors hp
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd

theorem radical_le_of_dvd {a b : ℕ} (hab : a ∣ b) (hb : b ≠ 0) :
    radical a ≤ radical b := by
  unfold radical
  apply Finset.prod_le_prod_of_subset_of_one_le
  · exact Nat.primeFactors_mono hab hb
  · intro p hp _
    exact (Nat.prime_of_mem_primeFactors hp).one_le

theorem radical_mul_le (a b : ℕ) : radical (a * b) ≤ radical a * radical b := by
  by_cases ha : a = 0
  · subst ha; rw [zero_mul]; exact Nat.le_mul_of_pos_right _ (radical_pos b)
  by_cases hb : b = 0
  · subst hb; rw [mul_zero]; exact Nat.le_mul_of_pos_left _ (radical_pos a)
  unfold radical
  rw [Nat.primeFactors_mul ha hb]
  have h1 : (a.primeFactors ∪ b.primeFactors).prod id * (a.primeFactors ∩ b.primeFactors).prod id =
      a.primeFactors.prod id * b.primeFactors.prod id :=
    Finset.prod_union_inter
  have hpos : 1 ≤ (a.primeFactors ∩ b.primeFactors).prod id :=
    Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p hp =>
      (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).ne_zero)
  calc (a.primeFactors ∪ b.primeFactors).prod id
      ≤ (a.primeFactors ∪ b.primeFactors).prod id * (a.primeFactors ∩ b.primeFactors).prod id :=
        Nat.le_mul_of_pos_right _ hpos
    _ = a.primeFactors.prod id * b.primeFactors.prod id := h1

theorem radical_pow_le (a k : ℕ) : radical (a ^ k) ≤ radical a := by
  by_cases hk : k = 0
  · subst hk; simp [radical]; exact radical_pos a
  · unfold radical
    rw [Nat.primeFactors_pow a hk]

theorem prod_prime_pow_dvd_of_forall {k m : ℕ} (s : Finset ℕ)
    (hp : ∀ p ∈ s, Nat.Prime p) (hdvd : ∀ p ∈ s, p ^ k ∣ m) :
    (∏ p ∈ s, p ^ k) ∣ m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_p : Nat.Prime a := hp a (Finset.mem_insert_self a s)
    have ha_d : a ^ k ∣ m := hdvd a (Finset.mem_insert_self a s)
    have hs_d : (∏ p ∈ s, p ^ k) ∣ m := ih (fun p h => hp p (Finset.mem_insert_of_mem h))
      (fun p h => hdvd p (Finset.mem_insert_of_mem h))
    have hcop : (a ^ k).Coprime (∏ p ∈ s, p ^ k) := by
      apply Nat.Coprime.prod_right
      intro p hps
      have hne : a ≠ p := fun h => ha (h ▸ hps)
      exact ((Nat.coprime_primes ha_p (hp p (Finset.mem_insert_of_mem hps))).mpr hne).pow k k
    exact hcop.mul_dvd_of_dvd_of_dvd ha_d hs_d

theorem radical_pow_le_of_full {k m : ℕ} (hm : m ≠ 0) (hfull : Nat.Full k m) :
    (radical m) ^ k ≤ m := by
  unfold radical
  rw [← Finset.prod_pow]
  have hdvd : (∏ p ∈ m.primeFactors, p ^ k) ∣ m :=
    prod_prime_pow_dvd_of_forall m.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp) hfull
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hdvd

theorem radical_le_rpow_of_full {k m : ℕ} (hk : 0 < k) (hm : m ≠ 0) (hfull : Nat.Full k m) :
    (radical m : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
  have h1 : ((radical m : ℝ)) ^ k ≤ (m : ℝ) := by
    exact_mod_cast radical_pow_le_of_full hm hfull
  have hrad : (0 : ℝ) ≤ (radical m : ℝ) := Nat.cast_nonneg _
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  calc (radical m : ℝ)
      = ((radical m : ℝ) ^ (k : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) := by
        rw [← Real.rpow_mul hrad, mul_one_div_cancel (ne_of_gt hkpos), Real.rpow_one]
    _ = ((radical m : ℝ) ^ k) ^ ((1 : ℝ) / (k : ℝ)) := by
        rw [Real.rpow_natCast]
    _ ≤ (m : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
        exact Real.rpow_le_rpow (by positivity) h1 (by positivity)

/-- Classical abc conjecture, from OpenAI's formalization. -/
theorem abc_conjecture : OAI.NumberTheory.ABC.Conjecture :=
  OAI.NumberTheory.ABC.Rational.reduction OAI.NumberTheory.ABC.finite_obstruction

/-- Strict constant form of abc with positive K. -/
theorem abc_lt_const_pos (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a.Coprime b → a + b = c →
      (c : ℝ) < K * (radical (a * b * c) : ℝ) ^ (1 + ε) := by
  obtain ⟨K, hKpos, hK⟩ := abc_conjecture ε hε
  refine ⟨K + 1, by linarith, ?_⟩
  intro a b c ha hb hc hcop hab
  have hle := hK a b c ha hb hc hab hcop
  have hrad_pos : (0 : ℝ) < (radical (a * b * c) : ℝ) ^ (1 + ε) := by
    exact Real.rpow_pos_of_pos (by exact_mod_cast radical_pos _) _
  rw [← radical_eq_oai] at hle
  linarith

theorem radical_le_four_pow_maxPrimeFac (n : ℕ) :
    radical n ≤ 4 ^ n.maxPrimeFac := by
  have hsub : n.primeFactors ⊆ (Finset.range (n.maxPrimeFac + 1)).filter Nat.Prime := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_range]
    have hne : n ≠ 0 := by intro h; subst h; simp at hp
    exact ⟨Nat.lt_succ_of_le (Nat.le_maxPrimeFac hne (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)),
      Nat.prime_of_mem_primeFactors hp⟩
  have h1 : radical n ≤ primorial n.maxPrimeFac := by
    unfold radical primorial
    exact Finset.prod_le_prod_of_subset_of_one_le hsub fun p hp _ =>
      (Finset.mem_filter.mp hp).2.one_le
  exact h1.trans (primorial_le_four_pow n.maxPrimeFac)

end ABC
