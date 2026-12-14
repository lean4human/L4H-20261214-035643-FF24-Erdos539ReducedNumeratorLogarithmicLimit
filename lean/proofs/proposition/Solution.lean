import Target
import Erdos539.Main

open Erdos539

private noncomputable def lowerThreshold (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∀ A : Finset ℕ, 0 ∉ A → A.card = n →
    m ≤ ((A.product A).image (fun ab => ab.1 / Nat.gcd ab.1 ab.2)).card}

private theorem quotient_set_eq (A : Finset ℕ) :
    quotientSet A = (A.product A).image (fun ab => ab.1 / Nat.gcd ab.1 ab.2) := by
  rfl

private theorem threshold_eq (n : ℕ) : lowerThreshold n = erdosH n := by
  obtain ⟨A, hA, hcard, hmin⟩ := erdosH_spec n
  have hA0 : 0 ∉ A := fun h => (Nat.lt_irrefl 0) (hA 0 h)
  have upper : ∀ m ∈ {m : ℕ | ∀ A : Finset ℕ, 0 ∉ A → A.card = n →
      m ≤ ((A.product A).image (fun ab => ab.1 / Nat.gcd ab.1 ab.2)).card}, m ≤ erdosH n := by
    intro m hm
    have h := hm A hA0 hcard
    rw [← quotient_set_eq A] at h
    exact h.trans hmin
  have mem : erdosH n ∈ {m : ℕ | ∀ A : Finset ℕ, 0 ∉ A → A.card = n →
      m ≤ ((A.product A).image (fun ab => ab.1 / Nat.gcd ab.1 ab.2)).card} := by
    intro B hB hcardB
    rw [← quotient_set_eq B]
    exact erdosH_le_of_witness ⟨B, fun a ha => Nat.pos_of_ne_zero (fun hn => hB (hn ▸ ha)),
      hcardB, le_rfl⟩
  exact le_antisymm (csSup_le ⟨_, mem⟩ upper) (le_csSup ⟨erdosH n, upper⟩ mem)

theorem wishpool_solution : wishpool_target_prop := by
  change Filter.Tendsto (fun n : ℕ => Real.log (lowerThreshold n : ℝ) / Real.log (n : ℝ))
    Filter.atTop (nhds ((1 : ℝ) / 2))
  simpa only [threshold_eq] using erdosH_log_div_log_tendsto
