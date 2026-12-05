/-
formalizer: "@xiaoxiaoxiaotao"
harness: "antigravity, devin"
model: "gemini-4-neon, swe-2.1-max"
reasoning_effort: "high, default"
primary_model: "gemini-4-neon"
-/
import Mathlib

def HEE.order_five_recurrence_nonvanishing : Prop :=
  ∀ u : ℕ → ℤ,
    u 0 = 2 → u 1 = 2 → u 2 = -1 →
    u 3 = -2 → u 4 = 1 →
    (∀ n : ℕ, u (n + 5) = 4 * u (n + 4) - 11 * u (n + 3) + 17 * u (n + 2) - 18 * u (n + 1) + 9 * u n) →
    ∀ n : ℕ, u n ≠ 0
