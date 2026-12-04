/-
formalizer: "@xiaoxiaoxiaotao"
harness: "antigravity, devin"
model: "gemini-4-neon, swe-2.1-max"
-/
import Mathlib

def HEE.order_six_recurrence_nonvanishing : Prop :=
  ∀ u : ℕ → ℤ,
    u 0 = 12 → u 1 = 49 → u 2 = -202 →
    u 3 = -1389 → u 4 = -36560 → u 5 = -727147 →
    (∀ n : ℕ, u (n + 6) = 12 * u (n + 5) - 135 * u (n + 4) + 1088 * u (n + 3) - 9039 * u (n + 2) + 15300 * u (n + 1) - 7225 * u n) →
    ∀ n : ℕ, u n ≠ 0
