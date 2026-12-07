/-
formalizer: "@xiaoxiaoxiaotao"
harness: "antigravity, devin"
model: "gemini-4-neon, swe-2.1-max"
reasoning_effort: "high, default"
primary_model: "gemini-4-neon"
-/
import Mathlib

def HEE.inhomogeneous_order_four_nonvanishing : Prop :=
  ∀ u : ℕ → ℤ,
    u 0 = 1 → u 1 = 1 → u 2 = 1 → u 3 = 1 →
    (∀ n : ℕ, u (n + 4) = 3 * u (n + 3) - 8 * u (n + 2) + 9 * u (n + 1) - 9 * u n + (n : ℤ)) →
    ∀ n : ℕ, u n ≠ 0
