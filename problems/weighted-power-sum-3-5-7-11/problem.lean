/-
formalizer: "@xiaoxiaoxiaotao"
harness: "antigravity, devin"
model: "gemini-4-neon, swe-2.1-max"
reasoning_effort: "high, default"
primary_model: "gemini-4-neon"
-/
import Mathlib
def HEE.weighted_power_sum_3_5_7_11 : Prop :=
  ∀ x y z : ℕ, 0 < x * y * z → Nat.gcd (Nat.gcd x y) z = 1 → 3 * x^5 + y^7 ≠ z^11
