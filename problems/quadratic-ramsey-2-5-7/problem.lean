/-
formalizer: "@xiaoxiaoxiaotao"
harness: "antigravity, devin"
model: "gemini-4-neon, swe-2.1-max"
reasoning_effort: "high, default"
primary_model: "gemini-4-neon"
-/
import Mathlib

def HEE.quadratic_ramsey_2_5_7 : Prop :=
  ∀ r : ℕ, 0 < r → ∀ c : ℕ → Fin r,
    ∃ x y z : ℕ,
      0 < x * y * z ∧ x ≠ y ∧ y ≠ z ∧ z ≠ x ∧
      c x = c y ∧ c y = c z ∧ 2 * x^2 + 5 * y^2 = 7 * z^2
