/-
formalizer: "@xiaoxiaoxiaotao"
harness: "antigravity, devin"
model: "gemini-4-neon, swe-2.1-max"
reasoning_effort: "high, default"
primary_model: "gemini-4-neon"
-/
import Mathlib

def HEE.cubic_dynamical_irreducibility : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    Irreducible (Nat.iterate (fun p : Polynomial ℚ => p.comp (Polynomial.X^3 + 2*Polynomial.X + 1)) n Polynomial.X)
