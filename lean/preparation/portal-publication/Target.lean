import Mathlib

/-- The necklace polynomial of arXiv:1106.4693v1, equation (3.2). -/
noncomputable def AmdeberhanCanMoll.necklacePolynomial (t : ℕ) : Polynomial ℚ :=
  Polynomial.C (1 / 2 : ℚ) *
    ((1 + Polynomial.X) ^ t +
      (1 + Polynomial.X ^ 2) ^ (t / 2) * (1 + Polynomial.X) ^ (t % 2))

/-- Amdeberhan, Can and Moll, arXiv:1106.4693v1, Problem 3.3. -/
def wishpool_target_prop : Prop :=
  ∀ j : ℕ, Irreducible (AmdeberhanCanMoll.necklacePolynomial (2 ^ j))
