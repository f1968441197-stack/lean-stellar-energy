import StellarEnergy

open StellarEnergy

/-! Concrete checks use exact integers. They illustrate the pointwise lemmas;
the convergence statement is intentionally kept over general scalars. -/

-- A nonzero exterior term makes the first upper bound strict.
example : (0 : Int) ≤ 3 + 2 ∧ (3 : Int) + 2 ≤ 5 + 1 ∧
    (5 : Int) + 1 ≤ 6 + 1 :=
  energy_squeeze (3 : Int) 2 1 1 5 6 (by decide) (by decide)
    (by decide) (by decide) (by decide)

-- With d = p = 1 and k = x = e = e₀ = 0, the factor two is sharp
-- for the scalar assumptions, without claiming such a PDE solution exists.
example : (0 : Int) ≤ 1 + 1 + 0 ∧ (1 : Int) + 1 + 0 ≤ 0 + 1 + 1 :=
  total_bound (1 : Int) 0 0 1 0 0 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

example : ¬ ((1 : Int) + 1 + 0 ≤ 0 + 1) := by decide

-- If x may be negative, the energy identity alone does not give (3.10).
example : (0 : Int) = 1 + (-1) - 0 + 0 ∧ ¬ ((1 : Int) + 0 ≤ 0 + 0) := by decide

#print axioms StellarEnergy.energy_squeeze
#print axioms StellarEnergy.total_bound
#print axioms StellarEnergy.stability_limit
#print axioms StellarEnergy.no_persistent_gap
#print axioms StellarEnergy.exclude_instability

-- Rational numbers provide a concrete dense scalar model for the limit argument.
example : CanSplit Rat := by
  intro ε hε
  refine ⟨ε / 3, ?_, ?_⟩ <;> grind
