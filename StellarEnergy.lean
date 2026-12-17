import Init

/-!
# The final energy estimate for non-isentropic gaseous stars

Based on Feng, Luo and Wang, doi:10.3934/cpaa.2026.102939,
equations (3.2), (3.8)–(3.10).  The energies e and e₀ below are
relative to the same minimum G(ρ̃).  The PDE and compactness
inputs are hypotheses. No integrals are evaluated by this file.
-/

namespace StellarEnergy

variable {α : Type} [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α]
  [Lean.Grind.IntModule α] [Lean.Grind.OrderedAdd α]

/-- Scalar content of (3.10). Here d is the relative internal term,
k kinetic energy, x the exterior integral, and p the field error. -/
theorem energy_squeeze (d k x p e e₀ : α)
    (hbalance : e = d + x - p + k) (hdiss : e ≤ e₀)
    (hd : 0 ≤ d) (hk : 0 ≤ k) (hx : 0 ≤ x) :
    0 ≤ d + k ∧ d + k ≤ e + p ∧ e + p ≤ e₀ + p := by
  constructor
  · grind
  constructor
  · grind
  · grind

/-- Putting the field error back into the stability functional costs
a second copy of p.  This is the bound after (3.10). -/
theorem total_bound (d k x p e e₀ : α)
    (hbalance : e = d + x - p + k) (hdiss : e ≤ e₀)
    (hd : 0 ≤ d) (hk : 0 ≤ k) (hx : 0 ≤ x) (hp : 0 ≤ p) :
    0 ≤ d + p + k ∧ d + p + k ≤ e₀ + p + p := by
  have ⟨hnonneg, hmid, hlast⟩ := energy_squeeze d k x p e e₀ hbalance hdiss hd hk hx
  clear hbalance hdiss hd hk hx
  constructor <;> grind

/-- Two-sided epsilon definition, to allow signed initial energy gaps. -/
def TendsToZero (u : Nat → α) : Prop :=
  ∀ ε : α, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → -ε < u n ∧ u n < ε

/-- For every positive tolerance we can choose a positive third (or less).
This makes the scalar assumption explicit, independently of division notation. -/
def CanSplit (β : Type) [LT β] [LE β] [Lean.Grind.IntModule β] : Prop :=
  ∀ ε : β, 0 < ε → ∃ δ : β, 0 < δ ∧ δ + δ + δ ≤ ε

/-- Convergence along the subsequence already supplied by compactness.
The arrays are indexed by the relabelled subsequence, not physical time. -/
theorem stability_limit (split : CanSplit α) (d k x p e e₀ : Nat → α)
    (hbalance : ∀ n, e n = d n + x n - p n + k n)
    (hdiss : ∀ n, e n ≤ e₀ n)
    (hd : ∀ n, 0 ≤ d n) (hk : ∀ n, 0 ≤ k n)
    (hx : ∀ n, 0 ≤ x n) (hp : ∀ n, 0 ≤ p n)
    (he₀ : TendsToZero e₀) (hp0 : TendsToZero p) :
    TendsToZero (fun n => d n + p n + k n) := by
  intro ε hε
  obtain ⟨δ, hδ, hthree⟩ := split ε hε
  obtain ⟨N₀, hN₀⟩ := he₀ δ hδ
  obtain ⟨Nₚ, hNₚ⟩ := hp0 δ hδ
  refine ⟨max N₀ Nₚ, ?_⟩
  intro n hn
  have hsmallE := (hN₀ n (Nat.le_trans (Nat.le_max_left _ _) hn)).2
  have hsmallP := (hNₚ n (Nat.le_trans (Nat.le_max_right _ _) hn)).2
  have ⟨hlower, hupper⟩ := total_bound (d n) (k n) (x n) (p n) (e n) (e₀ n)
    (hbalance n) (hdiss n) (hd n) (hk n) (hx n) (hp n)
  change -ε < d n + p n + k n ∧ d n + p n + k n < ε
  clear hbalance hdiss hd hk hx hp he₀ hp0 hN₀ hNₚ
  constructor <;> grind

omit [Lean.Grind.OrderedAdd α] in
/-- A sequence converging to zero cannot satisfy (3.8) at every index. -/
theorem no_persistent_gap (u : Nat → α) (hu : TendsToZero u)
    (ε : α) (hε : 0 < ε) : ¬ (∀ n, ε ≤ u n) := by
  intro hgap
  obtain ⟨N, hN⟩ := hu ε hε
  have hlt := (hN N (Nat.le_refl N)).2
  have hge := hgap N
  clear hgap hu hN
  grind

/-- Final contradiction in Theorem 1.4 once the analytic estimates and
the convergent subsequence are supplied. -/
theorem exclude_instability (split : CanSplit α) (d k x p e e₀ : Nat → α)
    (hbalance : ∀ n, e n = d n + x n - p n + k n)
    (hdiss : ∀ n, e n ≤ e₀ n)
    (hd : ∀ n, 0 ≤ d n) (hk : ∀ n, 0 ≤ k n)
    (hx : ∀ n, 0 ≤ x n) (hp : ∀ n, 0 ≤ p n)
    (he₀ : TendsToZero e₀) (hp0 : TendsToZero p)
    (ε : α) (hε : 0 < ε) : ¬ (∀ n, ε ≤ d n + p n + k n) := by
  have hlim := stability_limit split d k x p e e₀ hbalance hdiss hd hk hx hp he₀ hp0
  exact no_persistent_gap (fun n => d n + p n + k n) hlim ε hε

end StellarEnergy
