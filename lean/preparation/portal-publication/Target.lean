import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (V : Type*) [Fintype V] (G : SimpleGraph V) (k : ℕ),
    3 ≤ k →
    G.chromaticNumber = (k : ℕ∞) →
    G.CliqueFree k →
    ∃ u v : V, G.Adj u v ∧
      ((k - 1 : ℕ) : ℕ∞) ≤ (G.induce ({u, v} : Set V)ᶜ).chromaticNumber
