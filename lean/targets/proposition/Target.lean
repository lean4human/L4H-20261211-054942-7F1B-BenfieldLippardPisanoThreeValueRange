import Mathlib

def pisanoFib (a b : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => a * pisanoFib a b (n + 1) + b * pisanoFib a b n

def pisanoTailPeriod (a b : ℤ) (m start period : ℕ) : Prop :=
  ∀ n : ℕ, start ≤ n →
    (pisanoFib a b (n + period) : ZMod m) = (pisanoFib a b n : ZMod m)

def pisanoLeastEventualPeriod (a b : ℤ) (m period : ℕ) : Prop :=
  0 < period ∧
    (∃ start : ℕ, pisanoTailPeriod a b m start period) ∧
    (∀ other : ℕ, 0 < other →
      (∃ start : ℕ, pisanoTailPeriod a b m start other) → period ≤ other)

def pisanoZeroCount (a b : ℤ) (m start period : ℕ) : ℕ :=
  ((Finset.Ico start (start + period)).filter
    fun n => (pisanoFib a b n : ZMod m) = 0).card

def wishpool_target_prop : Prop :=
  ∀ a b : ℤ, b ≠ 1 → b ≠ -1 → a.natAbs = b.natAbs + 1 →
    {k : ℕ | ∃ m start period : ℕ,
      1 < m ∧ pisanoLeastEventualPeriod a b m period ∧
      pisanoTailPeriod a b m start period ∧ pisanoZeroCount a b m start period = k}
      = ({0, 1, 2} : Set ℕ)
