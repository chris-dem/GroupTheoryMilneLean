import MilneIndexLean.Abelian
import Mathlib.Data.Fin.Basic

/-!
# The integers and the integers modulo `n + 1`

`ZAddGroup` is `ℤ` under addition, and `ZModGroup n` is the integers modulo `n + 1` under
addition, represented by `Fin (n + 1)`. Both are abelian groups.
-/

/-- The integers `ℤ` under addition. -/
def ZAddGroup := ℤ deriving Add, Zero, Neg, Sub, OfNat, DecidableEq

instance : MyAbelianGroup ZAddGroup where
  add_assoc := Int.add_assoc
  add_zero := Int.add_zero
  add_neg_cancel := Int.sub_self
  add_comm := Int.add_comm

/-- The integers modulo `n + 1` under addition. (`Fin 0` is empty, so the modulus is `n + 1`.) -/
def ZModGroup (n : ℕ) := Fin (n + 1) deriving Add, Neg, Sub, OfNat, Zero, DecidableEq

instance (n : ℕ) : MyAbelianGroup (ZModGroup n) where
  add_assoc := by
    change ∀ (a b c : Fin (n + 1)), a + b + c = a + (b + c)
    grind
  add_zero := Fin.add_zero
  add_neg_cancel := by
    change ∀ (a : Fin (n + 1)), a + (-a) = 0
    grind
  add_comm := by
    change ∀ (a b : Fin (n + 1)), a + b = b + a
    grind
