import Mathlib.Logic.Function.Basic
import Mathlib.Algebra.Group.End
import MilneIndexLean.Basic

/-!
# Permutation groups

The permutations of `G` (bijections `G ≃ G`) form a group under composition.
-/

universe u
variable (G : Type u)

/-- The permutations of `G` under composition, built on Mathlib's `Equiv.Perm G`. -/
def PermGroup (G : Type u) := Equiv.Perm G deriving Mul, Inv, One

instance : MyGroup (PermGroup G) where
  mul_assoc := by
    change ∀ (a b c : Equiv.Perm G), a * b * c = a * (b * c)
    intro a b c
    ext x
    repeat rw [Equiv.Perm.mul_apply]
  mul_one := by
    change ∀ (a : Equiv.Perm G), a * 1 = a
    grind
  mul_inv_cancel := by
    change ∀ (a : Equiv.Perm G), a * a⁻¹ = 1
    intro a
    ext v
    -- `_root_.mul_inv_cancel` is Mathlib's lemma for its own group `Equiv.Perm G`.
    rw [_root_.mul_inv_cancel, Equiv.Perm.coe_one, id_eq]
