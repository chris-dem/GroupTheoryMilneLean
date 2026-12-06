import MilneIndexLean.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Data.Int.Init

/-!
# Powers of an element

`a ^ n` for `n : ℕ` (`MyGroup.npow`) and `n : ℤ` (`MyGroup.zpow`), with the laws of exponents.
In an additive group the same construction gives the multiples `n • a`
(`MyAddGroup.nsmul`, `MyAddGroup.zsmul`).
-/

universe u

namespace MyGroup

variable {G : Type u} [MyGroup G]

/-- `npow a n = a * (a * ⋯ (a * 1))` with `n` factors `a`. Written `a ^ n`. -/
@[simp]
def npow (a : G) : ℕ → G
  | .zero => 1
  | .succ n => a * npow a n

/-- `a ^ n` for `n : ℤ`, where `a ^ (-(n + 1)) = (a⁻¹) ^ (n + 1)`. -/
@[simp]
def zpow (a : G) : ℤ → G
  | .ofNat n => npow a n
  | .negSucc n => npow a⁻¹ (n + 1)

instance instPowInt : Pow G ℤ where
  pow := fun g n => zpow g n

instance instPowNat : Pow G ℕ where
  pow g n := zpow g (Int.ofNat n)

end MyGroup

namespace MyAddGroup

variable {G : Type u} [MyAddGroup G]

/-- `nsmul a n = a + (a + ⋯ (a + 0))` with `n` summands `a`. Written `n • a`. -/
@[simp]
def nsmul (a : G) : ℕ → G
  | .zero => 0
  | .succ n => a + nsmul a n

/-- `n • a` for `n : ℤ`, where `(-(n + 1)) • a = (n + 1) • (-a)`. -/
@[simp]
def zsmul (a : G) : ℤ → G
  | .ofNat n => nsmul a n
  | .negSucc n => nsmul (-a) (n + 1)

instance instSMulNat : SMul ℕ G where
  smul n a := nsmul a n

instance instSMulInt : SMul ℤ G where
  smul n a := zsmul a n

end MyAddGroup

-- The additive definitions mirror the multiplicative ones; registering them lets `to_additive`
-- turn statements and proofs about `a ^ n` into ones about `n • a`.
attribute [to_additive existing] MyGroup.npow MyGroup.zpow
attribute [to_additive existing instSMulNat] MyGroup.instPowNat
attribute [to_additive existing instSMulInt] MyGroup.instPowInt

namespace MyGroup

variable {G : Type u} [MyGroup G]

@[to_additive]
theorem npow_zero (a : G) : npow a 0 = 1 := rfl

@[to_additive]
theorem npow_succ (a : G) (n : ℕ) : npow a (n + 1) = a * npow a n := rfl

@[to_additive (attr := simp)]
theorem zpow_ofNat (a : G) (n : ℕ) : zpow a (.ofNat n) = npow a n := rfl

@[to_additive (attr := simp)]
theorem zpow_negSucc (a : G) (n : ℕ) : zpow a (.negSucc n) = npow a⁻¹ (n + 1) := rfl

@[to_additive (attr := simp)]
theorem mul_zpow_negSucc (a : G) (n : ℕ) : a * zpow a (.negSucc n) = npow a⁻¹ n := by
  induction n with
  | zero =>
    simp [mul_one, mul_inv_cancel]
  | succ x ih =>
    simp
    rw [← mul_assoc, mul_inv_cancel, one_mul]

/-- `a ^ (n + 1) = a * a ^ n` for `n : ℤ`. -/
@[to_additive (attr := simp) add_one_zsmul']
theorem zpow_add_one' (a : G) (n : ℤ) : a ^ (n + 1) = a * a ^ n := by
  change zpow a (n + 1) = a * zpow a n
  cases n with
  | ofNat x =>
    change zpow a (.ofNat (x + 1)) = a * zpow a (Int.ofNat x)
    simp only [zpow, npow]
  | negSucc n =>
    induction n with
    | zero =>
      simp only [zpow, Int.reduceNegSucc, neg_add_cancel, npow, mul_one, mul_inv_cancel]
    | succ h ih =>
      rw [zpow_negSucc] at ih
      rw [zpow, npow, ← mul_assoc, mul_inv_cancel, one_mul]
      apply mul_left_cancel_iff (c := a).mp
      simp only [zpow, Int.negSucc_eq, Int.natCast_add, Int.cast_ofNat_Int, neg_add_rev,
        Int.reduceNeg, neg_add_cancel_comm, npow, mul_left_cancel_iff]
      change zpow a (-1 + -h) = zpow a (-(h + 1))
      simp only [zpow, Int.reduceNeg, npow, neg_add_rev]

/-- `a ^ (n + 1) = a * a ^ n` for `n : ℕ`. -/
@[to_additive (attr := simp) succ_nsmul']
theorem pow_succ' (a : G) (n : ℕ) : a ^ (n + 1) = a * a ^ n :=
  zpow_add_one' a (Int.ofNat n)

/-- `a ^ (n - 1) = a⁻¹ * a ^ n` for `n : ℤ`. -/
@[to_additive (attr := simp) sub_one_zsmul']
theorem zpow_sub_one' (a : G) (n : ℤ) : a ^ (n - 1) = a⁻¹ * a ^ n := by
  change zpow a (n - 1) = a⁻¹ * zpow a n
  cases n with
  | negSucc n =>
    change zpow a (.negSucc (n + 1)) = a⁻¹ * zpow a (Int.negSucc n)
    simp only [zpow, npow]
  | ofNat n =>
    cases n with
    | zero =>
      simp only [zpow, Int.ofNat_eq_natCast, Int.cast_ofNat_Int, zero_sub, Int.reduceNeg,
        npow, mul_one]
      change a⁻¹ * npow a⁻¹ 0 = a⁻¹
      rw [npow, mul_one]
    | succ h =>
      simp only [zpow, Int.ofNat_eq_natCast, Int.natCast_add, Int.cast_ofNat_Int,
        add_sub_cancel_right, npow, ← mul_assoc, inv_mul_cancel, one_mul]

/-- The exponent law `a ^ n * a ^ m = a ^ (n + m)` for `n m : ℤ`. -/
@[to_additive]
theorem zpow_mul_zpow (a : G) : ∀ n m : ℤ, a ^ n * a ^ m = a ^ (n + m) := by
  intro n m
  induction n with
  | zero =>
    change zpow a 0 * zpow a m = zpow a (0 + m)
    simp
  | succ x ih =>
    rw [Int.add_right_comm, zpow_add_one', zpow_add_one', ← ih, mul_assoc]
  | pred x ih =>
    rw [Int.sub_eq_add_neg, Int.add_right_comm, ← Int.sub_eq_add_neg (b := 1),
      ← Int.sub_eq_add_neg (b := 1), zpow_sub_one', zpow_sub_one', ← ih, mul_assoc]

/-- The exponent law `a ^ n * a ^ m = a ^ (n + m)` for `n m : ℕ`. -/
@[to_additive]
theorem pow_mul_pow (a : G) : ∀ n m : ℕ, a ^ n * a ^ m = a ^ (n + m) := by
  intro n m
  exact zpow_mul_zpow a (.ofNat n) (.ofNat m)

theorem pow_one (a : G) : a ^ 1 = a := by
  change npow a 1 = a
  rw [npow, npow, mul_one]

end MyGroup
