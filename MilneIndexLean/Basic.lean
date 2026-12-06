import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.ToAdditive

/-!
# Groups

`MyGroup` is a group written multiplicatively (Milne, *Group Theory*, Chapter 1). The axioms only
ask for a right identity (`a * 1 = a`) and right inverses (`a * a⁻¹ = 1`); the left-hand
versions `one_mul` and `inv_mul_cancel` are proved below.

`MyAddGroup` is the same structure written additively. Theorems tagged `@[to_additive]` are also
generated for `MyAddGroup`, e.g. `MyGroup.one_mul` gives `MyAddGroup.zero_add`
(see `docs/additive-and-multiplicative-groups.md`).
-/

universe u

/-- A group, written multiplicatively. -/
class MyGroup (G : Type u) extends Mul G, One G, Inv G where
  mul_assoc : ∀ a b c : G, (a * b) * c = a * (b * c)
  mul_one : ∀ a : G, a * 1 = a
  mul_inv_cancel : ∀ a : G, a * a⁻¹ = 1

/-- A group, written additively: the additive counterpart of `MyGroup`. -/
class MyAddGroup (G : Type u) extends Add G, Zero G, Neg G where
  add_assoc : ∀ a b c : G, (a + b) + c = a + (b + c)
  add_zero : ∀ a : G, a + 0 = a
  add_neg_cancel : ∀ a : G, a + -a = 0

attribute [to_additive existing] MyGroup

attribute [simp] MyGroup.mul_one MyGroup.mul_inv_cancel MyAddGroup.add_zero
  MyAddGroup.add_neg_cancel

namespace MyGroup

variable {G : Type*} [MyGroup G]

@[to_additive]
theorem mul_right_cancel {a b c : G} (h : a * c = b * c) : a = b := by
  have h2 := congrArg (· * c⁻¹) h
  rw [mul_assoc, mul_assoc, mul_inv_cancel, mul_one, mul_one] at h2
  exact h2




@[to_additive (attr := simp, grind =)]
theorem mul_right_cancel_iff {a b c : G} : a * c = b * c ↔ a = b :=
  ⟨mul_right_cancel, congrArg (· * c)⟩

/-- `1` is also a left identity. -/
@[to_additive (attr := simp, grind =)]
theorem one_mul (x : G) : 1 * x = x := by
  apply (mul_right_cancel_iff (a := 1 * x) (b := x) (c := x⁻¹)).mp
  rw [mul_assoc, mul_inv_cancel, mul_one]

/-- `x⁻¹` is also a left inverse of `x`. -/
@[to_additive (attr := simp, grind =)]
theorem inv_mul_cancel (x : G) : x⁻¹ * x = 1 := by
  apply (mul_right_cancel_iff (a := x⁻¹ * x) (b := 1) (c := x⁻¹)).mp
  rw [mul_assoc, mul_inv_cancel, one_mul, mul_one]

@[to_additive]
theorem mul_left_cancel {a b c : G} (h : c * a = c * b) : a = b := by
  have h2 := congrArg (c⁻¹ * ·) h
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul, one_mul] at h2
  exact h2

@[to_additive (attr := simp, grind =)]
theorem mul_left_cancel_iff {a b c : G} : c * a = c * b ↔ a = b :=
  ⟨mul_left_cancel, congrArg (c * ·)⟩

/-- The identity is unique: if `x * y = x`, then `y = 1`. -/
@[to_additive]
theorem eq_one_of_mul_eq_left (x y : G) (h : x * y = x) : y = 1 := by
  have heq := congrArg (x⁻¹ * ·) h
  rw [← mul_assoc, inv_mul_cancel, one_mul] at heq
  exact heq

/-- Inverses are unique: if `x * y = 1`, then `y = x⁻¹`. -/
@[to_additive]
theorem eq_inv_of_mul_eq_one_right (x y : G) (h : x * y = 1) : y = x⁻¹ := by
  have heq := congrArg (x⁻¹ * ·) h
  rw [← mul_assoc, inv_mul_cancel, one_mul, mul_one] at heq
  exact heq

/-- `(x * y)⁻¹ = y⁻¹ * x⁻¹`. -/
@[to_additive neg_add_rev]
theorem mul_inv_rev {x y : G} : (x * y)⁻¹ = y⁻¹ * x⁻¹ := by
  apply (mul_right_cancel_iff (a := (x * y)⁻¹) (b := y⁻¹ * x⁻¹) (c := x * y)).mp
  rw [inv_mul_cancel, mul_assoc, ← mul_assoc x⁻¹, inv_mul_cancel, one_mul, inv_mul_cancel]




/-- Left multiplication by `x` is a bijection `G → G`. -/
theorem mulLeft_bijective (x : G) : Function.Bijective (fun a : G => x * a) := by
  constructor
  · -- Injective
    rw [Function.Injective]
    intro a b
    simp only [mul_left_cancel_iff, imp_self]
  · -- Surjective
    rw [Function.Surjective]
    intro b
    apply Exists.intro (x⁻¹ * b)
    rw [← mul_assoc, mul_inv_cancel, one_mul]

/-- Right multiplication by `a` is a bijection `G → G`. -/
theorem mulRight_bijective (a : G) : Function.Bijective (fun x : G => x * a) := by
  constructor
  · -- Injective
    rw [Function.Injective]
    intro x y
    simp only [mul_right_cancel_iff, imp_self]
  · -- Surjective
    rw [Function.Surjective]
    intro b
    apply Exists.intro (b * a⁻¹)
    rw [mul_assoc, inv_mul_cancel, mul_one]



@[to_additive]
theorem inv_inv_cancel {a : G} : a⁻¹⁻¹ = a := by
  apply mul_right_cancel (c:=a⁻¹)
  simp

end MyGroup
