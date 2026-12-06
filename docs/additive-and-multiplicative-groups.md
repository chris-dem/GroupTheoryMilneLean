# Additive and multiplicative groups in this project

This project has two notation hierarchies, following the pattern used by
Mathlib. [`MyGroup`](../MilneIndexLean/Basic.lean) uses multiplication;
`MyAddGroup` uses addition. [`MyAbelianGroup`](../MilneIndexLean/Abelian.lean)
extends `MyAddGroup` and adds commutativity.

| Multiplicative | Additive |
| --- | --- |
| `x * y` | `x + y` |
| `1` | `0` |
| `x⁻¹` | `-x` |
| `x ^ n` | `n • x` |

These are parallel kinds of structure. `MyAbelianGroup G` gives Lean a
`MyAddGroup G`, **not** a `MyGroup G`. A multiplicative theorem needs an
additive counterpart before it can be used on an additive abelian group.

## What `to_additive` does

The `MyGroup` and `MyAddGroup` classes are defined separately. In `Basic.lean`,
this line registers them as corresponding declarations:

```lean
attribute [to_additive existing] MyGroup
```

The `existing` modifier means the additive class is already defined. For a
selected multiplicative theorem, `@[to_additive]` then generates an
additive theorem from its statement and proof. For example, in the
`MyGroup` namespace:

```lean
@[to_additive (attr := simp, grind =)]
theorem mul_left_cancel_iff {a b c : G} :
    c * a = c * b ↔ a = b := ...
```

The generated `MyAddGroup.add_left_cancel_iff` has the statement
`c + a = c + b ↔ a = b` and requires `[MyAddGroup G]`. Its name is guessed by
translating each part of `MyGroup.mul_left_cancel_iff` (`MyGroup` → `MyAddGroup`,
`mul` → `add`, `one` → `zero`, `inv` → `neg`, `pow` → `nsmul`, `zpow` → `zsmul`).
When the guess is not the conventional name, it is given explicitly, as in
`@[to_additive neg_add_rev] theorem mul_inv_rev`. The cancellation example
in `Abelian.lean` uses it with `rw` and no notation conversion. There is one
handwritten proof, but Lean creates two theorem declarations. This reduces
proof maintenance; it does not avoid the compilation work of generating the
additive declaration.

`to_additive` is selective. The core identity, inverse, cancellation, and
power laws are translated here. The current morphism and finite group APIs
remain multiplicative, so they do not yet apply directly to additive groups.

## Powers and scalar multiplication

`Power.lean` defines powers recursively for `MyGroup` (`npow`, `zpow`) and
scalar multiplication recursively for `MyAddGroup` (`nsmul`, `zsmul`). It
registers the existing pairs of definitions and `Pow`/`SMul` instances with
`to_additive existing`. This lets the multiplicative proof of `zpow_mul_zpow`
generate the additive law:

```lean
MyAddGroup.zsmul_add_zsmul (a : G) (n m : ℤ) :
  n • a + m • a = (n + m) • a
```

`Abelian.lean` proves the additional commutative law
`MyAbelianGroup.nsmul_add : n • (x + y) = n • x + n • y` using additive notation.

## `simp` and `grind`

The group axioms are registered for `simp`, and the left identity, left
inverse and cancellation theorems for both `simp` and `grind`. Writing
`@[to_additive (attr := simp, grind =)]` registers the multiplicative theorem
and its generated additive version together. For example, `simp` knows both
`1 * x = x` and `0 + x = x`, and `rw [MyAddGroup.add_left_cancel_iff] at h`
cancels a common left summand. These rules operate on additive expressions
directly; no `+`-to-`*` bridge is needed.

## Relation to Mathlib and Milne

Mathlib likewise has `Group` and `AddGroup`, with `CommGroup` extending the
first and `AddCommGroup` extending the second. It uses `to_additive` to keep
many corresponding results in step. Milne generally writes groups
multiplicatively and commutative groups additively. This project follows that
notation convention through the two Lean hierarchies.

- [Milne, *Group Theory*, §1.6](https://jmilne.org/math/CourseNotes/GTe6.pdf)
- [Mathlib's group hierarchies](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Group/Defs.html)
- [Mathlib's `to_additive` documentation](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Tactic/Translate/ToAdditive.html)
