import MilneIndexLean.Basic

/-!
# Homomorphisms

Group homomorphisms `G →ᵍ H`, and the injective (`G ↪ᵍ H`) and surjective (`G ↠ᵍ H`) ones.
-/

universe u

/-- A homomorphism of groups: a map `G → H` that preserves multiplication. -/
structure MyGroupHom (G H : Type u) [MyGroup G] [MyGroup H] where
  toFun : G → H
  map_mul : ∀ x y : G, toFun (x * y) = toFun x * toFun y

/-- An injective homomorphism of groups. -/
structure MyGroupInjHom (G H : Type u) [MyGroup G] [MyGroup H] extends MyGroupHom G H where
  injectivity : Function.Injective toFun

/-- A surjective homomorphism of groups. -/
structure MyGroupSurjHom (G H : Type u) [MyGroup G] [MyGroup H] extends MyGroupHom G H where
  surjectivity : Function.Surjective toFun

@[inherit_doc] infixr:25 " →ᵍ " => MyGroupHom
@[inherit_doc] infixr:25 " ↪ᵍ " => MyGroupInjHom
@[inherit_doc] infixr:25 " ↠ᵍ " => MyGroupSurjHom
