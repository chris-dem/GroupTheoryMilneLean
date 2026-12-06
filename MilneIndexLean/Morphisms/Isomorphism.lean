import MilneIndexLean.Morphisms.Homomorphism

/-!
# Isomorphisms

Group isomorphisms `G ≃ᵍ H` (bijective homomorphisms), and `G ≅ᵍ H`: `G` and `H` are isomorphic.
-/

universe u

/-- An isomorphism of groups: a homomorphism that is both surjective and injective. -/
structure MyGroupIso (G H : Type u) [MyGroup G] [MyGroup H]
    extends MyGroupSurjHom G H, MyGroupInjHom G H

/-- `G` and `H` are isomorphic if there is an isomorphism `G ≃ᵍ H`. -/
def MyGroupIsomorphic (G H : Type u) [MyGroup G] [MyGroup H] : Prop :=
  Nonempty (MyGroupIso G H)

@[inherit_doc] infixl:25 " ≃ᵍ " => MyGroupIso
@[inherit_doc] infix:25 " ≅ᵍ " => MyGroupIsomorphic
