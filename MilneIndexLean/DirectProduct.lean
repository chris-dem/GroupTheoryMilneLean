import MilneIndexLean.Basic

/-!
# Direct products

The direct product `G ×ᵍ H` of two groups: pairs `⟪g, h⟫` multiplied componentwise.
-/

universe u

/-- The direct product `G ×ᵍ H`: pairs with a component `f : G` and a component `g : H`. -/
structure DirectProduct (G H : Type u) where
  f : G
  g : H

@[inherit_doc] infixr:35 " ×ᵍ " => DirectProduct

/-- `⟪a, b⟫` is the pair with components `a` and `b`. -/
notation "⟪" a ", " b "⟫" => DirectProduct.mk a b

@[ext] theorem DirectProduct.ext {G H : Type u} {a b : DirectProduct G H}
    (hf : a.f = b.f) (hg : a.g = b.g) : a = b := by
  cases a
  cases b
  cases hf
  cases hg
  rfl

variable {G H : Type u} [MyGroup G] [MyGroup H]

instance : Mul (DirectProduct G H) where
  mul a b := ⟨a.1 * b.1, a.2 * b.2⟩

instance : One (DirectProduct G H) where
  one := ⟨(1 : G), (1 : H)⟩

instance : Inv (DirectProduct G H) where
  inv a := ⟨a.1⁻¹, a.2⁻¹⟩

instance : MyGroup (G ×ᵍ H) where
  mul_assoc := by
    intro a b c
    apply DirectProduct.ext
    · exact MyGroup.mul_assoc a.f b.f c.f
    · exact MyGroup.mul_assoc a.g b.g c.g
  mul_one := by
    intro a
    ext
    · exact MyGroup.mul_one a.f
    · exact MyGroup.mul_one a.g
  mul_inv_cancel := by
    intro a
    ext
    · exact MyGroup.mul_inv_cancel a.f
    · exact MyGroup.mul_inv_cancel a.g
