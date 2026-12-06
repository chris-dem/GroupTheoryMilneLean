import MilneIndexLean.Basic
import Mathlib.Basic.SetLike.Basic

/-!
# Subgroups

A subgroup of `G` is a subset containing `1` that is closed under multiplication and inverses.
A subgroup `H` can be used as a set (`x ∈ H`) and as a group in its own right (`↥H`).
-/

universe u

/-- A subgroup of `G`: a subset that contains `1` and is closed under multiplication and
inverses. -/
structure MySubgroup (G : Type u) [MyGroup G] where
  carrier : Set G
  one_mem : (1 : G) ∈ carrier
  mul_mem : ∀ {a b : G}, a ∈ carrier → b ∈ carrier → a * b ∈ carrier
  inv_mem : ∀ {a : G}, a ∈ carrier → a⁻¹ ∈ carrier

namespace MySubgroup

variable {G : Type u} [MyGroup G]

instance : SetLike (MySubgroup G) G where
  coe H := H.carrier
  coe_injective H K h := by
    cases H
    cases K
    congr

instance : PartialOrder (MySubgroup G) :=
  .ofSetLike (MySubgroup G)

/-- The intersection of two subgroups. -/
def inter (x y : MySubgroup G) : MySubgroup G where
  carrier := x.carrier ∩ y.carrier
  one_mem := ⟨x.one_mem, y.one_mem⟩
  mul_mem := by
    intro a b ha hb
    obtain ⟨hax, hay⟩ := ha
    obtain ⟨hbx, hby⟩ := hb
    have habx := x.mul_mem hax hbx
    have haby := y.mul_mem hay hby
    exact ⟨habx, haby⟩
  inv_mem := by
    intro a ha
    exact ⟨x.inv_mem ha.left, y.inv_mem ha.right⟩

instance : Min (MySubgroup G) where
  min := MySubgroup.inter

/-- A subgroup is itself a group. -/
instance (H : MySubgroup G) : MyGroup H where
  mul a b := ⟨a.val * b.val, H.mul_mem a.prop b.prop⟩
  one := ⟨1, H.one_mem⟩
  inv a := ⟨a.val⁻¹, H.inv_mem a.prop⟩
  mul_assoc := by
    intro a b c
    apply Subtype.ext
    exact MyGroup.mul_assoc a.val b.val c.val
  mul_one := by
    intro a
    apply Subtype.ext
    exact MyGroup.mul_one a.val
  mul_inv_cancel := by
    intro a
    apply Subtype.ext
    exact MyGroup.mul_inv_cancel a.val

/-- The center of `G`: the elements that commute with every element of `G`. -/
def center (G : Type u) [MyGroup G] : MySubgroup G where
  carrier := {z | ∀ x : G, z * x = x * z}
  one_mem := by
    intro x
    rw [MyGroup.one_mul, MyGroup.mul_one]
  mul_mem := by
    intro a b ha hb u
    simp only [Set.mem_ofPred_eq] at *
    rw [MyGroup.mul_assoc, hb, ← MyGroup.mul_assoc, ha, MyGroup.mul_assoc]
  inv_mem := by
    intro a ha
    simp at *
    intro x
    have ha' := ha x
    apply MyGroup.mul_left_cancel_iff (c := a).mp
    rw [← MyGroup.mul_assoc, ← MyGroup.mul_assoc a, MyGroup.mul_inv_cancel a, ha',
      MyGroup.mul_assoc, MyGroup.mul_inv_cancel a]
    rw [MyGroup.one_mul, MyGroup.mul_one]

/-- `h ⊆ᶜ X`: the subgroup `h` is contained in the set `X`. -/
@[simp, grind] def set_contains (h : MySubgroup G) (X : Set G) : Prop := h.carrier ⊆ X

@[inherit_doc] infix:80 " ⊆ᶜ " => MySubgroup.set_contains

end MySubgroup
