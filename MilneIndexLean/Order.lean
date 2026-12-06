import MilneIndexLean.Power
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.Data.Fintype.Pigeonhole

/-!
# The order of a group and of its elements

The order `|G|` of a group, the order of an element, and finite groups. In a finite group every
element `a` has `a ^ n = 1` for some `n > 0` (`MyGroup.exists_pow_succ_eq_one`).
-/

universe u

/-- A finite group: a `MyGroup` together with a `Fintype` structure listing its elements. -/
class MyFiniteGroup (G : Type u) extends MyGroup G, Fintype G

namespace MyGroup

/-- The order `|G|` of a group: its number of elements, as a cardinal. -/
def groupOrder (G : Type u) [MyGroup G] : Cardinal := Cardinal.mk G

variable {G : Type u}

/-- The order of `a`: the least `n > 0` with `a ^ n = 1`, or `0` if there is no such `n`. -/
noncomputable def orderOf (a : G) [MyGroup G] : ℕ := by
  classical
  let A := {n : ℕ | n > 0 ∧ zpow a n = 1}
  exact if h : A.Nonempty then Nat.find h else 0

/-- In a finite group, every element `a` satisfies `a ^ (n + 1) = 1` for some `n`. -/
theorem exists_pow_succ_eq_one [MyFiniteGroup G] (a : G) : ∃ n : ℕ, a ^ (n + 1) = 1 := by
  by_contra h
  push Not at h
  let p := fun (n : ℕ) => a ^ (n + 1)
  have hphp := Finite.exists_ne_map_eq_of_infinite p
  obtain ⟨x, y, hne, heq⟩ := hphp
  wlog hmp : x < y generalizing x y with H
  · exact H y x hne.symm heq.symm (hne.lt_or_gt.resolve_left hmp)
  · -- Choose one of the two
    simp [p] at heq
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_lt hmp
    rw [hc, Nat.add_assoc, ← pow_mul_pow] at heq
    have h2 := congrArg ((a ^ x)⁻¹ * ·) heq
    rw [inv_mul_cancel (a ^ x), ← mul_assoc, inv_mul_cancel, one_mul] at h2
    symm at h2
    have hp' := h c
    exact hp' h2

/-- The least `n` with `a ^ (n + 1) = 1`, so that `n + 1` is the order of `a`. -/
def finOrderElem [MyFiniteGroup G] [DecidableEq G] (a : G) : ℕ :=
  Nat.find (exists_pow_succ_eq_one a)

end MyGroup
