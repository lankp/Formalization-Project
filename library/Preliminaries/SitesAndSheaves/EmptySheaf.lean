/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/EmptySheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.Sheaf

/-!
# The initial sheaf of sets

The sheaf with exactly one section over the objects covered by the empty sieve, and none over the
others, is the initial sheaf of sets, for values in any universe.

## Main definitions

* `CategoryTheory.emptySheaf`: this sheaf.
* `CategoryTheory.emptySheafIsInitial`: it is initial.

## Main results

* `CategoryTheory.hasInitialSheafOfTypes`: sheaves of sets on a site have an initial object.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

/-- The sheaf of sets with exactly one section over the objects covered by the empty sieve, and none
over the others. -/
def emptySheaf : Sheaf J (Type w) where
  obj :=
    { obj := fun U ↦ ULift.{w} (PLift ((⊥ : Sieve U.unop) ∈ J U.unop))
      map := fun f ↦ ↾fun h ↦ ⟨⟨by
        simpa using J.pullback_stable f.unop h.down.down⟩⟩ }
  property := by
    rw [isSheaf_iff_isSheaf_of_type]
    intro U S hS x hx
    refine ⟨⟨⟨J.transitive hS ⊥ ?_⟩⟩, ?_, ?_⟩
    · intro V f hf
      simpa using (x f hf).down.down
    · intro V f hf
      exact Subsingleton.elim _ _
    · intro y hy
      exact Subsingleton.elim _ _

/-- The sheaf `emptySheaf J` is initial. -/
noncomputable def emptySheafIsInitial : IsInitial (emptySheaf.{u, v, w} J) := by
  classical
  let h (F : Sheaf J (Type w)) (U : C) (e : (⊥ : Sieve U) ∈ J U) :
      Unique (F.obj.obj (op U)) :=
    Types.isTerminalEquivUnique _ (F.isTerminalOfBotCover U e)
  refine IsInitial.ofUniqueHom (fun F ↦ (⟨{
    app := fun U ↦ ↾fun x ↦ (h F U.unop x.down.down).default
    naturality := ?_ }⟩ : emptySheaf J ⟶ F)) ?_
  · rename_i F
    intro U V f
    ext x
    let := h F V.unop ((emptySheaf J).obj.map f x).down.down
    exact Subsingleton.elim _ _
  · intro F f
    ext U x
    let := h F U.unop x.down.down
    exact Subsingleton.elim _ _

/-- Sheaves of sets on a site have an initial object, for values in any universe. -/
theorem hasInitialSheafOfTypes : HasInitial (Sheaf J (Type w)) :=
  (emptySheafIsInitial J).hasInitial

end CategoryTheory
