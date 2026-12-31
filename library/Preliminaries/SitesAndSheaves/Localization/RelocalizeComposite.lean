/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Localization/RelocalizeComposite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SitesAndSheaves.Localization.RelocalizeRestrict

/-!
# Extension along a composite

Let `b : A' ⟶ A` and `a : A ⟶ X` be morphisms of a category `C`.

## Main definitions

* `CategoryTheory.OverShriek.relocalizeCompIso`: the extension of presheaves along `b` and then
  along `a` is the extension along `b ≫ a`.

## References

* [Stacks Project, Tag 03EH](https://stacks.math.columbia.edu/tag/03EH)
-/

@[expose] public section

open CategoryTheory Opposite CategoryTheory.Limits

namespace CategoryTheory.OverShriek

universe v u

variable {C : Type u} [Category.{v} C] {X A A' : C} (b : A' ⟶ A) (a : A ⟶ X)

/-- The extension of a presheaf along `b` and then along `a` is its extension along `b ≫ a`. -/
def relocalizeCompIso (F : (Over A')ᵒᵖ ⥤ Type v) :
    (relocalizePresheafFunctor a).obj ((relocalizePresheafFunctor b).obj F) ≅
      (relocalizePresheafFunctor (b ≫ a)).obj F :=
  NatIso.ofComponents (fun W ↦ Equiv.toIso
    { toFun := fun x ↦
        relocalizeMk (W := W) (b ≫ a) F x.1.2.1.1 x.1.2.1.2 (by
          have hy : x.1.2.1.1 ≫ b = x.1.1 := relocalizeFactors b F x.1.2
          have hz : x.1.1 ≫ a = (unop W).hom :=
            relocalizeFactors a ((relocalizePresheafFunctor b).obj F) x
          rw [← Category.assoc, hy]
          exact hz)
      invFun := fun y ↦
        relocalizeMk (W := W) a ((relocalizePresheafFunctor b).obj F) (y.1.1 ≫ b)
          (relocalizeMk (W := op (Over.mk (y.1.1 ≫ b))) b F y.1.1 y.1.2 rfl) (by
            have hy : y.1.1 ≫ b ≫ a = (unop W).hom := relocalizeFactors (b ≫ a) F y
            rw [Category.assoc]
            exact hy)
      left_inv := by
        intro x
        have hw : x.1.2.1.1 ≫ b = x.1.1 := relocalizeFactors b F x.1.2
        apply Subtype.ext
        refine Sigma.subtype_ext (x₀ := ⟨x.1.2.1.1 ≫ b, ⟨x.1.2.1, rfl⟩⟩) (x₁ := x.1) hw ?_
        rfl
      right_inv := fun _ ↦ rfl })
    (by intro W W' f; ext x; rfl)

end CategoryTheory.OverShriek
