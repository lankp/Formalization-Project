/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/QuasicoherentOnSite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous

/-!
# Quasi-coherent sheaves of modules on a ringed site

## Main definitions

* `SheafOfModules.HasGlobalPresentation`: a sheaf of modules is a cokernel of a morphism between
  coproducts of copies of the structure sheaf.
* `SheafOfModules.IsQuasicoherentOnSite`: every object has a covering on whose members the sheaf of
  modules has a global presentation.

## Implementation notes

The coproducts are indexed by types of the size of the site. The presentations are therefore those
of `SheafOfModules.uliftForPresentation`, the sheaf of modules lifted to a larger universe.

## References

* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 03DE](https://stacks.math.columbia.edu/tag/03DE)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v r m t

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{r}}

/-- The lift of a sheaf of modules to a larger universe, over the same sheaf of rings. -/
noncomputable def uliftForPresentation (M : SheafOfModules.{m} R) : SheafOfModules.{max t m} R where
  val := {
    obj := fun X ↦ ModuleCat.of (R.obj.obj X) (ULift.{t} (M.val.obj X))
    map := fun {X Y} f ↦ ModuleCat.ofHom
      (Y := (ModuleCat.restrictScalars (R.obj.map f).hom).obj
        (ModuleCat.of (R.obj.obj Y) (ULift.{t} (M.val.obj Y)))) {
      toFun := fun x ↦ ULift.up (M.val.map f x.down)
      map_add' := fun x y ↦ congrArg ULift.up (map_add (M.val.map f).hom x.down y.down)
      map_smul' := fun a x ↦ congrArg ULift.up (M.val.map_smul f a x.down) }
    map_id := fun X ↦ by ext x; exact congrArg ULift.up (by simp)
    map_comp := fun f g ↦ by ext x; exact congrArg ULift.up (M.val.map_comp_apply f g x.down) }
  isSheaf :=
    Presheaf.isSheaf_comp_of_isSheaf J M.val.presheaf AddCommGrpCat.uliftFunctor M.isSheaf

/-- A global presentation of a sheaf of modules is a cokernel of a map between coproducts of copies
of the structure sheaf. -/
@[stacks 03DE "global presentation"]
noncomputable def HasGlobalPresentation (M : SheafOfModules.{m} R) : Prop :=
  ∃ (I K : Type (max u v r m))
    (P Q : SheafOfModules.{max u v r m} R)
    (ι : ∀ _ : I, uliftForPresentation.{u, v, r, r, max u v m} (SheafOfModules.unit R) ⟶ P)
    (κ : ∀ _ : K, uliftForPresentation.{u, v, r, r, max u v m} (SheafOfModules.unit R) ⟶ Q),
    Nonempty (IsColimit (Cofan.mk P ι)) ∧ Nonempty (IsColimit (Cofan.mk Q κ)) ∧
      ∃ (a : Q ⟶ P) (b : P ⟶ uliftForPresentation.{u, v, r, m, max u v r} M)
        (hab : a ≫ b = 0), Nonempty (IsColimit (CokernelCofork.ofπ b hab))

/-- A sheaf of modules on a site is quasi-coherent if every object has a covering on whose members
the restricted module has a global presentation. -/
@[stacks 03DL "quasi_coherent",
  stacks 03OH,
  stacks 07IS "part (2): quasi-coherent, on either crystalline site",
  stacks 07IU "a crystal in quasi-coherent modules on either crystalline site is a quasi-coherent
sheaf of modules, condition (1) of Stacks 07IT"]
class IsQuasicoherentOnSite (M : SheafOfModules.{m} R) : Prop where
  /-- Global presentations exist on a covering of each object. -/
  locally_hasGlobalPresentation : ∀ U : C,
    ∃ (I : Type (max u v)) (V : I → C) (f : ∀ i, V i ⟶ U),
      Sieve.ofArrows V f ∈ J U ∧ ∀ i, HasGlobalPresentation (M.over (V i))

/-- The object property defining the category of quasi-coherent modules on a site. -/
abbrev isQuasicoherentOnSite (R : Sheaf J RingCat.{r}) :
    ObjectProperty (SheafOfModules.{m} R) := IsQuasicoherentOnSite

/-- An object of the full subcategory cut out by `isQuasicoherentOnSite` is quasi-coherent. -/
instance instIsQuasicoherentOnSiteFullSubcategoryObj
    (M : (isQuasicoherentOnSite R).FullSubcategory) :
    M.obj.IsQuasicoherentOnSite := M.property

end SheafOfModules

end
