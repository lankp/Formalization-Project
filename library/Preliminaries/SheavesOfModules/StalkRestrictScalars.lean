/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Modules/StalkRestrictScalars.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ColimitFunctor
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.CategoryTheory.Comma.LocallySmall
public import Mathlib.Topology.Sheaves.Sheafify
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.SheavesOfModules.Colimits
public import Preliminaries.SheavesOnSpaces.Functors.Module.SemilinearStalk

/-!
# The stalk of a restriction of scalars

Let `α : 𝒪 ⟶ 𝒪'` be a morphism of sheaves of rings on a topological space.

## Main definitions

* `AlgebraicGeometry.SheafOfModules.stalkFunctorRestrictScalarsIso`: the stalk of a restriction of
  scalars is the restriction of scalars of the stalk.
* `AlgebraicGeometry.SheafOfModules.stalkFunctorRestrictScalarsFunctorIso`: the stalk of a
  restriction of scalars is the restriction of scalars of the stalk, as an isomorphism of functors.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry.SheafOfModules

variable {X : TopCat.{u}}
  {O O' : CategoryTheory.Sheaf (Opens.grothendieckTopology X) RingCat.{u}} (α : O ⟶ O') (x : X)

/-- The morphism from the stalk of a restriction of scalars to the restriction of scalars of the
stalk that is the identity on abelian groups. -/
def stalkFunctorRestrictScalarsHom (N : _root_.SheafOfModules.{u} O') :
    (stalkFunctor O x).obj ((_root_.SheafOfModules.restrictScalars α).obj N) ⟶
      (ModuleCat.restrictScalars.{u}
          (SemilinearStalk.ringStalkMap α.hom x).hom).obj ((stalkFunctor O' x).obj N) :=
  ConcreteCategory.ofHom
    (C := ModuleCat.{u} (TopCat.Presheaf.stalk (C := RingCat.{u}) O.obj x))
    { toFun := fun m ↦ m
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r m ↦ SemilinearStalk.restrictScalars_stalk_smul α.hom N.val x r m }

/-- On abelian groups, `stalkFunctorRestrictScalarsHom` is the identity. -/
theorem forget₂_map_stalkFunctorRestrictScalarsHom (N : _root_.SheafOfModules.{u} O') :
    (forget₂ (ModuleCat.{u} (TopCat.Presheaf.stalk (C := RingCat.{u}) O.obj x))
        AddCommGrpCat.{u}).map (stalkFunctorRestrictScalarsHom α x N) = 𝟙 _ := by
  ext m
  rfl

/-- The morphism `stalkFunctorRestrictScalarsHom` is an isomorphism. -/
instance isIso_stalkFunctorRestrictScalarsHom (N : _root_.SheafOfModules.{u} O') :
    IsIso (stalkFunctorRestrictScalarsHom α x N) := by
  rw [← isIso_iff_of_reflects_iso _
      (forget₂ (ModuleCat.{u} (TopCat.Presheaf.stalk (C := RingCat.{u}) O.obj x))
        AddCommGrpCat.{u}), forget₂_map_stalkFunctorRestrictScalarsHom]
  exact IsIso.id _

/-- The stalk of a restriction of scalars is the restriction of scalars of the stalk. -/
def stalkFunctorRestrictScalarsIso (N : _root_.SheafOfModules.{u} O') :
    (stalkFunctor O x).obj ((_root_.SheafOfModules.restrictScalars α).obj N) ≅
      (ModuleCat.restrictScalars.{u}
          (SemilinearStalk.ringStalkMap α.hom x).hom).obj ((stalkFunctor O' x).obj N) :=
  asIso (stalkFunctorRestrictScalarsHom α x N)

/-- On abelian groups, a morphism and its restriction of scalars have the same stalk. -/
theorem forget₂_map_stalkFunctor_map_restrictScalars_map
    {N N' : _root_.SheafOfModules.{u} O'} (f : N ⟶ N') :
    (forget₂ (ModuleCat.{u} (TopCat.Presheaf.stalk (C := RingCat.{u}) O.obj x))
          AddCommGrpCat.{u}).map
        ((stalkFunctor O x).map ((_root_.SheafOfModules.restrictScalars α).map f)) =
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
        ((PresheafOfModules.toPresheaf O'.obj).map f.val) := by
  ext m
  rfl

/-- The stalk of a restriction of scalars is the restriction of scalars of the stalk, as an
isomorphism of functors. -/
def stalkFunctorRestrictScalarsFunctorIso :
    _root_.SheafOfModules.restrictScalars.{u} α ⋙ stalkFunctor O x ≅
      stalkFunctor O' x ⋙
        ModuleCat.restrictScalars.{u} (SemilinearStalk.ringStalkMap α.hom x).hom :=
  NatIso.ofComponents (stalkFunctorRestrictScalarsIso α x) fun {N N'} f ↦ by
    apply (forget₂ (ModuleCat.{u} (TopCat.Presheaf.stalk (C := RingCat.{u}) O.obj x))
      AddCommGrpCat.{u}).map_injective
    simp only [Functor.comp_map, Functor.map_comp, stalkFunctorRestrictScalarsIso, asIso_hom,
      forget₂_map_stalkFunctorRestrictScalarsHom,
      forget₂_map_stalkFunctor_map_restrictScalars_map]
    rfl

end AlgebraicGeometry.SheafOfModules

end
