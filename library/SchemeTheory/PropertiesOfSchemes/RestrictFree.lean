/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/RestrictFree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFree
public import Preliminaries.CommutativeAlgebra.Module.LocallyFree.SheafBridge
public import Preliminaries.ModulesOnSites.Sheaf.RingedPoint
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import Mathlib.CategoryTheory.Sites.Spaces
public import Mathlib.Topology.Sheaves.Module

/-!
# Restriction of free sheaves of modules, and pointwise finite local freeness

Restricting a free sheaf of modules to an open subscheme gives a free sheaf of modules on the
same index set, because restriction is a left adjoint and a free sheaf is a coproduct of copies
of the structure sheaf. The same argument applies to the equivalence between modules over the
slice sheaf of rings and modules on the open subscheme.

This is what turns the class `DCAG.FiniteLocallyFree.IsFiniteLocallyFree`, whose local data
lives over the slice sheaves of rings, into the pointwise statement
`AlgebraicGeometry.Scheme.Modules.IsFiniteLocallyFree`, which says that every point has an open
neighbourhood on which the restricted module is free of finite rank.

## Main definitions

* `SheafOfModules.freeIsoOfUnitIso`: a coproduct-preserving functor between categories of sheaves
  of modules which carries the structure sheaf to the structure sheaf carries free sheaves to
  free sheaves.
* `AlgebraicGeometry.Scheme.Modules.restrictFunctorObjFree`: restriction along an open immersion
  preserves free sheaves of modules.

## Implementation notes

`AlgebraicGeometry.Scheme.Modules` is a `def`, not an abbreviation, and carries its own
`Category` instance; that instance is only definitionally the one on `SheafOfModules` after
delta-unfolding, so instance *synthesis* cannot see through it. Consequently the preservation
hypothesis of `SheafOfModules.freeIsoOfUnitIso` is an explicit argument rather than an instance
argument: at the use sites it is supplied by `inferInstanceAs` stated in the `Scheme.Modules`
vocabulary, which is checked against the `SheafOfModules` vocabulary by unification rather than
by instance search.

Mathlib's `TopologicalSpace.Opens.coversTop_iff` already identifies covering families for
`TopologicalSpace.Opens.grothendieckTopology` with open covers, and
`TopologicalSpace.IsOpenCover` is by definition `iSup U = ⊤`; so no separate bridge between
`CategoryTheory.GrothendieckTopology.CoversTop` and suprema of opens is needed.

## References

* [Stacks Project, Tag 01C6](https://stacks.math.columbia.edu/tag/01C6)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

namespace SheafOfModules

/-- **A coproduct-preserving functor which fixes the structure sheaf fixes free sheaves.**
`SheafOfModules.free I` is the coproduct of `I` copies of `SheafOfModules.unit`, so an
isomorphism `G.obj (unit R₁) ≅ unit R₂` together with preservation of `I`-indexed coproducts
gives `G.obj (free I) ≅ free I`. -/
def freeIsoOfUnitIso {C₁ : Type*} [Category* C₁] {J₁ : GrothendieckTopology C₁}
    {C₂ : Type*} [Category* C₂] {J₂ : GrothendieckTopology C₂}
    {R₁ : Sheaf J₁ RingCat.{u}} {R₂ : Sheaf J₂ RingCat.{u}}
    [HasWeakSheafify J₁ AddCommGrpCat.{u}] [J₁.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasWeakSheafify J₂ AddCommGrpCat.{u}] [J₂.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (G : SheafOfModules.{u} R₁ ⥤ SheafOfModules.{u} R₂)
    (e : G.obj (unit R₁) ≅ unit R₂) (I : Type u)
    (hG : PreservesColimitsOfShape (Discrete I) G) :
    G.obj (free I) ≅ free (R := R₂) I :=
  letI := hG
  letI : HasCoproducts.{u} (PresheafOfModules.{u} R₁.obj) := fun _ =>
    PresheafOfModules.hasColimitsOfShape _ _
  letI : HasCoproducts.{u} (PresheafOfModules.{u} R₂.obj) := fun _ =>
    PresheafOfModules.hasColimitsOfShape _ _
  letI : HasCoproducts.{u} (SheafOfModules.{u} R₁) := fun _ =>
    SheafOfModules.instHasColimitsOfShapeOfPresheafOfModulesObjFunctorOppositeRingCatIsSheaf _ _
  letI : HasCoproducts.{u} (SheafOfModules.{u} R₂) := fun _ =>
    SheafOfModules.instHasColimitsOfShapeOfPresheafOfModulesObjFunctorOppositeRingCatIsSheaf _ _
  letI : PreservesColimit (Discrete.functor (fun _ : I => unit R₁)) G :=
    PreservesColimitsOfShape.preservesColimit
  (PreservesCoproduct.iso G (fun _ : I => unit R₁)).trans (Sigma.mapIso (fun _ => e))

end SheafOfModules

namespace AlgebraicGeometry.Scheme.Modules

/-- **Restriction along an open immersion preserves free sheaves of modules.** Restriction is a
left adjoint, hence preserves coproducts, and it carries the structure sheaf to the structure
sheaf by `AlgebraicGeometry.Scheme.Modules.restrictUnitIso`. -/
def restrictFunctorObjFree {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] (I : Type u) :
    (Scheme.Modules.restrictFunctor f).obj (SheafOfModules.free I) ≅
      SheafOfModules.free (R := X.ringCatSheaf) I :=
  SheafOfModules.freeIsoOfUnitIso (Scheme.Modules.restrictFunctor f)
    (Scheme.Modules.restrictUnitIso f) I
    (inferInstanceAs (PreservesColimitsOfShape (Discrete I) (Scheme.Modules.restrictFunctor f)))

end AlgebraicGeometry.Scheme.Modules

end
