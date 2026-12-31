/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/RestrictFree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# Restriction of free modules

## Main definitions

* `SheafOfModules.freeIsoOfUnitIso`: a functor that preserves coproducts and the structure sheaf
  preserves free modules.
* `AlgebraicGeometry.Scheme.Modules.restrictFunctorObjFree`: restriction along an open immersion
  preserves free modules.

## References

* [Stacks Project, Tag 01C6](https://stacks.math.columbia.edu/tag/01C6)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

namespace SheafOfModules

/-- A functor `G` between categories of sheaves of modules that preserves coproducts indexed by `I`,
with `G.obj (unit R₁) ≅ unit R₂`, satisfies `G.obj (free I) ≅ free I`. -/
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
  letI : HasCoproducts.{u} (PresheafOfModules.{u} R₁.obj) := fun _ ↦
    PresheafOfModules.hasColimitsOfShape _ _
  letI : HasCoproducts.{u} (PresheafOfModules.{u} R₂.obj) := fun _ ↦
    PresheafOfModules.hasColimitsOfShape _ _
  letI : HasCoproducts.{u} (SheafOfModules.{u} R₁) := fun _ ↦
    SheafOfModules.instHasColimitsOfShapeOfPresheafOfModulesObjFunctorOppositeRingCatIsSheaf _ _
  letI : HasCoproducts.{u} (SheafOfModules.{u} R₂) := fun _ ↦
    SheafOfModules.instHasColimitsOfShapeOfPresheafOfModulesObjFunctorOppositeRingCatIsSheaf _ _
  letI : PreservesColimit (Discrete.functor (fun _ : I ↦ unit R₁)) G :=
    PreservesColimitsOfShape.preservesColimit
  (PreservesCoproduct.iso G (fun _ : I ↦ unit R₁)).trans (Sigma.mapIso (fun _ ↦ e))

end SheafOfModules

namespace AlgebraicGeometry.Scheme.Modules

/-- The restriction of the free module on `I` along an open immersion is the free module on `I`. -/
def restrictFunctorObjFree {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] (I : Type u) :
    (Scheme.Modules.restrictFunctor f).obj (SheafOfModules.free I) ≅
      SheafOfModules.free (R := X.ringCatSheaf) I :=
  SheafOfModules.freeIsoOfUnitIso (Scheme.Modules.restrictFunctor f)
    (Scheme.Modules.restrictUnitIso f) I
    (inferInstanceAs (PreservesColimitsOfShape (Discrete I) (Scheme.Modules.restrictFunctor f)))

end AlgebraicGeometry.Scheme.Modules
