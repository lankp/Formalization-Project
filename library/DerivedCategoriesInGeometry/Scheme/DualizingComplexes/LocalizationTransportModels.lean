/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/LocalizationTransportModels.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalizationTransport
public import Mathlib.Algebra.Category.ModuleCat.Descent
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Preliminaries.MoreOnAlgebra.Tor.BaseChangeTensorIso

/-!
# Derived extension of scalars along a flat ring map

If extension of scalars along a ring map `B → C` is exact, its total left derived functor is
extension of scalars in each degree.  The two derived categories are taken at arbitrary models.

## Main definitions

* `Dualizing.totalDerivedExtensionScalarsIsoExtendScalarsOfModels`: the isomorphism of functors.
* `Dualizing.totalDerivedExtensionScalarsSingleIsoOfFlat`: its value at a module in degree zero, for
  a flat ring map.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)

universe u w w'

namespace Dualizing

variable {B C : Type u} [CommRing B] [CommRing C] (φ : B →+* C)
  [PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} φ)]

/-- If extension of scalars along `φ` is exact, its total left derived functor is extension of
scalars in each degree. -/
@[no_expose] noncomputable def totalDerivedExtensionScalarsIsoExtendScalarsOfModels
    [HasDerivedCategory.{w} (ModuleCat.{u} B)] [HasDerivedCategory.{w'} (ModuleCat.{u} C)] :
    (totalDerivedExtensionScalars.{u, u, u} φ).functor ≅
      (ModuleCat.extendScalars φ).mapDerivedCategory := by
  let F := ModuleCat.extendScalars.{u, u, u} φ
  let D := totalDerivedExtensionScalars.{u, u, u} φ
  have : IsIso D.comparison := Functor.isIso_of_isLeftDerivedFunctor_of_inverts
    D.functor D.comparison
    (W := HomologicalComplex.quasiIso (ModuleCat.{u} B) (ComplexShape.up ℤ)) (by
      intro X Y g hg
      have : QuasiIso g := hg
      change IsIso (DerivedCategory.Q.map ((F.mapHomologicalComplex _).map g))
      infer_instance)
  exact Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso _ _)
    (DerivedCategory.Q ⋙ D.functor) (DerivedCategory.Q ⋙ F.mapDerivedCategory) _ _
    (asIso D.comparison ≪≫ F.mapDerivedCategoryFactors.symm)

attribute [local instance] HasDerivedCategory.standard

/-- Derived extension of scalars along a flat ring map takes a module `M` in degree zero to its base
change in degree zero. -/
noncomputable def totalDerivedExtensionScalarsSingleIsoOfFlat {R A : Type u} [CommRing R]
    [CommRing A] (f : R →+* A) (hf : f.Flat) (M : ModuleCat.{u} R) :
    (totalDerivedExtensionScalars.{u, u, u} f).functor.obj
        ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj M) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj
        ((ModuleCat.extendScalars.{u, u, u} f).obj M) :=
  let := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  (totalDerivedExtensionScalarsIsoExtendScalarsOfModels f).app _ ≪≫
    ((ModuleCat.extendScalars.{u, u, u} f).mapDerivedCategorySingleFunctor 0).app M

end Dualizing
