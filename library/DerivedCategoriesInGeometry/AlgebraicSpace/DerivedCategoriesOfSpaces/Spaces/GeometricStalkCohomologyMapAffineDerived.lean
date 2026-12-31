/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/GeometricStalkCohomologyMapAffineDerived.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; notation.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedPullbackGeometricStalk
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.InvertibleModuleQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedAffineModuleStalk
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheafGeometricStalk
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.AffineQuasicoherentDerivedBaseChange
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.RepresentedDerivedPullbackQuasicoherent
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RingCohomologyMapConstruction
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalizationTransportModels

/-!
# The degreewise geometric stalk of an associated complex on an affine representable space

Let `U` be an object of the big fppf site over `S` with affine underlying scheme, `A` its ring of
global functions and `x` a geometric point of `yoneda.obj U`. The stalk at `x` is an exact additive
functor on the `𝒪`-modules of `yoneda.obj U`. On the complex associated to a complex `K` of
`A`-modules it is `K ⊗_A 𝒪_x`, degree by degree and naturally in `K`
(`representedAffineComplexStalkIso`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

attribute [local instance 10000] HasDerivedCategory.standard

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

section Stalk

variable (U : BigFppfOver B S hS) [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]
  (x : GeometricPoint B S hS (yoneda.obj U))

/-- The geometric stalk at `x`, as a functor out of the `𝒪`-modules of `yoneda.obj U`. -/
abbrev representedStalkFunctor :
    Modules.{u, u} B S hS (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U) ⥤
      ModuleCat.{u} (geometricStalkRing B S hS
        (X := ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩) x) :=
  DCAG.sheafModuleFiberOfCommRing
    (etaleSitePoint B S hS (yoneda.obj U) x (isAlgebraicSpace_yoneda B S hS U))
    (smallEtaleRingedTopos B S hS ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩).O

/-- The geometric stalk functor at `x` is additive. -/
instance : (representedStalkFunctor B S hS U x).Additive :=
  DCAG.instAdditiveSheafModuleFiberOfCommRing
    (etaleSitePoint B S hS (yoneda.obj U) x (isAlgebraicSpace_yoneda B S hS U))
    (smallEtaleRingedTopos B S hS ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩).O

/-- The geometric stalk functor at `x` preserves finite limits. -/
instance : PreservesFiniteLimits (representedStalkFunctor B S hS U x) :=
  DCAG.preservesFiniteLimits_sheafModuleFiberOfCommRing
    (etaleSitePoint B S hS (yoneda.obj U) x (isAlgebraicSpace_yoneda B S hS U))
    (smallEtaleRingedTopos B S hS ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩).O

/-- The geometric stalk functor at `x` preserves finite colimits. -/
instance : PreservesFiniteColimits (representedStalkFunctor B S hS U x) :=
  DCAG.instPreservesFiniteColimitsSheafModuleFiberOfCommRing
    (etaleSitePoint B S hS (yoneda.obj U) x (isAlgebraicSpace_yoneda B S hS U))
    (smallEtaleRingedTopos B S hS ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩).O

/-- Extension of scalars along `A ⟶ 𝒪_x` is additive. -/
instance :
    (ModuleCat.extendScalars.{u, u, u} (representedAffineGlobalStalkRingHom B S hS U x)).Additive :=
  (ModuleCat.extendRestrictScalarsAdj
    (representedAffineGlobalStalkRingHom B S hS U x)).left_adjoint_additive

/-- The degreewise geometric stalk of the degreewise associated module is degreewise extension
of scalars along `A ⟶ 𝒪_x`. -/
def representedAffineComplexStalkIso :
    (representedAffineAssociated B S hS U).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        (representedStalkFunctor B S hS U x).mapHomologicalComplex (ComplexShape.up ℤ) ≅
      (ModuleCat.extendScalars.{u, u, u}
        (representedAffineGlobalStalkRingHom B S hS U x)).mapHomologicalComplex
          (ComplexShape.up ℤ) :=
  haveI : (representedStalkFunctor B S hS U x).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_additive _
  Functor.mapHomologicalComplexCompIso (F := representedAffineAssociated B S hS U)
      (G := representedStalkFunctor B S hS U x) (Iso.refl (representedAffineStalk B S hS U x)) _ ≪≫
    (NatIso.mapHomologicalComplex (representedAffineStalkIso B S hS U x) _).symm

end Stalk

end AlgebraicGeometry.Space

end
