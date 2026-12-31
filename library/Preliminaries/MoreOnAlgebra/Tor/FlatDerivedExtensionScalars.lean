/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Tor/FlatDerivedExtensionScalars.lean
StacksFrontier/Homology/Tor/FlatExtendRestrictCounitComplex.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionBySumsOfExtensionsByZero
public import Mathlib.Algebra.Category.ModuleCat.Descent
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Preliminaries.MoreOnAlgebra.ExtendScalars.Flat
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalars

/-!
# Derived extension of scalars along a flat ring map

Let `f : R → S` be a homomorphism of commutative rings and `G : Mod R ⥤ Mod S` an exact functor
isomorphic to `ModuleCat.extendScalars f`. Then `G`, applied degreewise, inverts the
quasi-isomorphisms, so it is the total derived extension of scalars along `f`. For `f` flat this
applies to `ModuleCat.extendScalars f` itself.

## Main definitions

* `RingTheory.TorIndependence.totalDerivedExtensionScalarsIsoMapDerivedCategory`: derived extension
  of scalars is `G.mapDerivedCategory`.
* `RingTheory.TorIndependence.flatDerivedExtensionScalarsIso`: the case of a flat `f`.

## Main results

* `RingTheory.TorIndependence.totalDerivedExtensionScalarsIsoMapDerivedCategory_app_comp_factors`:
  the isomorphism is compatible with the two comparisons with the degreewise functor.
*
  `CochainComplex.DerivedExtensionScalars.TotalDerivedExtensionScalars.isIso_comparison_app_of_flat`:
  for `f` flat, the comparison is an isomorphism at every complex.

## References

* [Stacks Project, Tag 06Y1](https://stacks.math.columbia.edu/tag/06Y1)
* [Stacks Project, Tag 06Y5](https://stacks.math.columbia.edu/tag/06Y5)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u w w'

namespace RingTheory.TorIndependence

variable {R S : Type u} [CommRing R] [CommRing S]
  [HasDerivedCategory.{w} (ModuleCat.{u} R)] [HasDerivedCategory.{w} (ModuleCat.{u} S)]

section

variable (f : R →+* S) (G : ModuleCat.{u} R ⥤ ModuleCat.{u} S) [G.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (e : G ≅ ModuleCat.extendScalars.{u, u, u} f)

/-- Degreewise extension of scalars followed by localization is `G`, applied degreewise, followed by
localization. -/
def mapHomologicalComplexIsoOfExtendScalars :
    CochainComplex.DerivedExtensionScalars.extensionOfScalarsComplexGeneral.{u, u, u} f ≅
      G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q :=
  Functor.isoWhiskerRight (NatIso.mapHomologicalComplex e.symm (ComplexShape.up ℤ))
    DerivedCategory.Q

/-- The functor that an exact functor induces on derived categories is its total left derived
functor. -/
theorem isLeftDerivedFunctor_mapDerivedCategory :
    G.mapDerivedCategory.IsLeftDerivedFunctor G.mapDerivedCategoryFactors.hom
      (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ)) :=
  Functor.isLeftDerivedFunctor_of_inverts
    (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ))
    G.mapDerivedCategory G.mapDerivedCategoryFactors

/-- If `G` is exact and isomorphic to extension of scalars along `f`, then derived extension of
scalars along `f` is the functor that `G` induces on derived categories. -/
def totalDerivedExtensionScalarsIsoMapDerivedCategory :
    (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u} f).functor ≅
      G.mapDerivedCategory :=
  haveI := isLeftDerivedFunctor_mapDerivedCategory (R := R) (S := S) G
  Functor.leftDerivedNatIso
    (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u} f).functor
    G.mapDerivedCategory
    (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u} f).comparison
    G.mapDerivedCategoryFactors.hom
    (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ))
    (mapHomologicalComplexIsoOfExtendScalars f G e)

/-- The isomorphism `totalDerivedExtensionScalarsIsoMapDerivedCategory` is compatible with the
comparisons of both functors with the degreewise one. -/
theorem totalDerivedExtensionScalarsIsoMapDerivedCategory_app_comp_factors
    (P : CochainComplex (ModuleCat.{u} R) ℤ) :
    (totalDerivedExtensionScalarsIsoMapDerivedCategory f G e).hom.app
          (DerivedCategory.Q.obj P) ≫ G.mapDerivedCategoryFactors.hom.app P =
      (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
          f).comparison.app P ≫
        (mapHomologicalComplexIsoOfExtendScalars f G e).hom.app P :=
  have := isLeftDerivedFunctor_mapDerivedCategory (R := R) (S := S) G
  Functor.leftDerivedNatTrans_app
    (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u} f).functor
    G.mapDerivedCategory
    (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u} f).comparison
    G.mapDerivedCategoryFactors.hom
    (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ))
    (mapHomologicalComplexIsoOfExtendScalars f G e).hom P

end

/-- For `f : R → S` flat, derived extension of scalars is the functor that extension of scalars
induces on derived categories. -/
def flatDerivedExtensionScalarsIso (f : R →+* S) (hf : f.Flat) :
    letI := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
    (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
        f).functor ≅
      (ModuleCat.extendScalars.{u, u, u} f).mapDerivedCategory :=
  letI := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  totalDerivedExtensionScalarsIsoMapDerivedCategory f
    (ModuleCat.extendScalars.{u, u, u} f) (Iso.refl _)

end RingTheory.TorIndependence

namespace CochainComplex.DerivedExtensionScalars

variable {R S : Type u} [CommRing R] [CommRing S]

/-- For `f` flat, the comparison `P ⊗ᴸ_R S ⟶ P ⊗_R S` is an isomorphism at every complex `P`. -/
theorem TotalDerivedExtensionScalars.isIso_comparison_app_of_flat {f : R →+* S}
    {_ : HasDerivedCategory.{w} (ModuleCat.{u} R)} {_ : HasDerivedCategory.{w'} (ModuleCat.{u} S)}
    (D : TotalDerivedExtensionScalars.{u, u, u, w, w'} f) (hf : f.Flat)
    (P : CochainComplex (ModuleCat.{u} R) ℤ) : IsIso (D.comparison.app P) := by
  let := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  let : (ModuleCat.extendScalars.{u, u, u} f).IsLeftAdjoint :=
    (ModuleCat.extendRestrictScalarsAdj.{u, u, u} f).isLeftAdjoint
  have hF : (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ)).IsInvertedBy
      (extensionOfScalarsComplexGeneral.{u, u, u, w'} f) := by
    intro K L φ hφ
    have : QuasiIso φ := hφ
    change IsIso (DerivedCategory.Q.map
      ((ModuleCat.extendScalars.{u, u, u} f).mapHomologicalComplex (ComplexShape.up ℤ) |>.map φ))
    infer_instance
  have := Functor.isIso_of_isLeftDerivedFunctor_of_inverts D.functor D.comparison hF
  infer_instance

end CochainComplex.DerivedExtensionScalars
