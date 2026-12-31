/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/QuasiCoherent/WeakSerre/DerivedComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Schemes.PseudoCoherentRelative.TildeExact
public import SchemeTheory.Schemes.DerivedQCoh.QuasiCoherentAbelian
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Locality
public import SchemeTheory.CohomologyOfSchemes.Duality.DerivedPushforward.QuasicoherentWeakSerre
public import SchemeTheory.PropertiesOfSchemes.GabberResult.Abelian

/-!
# The comparison functor `D(QCoh(𝒪_X)) ⥤ D_QCoh(𝒪_X)`

For a scheme `X` the inclusion of the quasi-coherent modules into all `𝒪_X`-modules is exact. It
induces a triangulated functor from `D(QCoh(𝒪_X))` to the full subcategory `D_QCoh(𝒪_X)` of `D(𝒪_X)`
of objects with quasi-coherent cohomology [Stacks, Tag 06VT].

## Main definitions

* `DCAG.AlgebraicGeometry.QuasicoherentDerived.derivedQuasicoherentComparison`: the comparison
  functor.
* `DCAG.AlgebraicGeometry.QuasicoherentDerived.derivedQuasicoherentComparisonCompι`: followed by the
  inclusion into `D(𝒪_X)` it is the functor of derived categories induced by the inclusion.

## References

* [Stacks Project, Tag 06VT](https://stacks.math.columbia.edu/tag/06VT)
* [Stacks Project, Tag 06UP](https://stacks.math.columbia.edu/tag/06UP)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty

universe w u

namespace DCAG.AlgebraicGeometry.QuasicoherentDerived

variable (X : Scheme.{u})

/-- The inclusion of the quasi-coherent modules into all modules preserves finite limits. -/
instance isQuasicoherent_ι_preservesFiniteLimits :
    PreservesFiniteLimits (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι :=
  preservesFiniteLimits_ι_of_isWeakSerreClass _

/-- The inclusion of the quasi-coherent modules into all modules preserves finite colimits. -/
instance isQuasicoherent_ι_preservesFiniteColimits :
    PreservesFiniteColimits (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι :=
  preservesFiniteColimits_ι_of_isWeakSerreClass _

variable [HasDerivedCategory.{w} (SheafOfModules X.ringCatSheaf)]
  [HasDerivedCategory.{w} (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory]

/-- The subcategory `D_QCoh(𝒪_X)` of `D(𝒪_X)` is triangulated. -/
instance isTriangulated_derivedQuasicoherent :
    (DerivedCategoryB.derivedCategoryB
      (SheafOfModules.isQuasicoherent X.ringCatSheaf)).IsTriangulated :=
  DerivedCategoryB.derivedCategoryB_isTriangulated _
    (QuasicoherentWeakSerre.isQuasicoherent_isWeakSerre X)

/-- A complex of quasi-coherent modules has quasi-coherent cohomology in `D(𝒪_X)`. -/
theorem derivedQuasicoherentComparison_mem
    (K : DerivedCategory (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory) :
    DerivedCategoryB.derivedCategoryB (SheafOfModules.isQuasicoherent X.ringCatSheaf)
      ((SheafOfModules.isQuasicoherent X.ringCatSheaf).ι.mapDerivedCategory.obj K) := fun n ↦
  (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    ((DCAG.PseudoCoherence.mapDerivedCategoryCompHomologyFunctorIso
      (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι n).app K).symm
    ((DerivedCategory.homologyFunctor _ n).obj K).2

/-- The comparison functor `D(QCoh(𝒪_X)) ⥤ D_QCoh(𝒪_X)`. -/
@[stacks 06VT "comparison functor"]
def derivedQuasicoherentComparison :
    DerivedCategory (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory ⥤
      (DerivedCategoryB.derivedCategoryB
        (SheafOfModules.isQuasicoherent X.ringCatSheaf)).FullSubcategory :=
  (DerivedCategoryB.derivedCategoryB (SheafOfModules.isQuasicoherent X.ringCatSheaf)).lift
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι.mapDerivedCategory
    (derivedQuasicoherentComparison_mem X)

/-- The comparison functor commutes with the shift. -/
@[stacks 06VT "shift compatibility"]
instance derivedQuasicoherentComparisonCommShift :
    (derivedQuasicoherentComparison.{w} X).CommShift ℤ :=
  inferInstanceAs
    (((DerivedCategoryB.derivedCategoryB (SheafOfModules.isQuasicoherent X.ringCatSheaf)).lift
      _ (derivedQuasicoherentComparison_mem X)).CommShift ℤ)

/-- The comparison functor is triangulated. -/
@[stacks 06VT "exactness"]
instance derivedQuasicoherentComparisonIsTriangulated :
    (derivedQuasicoherentComparison.{w} X).IsTriangulated :=
  inferInstanceAs
    (((DerivedCategoryB.derivedCategoryB (SheafOfModules.isQuasicoherent X.ringCatSheaf)).lift
      _ (derivedQuasicoherentComparison_mem X)).IsTriangulated)

/-- The comparison functor followed by the inclusion into `D(𝒪_X)` is the functor of derived
categories induced by the inclusion of the quasi-coherent modules. -/
def derivedQuasicoherentComparisonCompι :
    derivedQuasicoherentComparison.{w} X ⋙
        (DerivedCategoryB.derivedCategoryB
          (SheafOfModules.isQuasicoherent X.ringCatSheaf)).ι ≅
      (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι.mapDerivedCategory :=
  ObjectProperty.liftCompιIso _ _ _

end DCAG.AlgebraicGeometry.QuasicoherentDerived

end
