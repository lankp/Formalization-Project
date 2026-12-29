/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/SupportClosedSubset/QuasicoherentSupportedComplexes.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDirectImage
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.SupportedQuasiCoherent
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.RestrictionOfKInjectives
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.ClosedSupportPerfect
public import Preliminaries.CohomologyOfSheaves.RingedSpace.DerivedPushforward
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.SupportedSectionsCanonicalMaps
public import SchemeTheory.CohomologyOfSchemes.Duality.DerivedPushforward.QuasicoherentWeakSerre
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Quasi-coherent complexes with support in a closed subset

Let `X` be a scheme, let `T ⊆ X` be a closed subset whose open complement `U = X ∖ T` is
retrocompact, and let `i : T → X` be the inclusion.  Write `R𝓗_T : D(𝒪_X) ⥤ D(𝒪_X|_T)` for the
derived functor of sections supported on `T`.  This file proves Stacks 0G7G: the composite
`i_* ∘ R𝓗_T` carries `D_QCoh(𝒪_X)` into `D_{QCoh, T}(𝒪_X)`, and is there right adjoint to the
inclusion of `D_{QCoh, T}(𝒪_X)` in `D_QCoh(𝒪_X)`.

## Implementation notes

Both `i_* R𝓗_T` and `Rj_*(-|_U)` are produced as right derived functors of the two sheaf-level
functors appearing in the triangle of Stacks 0G72, so that triangle applies to them verbatim.
In each case one of the two factors is exact and therefore needs no deriving: the direct image
from a closed subset is exact by Stacks 08KS, and restriction to an open is exact because it
has adjoints on both sides.  The comparison transformation is accordingly the derivation unit
of the inexact factor flanked by two invertible reassociations, and it is invertible at a
K-injective complex because restriction preserves K-injectivity (Stacks 08BS).

Part (1) is the argument of the source.  In the triangle
`i_* R𝓗_T(E) ⟶ E ⟶ Rj_*(E|_U) ⟶ (i_* R𝓗_T(E))⟦1⟧` the middle term is quasi-coherent by
hypothesis and the right-hand term by Stacks 08D5, so the left-hand term is, `D_QCoh(𝒪_X)` being
a triangulated subcategory (Stacks 06UP applied to the weak Serre subcategory of Stacks 06VT).
Retrocompactness of `U` enters exactly once, as quasi-compactness of `j`, which is the
hypothesis of Stacks 08D5.  Support on `T` is separate and unconditional: it is Stacks 0AEF (1)
for the direct image from `T`.

Part (2) restricts the ambient adjunction `i_* ⊣ R𝓗_T` of Stacks 0A3B along two fully faithful
inclusions, using `CategoryTheory.Adjunction.restrictFullyFaithful`.  On the right that is the
inclusion of `D_QCoh(𝒪_X)` in `D(𝒪_X)`.  On the left it is `R𝓗_T` read on `D_{QCoh, T}(𝒪_X)`,
which is fully faithful because the counit `i_* R𝓗_T(A) ⟶ A` is invertible there — the
essential-image half of Stacks 0AEF, proved here from the same triangle: a complex supported on
`T` restricts to zero on `U`, so the third term of its triangle vanishes and the first map is an
isomorphism.

The derived category is the standard model throughout.  The locally small model arrives as a
global instance through the import of Stacks 08D5; see the comment on the priority attribute
below.

## References

* [Stacks Project, Lemma 36.6.4 (Tag 0G7G)](https://stacks.math.columbia.edu/tag/0G7G)
* [Stacks Project, Lemma 20.34.6 (Tag 0G72)](https://stacks.math.columbia.edu/tag/0G72)
* [Stacks Project, Lemma 20.34.1 (Tag 0A3B)](https://stacks.math.columbia.edu/tag/0A3B)
* [Stacks Project, Tag 0AEF](https://stacks.math.columbia.edu/tag/0AEF)
* [Stacks Project, Tag 08D5](https://stacks.math.columbia.edu/tag/08D5)
* [Stacks Project, Tag 06VT](https://stacks.math.columbia.edu/tag/06VT)
* [Stacks Project, Tag 08BS](https://stacks.math.columbia.edu/tag/08BS)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open CategoryTheory.Pretriangulated
open ExtensionByZeroModules RingedSpaceModuleAdjunction
open DCAG.Cohomology.RestrictionCover

open DCAG.Cohomology.SupportedComplexes
universe u

namespace DCAG.Perfect.SupportedQuasicoherent

-- The locally small model of
-- `library/Preliminaries/MoreOnAlgebra/DerivedCategory/LocallySmall.lean` arrives
-- through the import of Stacks 08D5 as a *global* instance, and a global instance beats a
-- default-priority local one, so it would capture the unconstrained universe of an occurrence
-- of `DerivedCategory` here. Every library statement used below -- Stacks 08D5, Stacks 0A3B,
-- Stacks 0G72, Stacks 0AEF -- is elaborated at the standard model, so the standard model is
-- given a priority that wins.
attribute [local instance 10000] HasDerivedCategory.standard

section Restriction

variable (X : RingedSpace.{u, u}) (U : Opens X.carrier)

/-- Restriction of modules to an open subspace is additive: it has adjoints on both sides. -/
instance jStar_additive : (jStar U (structureSheafRing X)).Additive := by
  have : (jStar U (structureSheafRing X)).IsLeftAdjoint :=
    (jStarAdjunction U (structureSheafRing X)).isLeftAdjoint
  exact Functor.additive_of_preserves_binary_products _

/-- Restriction of modules to an open subspace preserves finite limits, being a right
adjoint to extension by zero. -/
instance jStar_preservesFiniteLimits : PreservesFiniteLimits (jStar U (structureSheafRing X)) :=
  preservesFiniteLimits_jStar U (structureSheafRing X)

/-- Restriction of modules to an open subspace preserves finite colimits, being a left
adjoint to pushforward. -/
instance jStar_preservesFiniteColimits : PreservesFiniteColimits (jStar U (structureSheafRing X)) :=
  preservesFiniteColimits_jStar U (structureSheafRing X)

/-- Pushforward from an open subspace is additive, being a right adjoint to restriction. -/
instance jPush_additive : (jPush U (structureSheafRing X)).Additive := by
  have : (jPush U (structureSheafRing X)).IsRightAdjoint :=
    (jStarAdjunction U (structureSheafRing X)).isRightAdjoint
  exact Functor.additive_of_preserves_binary_products _

end Restriction

section Main

variable (X : Scheme.{u}) (T : Set X) (hT : IsClosed T)

/-- Quasi-coherent cohomology is a triangulated subcategory of `D(𝒪_X)`: quasi-coherent
modules are a weak Serre subcategory (Stacks 06VT), so Stacks 06UP applies. -/
instance derivedQuasiCoherent_isTriangulated :
    (DerivedCategoryB.derivedCategoryB
      (SheafOfModules.isQuasicoherent X.ringCatSheaf)).IsTriangulated :=
  DerivedCategoryB.derivedCategoryB_isTriangulated _
    (DCAG.AlgebraicGeometry.QuasicoherentWeakSerre.isQuasicoherent_isWeakSerre X)

/-- Quasi-coherent cohomology is a strictly full subcategory of `D(𝒪_X)`. -/
instance derivedQuasiCoherent_isClosedUnderIsomorphisms :
    (DerivedCategoryB.derivedCategoryB
      (SheafOfModules.isQuasicoherent X.ringCatSheaf)).IsClosedUnderIsomorphisms :=
  DerivedCategoryB.derivedCategoryB_isClosedUnderIsomorphisms _
    (DCAG.AlgebraicGeometry.QuasicoherentWeakSerre.isQuasicoherent_isWeakSerre X)

end Main

end DCAG.Perfect.SupportedQuasicoherent

end
