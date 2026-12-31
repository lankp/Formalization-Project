/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/GorensteinSchemes/GlobalInvertible.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings, proofs.
-/
module

public import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Sheaves.ClosedImmersion.StalkRingMapSurjective
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalk.StalkSpellingFunctorBridge
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.GorensteinSchemes.StalkwiseInvertible
public import Preliminaries.Categories.Monoidal.InvertibleTransport
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Unconditional
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ClosedEmbedding
public import Preliminaries.CohomologyOfSheaves.KFlat.StalkInvertibleCanonical
public import SchemeTheory.PropertiesOfSchemes.DerivedMonoidal
public import SchemeTheory.PropertiesOfSchemes.Duality.GorensteinSchemes.Basic
import all DerivedCategoriesInGeometry.Scheme.DualizingComplexes.InvertibleHomologySingle

/-!
# A scheme with an invertible dualizing complex is Gorenstein

Let `X` be a locally Noetherian scheme with a dualizing complex `K`.  If `K` is an invertible object
of `D(𝒪_X)`, then its derived stalks are invertible, so the local rings of `X` are Gorenstein.

## Main definitions

* `AlgebraicGeometry.derivedStalkFunctorIsoRestrictScalars`: the derived stalk over the local ring
  `𝒪_{X,x}` is the restriction of scalars of the derived stalk over the stalk of the sheaf of rings.

## Main results

* `DCAG.Duality.isInvertible_derivedStalkFunctor_of_isInvertible`: the derived stalks of an
  invertible object of `D(𝒪_X)` are invertible.
* `DCAG.Duality.isGorenstein_of_isInvertible_dualizingComplex`: a locally Noetherian scheme with an
  invertible dualizing complex is Gorenstein.

## Implementation notes

The stalk at `x` of the sheaf of commutative rings `𝒪_X` and that of the underlying sheaf of rings
are isomorphic by `AlgebraicGeometry.ringCatStalkRingEquiv`, but not equal.

## References

* [Stacks Project, Tag 0BFQ](https://stacks.math.columbia.edu/tag/0BFQ)
* [Stacks Project, Tag 0FNQ](https://stacks.math.columbia.edu/tag/0FNQ)
* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.PerfectComplexTriangles
open DCAG.SheafOfModules.DerivedTensorStalk

universe u

attribute [local instance] HasDerivedCategory.standard

namespace AlgebraicGeometry

variable {X : Scheme.{u}} (x : X) [HasDerivedCategory.{u + 1} X.Modules]

/-- The derived stalk functor over the local ring `𝒪_{X,x}` is the derived stalk functor over the
stalk of the sheaf of rings, followed by restriction of scalars along the isomorphism of the two
rings. -/
def derivedStalkFunctorIsoRestrictScalars :
    AlgebraicGeometry.derivedStalkFunctor x ≅
      (modulesRingCatStalkFunctor x).mapDerivedCategory ⋙
        (ModuleCat.restrictScalars.{u, u, u}
          (ringCatStalkRingEquiv x).symm.toRingHom).mapDerivedCategory :=
  (mapDerivedCategoryIsoOfNatIso _ _ (modulesRingCatStalkFunctorIso x)).symm ≪≫
    mapDerivedCategoryCompIso (modulesRingCatStalkFunctor x)
      (ModuleCat.restrictScalars.{u, u, u} (ringCatStalkRingEquiv x).symm.toRingHom)

end AlgebraicGeometry

namespace DCAG.Duality

variable {X : Scheme.{u}} [HasDerivedCategory.{u + 1} X.Modules]

/-- **The derived stalks of an invertible object of `D(𝒪_X)` are invertible**, for the monoidal
structures of [Stacks, Tag 0FPT] on `D(𝒪_X)` and of [Stacks, Tag 0FNQ] on `D(𝒪_{X,x})`. -/
theorem isInvertible_derivedStalkFunctor_of_isInvertible (x : X)
    (K : DerivedCategory X.Modules)
    (hK : letI := Scheme.Modules.derivedMonoidal X
      CategoryTheory.MonoidalCategory.IsInvertible K) :
    letI := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory
      (X.presheaf.stalk x)).choose
    CategoryTheory.MonoidalCategory.IsInvertible ((derivedStalkFunctor x).obj K) := by
  let : HasDerivedCategory.{u + 1} (DCAG.SheafOfModules.DerivedMonoidal.Mod X.sheaf) :=
    inferInstanceAs (HasDerivedCategory.{u + 1} X.Modules)
  let : CommRing (stalkRing X.sheaf x : Type u) :=
    DCAG.StalkTensor.commRingStalkRingSheaf X.sheaf x
  let : IsLocalRing (stalkRing X.sheaf x : Type u) :=
    (ringCatStalkRingEquiv (X := X) x).symm.isLocalRing
  obtain ⟨n, ⟨e⟩⟩ := (Dualizing.isInvertible_iff_exists_iso_single
    (B := (stalkRing X.sheaf x : Type u)) ((derivedStalk X.sheaf x).obj K)).mp
      (DCAG.SheafOfModules.DerivedTensorStalk.isInvertible_derivedStalk X.sheaf x K hK)
  refine (Dualizing.isInvertible_iff_exists_iso_single
    (B := ToType (X.presheaf.stalk x)) ((derivedStalkFunctor x).obj K)).mpr ⟨n, ⟨?_⟩⟩
  exact (derivedStalkFunctorIsoRestrictScalars x).app K ≪≫
    (ModuleCat.restrictScalars
      (ringCatStalkRingEquiv (X := X) x).symm.toRingHom).mapDerivedCategory.mapIso e ≪≫
    ((ModuleCat.restrictScalars (ringCatStalkRingEquiv (X := X)
      x).symm.toRingHom).mapDerivedCategorySingleFunctor n).app _ ≪≫
        (DerivedCategory.singleFunctor _ n).mapIso
          (ModuleCat.restrictScalarsIsoOfEquiv (ringCatStalkRingEquiv (X := X) x).symm)

/-- **A locally Noetherian scheme with a dualizing complex that is invertible in `D(𝒪_X)` is
Gorenstein.** See also [Stacks, Tag 0BFQ (1)(a)]. -/
theorem isGorenstein_of_isInvertible_dualizingComplex [IsLocallyNoetherian X]
    (K : DerivedCategory X.Modules) (hK : IsDualizingComplex K)
    (hinv : letI := Scheme.Modules.derivedMonoidal X
      CategoryTheory.MonoidalCategory.IsInvertible K) :
    AlgebraicGeometry.IsGorenstein X where
  isGorensteinLocalRing x :=
    (isGorensteinLocalRing_stalk_iff_isInvertible_derivedStalk K hK x).mpr
      (isInvertible_derivedStalkFunctor_of_isInvertible x K hinv)

end DCAG.Duality

end
