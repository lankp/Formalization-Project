/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/RelativelyPerfectTriangulated.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; docstrings.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.AffinePairLocality
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectObject
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomBaseChange.Conservative
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.StrictlyPerfectIsKFlat
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.Defs
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.DirectSummands
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Representatives
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Triangle
public import Preliminaries.CohomologyOfSheaves.PushforwardClosedImmersion
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.RestrictModules
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.RestrictionToComplement
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.Triangles
public import Preliminaries.CohomologyOnSites.KFlat.BoundedAboveFlatComplexes
public import Preliminaries.DerivedCategories.HomotopyCategory.DegreewiseSplit
public import Preliminaries.HomologicalAlgebra.Abelian.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Isomorphism invariance of relative perfectness

Let `f : X ⟶ S` be a morphism of schemes, flat and locally of finite presentation.  The `S`-perfect
objects ([Stacks, Tag 0DI0]) form a strictly full subcategory of `D(𝒪_X)`.  See also
[Stacks, Tag 0DI3].

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.isPerfectRelativeTo`: relative perfectness as a property of the
  objects of `D(𝒪_X)`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.isClosedUnderIsomorphisms_isPerfectRelativeTo`: this property is
  invariant under isomorphism.

## References

* [Stacks Project, Tag 0DI0](https://stacks.math.columbia.edu/tag/0DI0)
* [Stacks Project, Tag 0DI3](https://stacks.math.columbia.edu/tag/0DI3)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TopologicalSpace
  StrictlyPerfect ZeroObject

universe d d' u

namespace AlgebraicGeometry.RingedSpace

/-! ### Tor amplitude at a single certificate -/

namespace CertifiedDerivedSheafTensoring

section OneSpace

variable {X : RingedSpace.{u, u}} [HasDerivedCategory.{d} (OXMod.{u, u} X)]
  (D : CertifiedDerivedSheafTensoring.{d, u} X)

/-- Tor amplitude is invariant under isomorphism. -/
private theorem hasTorAmplitudeIn_of_iso {E E' : DerivedCategory (OXMod.{u, u} X)} (e : E ≅ E')
    {a b : ℤ} (h : D.HasTorAmplitudeIn E a b) : D.HasTorAmplitudeIn E' a b := fun F i hi ↦
  (h F i hi).of_iso ((DerivedCategory.homologyFunctor (OXMod.{u, u} X) i).mapIso
    ((D.derivedTensor.mapIso e).app
      ((DerivedCategory.singleFunctor (OXMod.{u, u} X) 0).obj F))).symm

/-- Finiteness of the Tor dimension is invariant under isomorphism. -/
private theorem hasFiniteTorDimension_of_iso {E E' : DerivedCategory (OXMod.{u, u} X)}
    (e : E ≅ E') (h : D.HasFiniteTorDimension E) : D.HasFiniteTorDimension E' := by
  obtain ⟨a, b, h⟩ := h
  exact ⟨a, b, hasTorAmplitudeIn_of_iso D e h⟩

end OneSpace

end CertifiedDerivedSheafTensoring

/-! ### Locally finite Tor dimension -/

section Local

open CertifiedDerivedSheafTensoring

variable (X : RingedSpace.{u, u}) [HasDerivedCategory.{d} (OXMod.{u, u} X)]
  [∀ U : Opens X.carrier,
    HasDerivedCategory.{d'} (OXMod.{u, u} (X.restrict U.isOpenEmbedding))]
  (D : ∀ U : Opens X.carrier,
    CertifiedDerivedSheafTensoring.{d', u} (X.restrict U.isOpenEmbedding))

/-- Local finiteness of the Tor dimension is invariant under isomorphism. -/
private theorem locallyHasFiniteTorDimension_of_iso {E E' : DerivedCategory (OXMod.{u, u} X)}
    (e : E ≅ E') (h : LocallyHasFiniteTorDimension X D E) :
    LocallyHasFiniteTorDimension X D E' := by
  obtain ⟨I, U, hU, hI⟩ := h
  exact ⟨I, U, hU, fun i ↦ hasFiniteTorDimension_of_iso (D (U i))
    ((derivedRestrictModules X (U i)).mapIso e) (hI i)⟩

end Local

end AlgebraicGeometry.RingedSpace

/-! ### The subcategory of objects perfect relative to the base -/

namespace AlgebraicGeometry.Scheme.Hom

open CategoryTheory.ObjectProperty AlgebraicGeometry.RingedSpace
  AlgebraicGeometry.RingedSpace.CertifiedDerivedSheafTensoring

variable {X S : Scheme.{u}} (f : X ⟶ S)
  [HasDerivedCategory.{d} (OXMod.{u, u} X.toRingedSpace)]
  [HasDerivedCategory.{d'} (OXMod.{u, u} (RingedSpace.inverseImage S.toRingedSpace f.base))]
  [∀ U : TopologicalSpace.Opens
      (RingedSpace.inverseImage S.toRingedSpace f.base).carrier,
    HasDerivedCategory.{d'}
      (OXMod.{u, u} ((RingedSpace.inverseImage S.toRingedSpace f.base).restrict
        U.isOpenEmbedding))]
  [Flat f] [LocallyOfFinitePresentation f]
  (D : ∀ U : TopologicalSpace.Opens
      (RingedSpace.inverseImage S.toRingedSpace f.base).carrier,
    RingedSpace.CertifiedDerivedSheafTensoring.{d', u}
      ((RingedSpace.inverseImage S.toRingedSpace f.base).restrict U.isOpenEmbedding))

/-- **Relative perfectness as a property of objects** ([Stacks, Tag 0DI0]): the objects of `D(𝒪_X)`
that are perfect relative to `S`. -/
def isPerfectRelativeTo :
    ObjectProperty (DerivedCategory (OXMod.{u, u} X.toRingedSpace)) :=
  fun E ↦ f.IsPerfectRelativeTo D E

/-- The `S`-perfect objects form a strictly full subcategory of `D(𝒪_X)`.  See also
[Stacks, Tag 0DI3]. -/
theorem isClosedUnderIsomorphisms_isPerfectRelativeTo :
    (isPerfectRelativeTo f D).IsClosedUnderIsomorphisms :=
  ⟨fun e h ↦ ⟨h.1.of_iso e,
    locallyHasFiniteTorDimension_of_iso _ D ((derivedScalarRestriction f).mapIso e) h.2⟩⟩

end AlgebraicGeometry.Scheme.Hom

end
