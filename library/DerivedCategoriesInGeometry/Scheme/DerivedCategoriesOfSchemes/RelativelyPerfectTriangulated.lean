/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/RelativelyPerfectTriangulated.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectObject
public import Preliminaries.CohomologyOfSheaves.AffineCrossing
public import SchemeTheory.MorphismsOfSchemes.PseudoCoherentFrom
public import Preliminaries.CohomologyOfSheaves.DerivedPushforwardRelative
public import Preliminaries.CohomologyOfSheaves.PseudoCoherentSummand
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.AffinePairLocality
public import Preliminaries.CohomologyOfSheaves.TriangleLemmas
public import Preliminaries.DerivedCategories.Quotient
public import Preliminaries.CohomologyOfSheaves.Restriction
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Representative
public import Preliminaries.CohomologyOfSheaves.PseudoCoherentTriangle
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.DirectSummands
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Objects perfect relative to a base scheme form a saturated triangulated subcategory

Let `f : X ⟶ S` be a morphism of schemes which is flat and locally of finite presentation. The
`S`-perfect objects of `D(𝒪_X)` (Stacks 0DI0) form a strictly full, saturated, triangulated
subcategory: the property is closed under isomorphisms, it contains the zero object and is closed
under shifts and extensions, and it passes to direct summands. This is Stacks 0DI3.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.isPerfectRelativeTo` is relative perfectness packaged as a
  property of the objects of `D(𝒪_X)`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.isClosedUnderIsomorphisms_isPerfectRelativeTo` and
  `AlgebraicGeometry.Scheme.Hom.isSaturated_isPerfectRelativeTo`: for an arbitrary
  family of certificates, the `S`-perfect objects form a strictly full saturated subcategory.
* `AlgebraicGeometry.Scheme.Hom.isTriangulated_isPseudoCoherentOfFiniteTorDimensionRelativeTo`
  together with its `isClosedUnderIsomorphisms_` companion (Stacks 0DI9, condition (B)): for `f`
  only locally of finite type, the objects of `D(𝒪_X)` pseudo-coherent relative to `S` and of
  locally finite Tor dimension in `D(f⁻¹𝒪_S)` form a strictly full triangulated subcategory. The
  `isSaturated_` companion adds that it is saturated.

## Implementation notes

Strict fullness is `CategoryTheory.ObjectProperty.IsClosedUnderIsomorphisms`, the
triangulated-subcategory condition is `CategoryTheory.ObjectProperty.IsTriangulated` and
saturation is `CategoryTheory.ObjectProperty.IsSaturated` (Stacks 05RB).

Pseudo-coherence contributes through its own providers: it is preserved by isomorphisms, it holds
for a zero object, it satisfies two-out-of-three in a distinguished triangle (Stacks 08CD) and it
passes to direct summands (Stacks 08CE).

Finite Tor dimension contributes through Stacks 08CK for summands — proved here for a retract, so
that no additivity of the restriction functors is needed — and through the long exact cohomology
sequence for a distinguished triangle, which is Stacks 08CJ. The latter uses that each
`- ⊗^{L} ℱ[0]` is exact, a property that
`AlgebraicGeometry.RingedSpace.CertifiedDerivedSheafTensoring` does not record, so the statements
that use it are stated for families with shift-compatible exact operations, exactly as in
`Preliminaries.MoreOnAlgebra.RelativelyPerfect.Triangulated` for a ring map.

Closure under extensions needs one further property. Part (3) of Stacks 08CG is an existential
over open coverings, so combining two coverings requires passing to a common refinement, and a
certificate on an open subspace has no relation to the certificate on a smaller one. The
triangulated statement is therefore stated for families with the locality of finite Tor dimension,
`AlgebraicGeometry.RingedSpace.FiniteTorDimensionRestricts`; the derived tensor product of
Stacks 06YU has it, since it commutes with restriction to an open
(`StacksFrontier.AlgebraicGeometry.Perfect.RelativelyPerfectTriangulatedCanonical`). Strict fullness
and saturation hold for an arbitrary family of certificates.

## References

* [Stacks Project, Lemma 36.35.4 (Tag 0DI3)](https://stacks.math.columbia.edu/tag/0DI3)
* [Stacks Project, Lemma 20.47.4 (Tag 08CD)](https://stacks.math.columbia.edu/tag/08CD)
* [Stacks Project, Lemma 20.47.6 (Tag 08CE)](https://stacks.math.columbia.edu/tag/08CE)
* [Stacks Project, Lemma 20.48.6 (Tag 08CJ)](https://stacks.math.columbia.edu/tag/08CJ)
* [Stacks Project, Lemma 20.48.8 (Tag 08CK)](https://stacks.math.columbia.edu/tag/08CK)
* [Stacks Project, Definition 13.6.1 (Tag 05RB)](https://stacks.math.columbia.edu/tag/05RB)
* [Stacks Project, Remark 36.35.5 (Tag 0DI9)](https://stacks.math.columbia.edu/tag/0DI9)
* [Stacks Project, Lemma 36.61.6 (Tag 09UL)](https://stacks.math.columbia.edu/tag/09UL)
* [Stacks Project, Lemma 36.61.9 (Tag 09UN)](https://stacks.math.columbia.edu/tag/09UN)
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

/-- Tor amplitude only depends on the isomorphism class of the object. -/
private theorem hasTorAmplitudeIn_of_iso {E E' : DerivedCategory (OXMod.{u, u} X)} (e : E ≅ E')
    {a b : ℤ} (h : D.HasTorAmplitudeIn E a b) : D.HasTorAmplitudeIn E' a b := fun F i hi =>
  (h F i hi).of_iso ((DerivedCategory.homologyFunctor (OXMod.{u, u} X) i).mapIso
    ((D.derivedTensor.mapIso e).app
      ((DerivedCategory.singleFunctor (OXMod.{u, u} X) 0).obj F))).symm

/-- Finite Tor dimension only depends on the isomorphism class of the object. -/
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

/-- Locally finite Tor dimension only depends on the isomorphism class of the object: the covering
witnessing it for one object witnesses it for any object isomorphic to it. -/
private theorem locallyHasFiniteTorDimension_of_iso {E E' : DerivedCategory (OXMod.{u, u} X)}
    (e : E ≅ E') (h : LocallyHasFiniteTorDimension X D E) :
    LocallyHasFiniteTorDimension X D E' := by
  obtain ⟨I, U, hU, hI⟩ := h
  exact ⟨I, U, hU, fun i => hasFiniteTorDimension_of_iso (D (U i))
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

/-- **Stacks 0DI3.** The objects of `D(𝒪_X)` that are perfect relative to `S` (Stacks 0DI0),
viewed as a property of the objects of `D(𝒪_X)`. The packaging is what lets the closure
properties of Stacks 0DI3 be stated as conditions on a subcategory. -/
public def isPerfectRelativeTo :
    ObjectProperty (DerivedCategory (OXMod.{u, u} X.toRingedSpace)) :=
  fun E => f.IsPerfectRelativeTo D E

/-- For a flat, locally finitely presented morphism `f : X ⟶ S` of schemes and an arbitrary
family of Stacks 08CG certificates, the `S`-perfect objects of `D(𝒪_X)` form a *strictly full*
subcategory: relative perfectness is invariant under isomorphism in `D(𝒪_X)`. -/
public theorem isClosedUnderIsomorphisms_isPerfectRelativeTo :
    (isPerfectRelativeTo f D).IsClosedUnderIsomorphisms :=
  ⟨fun e h => ⟨h.1.of_iso e,
    locallyHasFiniteTorDimension_of_iso _ D ((derivedScalarRestriction f).mapIso e) h.2⟩⟩

end AlgebraicGeometry.Scheme.Hom

end
