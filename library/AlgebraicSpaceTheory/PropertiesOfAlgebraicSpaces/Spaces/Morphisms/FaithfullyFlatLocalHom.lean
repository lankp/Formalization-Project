/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/FaithfullyFlatLocalHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ElementaryEtaleNeighborhood
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.EtaleLocalRingMap
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.LocalProperties.EtaleLocalList
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesFormallySmooth
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesPresentation
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import SchemeTheory.Descent.LocalProperties.CohenMacaulay
public import SchemeTheory.MoreOnMorphisms.FibreStalk
public import SchemeTheory.MoreOnMorphisms.Fibres
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic

/-!
# The étale local rings of a flat morphism of algebraic spaces

## Main results

* `RingHom.Flat.faithfullyFlat_of_isLocalHom`: a flat local homomorphism of local rings is
  faithfully flat.
* `AlgebraicGeometry.Space.faithfullyFlat_etaleLocalRingMap`: the maps of étale local rings of a
  flat morphism are faithfully flat.

## References

* [Stacks Project, Tag 00HR](https://stacks.math.columbia.edu/tag/00HR)
-/

public section

open CategoryTheory

universe u

namespace RingHom.Flat

/-- A flat local homomorphism of local rings is faithfully flat ([Stacks, Tag 00HR]). -/
@[stacks 00HR "for a ring homomorphism",
  ega "0 6.6.1" "(e) ⇒ (a), special case",
  ega "0 6.6.2" "partial, special case",
  sga "1 IV 2.2" "special case",
  sga "1 IV 2.6" "(i), special case"]
theorem faithfullyFlat_of_isLocalHom {R S : Type*} [CommRing R] [CommRing S] [IsLocalRing R]
    [IsLocalRing S] {f : R →+* S} (hf : f.Flat) [IsLocalHom f] : f.FaithfullyFlat := by
  let : Algebra R S := f.toAlgebra
  have : Module.Flat R S := hf
  have : IsLocalHom (algebraMap R S) := ‹IsLocalHom f›
  exact Module.FaithfullyFlat.of_flat_of_isLocalHom

end RingHom.Flat

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- For a flat morphism $f \colon F \to G$ of algebraic spaces and a geometric point $\bar x$ of
$F$, the map $\mathcal O_{G, f(\bar x)} \to \mathcal O_{F, \bar x}$ of étale local rings is
faithfully flat. -/
theorem faithfullyFlat_etaleLocalRingMap {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) (hG : IsAlgebraicSpace B S hS G) (f : F ⟶ G)
    (hf : IsFlat B S hS f) (x : GeometricPoint B S hS F) :
    (etaleLocalRingMap hF f x).FaithfullyFlat := by
  have : IsLocalRing (etaleLocalRing B S hS G (geometricPointMap f x)) :=
    isLocalRing_etaleLocalRing B S hS G hG (geometricPointMap f x)
  have : IsLocalRing (etaleLocalRing B S hS F x) := isLocalRing_etaleLocalRing B S hS F hF x
  have : IsLocalHom (etaleLocalRingMap hF f x) := isLocalHom_etaleLocalRingMap B S hS hF hG f x
  exact (flat_etaleLocalRingMap B S hS hF hG f hf x).faithfullyFlat_of_isLocalHom

end AlgebraicGeometry.Space
