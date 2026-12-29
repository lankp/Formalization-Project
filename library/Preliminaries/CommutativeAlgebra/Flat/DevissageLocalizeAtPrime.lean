/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/DevissageLocalizeAtPrime.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.RingHom.Finite
public import Mathlib.RingTheory.RingHom.FinitePresentation
public import Mathlib.RingTheory.RingHom.Smooth
public import SchemeTheory.MoreOnFlatness.Flat.EtaleNeighborhoodProjectiveSections
public import SchemeTheory.MoreOnFlatness.Smooth.GeometricallyIrreducibleFibres
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Localizing the base of a complete dévissage at the prime it sits over

Let `B` be an algebra over `R`, let `P` be a submonoid of `R` (typically `r.primeCompl` for a
prime `r`), and let `R'` and `B'` be localizations of `R` at `P` and of `B` at the image of `P`,
with the two scalar towers relating them. Then `B'` is the base change `R' ⊗[R] B`, and
smoothness, finiteness, finite presentation and geometric irreducibility of the fibres pass from
`B/R` to `B'/R'`. For smooth `B` with geometrically irreducible fibres, `B'` is projective over
`R'` and the maximal ideal of `R'` extends to a prime of `B'`. These statements are specialized to
the lower algebras of a complete dévissage.

## Main results

* `Module.faithfullyFlat_of_geometricallyIrreducible` and
  `Ideal.comap_map_of_geometricallyIrreducible`: a flat algebra with geometrically irreducible
  fibres is faithfully flat, and therefore `rB` contracts to `r`.

## References

* [Stacks Project, Tag 05HX](https://stacks.math.columbia.edu/tag/05HX)
* [Stacks Project, Tag 05IB](https://stacks.math.columbia.edu/tag/05IB)
* [Stacks Project, Tag 05FT](https://stacks.math.columbia.edu/tag/05FT)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CommRingCat

universe u v w

/-- **A flat algebra with geometrically irreducible fibres is faithfully flat.** -/
public theorem Module.faithfullyFlat_of_geometricallyIrreducible (R B : Type u) [CommRing R]
    [CommRing B] [Algebra R B] [Module.Flat R B]
    [GeometricallyIrreducible (Spec.map (ofHom (algebraMap R B)))] :
    Module.FaithfullyFlat R B :=
  have hs : Surjective (Spec.map (ofHom (algebraMap R B))) := inferInstance
  Module.FaithfullyFlat.of_comap_surjective hs.1

/-- **The generic point of the fibre over `r` lies over `r`.** For a flat algebra with
geometrically irreducible fibres the ideal `rB` contracts to `r`. -/
@[ega "0 22.4.8" "special case"]
public theorem Ideal.comap_map_of_geometricallyIrreducible (R B : Type u) [CommRing R]
    [CommRing B] [Algebra R B] [Module.Flat R B]
    [GeometricallyIrreducible (Spec.map (ofHom (algebraMap R B)))] (r : Ideal R) :
    (Ideal.map (algebraMap R B) r).comap (algebraMap R B) = r :=
  have := Module.faithfullyFlat_of_geometricallyIrreducible R B
  Ideal.comap_map_eq_self_of_faithfullyFlat r

end
