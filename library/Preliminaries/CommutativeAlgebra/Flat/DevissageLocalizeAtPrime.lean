/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/DevissageLocalizeAtPrime.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible

/-!
# The algebras of a complete dévissage after localization of the base

Let `B` be an `R`-algebra and let `R'` and `B'` be the localizations of `R` and `B` at a submonoid
of `R`. Smoothness, finiteness, finite presentation and geometric irreducibility of the fibres pass
from `B/R` to `B'/R'`. If `B` is smooth with geometrically irreducible fibres and `R'` is local,
then `B'` is projective over `R'` and the maximal ideal of `R'` extends to a prime of `B'`.

## Main results

* `Module.faithfullyFlat_of_geometricallyIrreducible`: a flat algebra with geometrically irreducible
  fibres is faithfully flat.
* `Ideal.comap_map_of_geometricallyIrreducible`: in such an algebra `rB` contracts to `r`.

## References

* [Stacks Project, Tag 05HX](https://stacks.math.columbia.edu/tag/05HX)
* [Stacks Project, Tag 05IB](https://stacks.math.columbia.edu/tag/05IB)
* [Stacks Project, Tag 05FT](https://stacks.math.columbia.edu/tag/05FT)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CommRingCat

universe u v w

/-- A flat algebra with geometrically irreducible fibres is faithfully flat. -/
theorem Module.faithfullyFlat_of_geometricallyIrreducible (R B : Type u) [CommRing R]
    [CommRing B] [Algebra R B] [Module.Flat R B]
    [GeometricallyIrreducible (Spec.map (ofHom (algebraMap R B)))] :
    Module.FaithfullyFlat R B :=
  have hs : Surjective (Spec.map (ofHom (algebraMap R B))) := inferInstance
  Module.FaithfullyFlat.of_comap_surjective hs.1

/-- For a flat algebra with geometrically irreducible fibres the ideal `rB` contracts to `r`. See
also [EGA, 0 22.4.8]. -/
theorem Ideal.comap_map_of_geometricallyIrreducible (R B : Type u) [CommRing R]
    [CommRing B] [Algebra R B] [Module.Flat R B]
    [GeometricallyIrreducible (Spec.map (ofHom (algebraMap R B)))] (r : Ideal R) :
    (Ideal.map (algebraMap R B) r).comap (algebraMap R B) = r :=
  have := Module.faithfullyFlat_of_geometricallyIrreducible R B
  Ideal.comap_map_eq_self_of_faithfullyFlat r
