/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FiniteTypeSubalgebraFiltered/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.AlgebraImageSurjective.Quasicoherent
public import SchemeTheory.PropertiesOfSchemes.FiniteTypeDominating.Basic
public import SchemeTheory.PropertiesOfSchemes.FiniteTypeSubalgebraJoin.Generated
public import SchemeTheory.PropertiesOfSchemes.SubalgebraGeneratedByModule.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Finite type subalgebras of a quasi-coherent algebra sheaf

Let `X` be a scheme and `A` a quasi-coherent sheaf of commutative `𝒪_X`-algebras. The finite
type quasi-coherent subalgebras of `A` form a filtered category, with no hypothesis on `X`.
When `X` is quasi-compact and quasi-separated, `A` is the colimit of these subalgebras, with the
canonical inclusions.

## Main results

All in the namespace `DCAG.AlgebraicGeometry.FiniteTypeSubalgebraFiltered`:

* `isFiltered_finiteTypeSubalgebra`: the finite type quasi-coherent subalgebras of `A` form a
  filtered category.

## Implementation notes

Filteredness is `DCAG.AlgebraicGeometry.FiniteTypeDominating.isFiltered`, fed with
`DCAG.AlgebraImageSurjective.imageIsQuasicoherent` (the image of a morphism of quasi-coherent
algebra sheaves is quasi-coherent) and `DCAG.AlgebraImageSurjective.imageIsLocallySurjective`
(the corestriction to the image is locally surjective).

## References

* [Stacks Project, Tag 05JT](https://stacks.math.columbia.edu/tag/05JT)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.RelativeSpec

universe u

namespace DCAG.AlgebraicGeometry.FiniteTypeSubalgebraFiltered

/-- The finite type quasi-coherent subalgebras of a quasi-coherent sheaf of commutative
`𝒪_X`-algebras form a filtered category. No hypothesis on `X` is needed.

An upper bound of two subalgebras is the image of the morphism to `A` out of the pushed-forward
structure sheaf of the fibre product of their relative spectra, and the category is nonempty
because it contains the image of the initial algebra sheaf `𝒪_X`. -/
@[stacks 05JT "directedness"]
theorem isFiltered_finiteTypeSubalgebra {X : Scheme.{u}} (A : AlgebraSheaf X)
    (hA : AlgebraSheaf.IsQuasicoherent A) :
    IsFiltered (FiniteTypeSubalgebras.FiniteTypeSubalgebra A) :=
  FiniteTypeDominating.isFiltered (DCAG.AlgebraImageSurjective.imageIsQuasicoherent X)
    (DCAG.AlgebraImageSurjective.imageIsLocallySurjective X) A hA

end DCAG.AlgebraicGeometry.FiniteTypeSubalgebraFiltered

end
