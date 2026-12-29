/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/FibreDimension/EtaleDiagonalComplement.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.Descent.Germs.EtaleQuasiFinite
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.EtaleUniversallyBounded
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.UniversallyBoundedBaseChange
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.AlgebraicGeometry.Cover.Open
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Mathlib.RingTheory.Localization.BaseChange
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.Field
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.QuasiFiniteUniversallyBounded
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.BaseChange
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.UniversallyBounded
public import SchemeTheory.MorphismsOfSchemes.Unramified.Diagonal

/-!
# The complement of the diagonal of an étale separated morphism, and its fibre degrees

Let `t : T' ⟶ T` be a separated morphism of schemes. Its diagonal
`pullback.diagonal t : T' ⟶ T' ×_T T'` is a closed immersion, so the complement of its image is an
open subscheme `AlgebraicGeometry.diagonalComplement` of `T' ×_T T'`. For `t` étale, the image of
the diagonal is also open, and if `n + 1` bounds the degrees of the fibres of `t`, then `n` bounds
the degrees of the fibres of the second projection restricted to the complement of the diagonal.
The degrees of the fibres of an étale morphism with quasi-compact source are bounded by a natural
number.

## Main results

* `AlgebraicGeometry.isClopen_range_diagonal`: the image of the diagonal of an étale separated
  morphism is open and closed.

## Implementation notes

The bound of `AlgebraicGeometry.boundsFiberDegrees_diagonalComplement` is written `n + 1` rather
than as a subtraction, so that no truncated subtraction appears.

## References

* [Stacks Project, Tag 02GE](https://stacks.math.columbia.edu/tag/02GE)
* [Stacks Project, Tag 03J5](https://stacks.math.columbia.edu/tag/03J5)
* [Stacks Project, Tag 03J7](https://stacks.math.columbia.edu/tag/03J7)
* [Stacks Project, Tag 03JA](https://stacks.math.columbia.edu/tag/03JA)
* [Stacks Project, Tag 03WU](https://stacks.math.columbia.edu/tag/03WU)
* [Stacks Project, Tag 03XW](https://stacks.math.columbia.edu/tag/03XW)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

variable {T' T : Scheme.{u}} (t : T' ⟶ T)

/-- The image of the diagonal of an étale separated morphism of schemes is open and closed. -/
public theorem isClopen_range_diagonal [Etale t] [IsSeparated t] :
    IsClopen (Set.range (pullback.diagonal t).base) :=
  ⟨(inferInstance : IsClosedImmersion (pullback.diagonal t)).isClosedEmbedding.isClosed_range,
    (inferInstance : IsOpenImmersion (pullback.diagonal t)).isOpen_range⟩

end AlgebraicGeometry

end
