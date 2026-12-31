/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/FibreDimension/EtaleDiagonalComplement.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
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
# The diagonal of a separated étale morphism

* `AlgebraicGeometry.isClopen_range_diagonal`: the image of the diagonal of a separated étale
  morphism is open and closed.

## References

* [Stacks Project, Tag 02GE](https://stacks.math.columbia.edu/tag/02GE)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

variable {T' T : Scheme.{u}} (t : T' ⟶ T)

/-- The image of the diagonal of a separated étale morphism is open and closed. -/
public theorem isClopen_range_diagonal [Etale t] [IsSeparated t] :
    IsClopen (Set.range (pullback.diagonal t).base) :=
  ⟨(inferInstance : IsClosedImmersion (pullback.diagonal t)).isClosedEmbedding.isClosed_range,
    (inferInstance : IsOpenImmersion (pullback.diagonal t)).isOpen_range⟩

end AlgebraicGeometry

end
