/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/WeaklyAssociatedVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Grp.Zero
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleLocalRingNoetherian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalk
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.GeometricPoints
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.Defs

/-!
# Vanishing and weakly associated points on an algebraic space

Let `X` be an algebraic space over `S` and `F` an `𝒪_X`-module. If `F` is the zero module then
it has no weakly associated points: every section of `F` vanishes, hence every geometric stalk
of the abelian sheaf underlying `F` is zero, so the support of that sheaf is empty, and the
weakly associated points lie in the support.

## Implementation notes

The statement is proved for an arbitrary `𝒪_X`-module rather than only for a quasi-coherent
one, since quasi-coherence plays no role in this direction. The converse — that an
`𝒪_X`-module with no weakly associated points vanishes — is genuinely a statement about
quasi-coherent modules and is not proved here.

Emptiness of the geometric stalks uses that the small étale neighbourhoods of a geometric
point are cofiltered, by `AlgebraicGeometry.Space.isCofiltered_smallEtaleNeighborhood`: the
set-valued stalk is a quotient of the disjoint union of the sections over all neighbourhoods,
so two germs are compared on a common refinement.

## References

* [Stacks Project, Tag 0CU0](https://stacks.math.columbia.edu/tag/0CU0)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u m

namespace AlgebraicGeometry.Space

/-- The sections of a zero `𝒪_X`-module over any étale chart form a subsingleton. -/
theorem subsingleton_sections_of_isZero
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS) {F : Modules.{u, m} B S hS X.1 X.2} (hF : IsZero F)
    (U : (SmallEtale B S hS X.1)ᵒᵖ) : Subsingleton (F.val.obj U) :=
  AddCommGrpCat.subsingleton_of_isZero
    (Functor.map_isZero ((evaluation _ _).obj U)
      (Functor.map_isZero (PresheafOfModules.toPresheaf.{m} _)
        (Functor.map_isZero (SheafOfModules.forget _) hF)))

end AlgebraicGeometry.Space

end
