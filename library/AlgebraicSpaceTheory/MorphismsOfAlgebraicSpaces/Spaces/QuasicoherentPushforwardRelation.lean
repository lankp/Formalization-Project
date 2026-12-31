/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasicoherentPushforwardRelation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Descent.AffineHomFpqcLocal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SeparationAxioms
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.MapDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasicoherentPushforwardReduction
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedTfae
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction

/-!
# The relation of a quasi-compact chart

Let `f : X ⟶ Y` be a quasi-separated morphism of algebraic spaces and `U ⟶ X` a morphism from a
quasi-compact algebraic space such that `U ⟶ Y` is quasi-compact. The fibre product `U ×_X U` is
quasi-compact.

## References

* [Stacks Project, Tag 03M9](https://stacks.math.columbia.edu/tag/03M9)
* [Stacks Project, Tag 03KQ](https://stacks.math.columbia.edu/tag/03KQ)
* [Stacks Project, Tag 03KN](https://stacks.math.columbia.edu/tag/03KN)
* [Stacks Project, Tag 03KK](https://stacks.math.columbia.edu/tag/03KK)
* [Stacks Project, Tag 03HE](https://stacks.math.columbia.edu/tag/03HE)
* [Stacks Project, Tag 03HG](https://stacks.math.columbia.edu/tag/03HG)
* [Stacks Project, Tag 03HL](https://stacks.math.columbia.edu/tag/03HL)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

variable {X Y U : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- Let `f : X ⟶ Y` be quasi-separated, `U` a quasi-compact algebraic space and `U ⟶ X` a morphism
such that `U ⟶ Y` is quasi-compact. The fibre product `U ×_X U` is quasi-compact. -/
theorem isQuasiCompactSpace_selfPullback (τ : U ⟶ X) (f : X ⟶ Y)
    (hU : IsAlgebraicSpace B S hS U) (hY : IsAlgebraicSpace B S hS Y)
    (hUqc : IsQuasiCompactSpace B S hS U) (hfqs : IsQuasiSeparated B S hS f)
    (haqc : IsQuasiCompact B S hS (τ ≫ f)) :
    IsQuasiCompactSpace B S hS (pullback τ τ) :=
  (isQuasiCompact_mapDesc B S hS τ τ f hfqs _
    (isAlgebraicSpace_pullback B S hS (τ ≫ f) (τ ≫ f) hU hU hY)
    (haqc U hU hUqc (τ ≫ f)) (𝟙 _)).of_iso B S hS
      (IsPullback.of_id_snd (f := pullback.mapDesc τ τ f)).isoPullback.symm

end AlgebraicGeometry.Space

end
