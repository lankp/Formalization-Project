/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/Normalization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Descent.AffineHomEffectiveDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.EtaleAtPoint
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IntegralFiniteEtaleLocal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeNormalization
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CodimensionZeroPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FactorThroughOpenSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSiteObject
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedClosedSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedFactorThroughClosedSubspace
public import Mathlib.AlgebraicGeometry.Birational.Composition
public import Preliminaries.CommutativeAlgebra.Tor.Balancing.Naturality
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Descent.LocalProperties.IrreducibleComponents
public import SchemeTheory.Descent.LocalProperties.Nagata
public import SchemeTheory.Divisors.GenericPointGluing.GenericPoints
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.EtaleLocalHom
public import SchemeTheory.FundamentalGroupsOfSchemes.Descent.EtaleLocal.Normal
public import SchemeTheory.MoreOnMorphisms.FppfLocalTarget
public import SchemeTheory.MoreOnMorphisms.NormalMorphism
public import SchemeTheory.MorphismsOfSchemes.AffineAmbientMinimalPrimes.Basic
public import SchemeTheory.MorphismsOfSchemes.AffinePushforwardStalk.Basic
public import SchemeTheory.MorphismsOfSchemes.NagataNormalization.Basic
public import SchemeTheory.MorphismsOfSchemes.Normalization.BirationalIsIso
public import SchemeTheory.MorphismsOfSchemes.Normalization.FlatCodimensionZero
public import SchemeTheory.MorphismsOfSchemes.Normalization.GenericPointResidueSpectrum
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral
public import SchemeTheory.PropertiesOfSchemes.AlgebraicGeometry.Properties.Noetherian
public import SchemeTheory.Varieties.Defs.Basic
public import SchemeTheory.Varieties.Varieties.FunctionFieldEquivalence.Basic

/-!
# Integral and finite morphisms on an étale chart

A morphism of algebraic spaces is integral if and only if its base change along some surjective
étale morphism from a scheme is.

## References

* [Stacks Project, Tag 03ZQ](https://stacks.math.columbia.edu/tag/03ZQ)
* [Stacks Project, Tag 0BB1](https://stacks.math.columbia.edu/tag/0BB1)
* [Stacks Project, Tag 0BB2](https://stacks.math.columbia.edu/tag/0BB2)
* [Stacks Project, Tag 0BB3](https://stacks.math.columbia.edu/tag/0BB3)
* [Stacks Project, Tag 0BB4](https://stacks.math.columbia.edu/tag/0BB4)
* [Stacks Project, Tag 0BB5](https://stacks.math.columbia.edu/tag/0BB5)
* [Stacks Project, Tag 0GMB](https://stacks.math.columbia.edu/tag/0GMB)
* [Stacks Project, Tag 0GMC](https://stacks.math.columbia.edu/tag/0GMC)
* [Stacks Project, Tag 0GMD](https://stacks.math.columbia.edu/tag/0GMD)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The property of a scheme that its quasi-compact open subsets have finitely many irreducible
components is étale local. -/
private instance finiteIrreducibleComponents_isLocal_etale :
    ObjectProperty.IsLocal
      (fun X : Scheme.{u} ↦
        ∀ V : X.Opens, IsCompact (V : Set X) → (irreducibleComponents V).Finite)
      Scheme.etalePrecoverage :=
  ObjectProperty.IsLocal.of_le Scheme.etalePrecoverage_le_fppfPrecoverage

/-! ### Integral and finite morphisms on an étale chart -/

/-- A morphism of algebraic spaces is integral if and only if its base change along some surjective
étale morphism from a scheme is. -/
@[stacks 03ZQ "integral: conditions (2) and (3)"]
theorem isIntegralHom_iff_etaleChart {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y)
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) :
    IsIntegralHom B S hS f ↔
      ∃ (V : BigFppfOver B S hS) (g : yoneda.obj V ⟶ Y),
        (MorphismProperty.inverseImage
          (@AlgebraicGeometry.Surjective.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS)).presheaf g ∧
        (MorphismProperty.inverseImage
          (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS)).presheaf g ∧
          IsIntegralHom B S hS (pullback.snd f g) :=
  have _hri : MorphismProperty.RespectsIso
      (@AlgebraicGeometry.IsIntegralHom.{u} : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  holdsOnAffineBaseChange_iff_exists_etaleChart B S hS isZariskiLocalAtTarget_isIntegralHom
    (fun p hp hZ ↦ isAffine_of_isIntegralHom p hp hZ)
    (isEffectiveDescentAlongSurjectiveEtale_isIntegralHom B S hS) hX hY f

end AlgebraicGeometry.Space

end
