/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/PerfectMorphism/Composition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MoreOnMorphisms.PerfectMorphism.AffineLocal
public import SchemeTheory.MoreOnMorphisms.PerfectMorphism.Flat

/-!
# Composition of perfect morphisms

## Main results

* `AlgebraicGeometry.perfect_comp`: a composition of perfect morphisms is perfect (Tag 0689).
* `AlgebraicGeometry.Perfect.isStableUnderComposition`: the same as a property of morphisms.
* `AlgebraicGeometry.Perfect.respectsLeft_etale` and
  `AlgebraicGeometry.Perfect.respectsRight_etale`: composition with étale morphisms.

## References

* [Stacks Project, Lemma 37.61.4 (Tag 0689)](https://stacks.math.columbia.edu/tag/0689)
-/

public section

open CategoryTheory

namespace AlgebraicGeometry

universe u

/-- Perfectness of morphisms of schemes is stable under composition. -/
public instance Perfect.isStableUnderComposition :
    MorphismProperty.IsStableUnderComposition (@Perfect.{u}) :=
  HasRingHomProperty.stableUnderComposition RingHom.Perfect.stableUnderComposition

/-- A composition of perfect morphisms of schemes is perfect. -/
@[stacks 0689, instance]
public theorem perfect_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [Perfect f] [Perfect g] : Perfect (f ≫ g) :=
  MorphismProperty.comp_mem _ f g ‹_› ‹_›

/-- Precomposing a perfect morphism of schemes with an étale morphism leaves it perfect, an étale
morphism being flat and locally of finite presentation and hence perfect. -/
public theorem Perfect.respectsLeft_etale :
    MorphismProperty.RespectsLeft (@Perfect.{u}) (@Etale.{u}) where
  precomp i hi f hf :=
    have : Etale i := hi
    have : Perfect f := hf
    inferInstance

/-- Postcomposing a perfect morphism of schemes with an étale morphism leaves it perfect, an étale
morphism being flat and locally of finite presentation and hence perfect. -/
public theorem Perfect.respectsRight_etale :
    MorphismProperty.RespectsRight (@Perfect.{u}) (@Etale.{u}) where
  postcomp i hi f hf :=
    have : Etale i := hi
    have : Perfect f := hf
    inferInstance

end AlgebraicGeometry
