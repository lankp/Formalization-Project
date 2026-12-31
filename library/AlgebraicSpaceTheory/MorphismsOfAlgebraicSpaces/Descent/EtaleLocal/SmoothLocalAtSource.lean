/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/EtaleLocal/SmoothLocalAtSource.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Descent.EtaleLocal.FromLocalAtSource
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Comp
public import SchemeTheory.MorphismsOfSchemes.Syntomic.OpenImmersion
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Smooth
public import SchemeTheory.Descent.Morphisms.EtaleSourceLocality
public import SchemeTheory.Descent.SmoothDescent

/-!
# Smooth morphisms are étale local on the source and target

## Main results

* `AlgebraicGeometry.Smooth.isLocalAtSource_etalePrecoverage`: being smooth is local on the source
  for the étale topology.
* `AlgebraicGeometry.Smooth.isEtaleLocalOnSourceAndTarget`: being smooth is étale local on the
  source and target.
* `AlgebraicGeometry.Space.isSmooth_isStableUnderBaseChange`: smooth morphisms of algebraic spaces
  are stable under base change.

## References

* [Stacks Project, Tag 036H](https://stacks.math.columbia.edu/tag/036H)
* [Stacks Project, Tag 03ZE](https://stacks.math.columbia.edu/tag/03ZE)
* [Stacks Project, Tag 04R3](https://stacks.math.columbia.edu/tag/04R3)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- Being smooth is local on the source for the étale topology ([Stacks, Tag 036H]).  See also
[SGA, 1 II 1.3]. -/
instance Smooth.isLocalAtSource_etalePrecoverage :
    MorphismProperty.IsLocalAtSource (@Smooth : MorphismProperty Scheme.{u})
      Scheme.etalePrecoverage :=
  have : MorphismProperty.RespectsLeft (@Smooth.{u} : MorphismProperty Scheme.{u})
      (@Etale.{u} : MorphismProperty Scheme.{u}) :=
    { precomp := fun i (_ : Etale i) f (_ : Smooth f) ↦ (inferInstance : Smooth (i ≫ f)) }
  have : IsZariskiLocalAtSource (@Smooth.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Smooth)
  have : IsZariskiLocalAtTarget (@Smooth.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget (P := @Smooth.{u}) (Q := RingHom.Smooth)
  isLocalAtSource_etale_of_affine_descent (@Smooth.{u})
    fun g f (_ : Surjective g) (_ : Etale g) (_ : Smooth (g ≫ f)) ↦
      DCAG.Smooth.smooth_of_comp_surjective_smooth g f

/-- **Stacks 04R3, smooth morphisms.** Being a smooth morphism of schemes is étale local on the
source and target. See also [SGA, 1 II 1.3]. -/
@[stacks 04R3 "smooth"]
theorem Smooth.isEtaleLocalOnSourceAndTarget :
    IsEtaleLocalOnSourceAndTarget (@Smooth : MorphismProperty Scheme.{u}) :=
  smooth_isEtaleLocalOnSourceAndTarget

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Stacks 03ZE.** Smooth morphisms of algebraic spaces over `S` are stable under base change. -/
@[stacks 03ZE, sga "1 II 1.3" "(ii)"]
theorem isSmooth_isStableUnderBaseChange :
    MorphismProperty.IsStableUnderBaseChange
      (fun ⦃F G : AlgebraicSpaces B S hS⦄ (f : F ⟶ G) ↦ IsSmooth B S hS f.hom) :=
  holdsOnEveryEtaleChart_isStableUnderBaseChange B S hS (@Smooth.{u})
    Smooth.isEtaleLocalOnSourceAndTarget

end Space

end AlgebraicGeometry

end
