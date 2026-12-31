/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/EtaleLocal/FlatLocalAtSource.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Smooth
public import Mathlib.CategoryTheory.ObjectProperty.SiteLocal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBaseChange
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import SchemeTheory.Descent.EtaleLocal.FromLocalAtSource
public import SchemeTheory.Descent.LocalOnSource.Fpqc

/-!
# Flat morphisms are étale local on the source and target

## Main results

* `AlgebraicGeometry.Flat.isLocalAtSource_etalePrecoverage`: being flat is local on the source for
  the étale topology.
* `AlgebraicGeometry.Flat.isEtaleLocalOnSourceAndTarget`: being flat is étale local on the source
  and target.
* `AlgebraicGeometry.Space.isFlat_isStableUnderBaseChange`: flat morphisms of algebraic spaces are
  stable under base change.

## References

* [Stacks Project, Tag 036K](https://stacks.math.columbia.edu/tag/036K)
* [Stacks Project, Tag 03MO](https://stacks.math.columbia.edu/tag/03MO)
* [Stacks Project, Tag 04R3](https://stacks.math.columbia.edu/tag/04R3)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- Being flat is local on the source for the étale topology; for the fpqc topology this is
[Stacks, Tag 036K]. -/
instance Flat.isLocalAtSource_etalePrecoverage :
    MorphismProperty.IsLocalAtSource (@Flat : MorphismProperty Scheme.{u})
      Scheme.etalePrecoverage :=
  MorphismProperty.IsLocalAtSource.of_le
    (Scheme.etalePrecoverage_le_proetalePrecoverage.trans
      Scheme.proetalePrecoverage_le_fpqcPrecoverage)

/-- The composite of a flat morphism and an étale morphism is flat. -/
theorem Flat.respectsRight_etale :
    MorphismProperty.RespectsRight (@Flat : MorphismProperty Scheme.{u})
      (@Etale : MorphismProperty Scheme.{u}) where
  postcomp i (_ : Etale i) f (_ : Flat f) := (inferInstance : Flat (f ≫ i))

/-- **Stacks 04R3, flat morphisms.** Being a flat morphism of schemes is étale local on the source
and target. -/
@[stacks 04R3 "flat"]
theorem Flat.isEtaleLocalOnSourceAndTarget :
    IsEtaleLocalOnSourceAndTarget (@Flat : MorphismProperty Scheme.{u}) :=
  have := Flat.respectsRight_etale.{u}
  IsEtaleLocalOnSourceAndTarget.of_isLocalAtSource _

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Stacks 03MO.** Flat morphisms of algebraic spaces over `S` are stable under base change. -/
@[stacks 03MO]
theorem isFlat_isStableUnderBaseChange :
    MorphismProperty.IsStableUnderBaseChange
      (fun ⦃F G : AlgebraicSpaces B S hS⦄ (f : F ⟶ G) ↦ IsFlat B S hS f.hom) :=
  holdsOnEveryEtaleChart_isStableUnderBaseChange B S hS
    (@Flat.{u} : MorphismProperty Scheme.{u}) Flat.isEtaleLocalOnSourceAndTarget

end Space

end AlgebraicGeometry

end
