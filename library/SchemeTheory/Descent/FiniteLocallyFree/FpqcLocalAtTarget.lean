/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FiniteLocallyFree/FpqcLocalAtTarget.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Descent.LocalOnTarget.Integral
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.RankFpqcDescent

/-!
# Finite locally free morphisms are fpqc local on the base

## Main results

* `DCAG.Morphisms.isFiniteLocallyFree_isLocalAtTarget_fpqc`: being finite locally free is fpqc local
  on the base.
* `DCAG.Morphisms.isFiniteLocallyFreeOfRank_isLocalAtTarget_fpqc`: being finite locally free of
  degree `d` is fpqc local on the base.

## References

* [Stacks Project, Tag 02VO](https://stacks.math.columbia.edu/tag/02VO)
* [Stacks Project, Tag 02L5](https://stacks.math.columbia.edu/tag/02L5)
-/

@[expose] public section

open CategoryTheory MorphismProperty AlgebraicGeometry

universe u

namespace DCAG.Morphisms

/-- If two properties of morphisms are fpqc local on the base, then so is their conjunction. -/
private theorem isLocalAtTarget_inf_fpqc {P Q : MorphismProperty Scheme.{u}}
    (hP : MorphismProperty.IsLocalAtTarget P Scheme.fpqcPrecoverage)
    (hQ : MorphismProperty.IsLocalAtTarget Q Scheme.fpqcPrecoverage) :
    MorphismProperty.IsLocalAtTarget (P ⊓ Q) Scheme.fpqcPrecoverage :=
  @MorphismProperty.IsLocalAtTarget.inf _ _ Scheme.fpqcPrecoverage _ _ hP hQ

/-- Being finite locally free is fpqc local on the base. -/
@[stacks 02VO "finite locally free"]
instance isFiniteLocallyFree_isLocalAtTarget_fpqc :
    MorphismProperty.IsLocalAtTarget (@IsFiniteLocallyFree : MorphismProperty Scheme.{u})
      Scheme.fpqcPrecoverage := by
  have hprop : (@IsFiniteLocallyFree : MorphismProperty Scheme.{u}) =
      (@IsFinite ⊓ @Flat ⊓ @LocallyOfFinitePresentation : MorphismProperty Scheme.{u}) := by
    ext X S f
    rw [isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation]
    exact ⟨fun ⟨a, b, c⟩ ↦ ⟨⟨a, b⟩, c⟩, fun ⟨⟨a, b⟩, c⟩ ↦ ⟨a, b, c⟩⟩
  have hfin := AlgebraicGeometry.isFinite_isLocalAtTarget_fpqc.{u}
  have hflat := DCAG.Descent.flat_isLocalAtTarget_fpqc.{u}
  have hlfp := DCAG.Descent.locallyOfFinitePresentation_isLocalAtTarget_fpqc.{u}
  rw [hprop]
  exact isLocalAtTarget_inf_fpqc (isLocalAtTarget_inf_fpqc hfin hflat) hlfp

/-- Being finite locally free of degree `d` is fpqc local on the base. -/
@[stacks 02VO "finite locally free of fixed degree"]
instance isFiniteLocallyFreeOfRank_isLocalAtTarget_fpqc (d : ℕ) :
    MorphismProperty.IsLocalAtTarget (IsFiniteLocallyFreeOfRank.property.{u} d)
      Scheme.fpqcPrecoverage :=
  DCAG.Descent.isLocalAtTarget_fpqcPrecoverage _

end DCAG.Morphisms
