/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/EtaleLocal/FiniteType.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import SchemeTheory.Descent.EtaleLocal.Criterion
public import SchemeTheory.Descent.EtaleLocal.ZariskiToEtale
public import SchemeTheory.Descent.SurjectiveEtaleDescent

/-!
# Local finite type is étale local on source and target

## Main results

* `AlgebraicGeometry.isEtaleLocalOnSourceAndTarget_locallyOfFiniteType`: this statement.

## References

* [Stacks Project, Tag 02KL](https://stacks.math.columbia.edu/tag/02KL)
* [Stacks Project, Tag 04R3](https://stacks.math.columbia.edu/tag/04R3)
-/

@[expose] public section

namespace AlgebraicGeometry

open CategoryTheory CategoryTheory.Limits

universe u

/-- Being locally of finite type is preserved by postcomposition with open immersions. See also
[EGA, I 6.6.6], [EGA, IV 1.3.4]. -/
instance respectsRight_isOpenImmersion_locallyOfFiniteType :
    MorphismProperty.RespectsRight (@LocallyOfFiniteType.{u} : MorphismProperty Scheme.{u})
      (@IsOpenImmersion : MorphismProperty Scheme.{u}) where
  postcomp g hg f hf := by
    have : IsOpenImmersion g := hg
    have : LocallyOfFiniteType f := hf
    infer_instance

/-- Being locally of finite type is étale local on the source. -/
instance isLocalAtSource_etalePrecoverage_locallyOfFiniteType :
    MorphismProperty.IsLocalAtSource
      (@LocallyOfFiniteType.{u} : MorphismProperty Scheme.{u})
      Scheme.etalePrecoverage :=
  have _ : IsZariskiLocalAtSource (@LocallyOfFiniteType.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @LocallyOfFiniteType.{u})
  isLocalAtSource_etalePrecoverage_of_zariski_of_descent _
    (fun g f hg hf ↦ have : Etale g := hg; have : LocallyOfFiniteType f := hf; inferInstance)
    locallyOfFiniteType_of_comp_surjective_etale

/-- Being locally of finite type is étale local on the target. -/
instance isLocalAtTarget_etalePrecoverage_locallyOfFiniteType :
    MorphismProperty.IsLocalAtTarget
      (@LocallyOfFiniteType.{u} : MorphismProperty Scheme.{u})
      Scheme.etalePrecoverage :=
  have _ : IsZariskiLocalAtTarget (@LocallyOfFiniteType.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget (P := @LocallyOfFiniteType.{u})
  isLocalAtTarget_etalePrecoverage_of_zariski_of_descent _
    (fun f g hf hg ↦ have : Etale g := hg; have : LocallyOfFiniteType f := hf; inferInstance)
    locallyOfFiniteType_of_comp_surjective_etale

/-- Being locally of finite type is étale local on source and target. See [Stacks, Tag 04R3 (3)]. -/
theorem isEtaleLocalOnSourceAndTarget_locallyOfFiniteType :
    IsEtaleLocalOnSourceAndTarget (@LocallyOfFiniteType.{u} : MorphismProperty Scheme.{u}) :=
  isEtaleLocalOnSourceAndTarget_of_isLocalAtSource_isLocalAtTarget _

end AlgebraicGeometry
