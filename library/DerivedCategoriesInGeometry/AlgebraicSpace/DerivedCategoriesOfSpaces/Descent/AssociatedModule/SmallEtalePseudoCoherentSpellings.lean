/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/SmallEtalePseudoCoherentSpellings.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.PseudoCoherent.PseudoCoherentObjects
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleEssSurjReduction
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleOpenCoverQuasicoherence
public import SchemeTheory.Descent.QuasiCoherentModulesAndAffines
import Preliminaries.Tags.StacksAttribute

/-!
# Pseudo-coherence on the small étale ringed site of a scheme

The sheaf of rings `DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B X hX).O` of
the small étale ringed site of a scheme `X` is `AlgebraicGeometry.SmallEtale.structureSheaf`, and
a model of the derived category of modules over the latter gives one over the former. This makes
the pseudo-coherence predicate `AlgebraicGeometry.RingedSite.IsPseudoCoherentFrom` of
[Stacks, Tag 08FT] available on the small étale ringed site, as [Stacks, Tag 08HE] uses it.

## Main results

* `AlgebraicGeometry.SmallEtale.smallEtaleRingedSite_ringSheaf`: the sheaf of rings of the small
  étale ringed site is `AlgebraicGeometry.SmallEtale.structureSheaf`.
* `AlgebraicGeometry.SmallEtale.hasDerivedCategory_smallEtaleRingedSite`: a model of the derived
  category of modules over the sheaf of rings of the small étale ringed site, from one over
  `AlgebraicGeometry.SmallEtale.structureSheaf`.

## References

* [Stacks Project, Tag 08FT](https://stacks.math.columbia.edu/tag/08FT)
* [Stacks Project, Tag 08HE](https://stacks.math.columbia.edu/tag/08HE)
* [Stacks Project, Tag 08H7](https://stacks.math.columbia.edu/tag/08H7)
* [Stacks Project, Tag 08H8](https://stacks.math.columbia.edu/tag/08H8)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u d

namespace AlgebraicGeometry

namespace SmallEtale

variable (B : BigEtaleSite.{u}) (X : Scheme.{u}) (hX : B.Contains X)

variable [HasDerivedCategory.{d} (SheafOfModules.{u} (structureSheaf B X hX))]

/-- A model of the derived category of modules over the sheaf of rings of the small étale ringed
site of `X`, obtained from a model over `AlgebraicGeometry.SmallEtale.structureSheaf`. -/
public instance hasDerivedCategory_smallEtaleRingedSite :
    HasDerivedCategory.{d}
      (SheafOfModules.{u}
        (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B X hX).O)) :=
  inferInstanceAs (HasDerivedCategory.{d} (SheafOfModules.{u} (structureSheaf B X hX)))

end SmallEtale

end AlgebraicGeometry

end
