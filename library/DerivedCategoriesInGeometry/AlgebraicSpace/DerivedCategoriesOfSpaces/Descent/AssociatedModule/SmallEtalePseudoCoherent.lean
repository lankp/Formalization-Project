/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/SmallEtalePseudoCoherentObligation.lean
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/SmallEtalePseudoCoherentSpellings.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs; two files joined.
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Descent.AssociatedModule.SmallEtaleDerivedPushforward
public import Preliminaries.CohomologyOnSites.PseudoCoherent.PseudoCoherentObjects

/-!
# Pseudo-coherence on the small étale site of a scheme

Let `ε` be the morphism from the small étale site of a scheme `S` to its small Zariski site.  This
file states, for an object `E` of `D(𝒪_S)`, that `E` is `m`-pseudo-coherent and that `ε^*E` is
`m`-pseudo-coherent.

## Main definitions

* `AlgebraicGeometry.SmallEtale.IsPseudoCoherentFromZariski`: `E` is `m`-pseudo-coherent
* `AlgebraicGeometry.SmallEtale.IsPseudoCoherentFromSmallEtale`: `ε^*E` is `m`-pseudo-coherent

## References

* [Stacks Project, Tag 08FT](https://stacks.math.columbia.edu/tag/08FT)
* [Stacks Project, Tag 08HE](https://stacks.math.columbia.edu/tag/08HE)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u d d'

namespace AlgebraicGeometry.SmallEtale

/-- A derived category of modules over `AlgebraicGeometry.SmallEtale.structureSheaf`, as one of
modules on the small étale ringed site of `X`. -/
public instance instHasDerivedCategorySmallEtaleRingedSite (B : BigEtaleSite.{u}) (X : Scheme.{u})
    (hX : B.Contains X) [HasDerivedCategory.{d} (SheafOfModules.{u} (structureSheaf B X hX))] :
    HasDerivedCategory.{d}
      (SheafOfModules.{u}
        (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B X hX).O)) :=
  inferInstanceAs (HasDerivedCategory.{d} (SheafOfModules.{u} (structureSheaf B X hX)))

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  [HasDerivedCategory.{d}
    (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf S.zariskiRingedSite.O))]
  [HasDerivedCategory.{d'} (SheafOfModules.{u} (structureSheaf B S hS))]
  (E : DerivedCategory
    (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf S.zariskiRingedSite.O)))
  (m : ℤ)

/-- The object `E` of `D(𝒪_S)` is `m`-pseudo-coherent on the small Zariski site of `S`. -/
public abbrev IsPseudoCoherentFromZariski : Prop :=
  S.zariskiRingedSite.IsPseudoCoherentFrom E m

/-- The pullback `ε^*E` of the object `E` of `D(𝒪_S)` is `m`-pseudo-coherent on the small étale site
of `S`. -/
public abbrev IsPseudoCoherentFromSmallEtale : Prop :=
  (smallEtaleRingedSite B S hS).IsPseudoCoherentFrom
    ((@Functor.mapDerivedCategory.{d, d'}
      (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf S.zariskiRingedSite.O))
      _ _ inferInstance (SheafOfModules.{u} (structureSheaf B S hS)) _ _ inferInstance
      (associatedModuleOfSheaf B S hS)
      (inferInstance : (associatedModuleOfSheaf B S hS).Additive)
      (inferInstance : PreservesFiniteLimits (associatedModuleOfSheaf B S hS))
      (inferInstance : PreservesFiniteColimits (associatedModuleOfSheaf B S hS))).obj E) m

end AlgebraicGeometry.SmallEtale
