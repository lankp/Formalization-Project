/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/QuasicoherentDerivedPullbackOpenImmersion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.Composition
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.RestrictionToComplement
public import Preliminaries.DerivedCategories.DerivedCategory.SingleDegree
public import Preliminaries.SheavesOfModules.Sheaves.ClosedImmersion.SupportedSectionsOnClosed
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.AbelianPushforwardExact
public import Preliminaries.SheavesOnSpaces.Topologies.InverseImageRingedSpace
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Modules.SpecFieldDerivedPullback
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.OpenImmersionRestriction
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.ClosedSubsetPullbackRightExact
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme

/-!
# Derived pullback along an open immersion and quasi-coherence

## Main results

* `AlgebraicGeometry.isQuasicoherent_homology_derivedPullback_of_isOpenImmersion`: `Lf^*` preserves
  complexes with quasi-coherent cohomology for an open immersion `f`; the case of an open immersion
  of [Stacks, Tag 08DW] (1).

## References

* [Stacks Project, Tag 08DW](https://stacks.math.columbia.edu/tag/08DW)
* [Stacks Project, Tag 01BG](https://stacks.math.columbia.edu/tag/01BG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)

attribute [local instance 10000] HasDerivedCategory.standard

universe u

namespace AlgebraicGeometry

/-- For an open immersion `f`, if the cohomology sheaves of `E` are quasi-coherent, then so are
those of `Lf^* E`. -/
theorem isQuasicoherent_homology_derivedPullback_of_isOpenImmersion {X Y : Scheme.{u}}
    (f : X ⟶ Y) [IsOpenImmersion f]
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing Y.toRingedSpace)))
    (hE : ∀ n : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (structureSheafRing Y.toRingedSpace)) n).obj E).IsQuasicoherent)
    (i : ℤ) :
    ((DerivedCategory.homologyFunctor (SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
      i).obj ((derivedPullback f.toLRSHom.toShHom).obj E)).IsQuasicoherent := by
  have : SheafedSpace.IsOpenImmersion f.toLRSHom.toShHom :=
    inferInstanceAs (LocallyRingedSpace.IsOpenImmersion f.toLRSHom)
  have : PreservesFiniteLimits (modulePullback f.toLRSHom.toShHom) :=
    (modulePullback f.toLRSHom.toShHom).preservesFiniteLimits_of_preservesHomology
  have : PreservesFiniteColimits (modulePullback f.toLRSHom.toShHom) :=
    preservesFiniteColimits_modulePullback _
  have hq : ((Scheme.Modules.pullback f).obj
      ((DerivedCategory.homologyFunctor (SheafOfModules.{u} (structureSheafRing Y.toRingedSpace))
        i).obj E)).IsQuasicoherent :=
    DCAG.Modules.isQuasicoherent_pullback f _ (hE i)
  exact (SheafOfModules.isQuasicoherent (structureSheafRing X.toRingedSpace)).prop_of_iso
    (derivedHomologyMapIso (modulePullback f.toLRSHom.toShHom) E i ≪≫
      (DerivedCategory.homologyFunctor _ i).mapIso
        ((SpecField.derivedPullbackMapDerivedIso f.toLRSHom.toShHom).app E).symm) hq

end AlgebraicGeometry
