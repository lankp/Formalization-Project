/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveBundleSplitting/KernelLocallyFree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.CohomologyOfSchemes.ResolutionsAndBounds.IdealSheafResolution
public import Preliminaries.ModulesOnSites.Presheaf.WellPowered
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.FiniteFreeRepresentation
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.LocalApproximation
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.VanishingCohomology
public import Preliminaries.CohomologyOfSheaves.PushforwardClosedImmersion
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import Preliminaries.DerivedCategories.MappingConeDegreewiseIso
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Module
public import Preliminaries.SheavesOfModules.ExtensionByZero.Flat
public import Preliminaries.SheavesOfModules.FiniteLocallyFreeRank.ShortExact
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.PseudoCoherentTfae
public import SchemeTheory.MorphismsOfSchemes.PseudoCoherentFrom
public import Preliminaries.SheavesOfModules.ProjectiveBundleSplitting.KernelRank
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.Divisors.Transform.FittingKernel
public import SchemeTheory.Divisors.Transform.TwoTermResolution
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFreeDescent.FlatFinitePresentation
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteLocallyFreeBiprod
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The kernel of an epimorphism of finite locally free sheaves

## Main results

* `DCAG.ProjectiveBundleSplitting.isFiniteLocallyFree_kernel_of_epi`: the kernel of an epimorphism
  of finite locally free sheaves on a scheme is finite locally free.
* `DCAG.ProjectiveBundleSplitting.isFiniteLocallyFree_kernel_of_epi_isInvertible`: the case of an
  epimorphism onto an invertible sheaf.

## References

* [Stacks Project, Tag 0AYP](https://stacks.math.columbia.edu/tag/0AYP)
* [Stacks Project, Tag 05P2](https://stacks.math.columbia.edu/tag/05P2)
* [Stacks Project, Tag 01C6](https://stacks.math.columbia.edu/tag/01C6)
* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.ProjectiveBundleSplitting

attribute [local instance] HasDerivedCategory.standard

/-- The kernel of an epimorphism of finite locally free sheaves on a scheme is finite locally
free. -/
@[sga "6 I 1.3" "special case"]
theorem isFiniteLocallyFree_kernel_of_epi {P : Scheme.{u}} {M L : P.Modules}
    (q : M ⟶ L) (hq : Epi q)
    (hM : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} M)
    (hL : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} L) :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} (kernel q) := by
  have := hq
  have := hM
  have := hL
  have : M.IsFinitePresentation :=
    AlgebraicGeometry.SheafOfModules.isFinitePresentation_of_isFiniteLocallyFree M hM
  have : M.IsQuasicoherent :=
    DCAG.AlgebraicGeometry.CoherenceCriteria.isQuasicoherent_of_isFiniteLocallyFree M
  have hfp : (kernel q).IsFinitePresentation :=
    AlgebraicGeometry.isFinitePresentation_kernel_of_isFiniteLocallyFree q
  set S : ShortComplex P.Modules := ShortComplex.mk (kernel.ι q) q (kernel.condition q) with hS'
  have hS : S.ShortExact := { exact := ShortComplex.exact_kernel q }
  have h₃ : DCAG.Cohomology.TorAmplitude.HasTorAmplitude P.toRingedSpace
      ((DerivedCategory.singleFunctor P.Modules 0).obj S.X₃) (-1) 0 :=
    DCAG.Cohomology.TorAmplitude.HasTorAmplitude.mono.{u, u + 1}
      (AlgebraicGeometry.hasTorAmplitude_singleFunctor_of_isFiniteLocallyFree P S.X₃
        ‹_›)
      (show (-1 : ℤ) ≤ 0 by lia) (le_refl (0 : ℤ))
  exact AlgebraicGeometry.isFiniteLocallyFree_of_shortExact_hasTorAmplitude S hS
      hM h₃ hfp

/-- The kernel of an epimorphism from a finite locally free sheaf onto an invertible sheaf is finite
locally free. -/
theorem isFiniteLocallyFree_kernel_of_epi_isInvertible {P : Scheme.{u}} {M L : P.Modules}
    (q : M ⟶ L) (hq : Epi q)
    (hM : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} M)
    (hL : DCAG.SheafOfModules.IsInvertible P.presheaf P.ringCatSheaf.2 L) :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} (kernel q) :=
  have hL1 : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} L 1 :=
    isFiniteLocallyFreeOfRank_one_of_isInvertible L hL
  isFiniteLocallyFree_kernel_of_epi q hq hM hL1.isFiniteLocallyFree

end DCAG.ProjectiveBundleSplitting

end
