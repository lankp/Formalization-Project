/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasicoherentCoherator.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentColimits
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentGrothendieck
public import SchemeTheory.Descent.BigSiteColimits.AffineEssentialSurjectivity
public import SchemeTheory.Descent.BigSiteColimits.AffineFamilyDatum
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasicoherentCartesianOnAffineCharts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoproductCartesian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentCokernelsUnconditional

/-!
# Colimits of quasi-coherent modules on an algebraic space

Quasi-coherence of `𝒪_F`-modules in the universe of the schemes is closed under direct sums and
under colimits of every shape (Stacks 03M1, parts (1) and (2)).

## Main results

* `AlgebraicGeometry.Space.isClosedUnderColimitsOfShape_discrete_quasicoherentSheaves`: direct sums.
* `AlgebraicGeometry.Space.isClosedUnderColimitsOfShape_quasicoherentSheaves_schemeUniverse`:
  colimits.

## References

* [Stacks Project, Tag 03M1](https://stacks.math.columbia.edu/tag/03M1)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 077V](https://stacks.math.columbia.edu/tag/077V)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u w w'

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-! ### Colimits of quasi-coherent modules at the universe of the schemes -/

/-- Quasi-coherence of `𝒪_F`-modules is closed under direct sums (Stacks 03M1, part (1)). -/
theorem isClosedUnderColimitsOfShape_discrete_quasicoherentSheaves (ι : Type w)
    [HasColimitsOfShape (Discrete ι) (Modules.{u, u} B S hS F hF)] :
    (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      ((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS F hF).O))).IsClosedUnderColimitsOfShape (Discrete ι) :=
  isClosedUnderColimitsOfShape_discrete_quasicoherent B S hS F hF ι

/-- Quasi-coherence of `𝒪_F`-modules is closed under colimits of every shape (Stacks 03M1, part
(2)). -/
theorem isClosedUnderColimitsOfShape_quasicoherentSheaves_schemeUniverse (K : Type w)
    [Category.{w'} K] [HasCoproducts.{max w w'} (Modules.{u, u} B S hS F hF)] :
    (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      ((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS F hF).O))).IsClosedUnderColimitsOfShape K :=
  SheafOfModules.isClosedUnderColimitsOfShape_isQuasicoherentOnSite_of_coproducts _ K
    (fun I ↦ isClosedUnderColimitsOfShape_discrete_quasicoherentSheaves B S hS F hF I)
    (isClosedUnderCokernels_quasicoherentSheaves B S hS F hF)

end AlgebraicGeometry.Space

end
