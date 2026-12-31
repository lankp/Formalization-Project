/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FiniteTypeQuasicoherentSubobjectsQcqs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; revised, and without the
declarations that this library does not need.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ChartSubmodules
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteTypeQuasicoherentExtension
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteTypeQuasicoherentSubobjects
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.FpqcCoveringBaseChange
public import Preliminaries.Categories.Functor.NatIsoMonoEpi
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.FiniteType
public import Preliminaries.CohomologyOfSheaves.PushforwardClosedImmersion
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLifting
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.Truncation
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import Preliminaries.DerivedCategories.StrictlyPerfectApproximation
public import Preliminaries.ModulesOnSites.Sheaf.SliceRestrictionFinite
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorCoherence
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.PseudoCoherentTfae
public import SchemeTheory.MorphismsOfSchemes.PseudoCoherentFrom

/-!
# Chart submodules as subobjects

Let `F` be a quasi-coherent module on an algebraic space `X`.  A chart submodule of `F` over the
identity of `X` is a quasi-coherent subobject of finite type.  With the extension property of `F`,
it follows that `F` is the colimit of its quasi-coherent submodules of finite type.

## Main results

* `AlgebraicGeometry.Space.ChartSubmodule.finiteTypeQuasicoherentSubobjectProperty_mk`

## References

* [Stacks Project, Tag 0829](https://stacks.math.columbia.edu/tag/0829)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hX : IsAlgebraicSpace B S hS X}
    {F : Modules.{u, u} B S hS X hX}

/-- The submodule of `F` given by a chart submodule over the identity of `X` is a quasi-coherent
subobject of finite type. -/
theorem ChartSubmodule.finiteTypeQuasicoherentSubobjectProperty_mk
    (hF : IsCartesianOnAffineCharts F) (D : ChartSubmodule F (𝟙 X)) :
    finiteTypeQuasicoherentSubobjectProperty B S hS X hX F (Subobject.mk (D.toSubmodule F).ι) := by
  let e := Subobject.underlyingIso (D.toSubmodule F).ι
  exact ⟨SheafOfModules.IsQuasicoherentOnSite.of_iso e.symm
    ((isQuasicoherentOnSite_iff_isCartesianOnAffineCharts B S hS X hX _).2
      (D.isCartesianOnAffineCharts_toSubmodule hF)),
    (DCAG.SheafOfModules.isFiniteType_of_isFiniteTypeOnSite _
      (D.isFiniteTypeOnSite_toSubmodule hF)).of_iso e.symm⟩

end AlgebraicGeometry.Space

end
