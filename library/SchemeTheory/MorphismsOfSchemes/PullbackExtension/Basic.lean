/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PullbackExtension/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import Preliminaries.Categories.Functor.Bifunctor
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.LeftFactorTriangulated
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.RightFactorTriangulated
public import SchemeTheory.Descent.SectionUniverseLiftColimits
public import SchemeTheory.MorphismsOfSchemes.AmplePullback.Restriction
public import SchemeTheory.PropertiesOfSchemes.AmplePullback.TensorLargePowersReduction
public import SchemeTheory.PropertiesOfSchemes.SectionExtensionNoAmple.Basic
public import SchemeTheory.PropertiesOfSchemes.SectionExtensionNoAmple.Pullback

/-!
# Morphisms with a relatively ample module are quasi-separated

## Main results

* `DCAG.AmpleQuasiSeparated.quasiSeparated_of_isRelativelyAmple`: a morphism with a relatively ample
  invertible module is quasi-separated.
* `DCAG.AmpleQuasiSeparated.quasiSeparatedSpace_of_isRelativelyAmple`: if the target also has an
  ample invertible module, the source is quasi-separated.

## References

* [Stacks Project, Tag 01PY](https://stacks.math.columbia.edu/tag/01PY)
* [Stacks Project, Tag 01VH](https://stacks.math.columbia.edu/tag/01VH)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open RingedSpaceModuleAdjunction
open DCAG.Ample DCAG.AmpleTheory
open DCAG.SectionExtensionNoAmple
open DCAG.SectionExtension (resTop)
open DCAG.SectionTensorFormula (tensorSection)

universe u

namespace DCAG.AmpleQuasiSeparated

variable {X S : Scheme.{u}} (f : X ⟶ S) (L : X.Modules) (M : S.Modules)
  [IsInvertibleModule X L] [IsInvertibleModule S M]

section QuasiSeparated

attribute [local implicit_reducible] CategoryTheory.MorphismProperty
  AlgebraicGeometry.AffineTargetMorphismProperty

/-- A morphism with a relatively ample invertible module is quasi-separated. -/
theorem quasiSeparated_of_isRelativelyAmple (hL : DCAG.RelativeAmple.IsRelativelyAmple f L) :
    QuasiSeparated f := by
  refine HasAffineProperty.of_iSup_eq_top (P := @QuasiSeparated)
    (fun V : S.affineOpens ↦ V) (iSup_affineOpens_eq_top S) ?_
  intro V
  exact DCAG.AmplePullbackPart1.quasiSeparatedSpace_of_isAmple _
    (hL.isAmple_preimage f L V.1 V.2)

/-- The source of a morphism with a relatively ample invertible module is quasi-separated if the
target has an ample invertible module. -/
theorem quasiSeparatedSpace_of_isRelativelyAmple
    (hL : DCAG.RelativeAmple.IsRelativelyAmple f L) (hM : IsAmple S M) :
    QuasiSeparatedSpace X :=
  let : QuasiSeparatedSpace S := DCAG.AmplePullbackPart1.quasiSeparatedSpace_of_isAmple M hM
  let : QuasiSeparated f := quasiSeparated_of_isRelativelyAmple f L hL
  quasiSeparatedSpace_of_quasiSeparated f

end QuasiSeparated

end DCAG.AmpleQuasiSeparated
