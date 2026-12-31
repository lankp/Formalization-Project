/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/KoszulRegularRightAdjoint/SheafHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.TorIndependentBaseChange
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QcqsCompactGeneration

/-!
# The derived direct image along a closed immersion

Let `i : Z ⟶ X` be a closed immersion of schemes with `X` quasi-compact and quasi-separated.  Then
the functor `Ri_* : D_QCoh(𝒪_Z) ⥤ D_QCoh(𝒪_X)` has a right adjoint.

## Main results

* `DCAG.Duality.KoszulRegular.isLeftAdjoint_quasiCoherentDerivedPushforward_closedImmersion`: the
  functor `Ri_*` is a left adjoint.
* `DCAG.Duality.KoszulRegular.isBoundedBelow_singleFunctor_obj`: a module in degree zero is bounded
  below.

## References

* [Stacks Project, Tag 0A9E](https://stacks.math.columbia.edu/tag/0A9E)
-/

-- The derived categories in the locally small models, which are not global instances.
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace DCAG.Duality.KoszulRegular

variable {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] [CompactSpace X]
  [QuasiSeparatedSpace X]

/-- The canonical proof that `Ri_*` preserves quasi-coherent cohomology. -/
abbrev hpushClosedImmersion :=
  DCAG.Duality.isQuasicoherent_homology_derivedPushforward_of_qcqs i

/-- The functor `Ri_* : D_QCoh(𝒪_Z) ⥤ D_QCoh(𝒪_X)` of a closed immersion `i : Z ⟶ X` is a left
adjoint, for `X` quasi-compact and quasi-separated.  See also [Stacks, Tag 0A9E]. -/
instance isLeftAdjoint_quasiCoherentDerivedPushforward_closedImmersion :
    (quasiCoherentDerivedPushforward i
      (isQuasicoherent_homology_derivedPushforward_of_qcqs i)).IsLeftAdjoint := by
  have : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace i
  have : QuasiSeparatedSpace Z := quasiSeparatedSpace_of_quasiSeparated i
  infer_instance

/-- A module placed in degree zero is bounded below. -/
theorem isBoundedBelow_singleFunctor_obj {Y : Scheme.{u}} (M : Y.Modules) :
    DerivedCategoryB.IsBoundedBelow ((DerivedCategory.singleFunctor Y.Modules 0).obj M) :=
  ⟨0, fun n hn ↦ DerivedCategory.isZero_of_isGE (C := Y.Modules)
    ((DerivedCategory.singleFunctor Y.Modules 0).obj M) 0 n hn⟩

/-- `c(𝒪_X) ≅ R𝓗om_{𝒪_X}(𝒪_Z, 𝒪_X)` for a pseudo-coherent closed immersion. -/
def twistedInverseImageStructureSheafIso (hpc : PseudoCoherent i) :
    ((twistedInverseImage i (hpushClosedImmersion i)).obj
        (DerivedPushforward.derivedStructureSheaf X)).obj ≅
      (LocallySmall.derivedSheafHomExactSupport i).obj
        (DerivedPushforward.derivedStructureSheaf X).obj :=
  haveI := LocallySmall.isIso_rightAdjointToDerivedSheafHom_app i (hpushClosedImmersion i)
    (twistedInverseImage i (hpushClosedImmersion i))
    (twistedInverseImageAdjunction i (hpushClosedImmersion i)) hpc
    ⟨DerivedPushforward.derivedStructureSheaf X, isBoundedBelow_singleFunctor_obj _⟩
  asIso ((LocallySmall.rightAdjointToDerivedSheafHom i (hpushClosedImmersion i)
    (twistedInverseImage i (hpushClosedImmersion i))
    (twistedInverseImageAdjunction i (hpushClosedImmersion i))).app
      (DerivedPushforward.derivedStructureSheaf X))

end DCAG.Duality.KoszulRegular
