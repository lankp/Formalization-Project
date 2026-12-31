/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/StrictlyPerfect/HomDegreeProjectionEvaluation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; docstrings; proofs.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.LeftFactorTriangulated
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.RightFactorTriangulated
public import Preliminaries.CohomologyOnSites.InternalHom.EvaluatingSections
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.HomComplexOfAStrictlyPerfectComplex
public import Preliminaries.SitesAndSheaves.GlobalSections
public import Preliminaries.Tags.StacksAttribute

/-!
# The values of the sections of an internal Hom complex

Let `(C, O)` be a ringed site. The projection `SheafHom(E, F)^n ⟶ SheafHom(E^{-q}, F^{n-q})` and the
identifications that come from equalities of modules are described by the values of sections.

## Main results

* `AlgebraicGeometry.RingedSite.homDegreeProjection_app_eq_applyHomSectionOver`
* `AlgebraicGeometry.RingedSite.internalHomSheaf_eqToHom_source_app`,
  `AlgebraicGeometry.RingedSite.internalHomSheaf_eqToHom_target_app`

## References

* [Stacks Project, Tag 0A8Z](https://stacks.math.columbia.edu/tag/0A8Z)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe u

namespace AlgebraicGeometry.RingedSite

variable (Y : RingedSite.{u, u, u})

/-- An equality `M = M'` of the sources acts on a section of `SheafHom(M, N)` through its argument.
-/
theorem internalHomSheaf_eqToHom_source_app
    (N : SheafOfModules.{u} (ringSheaf Y.O))
    {M M' : SheafOfModules.{u} (ringSheaf Y.O)} (hM : M = M')
    (h : internalHomSheaf Y M N = internalHomSheaf Y M' N) (U : Y.C)
    (s : (internalHomSheaf Y M N).val.obj (op U)) (W : (CategoryTheory.Over U)ᵒᵖ)
    (y : (M'.over U).val.obj W) :
    ((eqToHom h).val.app (op U) s).app W y =
      s.app W (eqToHom (congrArg
        (fun Z : SheafOfModules.{u} (ringSheaf Y.O) ↦
          (Z.over U).val.obj W) hM.symm) y) := by
  subst hM
  rfl

/-- An equality `N = N'` of the targets acts on a section of `SheafHom(M, N)` through its value. -/
theorem internalHomSheaf_eqToHom_target_app
    (M : SheafOfModules.{u} (ringSheaf Y.O))
    {N N' : SheafOfModules.{u} (ringSheaf Y.O)} (hN : N = N')
    (h : internalHomSheaf Y M N = internalHomSheaf Y M N') (U : Y.C)
    (s : (internalHomSheaf Y M N).val.obj (op U)) (W : (CategoryTheory.Over U)ᵒᵖ)
    (y : (M.over U).val.obj W) :
    ((eqToHom h).val.app (op U) s).app W y =
      eqToHom (congrArg
        (fun Z : SheafOfModules.{u} (ringSheaf Y.O) ↦
          (Z.over U).val.obj W) hN) (s.app W y) := by
  subst hN
  rfl

/-- The projection of a section of `SheafHom(E, F)^n` to `SheafHom(E^{-q}, F^{n-q})`, applied to a
section of `E^{-q}`, is the value of the component of the section. -/
theorem homDegreeProjection_app_eq_applyHomSectionOver
    (E F : CochainComplex (SheafOfModules.{u} (ringSheaf Y.O)) ℤ)
    (n q : ℤ) (U V : Y.C) (i : V ⟶ U)
    (s : ((sheafHomComplex Y E F).obj.X n).val.obj (op U))
    (y : ((E.X (-q)).over U).val.obj (op (Over.mk i))) :
    ((homDegreeProjection Y E F n q).val.app (op U) s).app (op (Over.mk i)) y =
      applyHomSectionOver Y (sheafHomComplex Y E F) U V i n (-q) (n - q) (by lia) s y :=
  congrArg (fun φ : PresheafOfModules.Hom _ _ ↦ φ.app (op (Over.mk i)) y)
    (homDegreeProjection_val_app_apply Y E F n q U s)

end AlgebraicGeometry.RingedSite

end
