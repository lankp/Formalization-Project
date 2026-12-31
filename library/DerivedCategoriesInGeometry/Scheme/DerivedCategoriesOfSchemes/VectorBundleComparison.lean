/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/VectorBundleComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedLocallyFreeComplexes.Defs
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedLocallyFreeComplexes.FiniteLocallyFreeBiproduct
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedLocallyFreeComplexes.PerfectTriangulated
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.VectorBundleKGroup
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.FiniteFreeRepresentation
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.TensorProduct
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.FiniteType
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.LocalApproximation
public import Preliminaries.CohomologyOfSheaves.PushforwardClosedImmersion
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import Preliminaries.DerivedCategories.HomotopyCategory.Triangulated
public import Preliminaries.DerivedCategories.KGroup.Ring
public import Preliminaries.HomologicalAlgebra.Abelian.GrothendieckGroup
public import Preliminaries.ModulesOnSites.Sheaf.RingedPoint
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposModules
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleBifunctorTensor
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.PseudoCoherentTfae
public import SchemeTheory.MorphismsOfSchemes.PseudoCoherentFrom
public import SchemeTheory.PropertiesOfSchemes.RestrictFree

/-!
# Finite locally free modules are perfect

Let `X` be a scheme.  A finite locally free `𝒪_X`-module in degree zero is a perfect complex
([Stacks, Tag 08CM]), hence a perfect object of `D(𝒪_X)`.

## Main results

* `AlgebraicGeometry.isPerfectComplex_single_of_isFiniteLocallyFree`: the statement for complexes.
* `AlgebraicGeometry.isPerfect_singleFunctor_of_isFiniteLocallyFree`: the statement in `D(𝒪_X)`.

## References

* [Stacks Project, Tag 08CM](https://stacks.math.columbia.edu/tag/08CM)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry StrictlyPerfect
open DCAG.SheafOfModules.DerivedMonoidal
open DCAG.Cohomology.PerfectComplexes
open DCAG.FiniteLocallyFree
open scoped ZeroObject

universe u d

namespace AlgebraicGeometry

/-- A derived category of `𝒪_X`-modules for the module category of the ringed site of `X` is one for
`X.Modules`, which is the same category.  The priority is low, so that a derived category already
chosen for `X.Modules` is preferred. -/
instance (priority := low) hasDerivedCategorySchemeModules (X : Scheme.{u})
    [HasDerivedCategory.{d} (DCAG.DerivedTensor.RingedSite.Modules X.toRingedSpace.sheaf)] :
    HasDerivedCategory.{d} X.Modules :=
  inferInstanceAs (HasDerivedCategory.{d}
    (DCAG.DerivedTensor.RingedSite.Modules X.toRingedSpace.sheaf))

variable (X : Scheme.{u})
  [HasDerivedCategory.{d} (DCAG.DerivedTensor.RingedSite.Modules X.toRingedSpace.sheaf)]

/-! ### Finite locally free modules in degree zero are perfect -/

/-- If the restriction of `M` to the slice over an open `U` is free, then so is its restriction to
the open subspace `U`. -/
private def freeIsoRestrictModules (M : X.Modules)
    (U : TopologicalSpace.Opens X.toRingedSpace.carrier) {I : Type u}
    (e : SheafOfModules.free
        (R := (StrictlyPerfect.structureSheafOfRings X.toRingedSpace).over U) I ≅
      (SheafOfModules.overFunctor (StrictlyPerfect.structureSheafOfRings X.toRingedSpace) U).obj
        M) :
    SheafOfModules.free (R := StrictlyPerfect.structureSheafOfRings
        (X.toRingedSpace.restrict U.isOpenEmbedding)) I ≅
      (RingedSpace.restrictModules X.toRingedSpace U).obj M :=
  let T :=
    (U.sheafOfModulesEquivOver.{u} (StrictlyPerfect.structureSheafOfRings X.toRingedSpace)).functor
  let O : StrictlyPerfect.OXMod.{u, u} X.toRingedSpace ⥤
      SheafOfModules.{u} ((StrictlyPerfect.structureSheafOfRings X.toRingedSpace).over U) :=
    SheafOfModules.overFunctor (StrictlyPerfect.structureSheafOfRings X.toRingedSpace) U
  let e' : T.obj (O.obj M) ≅
      (RingedSpace.restrictModules X.toRingedSpace U).obj M :=
    Iso.refl _
  SheafOfModules.mapFreeIso T _ (Iso.refl _) ≪≫ T.mapIso e ≪≫ e'

omit [HasDerivedCategory.{d}
  (DCAG.DerivedTensor.RingedSite.Modules X.toRingedSpace.sheaf)] in
/-- **A finite locally free module in degree zero is a perfect complex.** -/
theorem isPerfectComplex_single_of_isFiniteLocallyFree (M : X.Modules)
    (hM : IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf) M) :
    IsPerfectComplex (X := X.toRingedSpace)
      ((CochainComplex.singleFunctor X.Modules 0).obj M) := by
  classical
  obtain ⟨q, hq, hfin⟩ := hM.exists_isFiniteLocallyFreeData
  refine ⟨q.I, q.X, (Opens.coversTop_iff _ _).mp q.coversTop, fun i ↦ ?_⟩
  have hfinI : Finite (q.generators i).I := (hfin.isFiniteType i).finite
  let U : TopologicalSpace.Opens X.toRingedSpace.carrier := q.X i
  let Y : RingedSpace.{u, u} := X.toRingedSpace.restrict U.isOpenEmbedding
  let F : StrictlyPerfect.OXMod.{u, u} X.toRingedSpace ⥤ StrictlyPerfect.OXMod.{u, u} Y :=
    RingedSpace.restrictModules X.toRingedSpace U
  let e : SheafOfModules.free (R := StrictlyPerfect.structureSheafOfRings Y)
      (q.generators i).I ≅ F.obj M :=
    freeIsoRestrictModules X M U (@asIso _ _ _ _ _ (hq.isIso i))
  let P : CochainComplex (StrictlyPerfect.OXMod.{u, u} Y) ℤ :=
    (CochainComplex.singleFunctor (StrictlyPerfect.OXMod.{u, u} Y) 0).obj
      (SheafOfModules.free (R := StrictlyPerfect.structureSheafOfRings Y) (q.generators i).I)
  let eP : P ≅ (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((CochainComplex.singleFunctor X.Modules 0).obj M) :=
    (CochainComplex.singleFunctor (StrictlyPerfect.OXMod.{u, u} Y) 0).mapIso e ≪≫
      ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).app M).symm
  exact ⟨P, isStrictlyPerfect_single
    (StrictlyPerfect.isDirectSummandOfFiniteFree_free Y (q.generators i).I) 0,
    eP.hom, inferInstance⟩

/-- **A finite locally free module in degree zero is a perfect object of `D(𝒪_X)`.** -/
theorem isPerfect_singleFunctor_of_isFiniteLocallyFree (M : X.Modules)
    (hM : IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf) M) :
    IsPerfect (X := X.toRingedSpace)
      ((DerivedCategory.singleFunctor X.Modules 0).obj M) :=
  ⟨(CochainComplex.singleFunctor X.Modules 0).obj M,
    isPerfectComplex_single_of_isFiniteLocallyFree X M hM,
    ⟨((DerivedCategory.singleFunctorIsoCompQ X.Modules 0).app M).symm⟩⟩

/-! ### Finite locally free modules in degree zero are K-flat -/

omit [HasDerivedCategory.{d}
  (DCAG.DerivedTensor.RingedSite.Modules X.toRingedSpace.sheaf)] in
/-- **A finite locally free module in degree zero is a K-flat complex.** It is bounded above and
its only possibly nonzero term is flat, so Tag 06YQ applies. -/
theorem kFlat_single_of_isFiniteLocallyFree (M : X.Modules)
    (hM : IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf) M) :
    DCAG.SheafOfModules.KFlat X.toRingedSpace.sheaf
      ((CochainComplex.singleFunctor X.Modules 0).obj M) := by
  refine DCAG.SheafOfModules.kFlat_of_boundedAbove_of_flat (R := X.toRingedSpace.sheaf) _
    ⟨0, inferInstanceAs (CochainComplex.IsStrictlyLE
      ((HomologicalComplex.single X.Modules
        (ComplexShape.up ℤ) 0).obj M) 0)⟩ fun i => ?_
  by_cases hi : i = 0
  · subst hi
    exact @Scheme.Modules.isFlat_of_isFiniteLocallyFree X M hM
  · have hzero : IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf)
        (((CochainComplex.singleFunctor X.Modules 0).obj M).X i) :=
      @IsFiniteLocallyFree.of_iso.{u, u, u} _ _ _ _ _ _ (0 : X.Modules) _
        ((isZero_zero X.Modules).iso
          (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 M i hi))
        (VectorBundleKZero.isFiniteLocallyFree_zero X)
    exact @Scheme.Modules.isFlat_of_isFiniteLocallyFree X _ hzero

/-! ### The derived tensor product of two modules in degree zero -/

variable (T : DCAG.DerivedTensor.RingedSite.DerivedTensorProduct X.toRingedSpace.sheaf)

/-- **The derived tensor product of two modules in degree zero, the second finite locally free,
is their tensor product in degree zero.** The second factor is a K-flat complex, so the
one-sided K-flat comparison of the derived tensor product computes it as the total tensor
complex of the two, and that total complex is the tensor product in degree zero. -/
theorem nonempty_derivedTensorSingleIso (M N : X.Modules)
    (hN : IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf) N) :
    Nonempty ((T.tensor.obj
        ((DerivedCategory.singleFunctor X.Modules 0).obj M)).obj
        ((DerivedCategory.singleFunctor X.Modules 0).obj N) ≅
      (DerivedCategory.singleFunctor X.Modules 0).obj
        (Scheme.Modules.tensorObjRingedSpace X M N)) := by
  let a := (DerivedCategory.singleFunctorIsoCompQ X.Modules 0).app M
  let b := (DerivedCategory.singleFunctorIsoCompQ X.Modules 0).app N
  exact ⟨(T.tensor.mapIso a).app _ ≪≫
    (T.tensor.obj ((DerivedCategory.Q (C := X.Modules)).obj
      ((CochainComplex.singleFunctor X.Modules 0).obj M))).mapIso b ≪≫
    T.comparisonRight _ _ (kFlat_single_of_isFiniteLocallyFree X N hN) ≪≫
    (DerivedCategory.Q (C := X.Modules)).mapIso
      (HomologicalComplex.mapBifunctorSingleIso
        (DCAG.SheafOfModules.Tensor.sheafTensor X.toRingedSpace.sheaf) M N) ≪≫
    ((DerivedCategory.singleFunctorIsoCompQ X.Modules 0).app
      (Scheme.Modules.tensorObjRingedSpace X M N)).symm⟩

end AlgebraicGeometry

end
