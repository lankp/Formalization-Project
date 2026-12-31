/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/VectorBundleComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.TensorProduct
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.TriangulatedSubcategory
public import Preliminaries.CohomologyOfSheaves.StructureSheafDegreeZero
public import Preliminaries.CohomologyOnSites.Monoidal.DerivedCategory
public import Preliminaries.DerivedCategories.KGroup.Ring
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedLocallyFreeComplexes.CanonicalFunctor
public import Preliminaries.Tags.StacksAttribute
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.VectorBundleKGroup
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleBifunctorTensor
public import Preliminaries.CohomologyOfSheaves.KFlat.OnARingedSpace
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.ModuleInDegreeZero
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import Mathlib.Algebra.Homology.Embedding.CochainComplex

/-!
# From vector bundles to perfect complexes

Let `X` be a scheme. A finite locally free `𝒪_X`-module, placed in degree zero, is a perfect
object of `D(𝒪_X)`, and the assignment `[ℰ] ↦ [ℰ[0]]` is the unique ring homomorphism
`K₀(Vect(X)) ⟶ K₀(D_perf(𝒪_X))` taking those values.

## Main results

* `AlgebraicGeometry.isPerfect_singleFunctor_of_isFiniteLocallyFree`: a finite locally free
  module in degree zero is a perfect object of the derived category.
* `AlgebraicGeometry.kFlat_single_of_isFiniteLocallyFree`: a finite locally free module in
  degree zero is a K-flat complex.
* `AlgebraicGeometry.nonempty_derivedTensorSingleIso`: the derived tensor product of two
  modules in degree zero, the second finite locally free, is their tensor product in degree
  zero.

## Implementation notes

Perfectness of `ℰ[0]` is the source's: a finite locally free module is, over each member of a
covering, a finite free module, and a finite free module in degree zero is strictly perfect
(`StrictlyPerfect.isStrictlyPerfect_single` at
`StrictlyPerfect.isDirectSummandOfFiniteFree_free`). The local trivialisation used is the one
packaged by `SheafOfModules.LocalGeneratorsData.IsLocallyFreeData`, carried from the slice
category over the open to the open subspace by `TopologicalSpace.Opens.sheafOfModulesEquivOver`.

Additivity of `ℰ ↦ [ℰ[0]]` is the single triangle of a short exact sequence
(`CategoryTheory.ShortComplex.ShortExact.singleTriangle_distinguished`), read inside the
perfect objects by `CategoryTheory.Pretriangulated.K0.cls_eq_add_of_distinguished_of_prop`.
That the additive group of the Grothendieck *ring* of
`AlgebraicGeometry.RingedSpace.exists_derivedTensorProduct_commRing` is the additive group
`K₀` already has is `K0.TensorStructure.commRing_toAddCommGroup`, true by `rfl`, so the
additive map is built once and no transport between two additive structures is needed.

Multiplicativity needs the derived tensor product of two finite locally free modules in degree
zero to be their tensor product in degree zero. A finite locally free module is flat, so in
degree zero it is a K-flat complex (Tag 06YQ), and then the one-sided K-flat comparison of the
derived tensor product computes it as the total tensor complex of two complexes concentrated in
degree zero, which is `HomologicalComplex.mapBifunctorSingleIso`.

The two spellings of "module in degree zero" in the derived category —
`DerivedCategory.singleFunctor` and `DerivedCategory.Q` of `CochainComplex.singleFunctor` — are
isomorphic but not equal, by `DerivedCategory.singleFunctorIsoCompQ`. The statements below use
the first, which is the one the single triangle of a short exact sequence is stated at, and
cross to the second only where the comparison of the derived tensor product with the total
tensor complex requires it.

## References

* [Stacks Project, Tag 0FDK](https://stacks.math.columbia.edu/tag/0FDK)
* [Stacks Project, Tag 08CM](https://stacks.math.columbia.edu/tag/08CM)
* [Stacks Project, Tag 06YQ](https://stacks.math.columbia.edu/tag/06YQ)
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

/-- The derived category of `𝒪_X`-modules on a scheme, at Mathlib's
`AlgebraicGeometry.Scheme.Modules` spelling of that category. It is the same category as
`DCAG.DerivedTensor.RingedSite.Modules X.toRingedSpace.sheaf`, by `rfl`, but instance search
does not cross the two spellings: their sheaves of rings are
`AlgebraicGeometry.Scheme.ringCatSheaf` and `DCAG.SheafOfModules.Tensor.ringSheaf`
respectively. Its priority is low, for the same reason as that of
`AlgebraicGeometry.RingedSpace.hasDerivedCategoryOXMod`: it must never be preferred to a
derived category a consumer has already fixed on `AlgebraicGeometry.Scheme.Modules`. -/
instance (priority := low) hasDerivedCategorySchemeModules (X : Scheme.{u})
    [HasDerivedCategory.{d} (DCAG.DerivedTensor.RingedSite.Modules X.toRingedSpace.sheaf)] :
    HasDerivedCategory.{d} X.Modules :=
  inferInstanceAs (HasDerivedCategory.{d}
    (DCAG.DerivedTensor.RingedSite.Modules X.toRingedSpace.sheaf))

variable (X : Scheme.{u})
  [HasDerivedCategory.{d} (DCAG.DerivedTensor.RingedSite.Modules X.toRingedSpace.sheaf)]

/-! ### Finite locally free modules in degree zero are perfect -/

omit [HasDerivedCategory.{d}
  (DCAG.DerivedTensor.RingedSite.Modules X.toRingedSpace.sheaf)] in
/-- **A finite locally free module in degree zero is a perfect complex.** Over each member `U`
of a covering on which `ℰ` is finite free, the restriction of `ℰ[0]` receives an isomorphism
from the complex with that finite free module in degree zero, which is strictly perfect. -/
theorem isPerfectComplex_single_of_isFiniteLocallyFree (M : X.Modules)
    (hM : IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf) M) :
    IsPerfectComplex (X := X.toRingedSpace)
      ((CochainComplex.singleFunctor X.Modules 0).obj M) := by
  classical
  obtain ⟨q, hq, hfin⟩ := hM.exists_isFiniteLocallyFreeData
  refine ⟨q.I, q.X, (Opens.coversTop_iff _ _).mp q.coversTop, fun i => ?_⟩
  have hfinI : Finite (q.generators i).I := (hfin.isFiniteType i).finite
  let U : TopologicalSpace.Opens X.toRingedSpace.carrier := q.X i
  let Y : RingedSpace.{u, u} := X.toRingedSpace.restrict U.isOpenEmbedding
  let F : StrictlyPerfect.OXMod.{u, u} X.toRingedSpace ⥤ StrictlyPerfect.OXMod.{u, u} Y :=
    AlgebraicGeometry.RingedSpace.PseudoCoherence.restrictModules X.toRingedSpace U
  let T :=
    (U.sheafOfModulesEquivOver.{u} (StrictlyPerfect.structureSheafOfRings X.toRingedSpace)).functor
  let O : StrictlyPerfect.OXMod.{u, u} X.toRingedSpace ⥤
      SheafOfModules.{u} ((StrictlyPerfect.structureSheafOfRings X.toRingedSpace).over U) :=
    SheafOfModules.overFunctor (StrictlyPerfect.structureSheafOfRings X.toRingedSpace) U
  let e₁ : SheafOfModules.free (R := StrictlyPerfect.structureSheafOfRings Y)
      (q.generators i).I ≅
      T.obj (SheafOfModules.free
        (R := (StrictlyPerfect.structureSheafOfRings X.toRingedSpace).over U)
        (q.generators i).I) :=
    SheafOfModules.mapFreeIso T _ (Iso.refl _)
  let e₂ : T.obj (SheafOfModules.free
      (R := (StrictlyPerfect.structureSheafOfRings X.toRingedSpace).over U)
      (q.generators i).I) ≅ T.obj (O.obj M) :=
    T.mapIso (@asIso _ _ _ _ _ (hq.isIso i))
  let e₃ : T.obj (O.obj M) ≅ F.obj M := Iso.refl _
  let e : SheafOfModules.free (R := StrictlyPerfect.structureSheafOfRings Y)
      (q.generators i).I ≅ F.obj M := e₁ ≪≫ e₂ ≪≫ e₃
  let P : CochainComplex (StrictlyPerfect.OXMod.{u, u} Y) ℤ :=
    (CochainComplex.singleFunctor (StrictlyPerfect.OXMod.{u, u} Y) 0).obj
      (SheafOfModules.free (R := StrictlyPerfect.structureSheafOfRings Y) (q.generators i).I)
  let eP : P ≅ (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((CochainComplex.singleFunctor X.Modules 0).obj M) :=
    (CochainComplex.singleFunctor (StrictlyPerfect.OXMod.{u, u} Y) 0).mapIso e ≪≫
      ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).app M).symm
  exact ⟨P, isStrictlyPerfect_single
    (AlgebraicGeometry.RingedSpace.isDirectSummandOfFiniteFree_free Y (q.generators i).I) 0,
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
