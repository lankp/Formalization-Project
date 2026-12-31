/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/GorensteinMorphisms/LocalInvertibility.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.GorensteinSchemes.DualizingInvertible
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.GorensteinSchemes.PullbackIsoInvertible
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.OpenImmersionRestrictionNaturality
public import Preliminaries.CohomologyOnSites.InternalHom.InvertibleDerivedSheafHomCounitOnASite
public import Preliminaries.CohomologyOnSites.InternalHom.SliceDerivedSheafHomTranspose
public import Preliminaries.DerivedCategories.DerivedCategory.CompositionOfRightDerivedFunctors
public import Preliminaries.ModulesOnSites.RingedSpace.RestrictTransitive
public import Preliminaries.MoreOnAlgebra.DerivedCategory.GrothendieckModelTargetIso
public import SchemeTheory.EtaleCohomology.BaseChangeHigher.BaseChangeCondition
public import SchemeTheory.EtaleCohomology.DerivedEtale
public import SchemeTheory.PropertiesOfSchemes.DerivedMonoidalInstanceIndependence
import Preliminaries.ModulesOnSites.ExtensionByZeroUnitIso

/-!
# Invertibility in `D(𝒪_X)` is local on `X`

An object `E` of `D(𝒪_X)` is invertible if every point of the scheme `X` has an open neighbourhood
`W` such that `E|_W` is an invertible object of `D(𝒪_W)`.

## Main results

* `DCAG.Duality.isInvertible_restrictD_of_isInvertible_restrictFunctor`: invertibility on the open
  subscheme `W` gives invertibility on the slice site over `W`.
* `DCAG.Duality.isInvertible_restrictFunctor_standard`: invertibility on `W` does not depend on the
  model of the derived category.
* `DCAG.Duality.isInvertible_of_forall_exists_isInvertible_restrictFunctor`: invertibility is local.

## Implementation notes

Invertibility of the evaluation morphism is local on a ringed site. The open subscheme `W` is
compared with the slice site `Opens(X)/W`; this is done for the standard model of the derived
category and then carried over to the locally small one.
-/

@[expose] public noncomputable section

-- The locally small models of the derived categories.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory TopologicalSpace

universe u

namespace DCAG.Duality

section Standard

variable {X : Scheme.{u}}

/-- The restriction of `E` to the open subscheme `W` is the transport of its restriction to the
slice site `Opens(X)/W`, in the standard derived categories. -/
private def overEquivMapDerivedCategoryIso (W : X.Opens)
    (E : @DerivedCategory X.Modules _ _ (HasDerivedCategory.standard _)) :
    letI : ∀ (C : Type (u + 1)) [Category.{u} C] [Abelian C], HasDerivedCategory.{u + 1} C :=
      fun C _ _ ↦ HasDerivedCategory.standard C
    (Scheme.Modules.overEquiv W).functor.mapDerivedCategory.obj
      ((SheafOfModules.overFunctor.{u} X.ringCatSheaf W).mapDerivedCategory.obj E) ≅
      (Scheme.Modules.restrictFunctor W.ι).mapDerivedCategory.obj E :=
  letI : ∀ (C : Type (u + 1)) [Category.{u} C] [Abelian C], HasDerivedCategory.{u + 1} C :=
    fun C _ _ ↦ HasDerivedCategory.standard C
  ((DCAG.Cohomology.PerfectComplexTriangles.mapDerivedCategoryCompIso
      (SheafOfModules.overFunctor.{u} X.ringCatSheaf W)
      (Scheme.Modules.overEquiv W).functor).symm ≪≫
    DCAG.Homology.mapDerivedCategoryIsoOfIso
      (SheafOfModules.overFunctor.{u} X.ringCatSheaf W ⋙ (Scheme.Modules.overEquiv W).functor)
      (Scheme.Modules.restrictFunctor W.ι)
      (instGa := Scheme.Modules.restrictFunctor_additive W.ι)
      (instGl := Scheme.Modules.restrictFunctor_preservesFiniteLimits W.ι)
      (instGc := preservesFiniteColimits_of_natIso (Scheme.Modules.overFunctorEquiv W))
      (Scheme.Modules.overFunctorEquiv W)).app E

/-- If `E|_W` is an invertible object of `D(𝒪_W)`, then the restriction of `E` to the slice site
`Opens(X)/W` is invertible for the derived tensor product of that ringed site. The derived
categories are the standard ones. -/
theorem isInvertible_restrictD_of_isInvertible_restrictFunctor (W : X.Opens)
    (E : @DerivedCategory X.Modules _ _ (HasDerivedCategory.standard _))
    (h : letI : ∀ (C : Type (u + 1)) [Category.{u} C] [Abelian C], HasDerivedCategory.{u + 1} C :=
        fun C _ _ ↦ HasDerivedCategory.standard C
      letI := Scheme.Modules.derivedMonoidal W.toScheme
      MonoidalCategory.IsInvertible
        ((Scheme.Modules.restrictFunctor W.ι).mapDerivedCategory.obj E)) :
    letI := RingedSite.derivedTensorMonoidal
      ((DCAG.SheafOfModules.ringedSite X.sheaf).over W)
    MonoidalCategory.IsInvertible
      ((DCAG.Cohomology.SliceDerivedSheafHom.restrictD
        (DCAG.SheafOfModules.ringedSite X.sheaf) W).obj E) := by
  let : ∀ (C : Type (u + 1)) [Category.{u} C] [Abelian C], HasDerivedCategory.{u + 1} C :=
    fun C _ _ ↦ HasDerivedCategory.standard C
  have : HasSheafify ((Opens.grothendieckTopology X).over W) AddCommGrpCat.{u} := inferInstance
  have : HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u} := inferInstance
  have h3 := @MonoidalCategory.isInvertible_of_iso _ _
    (DCAG.SheafOfModules.DerivedMonoidal.derivedMonoidal
      (DCAG.SheafOfModules.OverEquivTensor.openRingSheaf X W)) _ _
    (overEquivMapDerivedCategoryIso W E).symm h
  have h4 := DCAG.SheafOfModules.OverEquivTensor.isInvertible_of_isInvertible_overEquiv X W _ h3
  exact @MonoidalCategory.isInvertible_of_tensorComparison_of_braided _ _
      (DCAG.SheafOfModules.DerivedMonoidal.derivedMonoidal
        (DCAG.SheafOfModules.OverEquivTensor.sliceRingSheaf X W)) _ _
      (RingedSite.derivedTensorMonoidal ((DCAG.SheafOfModules.ringedSite X.sheaf).over W))
      (RingedSite.derivedTensorSymmetric
        ((DCAG.SheafOfModules.ringedSite X.sheaf).over W)).toBraidedCategory
      (𝟭 _)
      (fun A B ↦ ((DCAG.SheafOfModules.DerivedMonoidal.derivedTensorMonoidalIso
        (DCAG.SheafOfModules.OverEquivTensor.sliceRingSheaf X W)
        (DCAG.SheafOfModules.DerivedTensorProduct.toRingedSiteDerivedTensorProduct.{u, u + 1}
          (DCAG.SheafOfModules.canonicalDerivedTensorProduct
            ((DCAG.SheafOfModules.ringedSite X.sheaf).over W)))).app A).app B)
      (DCAG.SheafOfModules.DerivedMonoidal.canonicalUnitIso
        (DCAG.SheafOfModules.OverEquivTensor.sliceRingSheaf X W)) _ h4

/-- Invertibility in `D(𝒪_X)` is local on `X`, for the standard model of the derived category. -/
theorem isInvertible_of_forall_exists_isInvertible_restrictFunctor_standard
    (E : @DerivedCategory X.Modules _ _ (HasDerivedCategory.standard _))
    (h : ∀ x : X, ∃ W : X.Opens, x ∈ W ∧
      letI : ∀ (C : Type (u + 1)) [Category.{u} C] [Abelian C], HasDerivedCategory.{u + 1} C :=
        fun C _ _ ↦ HasDerivedCategory.standard C
      letI := Scheme.Modules.derivedMonoidal W.toScheme
      MonoidalCategory.IsInvertible
        ((Scheme.Modules.restrictFunctor W.ι).mapDerivedCategory.obj E)) :
    letI := HasDerivedCategory.standard X.Modules
    letI := Scheme.Modules.derivedMonoidal X
    MonoidalCategory.IsInvertible E := by
  let : ∀ (C : Type (u + 1)) [Category.{u} C] [Abelian C], HasDerivedCategory.{u + 1} C :=
    fun C _ _ ↦ HasDerivedCategory.standard C
  choose W hxW hW using h
  have hY : (DCAG.SheafOfModules.ringedSite X.sheaf).J.CoversTop W :=
    (Opens.coversTop_iff _ _).2 (TopologicalSpace.IsOpenCover.mk (eq_top_iff.2 fun x _ ↦
      Opens.mem_iSup.2 ⟨x, hxW x⟩))
  have h' := DCAG.Cohomology.SliceDerivedSheafHom.isInvertible_of_isInvertible_restriction
    (DCAG.SheafOfModules.ringedSite X.sheaf) hY E
    (fun x ↦ isInvertible_restrictD_of_isInvertible_restrictFunctor (W x) E (hW x))
  exact @MonoidalCategory.isInvertible_of_tensorComparison_of_braided _ _
      (RingedSite.derivedTensorMonoidal (DCAG.SheafOfModules.ringedSite X.sheaf)) _ _
      (Scheme.Modules.derivedMonoidal X) (Scheme.Modules.derivedSymmetric X).toBraidedCategory
      (𝟭 _)
      (fun A B ↦ (((DCAG.SheafOfModules.DerivedMonoidal.derivedTensorMonoidalIso X.sheaf
        (DCAG.SheafOfModules.DerivedTensorProduct.toRingedSiteDerivedTensorProduct.{u, u + 1}
          (DCAG.SheafOfModules.canonicalDerivedTensorProduct
            (DCAG.SheafOfModules.ringedSite X.sheaf)))).app A).app B).symm)
      (DCAG.SheafOfModules.DerivedMonoidal.canonicalUnitIso X.sheaf).symm E h'

end Standard

variable {X : Scheme.{u}}

/-- If `E|_W` is an invertible object of `D(𝒪_W)`, it is so in the standard derived categories. -/
theorem isInvertible_restrictFunctor_standard (W : X.Opens) (E : DerivedCategory X.Modules)
    (h : letI := Scheme.Modules.derivedMonoidal W.toScheme
      MonoidalCategory.IsInvertible
        ((Scheme.Modules.restrictFunctor W.ι).mapDerivedCategory.obj E)) :
    letI : ∀ (C : Type (u + 1)) [Category.{u} C] [Abelian C], HasDerivedCategory.{u + 1} C :=
      fun C _ _ ↦ HasDerivedCategory.standard C
    letI := Scheme.Modules.derivedMonoidal W.toScheme
    MonoidalCategory.IsInvertible
      ((Scheme.Modules.restrictFunctor W.ι).mapDerivedCategory.obj E) := by
  let Φ := DCAG.DerivedModel.schemeModulesComparison W.toScheme
  let Mstd := @Functor.mapDerivedCategory _ _ _ (HasDerivedCategory.standard _) _ _ _
    (HasDerivedCategory.standard _) (Scheme.Modules.restrictFunctor W.ι) _ _ _ |>.obj E
  let c : Φ.functor.obj Mstd ≅ Φ.functor.obj
      ((Scheme.Modules.restrictFunctor W.ι).mapDerivedCategory.obj E) :=
    (DCAG.Injectives.mapDerivedCategoryTargetModelIso W.toScheme.Modules
        (hd₁ := HasDerivedCategory.standard _) (Scheme.Modules.restrictFunctor W.ι)).app E ≪≫
      DCAG.Injectives.mapDerivedCategoryObjIso X.Modules
        (Scheme.Modules.restrictFunctor W.ι) E
  exact @MonoidalCategory.isInvertible_of_iso _ _
    (@Scheme.Modules.derivedMonoidal W.toScheme (HasDerivedCategory.standard _)) _ _
    (Φ.functor.preimageIso c).symm ((Scheme.Modules.isInvertible_standard_iff W.toScheme _).2 h)

/-- If every point of `X` has an open neighbourhood `W` on which `E|_W` is an invertible object of
`D(𝒪_W)`, then `E` is an invertible object of `D(𝒪_X)`. -/
theorem isInvertible_of_forall_exists_isInvertible_restrictFunctor
    (E : DerivedCategory X.Modules)
    (h : ∀ x : X, ∃ W : X.Opens, x ∈ W ∧
      letI := Scheme.Modules.derivedMonoidal W.toScheme
      MonoidalCategory.IsInvertible
        ((Scheme.Modules.restrictFunctor W.ι).mapDerivedCategory.obj E)) :
    letI := Scheme.Modules.derivedMonoidal X
    MonoidalCategory.IsInvertible E := by
  refine (Scheme.Modules.isInvertible_standard_iff X E).1
    (isInvertible_of_forall_exists_isInvertible_restrictFunctor_standard E fun x ↦ ?_)
  obtain ⟨W, hxW, hW⟩ := h x
  exact ⟨W, hxW, isInvertible_restrictFunctor_standard W E hW⟩

end DCAG.Duality
