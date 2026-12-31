/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/SliceDerivedSheafHomTranspose.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; joined with
`SliceDerivedSheafHomTransposeIsIso`; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Sites.Continuous.PullbackOfRepresentable
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
public import Mathlib.Algebra.Homology.ConcreteCategory
public import Mathlib.CategoryTheory.Abelian.Projective.Extend
public import Mathlib.CategoryTheory.LocallyCartesianClosed.Over
public import Preliminaries.Categories.Monoidal.InternalHomTransfer
public import Preliminaries.Categories.MorphismProperty.NatIsoTransport
public import Preliminaries.Categories.Shift.CommShiftTwoOfIso
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOfSheaves.KFlat.StalkDerivedTensorTransport
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackExistence
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackTensorOfToposHom
public import Preliminaries.CohomologyOnSites.DerivedTensor.CanonicalBifunctorComparison
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.CohomologyOnSites.DerivedTensor.SymmetricMonoidal
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedCurryingHomEquivNaturality
public import Preliminaries.CohomologyOnSites.KFlat.SliceDerivedTensorTransport
public import Preliminaries.CohomologyOnSites.Monoidal.CanonicalDerivedTensorComparison
public import Preliminaries.CohomologyOnSites.Slice.Sheafification
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Functoriality
public import Preliminaries.HomologicalAlgebra.HomologicalFiltration
public import Preliminaries.ModulesOnSites.LocallyRingedSites.Morphisms
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.ModulesOnSites.RingedToposSiteHomOfRingedSite
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraSheafification
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposTwoMorphism
public import Preliminaries.ModulesOnSites.Simplicial.ComponentRingedTopos.CommRingPullback
public import Preliminaries.ModulesOnSites.Sites.Localization.RingedSiteMorphismLocalization
public import Preliminaries.ModulesOnSites.ToposThickening.PushforwardComparison.Basic
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorOneSidedCommShift
public import Preliminaries.MoreOnAlgebra.TensorComplex.BifunctorSingleRightComplex
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleBifunctorTensor
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorComparisonLeft
import Preliminaries.CohomologyOnSites.DerivedTensor.ExtensionByZeroDerivedAdjunction
import Preliminaries.Tags.StacksAttribute

/-!
# Restriction of `RSheafHom` to a slice site, through the evaluation

Let `(C, O)` be a ringed site, `U ∈ C` and `L`, `M ∈ D(O)`. The restriction to `C/U` of the
evaluation `RSheafHom(L, M) ⊗ᴸ L ⟶ M` corresponds to a morphism
`RSheafHom(L, M)|_U ⟶ RSheafHom(L|_U, M|_U)`. If `U` is a subobject of the terminal object, as every
open subset of a space is, this morphism is an isomorphism.

## Main definitions

* `DCAG.Cohomology.SliceDerivedSheafHom.sliceTensorRestrictionObjIso`:
  `(K ⊗ᴸ L)|_U ≅ K|_U ⊗ᴸ L|_U`.
* `DCAG.Cohomology.SliceDerivedSheafHom.projectionIso`: `j_! Z ⊗ᴸ L ≅ j_!(Z ⊗ᴸ L|_U)`.
* `DCAG.Cohomology.SliceDerivedSheafHom.derivedSheafHomRestrictionTranspose`: the morphism above.
* `DCAG.Cohomology.SliceDerivedSheafHom.derivedSheafHomRestrictionTransposeIso`: the isomorphism.

## Main results

* `DCAG.Cohomology.SliceDerivedSheafHom.isIso_derivedSheafHomRestrictionTranspose`: the morphism is
  an isomorphism for a subobject `U` of the terminal object.
* `DCAG.Cohomology.SliceDerivedSheafHom.isIso_map_derivedSheafHomCounit_iff`: the restriction of the
  evaluation is an isomorphism if and only if the evaluation of the restrictions is one.

## References

* [Stacks Project, Tag 08DL](https://stacks.math.columbia.edu/tag/08DL)
* [Stacks Project, Tag 08I3](https://stacks.math.columbia.edu/tag/08I3)
* [Stacks Project, Tag 08J8](https://stacks.math.columbia.edu/tag/08J8)
* [Stacks Project, Tag 0GL1](https://stacks.math.columbia.edu/tag/0GL1)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DCAG.DerivedTensor.ExtensionByZero (restriction extension)
open DCAG.SheafOfModules (derivedTensorProductFunctor)
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe u

namespace DCAG.Cohomology.SliceDerivedSheafHom

attribute [local instance] HasDerivedCategory.standard

variable (X : RingedSite.{u, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The derived bifunctor computed by K-flat complexes is the derived tensor product. -/
abbrev kFlatTensorBridge :=
  DCAG.SheafOfModules.DerivedMonoidal.interfaceDerivedBifunctorTensorIso X
    (DCAG.SheafOfModules.canonicalDerivedTensorProduct X)

/-- With `L` fixed, `g ↦ (g ⊗ 1) ≫ e`, for the evaluation `e : RSheafHom(L, M) ⊗ᴸ L ⟶ M`, is a
bijection from `Hom(Z, RSheafHom(L, M))` to `Hom(Z ⊗ᴸ L, M)`. -/
@[stacks 08J8 "the bijection of morphism groups is given by the evaluation"]
theorem bijective_derivedSheafHomCounit
    (Z L M : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))) :
    Function.Bijective (fun g : Z ⟶ ((RingedSite.derivedSheafHomBifunctor X).obj (op L)).obj M ↦
      ((derivedTensorProductFunctor X).map g).app L ≫ RingedSite.derivedSheafHomCounit X L M) := by
  convert (RingedSite.derivedCurryHomEquiv X Z L M).bijective using 1
  exact funext fun g ↦ (RingedSite.derivedCurryHomEquiv_apply X Z L M g).symm

variable (U : X.C)
  [HasSheafify (X.J.over U) AddCommGrpCat.{u}]
  [(X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Restriction `D(O) ⥤ D(O_U)` to the slice site. -/
abbrev restrictD :
    DerivedCategory (SheafOfModules.{u} (ringSheaf X.O)) ⥤
      DerivedCategory (SheafOfModules.{u} (ringSheaf (X.over U).O)) :=
  (restriction X U).mapDerivedCategory

/-- Extension by zero `D(O_U) ⥤ D(O)` from the slice site. -/
abbrev extensionD :
    DerivedCategory (SheafOfModules.{u} (ringSheaf (X.over U).O)) ⥤
      DerivedCategory (SheafOfModules.{u} (ringSheaf X.O)) :=
  (extension X U).mapDerivedCategory

/-- The isomorphism `(K ⊗ᴸ L)|_U ≅ K|_U ⊗ᴸ L|_U` of bifunctors. -/
def sliceTensorRestrictionNatIso :
    derivedTensorProductFunctor X ⋙ (Functor.whiskeringRight _ _ _).obj (restrictD X U) ≅
      restrictD X U ⋙ derivedTensorProductFunctor (X.over U) ⋙
        (Functor.whiskeringLeft _ _ _).obj (restrictD X U) :=
  Functor.isoWhiskerRight (kFlatTensorBridge X).symm
      ((Functor.whiskeringRight _ _ _).obj (restrictD X U)) ≪≫
    DCAG.Cohomology.SliceDerivedTensor.derivedTensorRestrictionNatIso X U ≪≫
    Functor.isoWhiskerLeft (restrictD X U)
      (Functor.isoWhiskerRight (kFlatTensorBridge (X.over U))
        ((Functor.whiskeringLeft _ _ _).obj (restrictD X U)))

/-- The isomorphism `(K ⊗ᴸ L)|_U ≅ K|_U ⊗ᴸ L|_U`. -/
def sliceTensorRestrictionObjIso
    (K L : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))) :
    (restrictD X U).obj (((derivedTensorProductFunctor X).obj K).obj L) ≅
      ((derivedTensorProductFunctor (X.over U)).obj ((restrictD X U).obj K)).obj
        ((restrictD X U).obj L) :=
  ((sliceTensorRestrictionNatIso X U).app K).app L

/-- The isomorphism `(K ⊗ᴸ L)|_U ≅ K|_U ⊗ᴸ L|_U` is natural in `K`. -/
theorem sliceTensorRestrictionObjIso_naturality
    {K K' : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))} (f : K ⟶ K')
    (L : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))) :
    (restrictD X U).map (((derivedTensorProductFunctor X).map f).app L) ≫
        (sliceTensorRestrictionObjIso X U K' L).hom =
      (sliceTensorRestrictionObjIso X U K L).hom ≫
        ((derivedTensorProductFunctor (X.over U)).map ((restrictD X U).map f)).app
          ((restrictD X U).obj L) :=
  NatTrans.congr_app ((sliceTensorRestrictionNatIso X U).hom.naturality f) L

/-- The isomorphism `(K ⊗ᴸ L)|_U ≅ K|_U ⊗ᴸ L|_U` is natural in `L`. -/
theorem sliceTensorRestrictionObjIso_naturality_right
    (K : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O)))
    {L L' : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))} (g : L ⟶ L') :
    (restrictD X U).map (((derivedTensorProductFunctor X).obj K).map g) ≫
        (sliceTensorRestrictionObjIso X U K L').hom =
      (sliceTensorRestrictionObjIso X U K L).hom ≫
        ((derivedTensorProductFunctor (X.over U)).obj ((restrictD X U).obj K)).map
          ((restrictD X U).map g) :=
  ((sliceTensorRestrictionNatIso X U).hom.app K).naturality g

/-- The projection formula `j_! Z ⊗ᴸ L ≅ j_!(Z ⊗ᴸ L|_U)`. -/
def projectionIso
    (Z : DerivedCategory (SheafOfModules.{u} (ringSheaf (X.over U).O)))
    (L : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))) :
    ((derivedTensorProductFunctor X).obj ((extensionD X U).obj Z)).obj L ≅
      (extensionD X U).obj
        (((derivedTensorProductFunctor (X.over U)).obj Z).obj ((restrictD X U).obj L)) :=
  ((DCAG.SheafOfModules.DerivedMonoidal.interfaceTensorCanonicalIso X).app
      ((extensionD X U).obj Z)).app L ≪≫
    DCAG.DerivedTensor.ExtensionByZero.derivedTensorExtensionIso X U Z L ≪≫
    (extensionD X U).mapIso
      (((DCAG.SheafOfModules.DerivedMonoidal.interfaceTensorCanonicalIso (X.over U)).app Z).app
        ((restrictD X U).obj L)).symm

variable (L M : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O)))

/-- The morphism `RSheafHom(L, M)|_U ⟶ RSheafHom(L|_U, M|_U)` that corresponds to the restriction
`RSheafHom(L, M)|_U ⊗ᴸ L|_U ⟶ M|_U` of the evaluation. -/
@[stacks 08I3 "for the localization at an object of the site"]
def derivedSheafHomRestrictionTranspose :
    (restrictD X U).obj (((RingedSite.derivedSheafHomBifunctor X).obj (op L)).obj M) ⟶
      ((RingedSite.derivedSheafHomBifunctor (X.over U)).obj (op ((restrictD X U).obj L))).obj
        ((restrictD X U).obj M) :=
  (RingedSite.derivedCurryHomEquiv (X.over U) _ _ _).symm
    ((sliceTensorRestrictionObjIso X U _ L).inv ≫
      (restrictD X U).map (RingedSite.derivedSheafHomCounit X L M))

/-- The defining equation of `derivedSheafHomRestrictionTranspose`. -/
theorem tensor_derivedSheafHomRestrictionTranspose_comp_counit :
    ((derivedTensorProductFunctor (X.over U)).map
          (derivedSheafHomRestrictionTranspose X U L M)).app ((restrictD X U).obj L) ≫
        RingedSite.derivedSheafHomCounit (X.over U) ((restrictD X U).obj L)
          ((restrictD X U).obj M) =
      (sliceTensorRestrictionObjIso X U _ L).inv ≫
        (restrictD X U).map (RingedSite.derivedSheafHomCounit X L M) := by
  rw [← RingedSite.derivedCurryHomEquiv_apply, derivedSheafHomRestrictionTranspose,
    AddEquiv.apply_symm_apply]

variable [HasBinaryProducts X.C] [IsIso (Over.forgetAdjStar U).unit]

/-- Let `U` be a subobject of the terminal object. The morphism
`RSheafHom(L, M)|_U ⟶ RSheafHom(L|_U, M|_U)` is an isomorphism. -/
@[stacks 08DL "for an object of the site under the terminal object"]
theorem isIso_derivedSheafHomRestrictionTranspose :
    IsIso (derivedSheafHomRestrictionTranspose X U L M) := by
  have := DCAG.DerivedTensor.ExtensionByZero.isIso_derivedAdjunction_unit X U
  exact CategoryTheory.InternalHomTransfer.isIso_of_tensorHomBijective
    (derivedTensorProductFunctor X) (derivedTensorProductFunctor (X.over U))
    (DCAG.DerivedTensor.ExtensionByZero.derivedAdjunction X U) (sliceTensorRestrictionObjIso X U)
    (fun f B ↦ sliceTensorRestrictionObjIso_naturality X U f B) (projectionIso X U)
    (RingedSite.derivedSheafHomCounit X L M) (fun Z ↦ bijective_derivedSheafHomCounit X Z L M)
    (RingedSite.derivedSheafHomCounit (X.over U) ((restrictD X U).obj L) ((restrictD X U).obj M))
    (fun Z ↦ bijective_derivedSheafHomCounit (X.over U) Z _ _) _
    (tensor_derivedSheafHomRestrictionTranspose_comp_counit X U L M)

/-- The isomorphism `RSheafHom(L, M)|_U ≅ RSheafHom(L|_U, M|_U)` for a subobject `U` of the terminal
object. -/
def derivedSheafHomRestrictionTransposeIso :
    (restrictD X U).obj (((RingedSite.derivedSheafHomBifunctor X).obj (op L)).obj M) ≅
      ((RingedSite.derivedSheafHomBifunctor (X.over U)).obj (op ((restrictD X U).obj L))).obj
        ((restrictD X U).obj M) :=
  haveI := isIso_derivedSheafHomRestrictionTranspose X U L M
  asIso (derivedSheafHomRestrictionTranspose X U L M)

/-- Let `U` be a subobject of the terminal object. The restriction to `C/U` of the evaluation
`RSheafHom(L, M) ⊗ᴸ L ⟶ M` is an isomorphism if and only if the evaluation of `L|_U` and `M|_U` is
one. -/
theorem isIso_map_derivedSheafHomCounit_iff :
    IsIso ((restrictD X U).map (RingedSite.derivedSheafHomCounit X L M)) ↔
      IsIso (RingedSite.derivedSheafHomCounit (X.over U) ((restrictD X U).obj L)
        ((restrictD X U).obj M)) := by
  have := isIso_derivedSheafHomRestrictionTranspose X U L M
  rw [← isIso_comp_left_iff (sliceTensorRestrictionObjIso X U _ L).inv,
    ← tensor_derivedSheafHomRestrictionTranspose_comp_counit, isIso_comp_left_iff]

end DCAG.Cohomology.SliceDerivedSheafHom

end
