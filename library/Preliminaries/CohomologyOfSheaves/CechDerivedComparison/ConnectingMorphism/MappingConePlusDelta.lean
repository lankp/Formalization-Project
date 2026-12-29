/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/CechDerivedComparison/ConnectingMorphism/MappingConePlusDelta.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pushforward
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech
public import Mathlib.CategoryTheory.Sites.Spaces
public import Mathlib.Topology.Category.TopCat.Basic
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CohomologyOfSheaves.CechOfPresheavesOfModules.TermFunctorExactness
public import Preliminaries.CohomologyOfSheaves.CechDerived.CechIsTheDerivedFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.AcyclicResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.DeltaFunctor
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Preliminaries.DerivedCategories.DefinedAt
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Exactness
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Leray
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import Preliminaries.CohomologyOfSheaves.CechDerivedEffaceability.EffaceabilityInput
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.PresheafOfModules
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Preliminaries.Categories.Abelian.DeltaFunctor.Transport
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.SheafifiedCohomologyPresheaf
public import Preliminaries.CohomologyOfSheaves.CechDerivedComparison.ConnectingMorphism.ExtendedHomologyDelta

/-!
# The connecting morphism of the extended sequence of resolutions, and its image under `RF`

*(b)* The compatibility of the connecting morphism with `RF`.  The unit
`CategoryTheory.Functor.rightDerivedFunctorPlusUnith` is a natural transformation
`F.mapHomotopyCategoryPlus ⋙ Plus.Qh ⟶ Plus.Qh ⋙ RF` which is invertible at a bounded below
complex of injectives and commutes with the shift
(`DCAG.Cohomology.CategoryTheory.Functor.natTransCommShiftRightDerivedFunctorPlusUnit`), so
`CategoryTheory.Functor.mapδ_commShift` applies to it; that is
`descKPlus_comp_unit_comp_mapδ`.  The other input is that applying `F` degreewise commutes with
the mapping-cone triangle, which is `CochainComplex.mappingCone.map_δ` composed with
`CochainComplex.mappingCone.mapHomologicalComplexIso_hom_descShortComplex` and
`DerivedCategory.descShortComplex_triangleOfSESδ`; that is `descKPlus_comp_triangleOfSESδ`.
Both squares are stated at the mapping cone `conePlusδ` of the extended sequence, read in the
bounded below homotopy category of `𝒜`, because the connecting morphism of a short exact
sequence of complexes exists only in the derived category while the unit of `RF` is a natural
transformation on `K⁺(𝒜)`; the two are related by the quasi-isomorphism `descKPlus`, which
`DerivedCategory.Plus.Qh` inverts.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits ComplexShape Opposite TopologicalSpace
open DCAG.Cohomology.HigherDirectImagePresheaf

namespace DCAG.Cohomology.HigherDirectImagePresheaf

/-- Cancelling a fully faithful functor off a natural isomorphism, read on components. -/
theorem map_fullyFaithfulCancelRight_hom_app {Ca Cb Cc : Type*} [Category* Ca] [Category* Cb]
    [Category* Cc] {Fa Ga : Ca ⥤ Cb} (H : Cb ⥤ Cc) [H.Full] [H.Faithful]
    (iso : Fa ⋙ H ≅ Ga ⋙ H) (X : Ca) :
    H.map ((Functor.fullyFaithfulCancelRight H iso).hom.app X) = iso.hom.app X := by
  rw [Functor.fullyFaithfulCancelRight_hom_app]
  exact CategoryTheory.Functor.map_preimage _ _

variable {A : Type*} [Category* A] [Abelian A]

/-- **`resolutionSingleHom` is natural**: a comparison of injective resolutions over a morphism
`φ` carries the extended augmentation of one to the extended augmentation of the other. -/
theorem resolutionSingleHom_naturality {M N : A} (I : InjectiveResolution M)
    (J : InjectiveResolution N) (φ : M ⟶ N) (ψ : I.cocomplex ⟶ J.cocomplex)
    (hψ : (CochainComplex.single₀ A).map φ ≫ J.ι = I.ι ≫ ψ) :
    (HomologicalComplex.single A (up ℤ) 0).map φ ≫ resolutionSingleHom J =
      resolutionSingleHom I ≫
        HomologicalComplex.extendMap ψ ComplexShape.embeddingUpNat := by
  apply HomologicalComplex.from_single_hom_ext (j := (0 : ℤ))
  have hψ0 := HomologicalComplex.congr_hom hψ 0
  simp only [HomologicalComplex.comp_f, HomologicalComplex.single_map_f_self] at hψ0
  dsimp only [resolutionSingleHom]
  simp only [HomologicalComplex.comp_f,
    HomologicalComplex.extendMap_f _ _ (show ComplexShape.embeddingUpNat.f 0 = 0 by simp),
    HomologicalComplex.extendSingleIso_inv_f, HomologicalComplex.single_map_f_self,
    Category.assoc, Iso.inv_hom_id_assoc]
  rw [← reassoc_of% hψ0]
  simp

/-- The image in the unbounded homotopy category of the comparison of the two constructions of
a single complex in `K⁺(𝒜)`. -/
theorem ι_map_singlePlusToCochainQuotientIso (M : A) :
    (HomotopyCategory.Plus.ι A).map ((singlePlusToCochainQuotientIso (A := A)).hom.app M) =
      (HomotopyCategory.singleFunctorPostcompQuotientIso A 0).hom.app M := by
  dsimp only [singlePlusToCochainQuotientIso]
  rw [map_fullyFaithfulCancelRight_hom_app]
  exact (Category.comp_id ((HomotopyCategory.Plus.singleFunctorCompιIso A 0).hom.app M ≫
      (HomotopyCategory.singleFunctorPostcompQuotientIso A 0).hom.app M)).trans
    (Category.id_comp _)

variable [HasDerivedCategory A]

/-- The three factors of `resolutionDerivedIso`. -/
theorem resolutionDerivedIso_hom_eq' {M : A} (I : InjectiveResolution M) :
    (resolutionDerivedIso I).hom =
      (Functor.singleFunctorPlusIsoCompQh (A := A) 0).hom.app M ≫
        DerivedCategory.Plus.Qh.map ((singlePlusToCochainQuotientIso (A := A)).hom.app M) ≫
        DerivedCategory.Plus.Qh.map
          ((HomotopyCategory.Plus.quotient A).map (resolutionSinglePlusHom I)) := by
  dsimp only [resolutionDerivedIso]
  simp

/-- **`resolutionDerivedIso` is induced by `resolutionSingleHom`.**  Read in the full derived
category of `𝒜` and composed with `DerivedCategory.quotientCompQhIso`, the comparison of `M`
placed in degree zero with the extension of an injective resolution of `M` is the image under
`DerivedCategory.Q` of the extended augmentation. -/
theorem Q_map_resolutionSingleHom {M : A} (I : InjectiveResolution M) :
    DerivedCategory.Plus.ι.map (resolutionDerivedIso I).hom ≫
        (DerivedCategory.quotientCompQhIso A).hom.app
          (I.cocomplex.extend ComplexShape.embeddingUpNat) =
      DerivedCategory.Q.map (resolutionSingleHom I) := by
  have h1 : DerivedCategory.Plus.ι.map
      ((Functor.singleFunctorPlusIsoCompQh (A := A) 0).hom.app M) =
      (DerivedCategory.singleFunctorIsoCompQh A 0).hom.app M :=
    map_fullyFaithfulCancelRight_hom_app DerivedCategory.Plus.ι _ M
  have h2 : DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Qh.map
        ((singlePlusToCochainQuotientIso (A := A)).hom.app M)) =
      DerivedCategory.Qh.map
        ((HomotopyCategory.singleFunctorPostcompQuotientIso A 0).hom.app M) :=
    congrArg (fun u => DerivedCategory.Qh.map u) (ι_map_singlePlusToCochainQuotientIso M)
  have h4 : DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Qh.map
        ((HomotopyCategory.Plus.quotient A).map (resolutionSinglePlusHom I))) =
      DerivedCategory.Qh.map
        ((HomotopyCategory.quotient A (up ℤ)).map (resolutionSingleHom I)) := rfl
  have h3 := DerivedCategory.quotientCompQhIso_hom_naturality (resolutionSingleHom I)
  have key : (DerivedCategory.singleFunctorIsoCompQh A 0).hom.app M ≫
      DerivedCategory.Qh.map
        ((HomotopyCategory.singleFunctorPostcompQuotientIso A 0).hom.app M) ≫
      (DerivedCategory.quotientCompQhIso A).hom.app
        ((CochainComplex.singleFunctor A 0).obj M) =
      𝟙 ((DerivedCategory.singleFunctor A 0).obj M) := by
    have e : DerivedCategory.Qh.map
        ((HomotopyCategory.singleFunctorPostcompQuotientIso A 0).hom.app M) = 𝟙 _ :=
      CategoryTheory.Functor.map_id _ _
    have hq : (DerivedCategory.singleFunctorIsoCompQh A 0).hom.app M =
        (DerivedCategory.quotientCompQhIso A).inv.app
          ((CochainComplex.singleFunctor A 0).obj M) ≫ 𝟙 _ := rfl
    exact (hq.trans (Category.comp_id _) =≫ _).trans
      ((whisker_eq _ ((e =≫ _).trans (Category.id_comp _))).trans (Iso.inv_hom_id_app _ _))
  rw [resolutionDerivedIso_hom_eq', CategoryTheory.Functor.map_comp,
    CategoryTheory.Functor.map_comp, h1, h2, h4]
  refine Eq.trans (Category.assoc _ _ _) ?_
  refine Eq.trans (whisker_eq _ (Category.assoc _ _ _)) ?_
  refine Eq.trans (whisker_eq _ (whisker_eq _ h3)) ?_
  refine Eq.trans (whisker_eq _ (Category.assoc _ _ _).symm) ?_
  refine Eq.trans (Category.assoc _ _ _).symm ?_
  exact (eq_whisker key _).trans (Category.id_comp _)

end DCAG.Cohomology.HigherDirectImagePresheaf

end
