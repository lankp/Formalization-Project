/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/CechDerivedComparison/ConnectingMorphism/
MappingConePlusDelta.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.HomologicalAlgebra.Homology.AlternatingCofaceMapComplex
public import Preliminaries.Categories.Abelian.DeltaFunctor.ComponentIso
public import Preliminaries.CohomologyOfSheaves.CechOfPresheavesOfModules.TermFunctorExactness
public import Preliminaries.CohomologyOnSites.HigherDirectImage.CompositeRightDerivedFunctors
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import Mathlib.CategoryTheory.Preadditive.LeftExact
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech
public import Preliminaries.Categories.Abelian.DeltaFunctor.Transport
public import Preliminaries.CohomologyOfSheaves.CechDerivedComparison.ConnectingMorphism.ExtendedHomologyDelta
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.SheafifiedCohomologyPresheaf
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.AcyclicResolutions
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.RightDerivedFunctorComparison

/-!
# An object and its injective resolution in the derived category

Let `I` be an injective resolution of `M`, extended by zero to a complex indexed by `ℤ`.  The
isomorphism of `M[0]` with `I` in the derived category is the image of the augmentation `M[0] ⟶ I`.

## Main results

* `resolutionSingleHom_naturality`: the augmentation is natural.
* `Q_map_resolutionSingleHom`: the isomorphism in `D⁺(A)`, read in `D(A)`, is the image of the
  augmentation.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits ComplexShape Opposite TopologicalSpace
open DCAG.Cohomology.HigherDirectImagePresheaf

namespace DCAG.Cohomology.HigherDirectImagePresheaf

/-- The natural isomorphism obtained by cancelling a fully faithful functor, on components. -/
theorem map_fullyFaithfulCancelRight_hom_app {Ca Cb Cc : Type*} [Category* Ca] [Category* Cb]
    [Category* Cc] {Fa Ga : Ca ⥤ Cb} (H : Cb ⥤ Cc) [H.Full] [H.Faithful]
    (iso : Fa ⋙ H ≅ Ga ⋙ H) (X : Ca) :
    H.map ((Functor.fullyFaithfulCancelRight H iso).hom.app X) = iso.hom.app X := by
  rw [Functor.fullyFaithfulCancelRight_hom_app]
  exact CategoryTheory.Functor.map_preimage _ _

variable {A : Type*} [Category* A] [Abelian A]

/-- **The augmentation of an injective resolution is natural.** -/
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

/-- The identification of `M[0]` in the homotopy category with the one in the category of complexes
is the identity in the derived category. -/
private theorem singleFunctorIsoCompQh_hom_comp (M : A) :
    (DerivedCategory.singleFunctorIsoCompQh A 0).hom.app M ≫
      DerivedCategory.Qh.map
        ((HomotopyCategory.singleFunctorPostcompQuotientIso A 0).hom.app M) ≫
      (DerivedCategory.quotientCompQhIso A).hom.app ((CochainComplex.singleFunctor A 0).obj M) =
      𝟙 ((DerivedCategory.singleFunctor A 0).obj M) := by
  have e : DerivedCategory.Qh.map
      ((HomotopyCategory.singleFunctorPostcompQuotientIso A 0).hom.app M) = 𝟙 _ :=
    CategoryTheory.Functor.map_id _ _
  have hq : (DerivedCategory.singleFunctorIsoCompQh A 0).hom.app M =
      (DerivedCategory.quotientCompQhIso A).inv.app
        ((CochainComplex.singleFunctor A 0).obj M) ≫ 𝟙 _ := rfl
  exact (hq.trans (Category.comp_id _) =≫ _).trans
    ((whisker_eq _ ((e =≫ _).trans (Category.id_comp _))).trans (Iso.inv_hom_id_app _ _))

/-- **The isomorphism of `M[0]` with an injective resolution in the derived category is the image of
the augmentation.** -/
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
    congrArg (fun u ↦ DerivedCategory.Qh.map u) (ι_map_singlePlusToCochainQuotientIso M)
  have h4 : DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Qh.map
        ((HomotopyCategory.Plus.quotient A).map (resolutionSinglePlusHom I))) =
      DerivedCategory.Qh.map
        ((HomotopyCategory.quotient A (up ℤ)).map (resolutionSingleHom I)) := rfl
  have h3 := DerivedCategory.quotientCompQhIso_hom_naturality (resolutionSingleHom I)
  rw [resolutionDerivedIso_hom_eq', CategoryTheory.Functor.map_comp,
    CategoryTheory.Functor.map_comp, h1, h2, h4]
  refine Eq.trans (Category.assoc _ _ _) ?_
  refine Eq.trans (whisker_eq _ (Category.assoc _ _ _)) ?_
  refine Eq.trans (whisker_eq _ (whisker_eq _ h3)) ?_
  refine Eq.trans (whisker_eq _ (Category.assoc _ _ _).symm) ?_
  refine Eq.trans (Category.assoc _ _ _).symm ?_
  exact (eq_whisker (singleFunctorIsoCompQh_hom_comp M) _).trans (Category.id_comp _)

end DCAG.Cohomology.HigherDirectImagePresheaf

end
