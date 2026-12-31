/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/
DerivedPullbackTensorAssociativity.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/
DerivedPullbackTensorAssociativityModels.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/DerivedPullbackTensorBraiding.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; the statements on complexes;
docstrings.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedPullback.PullbackTensorComplex
public import Preliminaries.CohomologyOnSites.DerivedTensor.AssociativityGeneral
public import Preliminaries.DerivedCategories.MapHomologicalComplexKoszulBraiding
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackTensorCoherence
public import Preliminaries.MoreOnAlgebra.MapHomologicalComplexTensorAssociativity

/-!
# Coherence of the pull-back of a total tensor complex

Let `f : X ⟶ Y` be a morphism of ringed topoi. The isomorphisms `f^*(K ⊗ L) ≅ f^*K ⊗ f^*L` of
complexes of `O_X`-modules are compatible with the associativity of the tensor product of complexes
and with its symmetry, which has the sign `(-1)^{pq}` on `K^p ⊗ L^q`. Both follow from the
statements for modules on the summands.

## Main results

* `DCAG.Cohomology.DerivedPullbackOfToposHom.pullbackTensorTotalComplexIso_associativity`
* `DCAG.Cohomology.DerivedPullbackOfToposHom.pullbackTensorTotalComplexIso_braiding`

## References

* [Stacks Project, Tag 03EL](https://stacks.math.columbia.edu/tag/03EL)
* [Stacks Project, Tag 07A4](https://stacks.math.columbia.edu/tag/07A4)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open DCAG.Sheaves.DerivedPullback.KFlatPullbackOfToposHom (pullbackComplex)
open DCAG.SheafOfModules
open DCAG.SheafOfModules.Tensor (ringSheaf sheafTensor)

namespace DCAG.Cohomology.DerivedPullbackOfToposHom

universe u c c'

attribute [local instance] SheafOfModules.monoidalCategorySheafTensor
  SheafOfModules.symmetricCategorySheafTensor SheafOfModules.monoidalPreadditiveSheafTensor
  CochainComplex.symmetricCategory

variable {X : RingedTopos.{u, c, u}} {Y : RingedTopos.{u, c', u}}
  [X.J.HasSheafCompose (forget RingCat.{u})] [Y.J.HasSheafCompose (forget RingCat.{u})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{u})] [Y.J.HasSheafCompose (forget AddCommGrpCat.{u})]
  [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify Y.J AddCommGrpCat.{u}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  (f : RingedToposHom X Y)

/-- The functor `f^*` between the categories of modules on which the tensor products are defined. -/
private abbrev pull : SheafOfModules.{u} (ringSheaf Y.O) ⥤ SheafOfModules.{u} (ringSheaf X.O) :=
  f.toModulesHom.pullbackModules

private instance : (pull f).Additive := RingedToposHom.pullbackModules_additive f

/-- The isomorphism `f^*K ⊗ f^*L ≅ f^*(K ⊗ L)`. -/
private def totμ (K L : CochainComplex (SheafOfModules.{u} (ringSheaf Y.O)) ℤ) :
    ((pull f).mapHomologicalComplex _).obj K ⊗ ((pull f).mapHomologicalComplex _).obj L ≅
      ((pull f).mapHomologicalComplex _).obj (K ⊗ L) :=
  (pullbackTensorTotalComplexIso f K L).symm

private theorem ι_totμ_hom (K L : CochainComplex (SheafOfModules.{u} (ringSheaf Y.O)) ℤ)
    (p q n : ℤ) (h : p + q = n) :
    HomologicalComplex.ιTensorObj (((pull f).mapHomologicalComplex _).obj K)
          (((pull f).mapHomologicalComplex _).obj L) p q n h ≫ (totμ f K L).hom.f n =
      pullbackTensorμ f.toModulesHom (K.X p) (L.X q) ≫
        (pull f).map (HomologicalComplex.ιTensorObj K L p q n h) :=
  DCAG.Sheaves.DerivedPullback.ι_pullbackTensorTotalIso_inv f.toModulesHom K L p q n h

private theorem totμ_associativity
    (K L M : CochainComplex (SheafOfModules.{u} (ringSheaf Y.O)) ℤ) :
    (totμ f K L).hom ▷ ((pull f).mapHomologicalComplex _).obj M ≫ (totμ f (K ⊗ L) M).hom ≫
        ((pull f).mapHomologicalComplex _).map (α_ K L M).hom =
      (α_ (((pull f).mapHomologicalComplex _).obj K) (((pull f).mapHomologicalComplex _).obj L)
            (((pull f).mapHomologicalComplex _).obj M)).hom ≫
        ((pull f).mapHomologicalComplex _).obj K ◁ (totμ f L M).hom ≫ (totμ f K (L ⊗ M)).hom :=
  Functor.mapHomologicalComplex_associativity_of_ι (pull f) (pullbackTensorμ f.toModulesHom)
    (fun a B ↦ pullbackTensorμ_natural_left f.toModulesHom a B)
    (fun A _ _ b ↦ pullbackTensorμ_natural_right f.toModulesHom A b)
    (pullbackTensorμ_associativity f.toModulesHom) (fun K L ↦ (totμ f K L).hom)
    (fun K L p q n h ↦ ι_totμ_hom f K L p q n h) K L M

private theorem totμ_braiding (K L : CochainComplex (SheafOfModules.{u} (ringSheaf Y.O)) ℤ) :
    (totμ f K L).hom ≫ ((pull f).mapHomologicalComplex _).map (β_ K L).hom =
      (β_ (((pull f).mapHomologicalComplex _).obj K)
        (((pull f).mapHomologicalComplex _).obj L)).hom ≫ (totμ f L K).hom :=
  Functor.mapHomologicalComplex_koszulBraiding_of_ι (pull f) (pullbackTensorμ f.toModulesHom)
    (pullbackTensorμ_braiding f.toModulesHom) (fun K L ↦ (totμ f K L).hom)
    (fun K L p q n h ↦ ι_totμ_hom f K L p q n h) K L

/-- The form of an equation between composites of three isomorphisms with the inverses. -/
private lemma hom_assoc_of_inv {C : Type*} [Category* C] {A B E F G H : C} (a : A ≅ B)
    (b : B ≅ E) (d : E ≅ F) (d' : A ≅ G) (e : G ≅ H) (g : H ≅ F)
    (h : e.inv ≫ d'.inv ≫ a.hom = g.hom ≫ d.inv ≫ b.inv) :
    a.hom ≫ b.hom ≫ d.hom = d'.hom ≫ e.hom ≫ g.hom := by
  have h' : a.hom = d'.hom ≫ e.hom ≫ g.hom ≫ d.inv ≫ b.inv := by
    rw [← h, Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc]
  rw [h']
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- The isomorphisms `f^*(K ⊗ L) ≅ f^*K ⊗ f^*L` are compatible with the associators. -/
theorem pullbackTensorTotalComplexIso_associativity
    (K L M : CochainComplex (SheafOfModules.{u} (ringSheaf Y.O)) ℤ) :
    (pullbackComplex f).map (α_ K L M).hom ≫ (pullbackTensorTotalComplexIso f K (L ⊗ M)).hom ≫
        (pullbackComplex f).obj K ◁ (pullbackTensorTotalComplexIso f L M).hom =
      (pullbackTensorTotalComplexIso f (K ⊗ L) M).hom ≫
        (pullbackTensorTotalComplexIso f K L).hom ▷ (pullbackComplex f).obj M ≫
          (α_ ((pullbackComplex f).obj K) ((pullbackComplex f).obj L)
            ((pullbackComplex f).obj M)).hom :=
  hom_assoc_of_inv ((pullbackComplex f).mapIso (α_ K L M))
    (pullbackTensorTotalComplexIso f K (L ⊗ M))
    (whiskerLeftIso ((pullbackComplex f).obj K) (pullbackTensorTotalComplexIso f L M))
    (pullbackTensorTotalComplexIso f (K ⊗ L) M)
    (whiskerRightIso (pullbackTensorTotalComplexIso f K L) ((pullbackComplex f).obj M))
    (α_ ((pullbackComplex f).obj K) ((pullbackComplex f).obj L) ((pullbackComplex f).obj M))
    (totμ_associativity f K L M)

/-- The isomorphisms `f^*(K ⊗ L) ≅ f^*K ⊗ f^*L` are compatible with the symmetries. -/
theorem pullbackTensorTotalComplexIso_braiding
    (K L : CochainComplex (SheafOfModules.{u} (ringSheaf Y.O)) ℤ) :
    (pullbackComplex f).map (β_ K L).hom ≫ (pullbackTensorTotalComplexIso f L K).hom =
      (pullbackTensorTotalComplexIso f K L).hom ≫
        (β_ ((pullbackComplex f).obj K) ((pullbackComplex f).obj L)).hom := by
  have h : (pullbackTensorTotalComplexIso f K L).inv ≫ (pullbackComplex f).map (β_ K L).hom =
      (β_ ((pullbackComplex f).obj K) ((pullbackComplex f).obj L)).hom ≫
        (pullbackTensorTotalComplexIso f L K).inv := totμ_braiding f K L
  rw [← Iso.inv_comp_eq, ← Category.assoc, h, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end DCAG.Cohomology.DerivedPullbackOfToposHom

end
