/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalGeometry/DerivedCompletionRinged/VanishingCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings, proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Preliminaries.Categories.MorphismProperty.NatIsoTransport
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomTriangulated
public import Preliminaries.CohomologyOnSites.InternalHom.FromTheStructureSheaf
public import Preliminaries.CohomologyOnSites.InternalHom.HomComplexFromSingle
public import Preliminaries.CohomologyOnSites.InternalHom.HomComplexTerms
public import Preliminaries.CohomologyOnSites.InternalHom.TermwiseSplitShortExact
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.StrictlyPerfectHomQuasiIso
public import Preliminaries.DerivedCategories.HomotopyLimit
public import Preliminaries.HomologicalAlgebra.Homology.TotalComplexHomotopy
public import Preliminaries.Injectives.DerivedCategory.KInjectiveProducts
public import Preliminaries.ModulesOnSites.InternalHomCoherent.FirstVariable
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.ModulesOnSites.Sheaf.GlobalSectionSmul
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatColimits
public import Preliminaries.SitesAndSheaves.GlobalSections
public import SchemeTheory.AlgebraicAndFormalGeometry.DerivedCompletionRinged.Basic
import Preliminaries.Categories.Adjunction.PiProduct

/-!
# The complex of morphisms from a free module

## Main definitions

* `AlgebraicGeometry.RingedSite.isLimitFanHomFree`: the complex `SheafHom(𝒪^{⊕ ι}[0], F)` is a
  product of copies of `SheafHom(𝒪[0], F)`.

## References

* [Stacks Project, Tag 0997](https://stacks.math.columbia.edu/tag/0997)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.RingedSite

variable (X : RingedSite.{u, u, u}) [HasWeakSheafify X.J CommRingCat.{u}]
section FreeSource

omit [HasWeakSheafify X.J CommRingCat.{u}]

open DCAG.SheafOfModules.InternalHom

/-- A product stays a product after isomorphisms of the factors. -/
def isLimitFanCompIso {C : Type*} [Category C] {α : Type*} {A B : α → C} {P : C}
    {q : ∀ a, P ⟶ A a} (hq : IsLimit (Fan.mk P q)) (e : ∀ a, A a ≅ B a) :
    IsLimit (Fan.mk P fun a ↦ q a ≫ (e a).hom) := by
  refine Fan.IsLimit.mk _ (fun s ↦ Fan.IsLimit.lift hq fun a ↦ s.proj a ≫ (e a).inv)
    (fun s a ↦ ?_) (fun s m hm ↦ ?_)
  · have h : (Fan.IsLimit.lift hq fun b ↦ s.proj b ≫ (e b).inv) ≫ q a =
      s.proj a ≫ (e a).inv := Fan.IsLimit.fac hq _ a
    change (Fan.IsLimit.lift hq fun b ↦ s.proj b ≫ (e b).inv) ≫ q a ≫ (e a).hom = s.proj a
    rw [← Category.assoc, h, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · refine Fan.IsLimit.hom_ext hq _ _ fun a ↦ ?_
    have ha : m ≫ q a ≫ (e a).hom = s.proj a := hm a
    have h : (Fan.IsLimit.lift hq fun b ↦ s.proj b ≫ (e b).inv) ≫ q a =
      s.proj a ≫ (e a).inv := Fan.IsLimit.fac hq _ a
    change m ≫ q a = (Fan.IsLimit.lift hq fun b ↦ s.proj b ≫ (e b).inv) ≫ q a
    rw [h, ← ha]
    simp

/-- An object isomorphic to a product is a product. -/
def isLimitFanIsoComp {C : Type*} [Category C] {α : Type*} {A : α → C} {P P' : C}
    {q : ∀ a, P ⟶ A a} (hq : IsLimit (Fan.mk P q)) (e : P' ≅ P) :
    IsLimit (Fan.mk P' fun a ↦ e.hom ≫ q a) := by
  have h : ∀ s : Fan A, ∀ a, (Fan.IsLimit.lift hq fun b ↦ s.proj b) ≫ q a = s.proj a :=
    fun s a ↦ Fan.IsLimit.fac hq _ a
  refine Fan.IsLimit.mk _ (fun s ↦ Fan.IsLimit.lift hq (fun a ↦ s.proj a) ≫ e.inv)
    (fun s a ↦ ?_) (fun s m hm ↦ ?_)
  · change (Fan.IsLimit.lift hq (fun b ↦ s.proj b) ≫ e.inv) ≫ e.hom ≫ q a = s.proj a
    rw [Category.assoc, ← Category.assoc e.inv, Iso.inv_hom_id, Category.id_comp, h s a]
  · rw [Iso.eq_comp_inv]
    refine Fan.IsLimit.hom_ext hq _ _ fun a ↦ ?_
    have ha : m ≫ e.hom ≫ q a = s.proj a := hm a
    change (m ≫ e.hom) ≫ q a = (Fan.IsLimit.lift hq fun b ↦ s.proj b) ≫ q a
    rw [h s a, Category.assoc, ha]

/-- A coproduct in the opposite category is a product. -/
def isLimitFanOfIsColimitCofanOp {C : Type*} [Category C] {α : Type*} {W : α → C}
    {P : C} (p : ∀ a, P ⟶ W a)
    (hc : IsColimit (Cofan.mk (op P) fun a ↦ (p a).op)) :
    IsLimit (Fan.mk P p) := by
  refine Fan.IsLimit.mk _
    (fun s ↦ (Cofan.IsColimit.desc hc fun a ↦ (s.proj a).op).unop)
    (fun s a ↦ ?_) (fun s m hm ↦ ?_)
  · exact Quiver.Hom.op_inj (by simpa using Cofan.IsColimit.fac hc _ a)
  · refine Quiver.Hom.op_inj (Cofan.IsColimit.hom_ext hc m.op _ fun a ↦ ?_)
    have ha : m ≫ p a = s.proj a := hm a
    simp only [Quiver.Hom.op_unop]
    rw [Cofan.IsColimit.fac hc]
    simp [← op_comp, ha]

variable [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The sheaf `SheafHom(𝒪^{⊕ ι}, G)` is the product of copies of `SheafHom(𝒪, G)`. -/
def isLimitFanInternalHomFree (G : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
    (ι : Type u) :
    IsLimit (Fan.mk (internalHomSheaf X (SheafOfModules.free ι) G)
      fun i : ι ↦ internalHomPre X (C := G)
        (SheafOfModules.ιFree (R := (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) i)) :=
  isLimitFanOfIsColimitCofanOp _
    ((Cofan.isColimitMapCoconeEquiv (internalHomFirstFunctor X G) _
        (SheafOfModules.freeCofan (R := (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ι))
      (isColimitOfPreserves (internalHomFirstFunctor X G)
        (SheafOfModules.isColimitFreeCofan (R := (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ι)))

/-- An isomorphism `A ≅ B` induces `SheafHom(B, C) ≅ SheafHom(A, C)`. -/
def internalHomPreIso {A B C : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)}
    (e : A ≅ B) :
    internalHomSheaf X B C ≅ internalHomSheaf X A C where
  hom := internalHomPre X e.hom
  inv := internalHomPre X e.inv
  hom_inv_id := by rw [internalHomPre_comp, e.inv_hom_id, internalHomPre_id]
  inv_hom_id := by rw [internalHomPre_comp, e.hom_inv_id, internalHomPre_id]

/-- The free module `𝒪^{⊕ ι}` in degree zero. -/
abbrev freeComplex (ι : Type u) :
    CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ :=
  (HomologicalComplex.single (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
    (ComplexShape.up ℤ) 0).obj (SheafOfModules.free ι)

/-- The inclusion of the `i`-th factor `𝒪 ⟶ 𝒪^{⊕ ι}` in degree zero. -/
abbrev freeComplexι (ι : Type u) (i : ι) : structureSheafComplex X ⟶ freeComplex X ι :=
  (HomologicalComplex.single (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
    (ComplexShape.up ℤ) 0).map (SheafOfModules.ιFree i)

/-- In each degree, `SheafHom(𝒪^{⊕ ι}[0], F)` is the product of copies of `SheafHom(𝒪[0], F)`. -/
def isLimitFanHomFreeDegree (ι : Type u)
    (F : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ)
    (n : ℤ) :
    IsLimit (Fan.mk ((sheafHomComplex X (freeComplex X ι) F).obj.X n)
      fun i : ι ↦ (homMap X (freeComplexι X ι i) (𝟙 F)).f n) := by
  have hE := isIso_homDegreeProjection_singleSource X (SheafOfModules.free ι) F n
  have hS := isIso_homDegreeProjection_singleSource X
    (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) F n
  set σS := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ)
    (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) with hσS
  set σE := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ)
    (SheafOfModules.free (R := (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ι) with hσE
  refine IsLimit.ofIsoLimit
    (isLimitFanCompIso
      (isLimitFanIsoComp
        (isLimitFanIsoComp
          (isLimitFanCompIso (isLimitFanInternalHomFree X (F.X (n - 0)) ι)
            fun _ : ι ↦ internalHomPreIso X (C := F.X (n - 0)) σS)
          (internalHomPreIso X (C := F.X (n - 0)) σE.symm))
        (asIso (homDegreeProjection X (freeComplex X ι) F n 0)))
      fun _ : ι ↦ (asIso (homDegreeProjection X (structureSheafComplex X) F n 0)).symm)
    (Cone.ext (Iso.refl _) fun j ↦ ?_)
  obtain ⟨i⟩ := j
  have hf : (freeComplexι X ι i).f (-0) = σS.hom ≫ SheafOfModules.ιFree i ≫ σE.inv :=
    HomologicalComplex.single_map_f_self _ _ _
  change _ ≫ (asIso (homDegreeProjection X (structureSheafComplex X) F n 0)).symm.hom =
    (Iso.refl _).hom ≫ (homMap X (freeComplexι X ι i) (𝟙 F)).f n
  rw [Iso.refl_hom, Category.id_comp, Iso.symm_hom, asIso_inv, IsIso.comp_inv_eq,
    homDegreeProjection_homMap, hf]
  dsimp only [internalHomPreIso, asIso_hom, Iso.symm_hom]
  rw [internalHomPre_comp, internalHomPre_comp, Category.assoc]

/-- The complex `SheafHom(𝒪^{⊕ ι}[0], F)` is the product of copies of `SheafHom(𝒪[0], F)`. -/
def isLimitFanHomFree (ι : Type u)
    (F : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ) :
    IsLimit (Fan.mk (sheafHomComplex X (freeComplex X ι) F).obj
      fun i : ι ↦ homMap X (freeComplexι X ι i) (𝟙 F)) :=
  HomologicalComplex.isLimitOfEval _ _ fun n ↦
    (Fan.isLimitMapConeEquiv (HomologicalComplex.eval _ _ n) _ _).symm
      (isLimitFanHomFreeDegree X ι F n)

end FreeSource

end AlgebraicGeometry.RingedSite
