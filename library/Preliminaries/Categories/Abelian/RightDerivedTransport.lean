/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Abelian/RightDerivedTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Preliminaries.Categories.Abelian.RightDerivedPostcompose

/-!
# Right derived functors and a functor of the source

Let `F : C' ⥤ D` be an additive functor from an abelian category with enough injectives, and
`G : C ⥤ C'` an additive functor that preserves homology and injective objects, for instance an
equivalence. Then `(G ⋙ F).rightDerived n ≅ G ⋙ F.rightDerived n`. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory

namespace Functor

variable {C : Type*} [Category* C] [Abelian C] [HasInjectiveResolutions C]
  {D : Type*} [Category* D] [Abelian D]
  {C' : Type*} [Category* C'] [Abelian C'] [HasInjectiveResolutions C']
  (G : C ⥤ C') [G.Additive] [G.PreservesInjectiveObjects] [G.PreservesHomology]

omit [HasInjectiveResolutions C'] in
/-- The image under `G` of the descent of `f : X ⟶ Y` to the chosen injective resolutions is a
descent of `G.map f` to their images. -/
lemma mapInjectiveResolution_desc_comm {X Y : C} (f : X ⟶ Y) :
    (G.mapInjectiveResolution (injectiveResolution X)).ι.f 0 ≫
        ((G.mapHomologicalComplex (ComplexShape.up ℕ)).map
          (InjectiveResolution.desc f (injectiveResolution Y) (injectiveResolution X))).f 0 =
      G.map f ≫ (G.mapInjectiveResolution (injectiveResolution Y)).ι.f 0 := by
  have key : ((HomologicalComplex.singleMapHomologicalComplex G (ComplexShape.up ℕ) 0).inv.app X ≫
        (G.mapHomologicalComplex _).map (injectiveResolution X).ι) ≫
      (G.mapHomologicalComplex (ComplexShape.up ℕ)).map
        (InjectiveResolution.desc f (injectiveResolution Y) (injectiveResolution X)) =
      (CochainComplex.single₀ C').map (G.map f) ≫
        ((HomologicalComplex.singleMapHomologicalComplex G (ComplexShape.up ℕ) 0).inv.app Y ≫
          (G.mapHomologicalComplex _).map (injectiveResolution Y).ι) := by
    rw [Category.assoc, ← Functor.map_comp, InjectiveResolution.desc_commutes,
      Functor.map_comp, ← Category.assoc, ← Category.assoc]
    congr 1
    exact ((HomologicalComplex.singleMapHomologicalComplex G
      (ComplexShape.up ℕ) 0).inv.naturality f).symm
  have h0 := HomologicalComplex.congr_hom key 0
  simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
    CochainComplex.single₀_map_f_zero] at h0
  exact h0

/-- The image under `G` of the chosen injective resolution of `X` is isomorphic in the homotopy
category to the chosen injective resolution of `G.obj X`. -/
def mapInjectiveResolutionIso (X : C) :
    (injectiveResolutions C').obj (G.obj X) ≅
      (G.mapHomologicalComplex (ComplexShape.up ℕ) ⋙
        HomotopyCategory.quotient C' (ComplexShape.up ℕ)).obj
          (injectiveResolution X).cocomplex :=
  (G.mapInjectiveResolution (injectiveResolution X)).iso

/-- The isomorphism `mapInjectiveResolutionIso` is natural. -/
lemma mapInjectiveResolutionIso_inv_naturality {X Y : C} (f : X ⟶ Y) :
    (mapInjectiveResolutionIso G X).inv ≫ (injectiveResolutions C').map (G.map f) =
      (G.mapHomologicalComplex (ComplexShape.up ℕ) ⋙
          HomotopyCategory.quotient C' (ComplexShape.up ℕ)).map
        (InjectiveResolution.desc f (injectiveResolution Y) (injectiveResolution X)) ≫
      (mapInjectiveResolutionIso G Y).inv :=
  InjectiveResolution.iso_inv_naturality (G.map f)
    (G.mapInjectiveResolution (injectiveResolution X))
    (G.mapInjectiveResolution (injectiveResolution Y)) _
    (mapInjectiveResolution_desc_comm G f)

/-- A functor `G` that preserves homology and injective objects carries the chosen injective
resolutions to the chosen injective resolutions, naturally. -/
def rightDerivedToHomotopyCategoryIso :
    G.rightDerivedToHomotopyCategory ≅ G ⋙ injectiveResolutions C' :=
  NatIso.ofComponents
    (fun X ↦ (injectiveResolution X).isoRightDerivedToHomotopyCategoryObj G ≪≫
      (mapInjectiveResolutionIso G X).symm)
    (fun {X Y} f ↦ by
      simp only [Iso.trans_hom, Iso.symm_hom, Functor.comp_map, Category.assoc]
      rw [← Category.assoc,
        InjectiveResolution.isoRightDerivedToHomotopyCategoryObj_hom_naturality f
          (injectiveResolution X) (injectiveResolution Y)
          (InjectiveResolution.desc f (injectiveResolution Y) (injectiveResolution X))
          (InjectiveResolution.desc_commutes_zero f _ _) G,
        Category.assoc, mapInjectiveResolutionIso_inv_naturality])

/-- The isomorphism `rightDerivedToHomotopyCategoryIso` followed by an additive functor `F`. -/
def compRightDerivedToHomotopyCategoryIso (F : C' ⥤ D) [F.Additive] :
    (G ⋙ F).rightDerivedToHomotopyCategory ≅ G ⋙ F.rightDerivedToHomotopyCategory :=
  Functor.isoWhiskerLeft (injectiveResolutions C)
      (G.mapHomotopyCategoryCompIso (Iso.refl (G ⋙ F)) (ComplexShape.up ℕ)).symm ≪≫
    Functor.isoWhiskerRight (rightDerivedToHomotopyCategoryIso G) (F.mapHomotopyCategory _)

/-- If `G : C ⥤ C'` is additive and preserves homology and injective objects, then
`(G ⋙ F).rightDerived n ≅ G ⋙ F.rightDerived n` for every additive functor `F : C' ⥤ D`. -/
def compRightDerivedIso (F : C' ⥤ D) [F.Additive] (n : ℕ) :
    (G ⋙ F).rightDerived n ≅ G ⋙ F.rightDerived n :=
  Functor.isoWhiskerRight (compRightDerivedToHomotopyCategoryIso G F)
    (HomotopyCategory.homologyFunctor D _ n)

end Functor

end CategoryTheory

end
