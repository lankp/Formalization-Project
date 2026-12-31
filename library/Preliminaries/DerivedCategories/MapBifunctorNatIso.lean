/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/MapBifunctorNatIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.Bifunctor

/-!
# Functoriality of the total complex of a bifunctor

Let `F, G : C₁ ⥤ C₂ ⥤ D` be bifunctors. An isomorphism `F ≅ G` induces an isomorphism of the total
complexes `Tot(F(K₁, K₂)) ≅ Tot(G(K₁, K₂))`, and `Tot(F(-, -))` respects identities and
compositions.

## Main definitions

* `HomologicalComplex.mapBifunctorNatIso`: the isomorphism of total complexes.

## Main results

* `HomologicalComplex.mapBifunctorMap_id`, `HomologicalComplex.mapBifunctorMap_comp`: identities and
  compositions.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex

variable {C₁ C₂ D I₁ I₂ J : Type*} [Category* C₁] [Category* C₂] [Category* D]
  [HasZeroMorphisms C₁] [HasZeroMorphisms C₂] [Preadditive D]
  {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂}
  (K₁ : HomologicalComplex C₁ c₁) (K₂ : HomologicalComplex C₂ c₂)
  {F G : C₁ ⥤ C₂ ⥤ D}
  [F.PreservesZeroMorphisms] [∀ X₁, (F.obj X₁).PreservesZeroMorphisms]
  [G.PreservesZeroMorphisms] [∀ X₁, (G.obj X₁).PreservesZeroMorphisms]

/-- The isomorphism of bicomplexes `F(K₁, K₂) ≅ G(K₁, K₂)` that an isomorphism `β : F ≅ G` of
bifunctors induces. -/
def mapBifunctorHomologicalComplexNatIso (β : F ≅ G) :
    ((F.mapBifunctorHomologicalComplex c₁ c₂).obj K₁).obj K₂ ≅
      ((G.mapBifunctorHomologicalComplex c₁ c₂).obj K₁).obj K₂ :=
  Hom.isoOfComponents
    (fun i₁ ↦ Hom.isoOfComponents
      (fun i₂ ↦ (β.app (K₁.X i₁)).app (K₂.X i₂))
      (fun i₂ i₂' _ ↦ ((β.hom.app (K₁.X i₁)).naturality (K₂.d i₂ i₂')).symm))
    (fun i₁ i₁' _ ↦ by
      ext i₂
      exact (NatTrans.congr_app (β.hom.naturality (K₁.d i₁ i₁')) (K₂.X i₂)).symm)

/-- The components of `mapBifunctorHomologicalComplexNatIso` are the components of `β`. -/
@[simp]
lemma mapBifunctorHomologicalComplexNatIso_hom_f_f (β : F ≅ G) (i₁ : I₁) (i₂ : I₂) :
    ((mapBifunctorHomologicalComplexNatIso K₁ K₂ β).hom.f i₁).f i₂ =
      (β.hom.app (K₁.X i₁)).app (K₂.X i₂) :=
  rfl

variable (c : ComplexShape J) [TotalComplexShape c₁ c₂ c]
  [DecidableEq J] [HasMapBifunctor K₁ K₂ F c] [HasMapBifunctor K₁ K₂ G c]

/-- The isomorphism of total complexes `Tot(F(K₁, K₂)) ≅ Tot(G(K₁, K₂))` that an isomorphism
`β : F ≅ G` of bifunctors induces. -/
def mapBifunctorNatIso (β : F ≅ G) :
    mapBifunctor K₁ K₂ F c ≅ mapBifunctor K₁ K₂ G c :=
  HomologicalComplex₂.total.mapIso (mapBifunctorHomologicalComplexNatIso K₁ K₂ β) c

/-- On the summand of bidegree `(i₁, i₂)` the isomorphism `mapBifunctorNatIso` is the component of
`β`. -/
@[reassoc (attr := simp)]
lemma ι_mapBifunctorNatIso_hom (β : F ≅ G) (i₁ : I₁) (i₂ : I₂) (j : J)
    (h : ComplexShape.π c₁ c₂ c (i₁, i₂) = j) :
    ιMapBifunctor K₁ K₂ F c i₁ i₂ j h ≫ (mapBifunctorNatIso K₁ K₂ c β).hom.f j =
      (β.hom.app (K₁.X i₁)).app (K₂.X i₂) ≫ ιMapBifunctor K₁ K₂ G c i₁ i₂ j h :=
  HomologicalComplex₂.ιTotal_map _ _ (mapBifunctorHomologicalComplexNatIso K₁ K₂ β).hom c i₁ i₂ j h

end HomologicalComplex

namespace HomologicalComplex

variable {C₁ C₂ D I₁ I₂ J : Type*} [Category* C₁] [Category* C₂] [Category* D]
  [HasZeroMorphisms C₁] [HasZeroMorphisms C₂] [Preadditive D]
  {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂}
  {K₁ L₁ M₁ : HomologicalComplex C₁ c₁} {K₂ L₂ M₂ : HomologicalComplex C₂ c₂}
  (F : C₁ ⥤ C₂ ⥤ D)
  [F.PreservesZeroMorphisms] [∀ X₁, (F.obj X₁).PreservesZeroMorphisms]
  (c : ComplexShape J) [TotalComplexShape c₁ c₂ c] [DecidableEq J]

/-- The map of total complexes that two identities induce is the identity. -/
@[simp]
lemma mapBifunctorMap_id [HasMapBifunctor K₁ K₂ F c] :
    mapBifunctorMap (𝟙 K₁) (𝟙 K₂) F c = 𝟙 _ := by
  ext
  simp

/-- The map of total complexes that two morphisms induce respects compositions. -/
@[reassoc (attr := simp)]
lemma mapBifunctorMap_comp [HasMapBifunctor K₁ K₂ F c] [HasMapBifunctor L₁ L₂ F c]
    [HasMapBifunctor M₁ M₂ F c]
    (f₁ : K₁ ⟶ L₁) (f₂ : K₂ ⟶ L₂) (g₁ : L₁ ⟶ M₁) (g₂ : L₂ ⟶ M₂) :
    mapBifunctorMap f₁ f₂ F c ≫ mapBifunctorMap g₁ g₂ F c =
      mapBifunctorMap (f₁ ≫ g₁) (f₂ ≫ g₂) F c := by
  ext
  simp

/-- The map of total complexes that `f₁` and `f₂` induce is the composition of the one that `f₁`
induces and the one that `f₂` induces. -/
lemma mapBifunctorMap_eq_map₂_comp [∀ (A : HomologicalComplex C₁ c₁)
      (B : HomologicalComplex C₂ c₂), HasMapBifunctor A B F c]
    (f₁ : K₁ ⟶ L₁) (f₂ : K₂ ⟶ L₂) :
    ((F.map₂HomologicalComplex c₁ c₂ c).map f₁).app K₂ ≫
        ((F.map₂HomologicalComplex c₁ c₂ c).obj L₁).map f₂ =
      mapBifunctorMap f₁ f₂ F c := by
  have h := mapBifunctorMap_comp F c f₁ (𝟙 K₂) (𝟙 L₁) f₂
  rw [Category.comp_id, Category.id_comp] at h
  rw [Functor.map₂HomologicalComplex_map_app, Functor.map₂HomologicalComplex_obj_map]
  exact h

end HomologicalComplex

end
