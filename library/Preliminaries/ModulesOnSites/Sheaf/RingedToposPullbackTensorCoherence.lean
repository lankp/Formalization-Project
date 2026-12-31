/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/
DerivedPullbackTensorAssociativity.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/DerivedPullbackTensorBraiding.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/PullbackTensorTotalAssociativity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; the statements on modules;
docstrings.
-/
module

public import Preliminaries.CommutativeAlgebra.EssentialFiniteness.Defs
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalSheafTensorBraidingAnyUniverse
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalStrictBifunctor
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorNaturality
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackBraiding
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackCoherence

/-!
# Coherence of the pull-back of a tensor product

Let `f : (Sh(C), O) ⟶ (Sh(D), O')` be a morphism of ringed topoi. The isomorphisms
`f^*A ⊗ f^*B ≅ f^*(A ⊗ B)` are compatible with the associativity and the symmetry of the tensor
products of `O'`-modules and `O`-modules.

## Main definitions

* `DCAG.SheafOfModules.pullbackTensorμ`: the morphism `f^*A ⊗ f^*B ⟶ f^*(A ⊗ B)`.

## Main results

* `DCAG.SheafOfModules.pullbackTensorμ_associativity`
* `DCAG.SheafOfModules.pullbackTensorμ_braiding`

## Implementation notes

The associativity is known for another monoidal structure with the same tensor product. The two
sides are compared factor by factor, because a comparison of the composites is slow.

## References

* [Stacks Project, Tag 03EL](https://stacks.math.columbia.edu/tag/03EL)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open DCAG.Sheaves.RingedToposModules
open DCAG.SheafOfModules.Tensor (ringSheaf sheafTensor)

universe w w' v u v' u'

attribute [local implicit_reducible] ringSheaf

namespace DCAG.SheafOfModules

section Associator

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (O : Sheaf J CommRingCat.{w})

/-- The two isomorphisms from the strict tensor product to `A ⊗ B` agree. -/
private theorem tensorObjIso_eq_sheafTensorNatIso_app_app
    (A B : _root_.SheafOfModules.{w} (ringSheaf O)) :
    tensorObjIso O.obj (isSheaf_ringPresheaf O) A B =
      ((_root_.SheafOfModules.sheafTensorNatIso O).app A).app B :=
  Iso.ext ((tensorObjIso_hom_eq O.obj _ A B).trans
    (_root_.SheafOfModules.sheafTensorNatIso_hom_app_app O A B).symm)

/-- The associators of the two monoidal structures on `O`-modules agree. -/
private theorem associator_sheafTensor_eq_strict
    (A B E : _root_.SheafOfModules.{w} (ringSheaf O)) :
    (@MonoidalCategoryStruct.associator _ _
        (_root_.SheafOfModules.monoidalCategorySheafTensor O).toMonoidalCategoryStruct A B E).hom =
      (@MonoidalCategoryStruct.associator _ _
        (Strict.monoidalUnderlyingRingSheaf O).toMonoidalCategoryStruct A B E).hom := by
  have h := @CategoryTheory.MonoidalCategory.reseat_associator _ _
    (_root_.SheafOfModules.monoidalCategory O) _ _
    (_root_.SheafOfModules.sheafTensorNatIso O) (_root_.SheafOfModules.unitIso O) A B E
  have h' := congrArg Iso.hom (Strict.associator_eq O.obj
    (isSheaf_ringPresheaf O) A B E)
  simp only [tensorObjIso_eq_sheafTensorNatIso_app_app, Iso.trans_hom, Category.assoc] at h'
  refine h.trans (.trans ?_ h'.symm)
  simp only [Category.assoc]
  exact .refl _

end Associator

/-- Two composites of three morphisms are equal if their factors are. -/
private lemma comp₃_heq {𝒞 : Type*} [Category 𝒞] {A B D E A' B' D' E' : 𝒞} (hA : A = A')
    (hB : B = B') (hD : D = D') (hE : E = E') {a : A ⟶ B} {b : B ⟶ D} {c : D ⟶ E}
    {a' : A' ⟶ B'} {b' : B' ⟶ D'} {c' : D' ⟶ E'} (ha : HEq a a') (hb : HEq b b')
    (hc : HEq c c') : HEq (a ≫ b ≫ c) (a' ≫ b' ≫ c') := by
  subst hA hB hD hE
  subst ha hb hc
  rfl

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]
  [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify Y.J AddCommGrpCat.{w'}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}]
  (f : DCAG.Sheaves.RingedToposModules.RingedToposHom X Y)

attribute [local instance] Strict.monoidalUnderlyingRingSheaf in
private theorem whiskerLeft_pullbackTensorComparison
    (F G H : _root_.SheafOfModules.{w'} (ringSheaf Y.O)) :
    ((sheafTensor X.O).obj
        (f.pullbackModules.obj F)).map
        ((pullbackTensorIso f).hom.app (G, H)) =
      f.pullbackModules.obj F ◁
        RingedToposPullback.pullbackTensorComparison f G H :=
  (Tensor.sheafTensor_uncurry_map X.O (𝟙 _) _).symm.trans
    (Strict.whiskerLeft_eq_tensorSheafBifunctor_map X.O _ _).symm

attribute [local instance] Strict.monoidalUnderlyingRingSheaf in
private theorem whiskerRight_pullbackTensorComparison
    (F G H : _root_.SheafOfModules.{w'} (ringSheaf Y.O)) :
    RingedToposPullback.pullbackTensorComparison f F G ▷ f.pullbackModules.obj H =
      ((sheafTensor X.O).map
        ((pullbackTensorIso f).hom.app (F, G))).app (f.pullbackModules.obj H) :=
  (Strict.whiskerRight_eq_tensorSheafBifunctor_map X.O _ _).trans
    (Tensor.sheafTensor_uncurry_map X.O _ (𝟙 _))

attribute [local instance] Strict.monoidalUnderlyingRingSheaf in
private theorem associativity_left_eq
    (F G H : _root_.SheafOfModules.{w'} (ringSheaf Y.O)) :
    f.pullbackModules.map (@MonoidalCategoryStruct.associator _ _
          (_root_.SheafOfModules.monoidalCategorySheafTensor Y.O).toMonoidalCategoryStruct
          F G H).hom ≫
        (pullbackTensorIso f).hom.app
          (F, ((sheafTensor Y.O).obj G).obj H) ≫
          ((sheafTensor X.O).obj
              (f.pullbackModules.obj F)).map
            ((pullbackTensorIso f).hom.app (G, H)) =
      f.pullbackModules.map (α_ F G H).hom ≫
        RingedToposPullback.pullbackTensorComparison f F (G ⊗ H) ≫
          (f.pullbackModules.obj F ◁
             RingedToposPullback.pullbackTensorComparison f G H) :=
  eq_of_heq (comp₃_heq rfl rfl rfl rfl
    (heq_of_eq (congrArg f.pullbackModules.map
      (associator_sheafTensor_eq_strict Y.O F G H))) HEq.rfl
    (heq_of_eq (whiskerLeft_pullbackTensorComparison f F G H)))

attribute [local instance] Strict.monoidalUnderlyingRingSheaf in
private theorem associativity_right_eq
    (F G H : _root_.SheafOfModules.{w'} (ringSheaf Y.O)) :
    RingedToposPullback.pullbackTensorComparison f (F ⊗ G) H ≫
        (RingedToposPullback.pullbackTensorComparison f F G ▷
            f.pullbackModules.obj H) ≫
          (α_ (f.pullbackModules.obj F) (f.pullbackModules.obj G)
            (f.pullbackModules.obj H)).hom =
      (pullbackTensorIso f).hom.app
          (((sheafTensor Y.O).obj F).obj G, H) ≫
        ((sheafTensor X.O).map
            ((pullbackTensorIso f).hom.app (F, G))).app (f.pullbackModules.obj H) ≫
          (@MonoidalCategoryStruct.associator _ _
            (_root_.SheafOfModules.monoidalCategorySheafTensor X.O).toMonoidalCategoryStruct
            (f.pullbackModules.obj F) (f.pullbackModules.obj G)
            (f.pullbackModules.obj H)).hom :=
  eq_of_heq (comp₃_heq rfl rfl rfl rfl HEq.rfl
    (heq_of_eq (whiskerRight_pullbackTensorComparison f F G H))
    (heq_of_eq (associator_sheafTensor_eq_strict X.O _ _ _).symm))

/-- The isomorphism `f^*(A ⊗ B) ≅ f^*A ⊗ f^*B` is compatible with the associators. -/
private theorem pullbackTensorIso_hom_associativity
    (F G H : _root_.SheafOfModules.{w'} (ringSheaf Y.O)) :
    f.pullbackModules.map (@MonoidalCategoryStruct.associator _ _
          (_root_.SheafOfModules.monoidalCategorySheafTensor Y.O).toMonoidalCategoryStruct
          F G H).hom ≫
        (pullbackTensorIso f).hom.app (F, ((sheafTensor Y.O).obj G).obj H) ≫
          ((sheafTensor X.O).obj (f.pullbackModules.obj F)).map
            ((pullbackTensorIso f).hom.app (G, H)) =
      (pullbackTensorIso f).hom.app (((sheafTensor Y.O).obj F).obj G, H) ≫
        ((sheafTensor X.O).map ((pullbackTensorIso f).hom.app (F, G))).app
            (f.pullbackModules.obj H) ≫
          (@MonoidalCategoryStruct.associator _ _
            (_root_.SheafOfModules.monoidalCategorySheafTensor X.O).toMonoidalCategoryStruct
            (f.pullbackModules.obj F) (f.pullbackModules.obj G) (f.pullbackModules.obj H)).hom :=
  (associativity_left_eq f F G H).trans ((RingedToposPullback.associativity f F G H).trans
    (associativity_right_eq f F G H))

/-- The inverse form of an equation between composites of three isomorphisms. -/
private lemma inv_assoc_of_hom {𝒞 : Type*} [Category* 𝒞] {A B C D E G : 𝒞} (a : A ≅ B)
    (b : B ≅ C) (c : C ≅ D) (d : A ≅ E) (e : E ≅ G) (g : G ≅ D)
    (h : a.hom ≫ b.hom ≫ c.hom = d.hom ≫ e.hom ≫ g.hom) :
    e.inv ≫ d.inv ≫ a.hom = g.hom ≫ c.inv ≫ b.inv := by
  rw [← cancel_epi e.hom, ← cancel_epi d.hom, ← cancel_mono b.hom, ← cancel_mono c.hom]
  simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id] using h

attribute [local instance] SheafOfModules.monoidalCategorySheafTensor
  SheafOfModules.symmetricCategorySheafTensor

/-- The morphism `f^*A ⊗ f^*B ⟶ f^*(A ⊗ B)`. -/
def pullbackTensorμ (A B : SheafOfModules.{w'} (ringSheaf Y.O)) :
    f.pullbackModules.obj A ⊗ f.pullbackModules.obj B ⟶ f.pullbackModules.obj (A ⊗ B) :=
  (pullbackTensorIso f).inv.app (A, B)

/-- The morphisms `f^*A ⊗ f^*B ⟶ f^*(A ⊗ B)` are compatible with the associators. -/
theorem pullbackTensorμ_associativity (A B E : SheafOfModules.{w'} (ringSheaf Y.O)) :
    pullbackTensorμ f A B ▷ f.pullbackModules.obj E ≫ pullbackTensorμ f (A ⊗ B) E ≫
        f.pullbackModules.map (α_ A B E).hom =
      (α_ (f.pullbackModules.obj A) (f.pullbackModules.obj B) (f.pullbackModules.obj E)).hom ≫
        f.pullbackModules.obj A ◁ pullbackTensorμ f B E ≫ pullbackTensorμ f A (B ⊗ E) :=
  inv_assoc_of_hom (f.pullbackModules.mapIso (α_ A B E))
    ((pullbackTensorIso f).app (A, ((sheafTensor Y.O).obj B).obj E))
    (((sheafTensor X.O).obj (f.pullbackModules.obj A)).mapIso ((pullbackTensorIso f).app (B, E)))
    ((pullbackTensorIso f).app (((sheafTensor Y.O).obj A).obj B, E))
    (((sheafTensor X.O).mapIso ((pullbackTensorIso f).app (A, B))).app (f.pullbackModules.obj E))
    (α_ (f.pullbackModules.obj A) (f.pullbackModules.obj B) (f.pullbackModules.obj E))
    (pullbackTensorIso_hom_associativity f A B E)

/-- The morphism `f^*A ⊗ f^*B ⟶ f^*(A ⊗ B)` is natural in `A`. -/
theorem pullbackTensorμ_natural_left {A A' : SheafOfModules.{w'} (ringSheaf Y.O)} (a : A ⟶ A')
    (B : SheafOfModules.{w'} (ringSheaf Y.O)) :
    f.pullbackModules.map a ▷ f.pullbackModules.obj B ≫ pullbackTensorμ f A' B =
      pullbackTensorμ f A B ≫ f.pullbackModules.map (a ▷ B) :=
  pullbackTensorIso_inv_naturality_fst f a B

/-- The morphism `f^*A ⊗ f^*B ⟶ f^*(A ⊗ B)` is natural in `B`. -/
theorem pullbackTensorμ_natural_right (A : SheafOfModules.{w'} (ringSheaf Y.O))
    {B B' : SheafOfModules.{w'} (ringSheaf Y.O)} (b : B ⟶ B') :
    f.pullbackModules.obj A ◁ f.pullbackModules.map b ≫ pullbackTensorμ f A B' =
      pullbackTensorμ f A B ≫ f.pullbackModules.map (A ◁ b) :=
  pullbackTensorIso_inv_naturality_snd f A b

/-- A square of isomorphisms commutes if the square of their inverses does. -/
private lemma inv_comp_eq_comp_inv {𝒞 : Type*} [Category* 𝒞] {A B A' B' : 𝒞} (e₁ : A ≅ B)
    (e₂ : A' ≅ B') {x : A ⟶ A'} {y : B ⟶ B'} (h : x ≫ e₂.hom = e₁.hom ≫ y) :
    e₁.inv ≫ x = y ≫ e₂.inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, h]

/-- The morphisms `f^*A ⊗ f^*B ⟶ f^*(A ⊗ B)` are compatible with the symmetries. -/
theorem pullbackTensorμ_braiding (A B : SheafOfModules.{w'} (ringSheaf Y.O)) :
    pullbackTensorμ f A B ≫ f.pullbackModules.map (β_ A B).hom =
      (β_ (f.pullbackModules.obj A) (f.pullbackModules.obj B)).hom ≫ pullbackTensorμ f B A := by
  rw [SheafOfModules.AnyUniverse.braiding_eq_sheafTensorBraiding,
    SheafOfModules.AnyUniverse.braiding_eq_sheafTensorBraiding]
  refine inv_comp_eq_comp_inv ((pullbackTensorIso f).app (A, B)) ((pullbackTensorIso f).app (B, A))
    (.trans (congrArg (fun z ↦ f.pullbackModules.map z ≫ (pullbackTensorIso f).hom.app (B, A))
      (congrArg Iso.hom (braiding_eq_tensorSheafBraiding Y.O.obj (ringSheaf Y.O).property A
        B)).symm)
      ((RingedToposPullback.braiding f A B).trans ?_))
  exact congrArg (fun z ↦ (pullbackTensorIso f).hom.app (A, B) ≫ z)
    (congrArg Iso.hom (braiding_eq_tensorSheafBraiding X.O.obj (ringSheaf X.O).property
      (f.pullbackModules.obj A) (f.pullbackModules.obj B)))

end DCAG.SheafOfModules

end
