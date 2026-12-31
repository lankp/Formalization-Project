/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/
DerivedPullbackTensorAssociativity.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/DerivedPullbackTensorComposition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; the statement on models, with the
models as a category; docstrings.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackTensorOfToposHom
public import Preliminaries.CohomologyOnSites.DerivedTensor.AssociativityGeneral

/-!
# The derived pull-back of a tensor product on K-flat complexes of flat modules

Let `f : X ⟶ Y` be a morphism of ringed topoi. The K-flat complexes of flat `O_Y`-modules are a
category with a tensor product, and `f^*` is a functor to the K-flat complexes of flat
`O_X`-modules. Every object of `D(O_Y)` is the class of such a complex. On these complexes `Lf^*`,
the derived tensor products and the isomorphism `Lf^*(K ⊗^L L) ≅ Lf^*K ⊗^L Lf^*L` are given by the
constructions for complexes.

## Main definitions

* `DCAG.Cohomology.DerivedPullbackOfToposHom.flatTensor`: the tensor product of two K-flat
  complexes of flat modules.
* `DCAG.Cohomology.DerivedPullbackOfToposHom.flatPullback`: the functor `f^*` on these complexes.

## Main results

* `DCAG.Cohomology.DerivedPullbackOfToposHom.derivedPullbackTensorIso_hom_app_comp_comparison`

## References

* [Stacks Project, Tag 07A4](https://stacks.math.columbia.edu/tag/07A4)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open CochainComplex.KFlatBifunctor (KFlat)
open DCAG.Sheaves.DerivedPullback
open DCAG.Sheaves.DerivedPullback.KFlatPullbackOfToposHom (pullbackComplex
  isFlat_pullbackComplex_X)
open DCAG.SheafOfModules.Tensor (ringSheaf sheafTensor)

namespace DCAG.Cohomology.DerivedPullbackOfToposHom

universe u c c'

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance] hasLeftDerivedFunctor_pullbackOnHomotopy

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
  [HasSheafify X.J (Type u)] [HasSheafify Y.J (Type u)]
  (f : RingedToposHom X Y)

variable (Y) in
/-- The functor from the K-flat complexes of flat modules to `D(O_Y)`. -/
abbrev flatQ : (flatKFlatComplexes Y).FullSubcategory ⥤
    DerivedCategory (SheafOfModules.{u} (ringSheaf Y.O)) :=
  (flatKFlatComplexes Y).ι ⋙ DerivedCategory.Q

omit [Y.J.HasSheafCompose (forget RingCat.{u})] [Y.J.HasSheafCompose (forget AddCommGrpCat.{u})]
  [HasSheafify Y.J (Type u)] in
variable (Y) in
/-- Every object of `D(O_Y)` is the class of a K-flat complex of flat modules. -/
instance flatQ_essSurj : (flatQ Y).EssSurj where
  mem_essImage L := by
    obtain ⟨N, hN, ⟨e⟩⟩ := exists_flatKFlatComplexes_iso L
    exact ⟨⟨N, hN⟩, ⟨e⟩⟩

variable (Y) in
/-- The tensor product of two K-flat complexes of flat modules. -/
def flatTensor (K M : (flatKFlatComplexes Y).FullSubcategory) :
    (flatKFlatComplexes Y).FullSubcategory :=
  ⟨K.obj ⊗ M.obj, DCAG.SheafOfModules.kFlat_tensorComplex Y.O K.2.1 M.2.1,
    isFlat_tensorComplex_X Y.O K.obj M.obj K.2.2 M.2.2⟩

/-- The functor `f^*` on K-flat complexes of flat modules. -/
def flatPullback : (flatKFlatComplexes Y).FullSubcategory ⥤
    (flatKFlatComplexes X).FullSubcategory :=
  ObjectProperty.lift _ ((flatKFlatComplexes Y).ι ⋙ pullbackComplex f) fun K ↦
    ⟨kFlat_pullbackComplex' f K.obj K.2.1 K.2.2, isFlat_pullbackComplex_X f K.obj K.2.2⟩

/-- The isomorphism `Lf^*K ≅ f^*K`. -/
def flatPullbackQIso (K : (flatKFlatComplexes Y).FullSubcategory) :
    (derivedPullback f).obj ((flatQ Y).obj K) ≅ (flatQ X).obj ((flatPullback f).obj K) :=
  flatPullbackIso f K.obj K.2.1 K.2.2

/-- The isomorphism `Lf^*K ≅ f^*K` is natural. -/
lemma flatPullbackQIso_naturality {K M : (flatKFlatComplexes Y).FullSubcategory} (g : K ⟶ M) :
    (derivedPullback f).map ((flatQ Y).map g) ≫ (flatPullbackQIso f M).hom =
      (flatPullbackQIso f K).hom ≫ (flatQ X).map ((flatPullback f).map g) :=
  flatPullbackIso_naturality f g.hom K.2.1 M.2.1 K.2.2 M.2.2

/-- The isomorphism `f^*(K ⊗ M) ≅ f^*K ⊗ f^*M`, as a morphism. -/
def flatPullbackTensor (K M : (flatKFlatComplexes Y).FullSubcategory) :
    (flatPullback f).obj (flatTensor Y K M) ⟶
      flatTensor X ((flatPullback f).obj K) ((flatPullback f).obj M) :=
  ObjectProperty.homMk (pullbackTensorTotalComplexIso f K.obj M.obj).hom

section Tensor

variable (TY : DCAG.SheafOfModules.DerivedTensorProduct.{c', u, u} Y.toRingedSite)

/-- The isomorphism `K ⊗^L M ≅ K ⊗ M`. -/
def flatTensorQIso (K M : (flatKFlatComplexes Y).FullSubcategory) :
    (TY.tensor.obj ((flatQ Y).obj K)).obj ((flatQ Y).obj M) ≅ (flatQ Y).obj (flatTensor Y K M) :=
  TY.comparison K.obj M.obj K.2.1 M.2.1

omit [Y.J.HasSheafCompose (forget RingCat.{u})] [Y.J.HasSheafCompose (forget AddCommGrpCat.{u})]
  [HasSheafify Y.J (Type u)] in
/-- The isomorphism `K ⊗^L M ≅ K ⊗ M` is natural. -/
lemma flatTensorQIso_naturality {K₁ K₂ M₁ M₂ : (flatKFlatComplexes Y).FullSubcategory}
    (g : K₁ ⟶ K₂) (h : M₁ ⟶ M₂) :
    (TY.tensor.map ((flatQ Y).map g)).app ((flatQ Y).obj M₁) ≫
        (TY.tensor.obj ((flatQ Y).obj K₂)).map ((flatQ Y).map h) ≫ (flatTensorQIso TY K₂ M₂).hom =
      (flatTensorQIso TY K₁ M₁).hom ≫ (flatQ Y).map
        (ObjectProperty.homMk (g.hom ⊗ₘ h.hom) : flatTensor Y K₁ M₁ ⟶ flatTensor Y K₂ M₂) :=
  TY.comparison_naturality g.hom h.hom K₁.2.1 K₂.2.1 M₁.2.1 M₂.2.1

end Tensor

variable (TX : DCAG.SheafOfModules.DerivedTensorProduct.{c, u, u} X.toRingedSite)
  (TY : DCAG.SheafOfModules.DerivedTensorProduct.{c', u, u} Y.toRingedSite)

/-- The morphism `Lf^*(K ⊗^L M) ⟶ Lf^*K ⊗^L Lf^*M`. -/
def derivedPullbackTensorHom (A B : DerivedCategory (SheafOfModules.{u} (ringSheaf Y.O))) :
    (derivedPullback f).obj ((TY.tensor.obj A).obj B) ⟶
      (TX.tensor.obj ((derivedPullback f).obj A)).obj ((derivedPullback f).obj B) :=
  (derivedPullbackTensorIso f TX TY).hom.app (A, B)

/-- An equation `x = l ≫ (a ≫ e ≫ q⁻¹)⁻¹` without the inverses. -/
private lemma comp_eq_of_eq_trans_symm {C : Type*} [Category* C] {A B E G H : C} {x : A ⟶ B}
    {l : A ≅ E} {a : B ≅ G} {e : G ≅ H} {q : E ≅ H}
    (h : x = (l ≪≫ (a ≪≫ e ≪≫ q.symm).symm).hom) : x ≫ a.hom ≫ e.hom = l.hom ≫ q.hom := by
  rw [h]
  simp

/-- For K-flat complexes of flat modules, `Lf^*(K ⊗^L L) ≅ Lf^*K ⊗^L Lf^*L` is given by
`f^* Tot(K ⊗ L) ≅ Tot(f^*K ⊗ f^*L)`. -/
theorem derivedPullbackTensorIso_hom_app_comp_comparison
    (K L : CochainComplex (SheafOfModules.{u} (ringSheaf Y.O)) ℤ)
    (hK : KFlat (sheafTensor Y.O) K) (hL : KFlat (sheafTensor Y.O) L)
    (hflatK : ∀ i : ℤ, SheafOfModules.IsFlat.{u, c', u, u} (O := Y.O) (K.X i))
    (hflatL : ∀ i : ℤ, SheafOfModules.IsFlat.{u, c', u, u} (O := Y.O) (L.X i)) :
    (derivedPullbackTensorIso f TX TY).hom.app
        (DerivedCategory.Q.obj K, DerivedCategory.Q.obj L) ≫
      (Functor.uncurry.obj TX.tensor).map
          (Prod.mkHom (flatPullbackIso f K hK hflatK).hom (flatPullbackIso f L hL hflatL).hom) ≫
        (TX.comparison ((pullbackComplex f).obj K) ((pullbackComplex f).obj L)
          (kFlat_pullbackComplex' f K hK hflatK) (kFlat_pullbackComplex' f L hL hflatL)).hom =
      (derivedPullback f).map (TY.comparison K L hK hL).hom ≫
        (flatPullbackIso f (HomologicalComplex.mapBifunctor K L (sheafTensor Y.O)
            (ComplexShape.up ℤ)) (DCAG.SheafOfModules.kFlat_tensorComplex Y.O hK hL)
          (isFlat_tensorComplex_X Y.O K L hflatK hflatL)).hom ≫
        DerivedCategory.Q.map (pullbackTensorTotalComplexIso f K L).hom :=
  (comp_eq_of_eq_trans_symm
    (derivedPullbackTensorIso_hom_app_model f TX TY K L hK hL hflatK hflatL)).trans
      (Category.assoc _ _ _)

/-- The morphism `Lf^*(K ⊗^L M) ⟶ Lf^*K ⊗^L Lf^*M` for K-flat complexes of flat modules. -/
theorem derivedPullbackTensorHom_flatQ (K M : (flatKFlatComplexes Y).FullSubcategory) :
    derivedPullbackTensorHom f TX TY ((flatQ Y).obj K) ((flatQ Y).obj M) ≫
        (TX.tensor.map (flatPullbackQIso f K).hom).app _ ≫
          (TX.tensor.obj _).map (flatPullbackQIso f M).hom ≫ (flatTensorQIso TX _ _).hom =
      (derivedPullback f).map (flatTensorQIso TY K M).hom ≫ (flatPullbackQIso f _).hom ≫
        (flatQ X).map (flatPullbackTensor f K M) := by
  have h : derivedPullbackTensorHom f TX TY ((flatQ Y).obj K) ((flatQ Y).obj M) ≫
        ((TX.tensor.map (flatPullbackQIso f K).hom).app _ ≫
          (TX.tensor.obj _).map (flatPullbackQIso f M).hom) ≫ (flatTensorQIso TX _ _).hom =
      (derivedPullback f).map (flatTensorQIso TY K M).hom ≫ (flatPullbackQIso f _).hom ≫
        (flatQ X).map (flatPullbackTensor f K M) :=
    derivedPullbackTensorIso_hom_app_comp_comparison f TX TY K.obj M.obj K.2.1 M.2.1 K.2.2 M.2.2
  simpa only [Category.assoc] using h

/-- The morphism `Lf^*(A ⊗^L B) ⟶ Lf^*A ⊗^L Lf^*B` is natural. -/
lemma derivedPullbackTensorHom_naturality
    {A A' B B' : DerivedCategory (SheafOfModules.{u} (ringSheaf Y.O))} (a : A ⟶ A')
    (b : B ⟶ B') :
    (derivedPullback f).map ((TY.tensor.map a).app B ≫ (TY.tensor.obj A').map b) ≫
        derivedPullbackTensorHom f TX TY A' B' =
      derivedPullbackTensorHom f TX TY A B ≫
        (TX.tensor.map ((derivedPullback f).map a)).app ((derivedPullback f).obj B) ≫
          (TX.tensor.obj ((derivedPullback f).obj A')).map ((derivedPullback f).map b) :=
  (derivedPullbackTensorIso f TX TY).hom.naturality ((a, b) : ((A, B) : _ × _) ⟶ (A', B'))

/-- The morphism `Lf^*(A ⊗^L B) ⟶ Lf^*A ⊗^L Lf^*B` is natural in `A`. -/
lemma derivedPullbackTensorHom_naturality_left
    {A A' : DerivedCategory (SheafOfModules.{u} (ringSheaf Y.O))} (a : A ⟶ A')
    (B : DerivedCategory (SheafOfModules.{u} (ringSheaf Y.O))) :
    (derivedPullback f).map ((TY.tensor.map a).app B) ≫ derivedPullbackTensorHom f TX TY A' B =
      derivedPullbackTensorHom f TX TY A B ≫
        (TX.tensor.map ((derivedPullback f).map a)).app ((derivedPullback f).obj B) := by
  simpa only [CategoryTheory.Functor.map_id, Category.comp_id] using
    derivedPullbackTensorHom_naturality f TX TY a (𝟙 B)

/-- The morphism `Lf^*(A ⊗^L B) ⟶ Lf^*A ⊗^L Lf^*B` is natural in `B`. -/
lemma derivedPullbackTensorHom_naturality_right
    (A : DerivedCategory (SheafOfModules.{u} (ringSheaf Y.O)))
    {B B' : DerivedCategory (SheafOfModules.{u} (ringSheaf Y.O))} (b : B ⟶ B') :
    (derivedPullback f).map ((TY.tensor.obj A).map b) ≫ derivedPullbackTensorHom f TX TY A B' =
      derivedPullbackTensorHom f TX TY A B ≫
        (TX.tensor.obj ((derivedPullback f).obj A)).map ((derivedPullback f).map b) := by
  simpa only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] using
    derivedPullbackTensorHom_naturality f TX TY (𝟙 A) b

end DCAG.Cohomology.DerivedPullbackOfToposHom

end
