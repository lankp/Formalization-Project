/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/DerivedPullbackTensorComparison.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/DerivedPullbackTensorOfToposHom.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/
DerivedPullbackTensorTotalSquare.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/PullbackTensorAlongASiteMorphism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; joined; shorter statements;
docstrings.
-/
module

public import Preliminaries.CohomologyOfSheaves.KFlat.TensorProduct
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackOfToposHom
public import Preliminaries.CohomologyOnSites.DerivedPullback.FlatTensorComplex
public import Preliminaries.CohomologyOnSites.DerivedPullback.KFlatModels
public import Preliminaries.CohomologyOnSites.DerivedPullback.PullbackTensorComplex
public import Preliminaries.CohomologyOnSites.DerivedPushforward.PullbackInvertsQuasiIsoOfToposHom
public import Preliminaries.CohomologyOnSites.DerivedTensor.Interface
public import Preliminaries.ModulesOnSites.LocallyRingedSites.Morphisms

/-!
# The derived pull-back of a derived tensor product

Let `f : X ⟶ Y` be a morphism of ringed topoi. For `K` and `L` in `D(O_Y)` there is a natural
isomorphism `Lf^*(K ⊗^L L) ≅ Lf^*K ⊗^L Lf^*L`. For K-flat complexes of flat modules both sides are
the class of `f^* Tot(K ⊗ L) ≅ Tot(f^*K ⊗ f^*L)`, because `Tot(K ⊗ L)`, `f^*K` and `f^*L` are again
K-flat complexes of flat modules. These complexes localize to `D(O_Y)`, so the isomorphism extends.

## Main definitions

* `DCAG.Cohomology.DerivedPullbackOfToposHom.flatPullbackIso`: `Lf^*K ≅ f^*K` for a K-flat complex
  `K` of flat modules.
* `DCAG.Cohomology.DerivedPullbackOfToposHom.derivedPullbackTensorIso`: the isomorphism
  `Lf^*(K ⊗^L L) ≅ Lf^*K ⊗^L Lf^*L`.

## Main results

* `DCAG.Cohomology.DerivedPullbackOfToposHom.derivedPullbackTensorIso_hom_app_model`

## Implementation notes

The isomorphism is one of functors on `D(O_Y) × D(O_Y)`, so it is natural in both variables.

## References

* [Stacks Project, Tag 06YY](https://stacks.math.columbia.edu/tag/06YY)
* [Stacks Project, Tag 07A4](https://stacks.math.columbia.edu/tag/07A4)
* [Stacks Project, Tag 0G7E](https://stacks.math.columbia.edu/tag/0G7E)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CochainComplex.KFlatBifunctor (KFlat)
open DCAG.Cohomology.DerivedPullbackPushforwardAdjunction (IsKFlat hasResolutions_isKFlat)
open DCAG.Sheaves.DerivedPullback
open DCAG.Sheaves.DerivedPullback.KFlatPullbackOfToposHom (pullbackComplex kFlat_pullbackComplex)
open DCAG.SheafOfModules.Tensor (ringSheaf sheafTensor)

namespace DCAG.Cohomology.DerivedPullbackOfToposHom

universe u c c'

section Squares

variable {C D : Type*} [Category* C] [Category* D]

/-- Two commutative squares give one for the composites. -/
private lemma trans_naturality {A A' B B' E E' : C} {u : A ⟶ A'} {v : B ⟶ B'} {w : E ⟶ E'}
    {e : A ≅ B} {e' : A' ≅ B'} {i : B ≅ E} {i' : B' ≅ E'} (he : u ≫ e'.hom = e.hom ≫ v)
    (hi : v ≫ i'.hom = i.hom ≫ w) : u ≫ (e' ≪≫ i').hom = (e ≪≫ i).hom ≫ w := by
  rw [Iso.trans_hom, reassoc_of% he, hi, Iso.trans_hom, Category.assoc]

/-- Two commutative squares with the same target give one for the induced isomorphisms. -/
private lemma trans_symm_naturality {A B E A' B' E' : C} {u : A ⟶ A'} {v : B ⟶ B'} {w : E ⟶ E'}
    {e : A ≅ E} {e' : A' ≅ E'} {i : B ≅ E} {i' : B' ≅ E'} (he : u ≫ e'.hom = e.hom ≫ w)
    (hi : v ≫ i'.hom = i.hom ≫ w) : u ≫ (e' ≪≫ i'.symm).hom = (e ≪≫ i.symm).hom ≫ v := by
  rw [← cancel_mono i'.hom]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id, he, hi,
    Iso.inv_hom_id_assoc]

/-- Isomorphisms `F(A') ≅ G(A')` that are natural for `g'` give isomorphisms `F(A) ≅ G(A)` that are
natural for `g`, if `g` and `g'` correspond under `A ≅ A'` and `B ≅ B'`. -/
private lemma conj_naturality (F G : C ⥤ D) {A B A' B' : C} (eA : A ≅ A') (eB : B ≅ B')
    (α : F.obj A' ≅ G.obj A') (β : F.obj B' ≅ G.obj B') (g : A ⟶ B) (g' : A' ⟶ B')
    (hg : g ≫ eB.hom = eA.hom ≫ g') (hg' : F.map g' ≫ β.hom = α.hom ≫ G.map g') :
    F.map g ≫ (F.mapIso eB ≪≫ β ≪≫ (G.mapIso eB).symm).hom =
      (F.mapIso eA ≪≫ α ≪≫ (G.mapIso eA).symm).hom ≫ G.map g := by
  have hgi : eA.inv ≫ g = g' ≫ eB.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, hg]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Functor.mapIso_inv, Category.assoc]
  rw [← F.map_comp_assoc, hg, F.map_comp_assoc, reassoc_of% hg', ← G.map_comp, ← G.map_comp, hgi]

/-- The composite of `eA`, `g` and the inverse of `eB`, followed by `eB`. -/
private lemma conj_hom_comp {A B A' B' : C} (eA : A ≅ A') (eB : B ≅ B') (g : A' ≅ B') :
    (eA ≪≫ g ≪≫ eB.symm).hom ≫ eB.hom = eA.hom ≫ g.hom := by
  simp

end Squares

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance] hasLeftDerivedFunctor_pullbackOnHomotopy

attribute [local instance 2000] CategoryTheory.Abelian.hasBinaryBiproducts

variable {X : RingedTopos.{u, c, u}} {Y : RingedTopos.{u, c', u}}
  [X.J.HasSheafCompose (forget RingCat.{u})] [Y.J.HasSheafCompose (forget RingCat.{u})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{u})] [Y.J.HasSheafCompose (forget AddCommGrpCat.{u})]
  [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify Y.J AddCommGrpCat.{u}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify X.J (Type u)] [HasSheafify Y.J (Type u)]
  (f : RingedToposHom X Y)

/-- The isomorphism `Lf^*K ≅ f^*K` for a K-flat complex `K` of flat modules. -/
def flatPullbackIso (K : CochainComplex (SheafOfModules.{u} (ringSheaf Y.O)) ℤ)
    (hK : KFlat (sheafTensor Y.O) K)
    (hflat : ∀ i : ℤ, SheafOfModules.IsFlat.{u, c', u, u} (O := Y.O) (K.X i)) :
    (derivedPullback f).obj (DerivedCategory.Q.obj K) ≅
      DerivedCategory.Q.obj ((pullbackComplex f).obj K) :=
  (derivedPullback f).mapIso ((DerivedCategory.quotientCompQhIso
      (SheafOfModules.{u} (ringSheaf Y.O))).app K).symm ≪≫
    (@asIso _ _ _ _ ((derivedPullbackComparison f).app
        ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K))
      (isIso_derivedPullbackComparison_app f (IsKFlat (Y := Y)) (hasResolutions_isKFlat (Y := Y))
        (pullbackInvertsQuasiIso_isKFlat f) _ ⟨hK, hflat⟩) ≪≫
      (DerivedCategory.quotientCompQhIso (SheafOfModules.{u} (ringSheaf X.O))).app
        ((pullbackComplex f).obj K))

/-- The isomorphism `Lf^*K ≅ f^*K` as a composite. -/
lemma flatPullbackIso_hom_eq (K : CochainComplex (SheafOfModules.{u} (ringSheaf Y.O)) ℤ)
    (hK : KFlat (sheafTensor Y.O) K)
    (hflat : ∀ i : ℤ, SheafOfModules.IsFlat.{u, c', u, u} (O := Y.O) (K.X i)) :
    (flatPullbackIso f K hK hflat).hom =
      (derivedPullback f).map ((DerivedCategory.quotientCompQhIso
          (SheafOfModules.{u} (ringSheaf Y.O))).inv.app K) ≫
        (derivedPullbackComparison f).app
          ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K) ≫
        (DerivedCategory.quotientCompQhIso (SheafOfModules.{u} (ringSheaf X.O))).hom.app
          ((pullbackComplex f).obj K) := rfl

/-- The isomorphism `Lf^*K ≅ f^*K` is natural in `K`. -/
lemma flatPullbackIso_naturality
    {K L : CochainComplex (SheafOfModules.{u} (ringSheaf Y.O)) ℤ} (a : K ⟶ L)
    (hK : KFlat (sheafTensor Y.O) K) (hL : KFlat (sheafTensor Y.O) L)
    (hflatK : ∀ i : ℤ, SheafOfModules.IsFlat.{u, c', u, u} (O := Y.O) (K.X i))
    (hflatL : ∀ i : ℤ, SheafOfModules.IsFlat.{u, c', u, u} (O := Y.O) (L.X i)) :
    (derivedPullback f).map (DerivedCategory.Q.map a) ≫ (flatPullbackIso f L hL hflatL).hom =
      (flatPullbackIso f K hK hflatK).hom ≫
        DerivedCategory.Q.map ((pullbackComplex f).map a) := by
  have hY : (derivedPullback f).map (DerivedCategory.Q.map a) ≫ (derivedPullback f).map
        ((DerivedCategory.quotientCompQhIso (SheafOfModules.{u} (ringSheaf Y.O))).inv.app L) =
      (derivedPullback f).map
          ((DerivedCategory.quotientCompQhIso (SheafOfModules.{u} (ringSheaf Y.O))).inv.app K) ≫
        (derivedPullback f).map (DerivedCategory.Qh.map
          ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map a)) := by
    rw [← Functor.map_comp, ← Functor.map_comp, DerivedCategory.quotientCompQhIso_inv_naturality]
  exact trans_naturality hY (trans_naturality ((derivedPullbackComparison f).naturality
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map a))
    (DerivedCategory.quotientCompQhIso_hom_naturality
      (C := SheafOfModules.{u} (ringSheaf X.O)) ((pullbackComplex f).map a)))

/-- The pull-back of a K-flat complex of flat modules is K-flat. -/
theorem kFlat_pullbackComplex' (K : CochainComplex (SheafOfModules.{u} (ringSheaf Y.O)) ℤ)
    (hK : KFlat (sheafTensor Y.O) K)
    (hflat : ∀ i : ℤ, SheafOfModules.IsFlat.{u, c', u, u} (O := Y.O) (K.X i)) :
    KFlat (sheafTensor X.O) ((pullbackComplex f).obj K) :=
  kFlat_pullbackComplex f K hK hflat

variable (TX : DCAG.SheafOfModules.DerivedTensorProduct.{c, u, u} X.toRingedSite)
  (TY : DCAG.SheafOfModules.DerivedTensorProduct.{c', u, u} Y.toRingedSite)

section Models

variable (K L : CochainComplex (SheafOfModules.{u} (ringSheaf Y.O)) ℤ)
  (hK : KFlat (sheafTensor Y.O) K) (hL : KFlat (sheafTensor Y.O) L)
  (hflatK : ∀ i : ℤ, SheafOfModules.IsFlat.{u, c', u, u} (O := Y.O) (K.X i))
  (hflatL : ∀ i : ℤ, SheafOfModules.IsFlat.{u, c', u, u} (O := Y.O) (L.X i))

/-- The isomorphism `Lf^*(K ⊗^L L) ≅ f^* Tot(K ⊗ L)` for K-flat complexes of flat modules. -/
def derivedPullbackTensorModelLeft :
    (derivedPullback f).obj
        ((TY.tensor.obj (DerivedCategory.Q.obj K)).obj (DerivedCategory.Q.obj L)) ≅
      DerivedCategory.Q.obj ((pullbackComplex f).obj
        (HomologicalComplex.mapBifunctor K L (sheafTensor Y.O) (ComplexShape.up ℤ))) :=
  (derivedPullback f).mapIso (TY.comparison K L hK hL) ≪≫
    flatPullbackIso f (HomologicalComplex.mapBifunctor K L (sheafTensor Y.O) (ComplexShape.up ℤ))
      (DCAG.SheafOfModules.kFlat_tensorComplex Y.O hK hL)
      (isFlat_tensorComplex_X Y.O K L hflatK hflatL)

/-- The isomorphism `Lf^*K ⊗^L Lf^*L ≅ f^* Tot(K ⊗ L)` for K-flat complexes of flat modules. -/
def derivedPullbackTensorModelRight :
    (TX.tensor.obj ((derivedPullback f).obj (DerivedCategory.Q.obj K))).obj
        ((derivedPullback f).obj (DerivedCategory.Q.obj L)) ≅
      DerivedCategory.Q.obj ((pullbackComplex f).obj
        (HomologicalComplex.mapBifunctor K L (sheafTensor Y.O) (ComplexShape.up ℤ))) :=
  (Functor.uncurry.obj TX.tensor).mapIso
      ((flatPullbackIso f K hK hflatK).prod (flatPullbackIso f L hL hflatL)) ≪≫
    TX.comparison ((pullbackComplex f).obj K) ((pullbackComplex f).obj L)
        (kFlat_pullbackComplex' f K hK hflatK) (kFlat_pullbackComplex' f L hL hflatL) ≪≫
      (DerivedCategory.Q.mapIso (pullbackTensorTotalComplexIso f K L)).symm

/-- The isomorphism `Lf^*(K ⊗^L L) ≅ Lf^*K ⊗^L Lf^*L` for K-flat complexes of flat modules. -/
def derivedPullbackTensorModelIso :
    (Functor.uncurry.obj TY.tensor ⋙ derivedPullback f).obj
        (DerivedCategory.Q.obj K, DerivedCategory.Q.obj L) ≅
      ((derivedPullback f).prod (derivedPullback f) ⋙ Functor.uncurry.obj TX.tensor).obj
        (DerivedCategory.Q.obj K, DerivedCategory.Q.obj L) :=
  derivedPullbackTensorModelLeft f TY K L hK hL hflatK hflatL ≪≫
    (derivedPullbackTensorModelRight f TX K L hK hL hflatK hflatL).symm

end Models

section Naturality

variable {K K' L L' : CochainComplex (SheafOfModules.{u} (ringSheaf Y.O)) ℤ}
  (a : K ⟶ K') (b : L ⟶ L')
  (hK : KFlat (sheafTensor Y.O) K) (hK' : KFlat (sheafTensor Y.O) K')
  (hL : KFlat (sheafTensor Y.O) L) (hL' : KFlat (sheafTensor Y.O) L')
  (hflatK : ∀ i : ℤ, SheafOfModules.IsFlat.{u, c', u, u} (O := Y.O) (K.X i))
  (hflatK' : ∀ i : ℤ, SheafOfModules.IsFlat.{u, c', u, u} (O := Y.O) (K'.X i))
  (hflatL : ∀ i : ℤ, SheafOfModules.IsFlat.{u, c', u, u} (O := Y.O) (L.X i))
  (hflatL' : ∀ i : ℤ, SheafOfModules.IsFlat.{u, c', u, u} (O := Y.O) (L'.X i))

/-- The isomorphism `Lf^*(K ⊗^L L) ≅ f^* Tot(K ⊗ L)` is natural. -/
private lemma derivedPullbackTensorModelLeft_naturality :
    (Functor.uncurry.obj TY.tensor ⋙ derivedPullback f).map
        ((DerivedCategory.Q.map a, DerivedCategory.Q.map b) :
          ((DerivedCategory.Q.obj K, DerivedCategory.Q.obj L) : _ × _) ⟶
            (DerivedCategory.Q.obj K', DerivedCategory.Q.obj L')) ≫
        (derivedPullbackTensorModelLeft f TY K' L' hK' hL' hflatK' hflatL').hom =
      (derivedPullbackTensorModelLeft f TY K L hK hL hflatK hflatL).hom ≫
        DerivedCategory.Q.map ((pullbackComplex f).map
          (HomologicalComplex.mapBifunctorMap a b (sheafTensor Y.O) (ComplexShape.up ℤ))) := by
  have h : (Functor.uncurry.obj TY.tensor ⋙ derivedPullback f).map
        ((DerivedCategory.Q.map a, DerivedCategory.Q.map b) :
          ((DerivedCategory.Q.obj K, DerivedCategory.Q.obj L) : _ × _) ⟶
            (DerivedCategory.Q.obj K', DerivedCategory.Q.obj L')) ≫
        (derivedPullback f).map (TY.comparison K' L' hK' hL').hom =
      (derivedPullback f).map (TY.comparison K L hK hL).hom ≫
        (derivedPullback f).map (DerivedCategory.Q.map
          (HomologicalComplex.mapBifunctorMap a b (sheafTensor Y.O) (ComplexShape.up ℤ))) := by
    rw [Functor.comp_map, Functor.uncurry_obj_map, ← Functor.map_comp, ← Functor.map_comp,
      Category.assoc]
    exact congrArg (derivedPullback f).map (TY.comparison_naturality a b hK hK' hL hL')
  exact trans_naturality h (flatPullbackIso_naturality f
    (HomologicalComplex.mapBifunctorMap a b (sheafTensor Y.O) (ComplexShape.up ℤ))
    (DCAG.SheafOfModules.kFlat_tensorComplex Y.O hK hL)
    (DCAG.SheafOfModules.kFlat_tensorComplex Y.O hK' hL')
    (isFlat_tensorComplex_X Y.O K L hflatK hflatL)
    (isFlat_tensorComplex_X Y.O K' L' hflatK' hflatL'))

/-- The isomorphism `Lf^*K ⊗^L Lf^*L ≅ f^* Tot(K ⊗ L)` is natural. -/
private lemma derivedPullbackTensorModelRight_naturality :
    ((derivedPullback f).prod (derivedPullback f) ⋙ Functor.uncurry.obj TX.tensor).map
        ((DerivedCategory.Q.map a, DerivedCategory.Q.map b) :
          ((DerivedCategory.Q.obj K, DerivedCategory.Q.obj L) : _ × _) ⟶
            (DerivedCategory.Q.obj K', DerivedCategory.Q.obj L')) ≫
        (derivedPullbackTensorModelRight f TX K' L' hK' hL' hflatK' hflatL').hom =
      (derivedPullbackTensorModelRight f TX K L hK hL hflatK hflatL).hom ≫
        DerivedCategory.Q.map ((pullbackComplex f).map
          (HomologicalComplex.mapBifunctorMap a b (sheafTensor Y.O) (ComplexShape.up ℤ))) := by
  have h : ((derivedPullback f).prod (derivedPullback f)).map
        ((DerivedCategory.Q.map a, DerivedCategory.Q.map b) :
          ((DerivedCategory.Q.obj K, DerivedCategory.Q.obj L) : _ × _) ⟶
            (DerivedCategory.Q.obj K', DerivedCategory.Q.obj L')) ≫
        ((flatPullbackIso f K' hK' hflatK').prod (flatPullbackIso f L' hL' hflatL')).hom =
      ((flatPullbackIso f K hK hflatK).prod (flatPullbackIso f L hL hflatL)).hom ≫
        ((DerivedCategory.Q.map ((pullbackComplex f).map a),
          DerivedCategory.Q.map ((pullbackComplex f).map b)) :
          ((DerivedCategory.Q.obj ((pullbackComplex f).obj K),
            DerivedCategory.Q.obj ((pullbackComplex f).obj L)) : _ × _) ⟶
          (DerivedCategory.Q.obj ((pullbackComplex f).obj K'),
            DerivedCategory.Q.obj ((pullbackComplex f).obj L'))) :=
    Prod.ext (flatPullbackIso_naturality f a hK hK' hflatK hflatK')
      (flatPullbackIso_naturality f b hL hL' hflatL hflatL')
  exact trans_naturality ((Functor.uncurry.obj TX.tensor).map_commSq ⟨h⟩).w
    (trans_naturality ((Category.assoc _ _ _).trans (TX.comparison_naturality
        ((pullbackComplex f).map a) ((pullbackComplex f).map b)
        (kFlat_pullbackComplex' f K hK hflatK) (kFlat_pullbackComplex' f K' hK' hflatK')
        (kFlat_pullbackComplex' f L hL hflatL) (kFlat_pullbackComplex' f L' hL' hflatL')))
      (CommSq.vert_inv (DerivedCategory.Q.map_commSq
        ⟨pullbackTensorTotalComplexIso_hom_naturality f a b⟩)).w)

/-- The isomorphism `Lf^*(K ⊗^L L) ≅ Lf^*K ⊗^L Lf^*L` for K-flat complexes of flat modules is
natural. -/
private lemma derivedPullbackTensorModelIso_naturality :
    (Functor.uncurry.obj TY.tensor ⋙ derivedPullback f).map
        ((DerivedCategory.Q.map a, DerivedCategory.Q.map b) :
          ((DerivedCategory.Q.obj K, DerivedCategory.Q.obj L) : _ × _) ⟶
            (DerivedCategory.Q.obj K', DerivedCategory.Q.obj L')) ≫
        (derivedPullbackTensorModelIso f TX TY K' L' hK' hL' hflatK' hflatL').hom =
      (derivedPullbackTensorModelIso f TX TY K L hK hL hflatK hflatL).hom ≫
        ((derivedPullback f).prod (derivedPullback f) ⋙ Functor.uncurry.obj TX.tensor).map
          ((DerivedCategory.Q.map a, DerivedCategory.Q.map b) :
            ((DerivedCategory.Q.obj K, DerivedCategory.Q.obj L) : _ × _) ⟶
              (DerivedCategory.Q.obj K', DerivedCategory.Q.obj L')) :=
  trans_symm_naturality
    (derivedPullbackTensorModelLeft_naturality f TY a b hK hK' hL hL' hflatK hflatK' hflatL hflatL')
    (derivedPullbackTensorModelRight_naturality f TX a b hK hK' hL hL' hflatK hflatK' hflatL
      hflatL')

end Naturality

/-- The isomorphism for K-flat complexes of flat modules, as one of functors of the pair. -/
def flatKFlatModelPairsTensorIso :
    flatKFlatModelPairsQ Y ⋙ Functor.uncurry.obj TY.tensor ⋙ derivedPullback f ≅
      flatKFlatModelPairsQ Y ⋙ (derivedPullback f).prod (derivedPullback f) ⋙
        Functor.uncurry.obj TX.tensor :=
  NatIso.ofComponents
    (fun P ↦ (Functor.uncurry.obj TY.tensor ⋙ derivedPullback f).mapIso
        (flatKFlatModelPairsIso Y P) ≪≫
      derivedPullbackTensorModelIso f TX TY P.1.obj.as P.2.obj.as
        P.1.property.1 P.2.property.1 P.1.property.2 P.2.property.2 ≪≫
      (((derivedPullback f).prod (derivedPullback f) ⋙ Functor.uncurry.obj TX.tensor).mapIso
        (flatKFlatModelPairsIso Y P)).symm)
    (fun {P R} g ↦ by
      exact conj_naturality (Functor.uncurry.obj TY.tensor ⋙ derivedPullback f)
        ((derivedPullback f).prod (derivedPullback f) ⋙ Functor.uncurry.obj TX.tensor)
        (flatKFlatModelPairsIso Y P) (flatKFlatModelPairsIso Y R)
        (derivedPullbackTensorModelIso f TX TY P.1.obj.as P.2.obj.as
          P.1.property.1 P.2.property.1 P.1.property.2 P.2.property.2)
        (derivedPullbackTensorModelIso f TX TY R.1.obj.as R.2.obj.as
          R.1.property.1 R.2.property.1 R.1.property.2 R.2.property.2)
        ((flatKFlatModelPairsQ Y).map g) _ (flatKFlatModelPairsIso_naturality Y g)
        (derivedPullbackTensorModelIso_naturality f TX TY g.1.hom.out g.2.hom.out
          P.1.property.1 R.1.property.1 P.2.property.1 R.2.property.1
          P.1.property.2 R.1.property.2 P.2.property.2 R.2.property.2))

/-- **Tag 07A4.** The isomorphism `Lf^*(K ⊗^L L) ≅ Lf^*K ⊗^L Lf^*L`, natural in the objects `K` and
`L` of `D(O_Y)`. -/
@[stacks 07A4]
def derivedPullbackTensorIso :
    Functor.uncurry.obj TY.tensor ⋙ derivedPullback f ≅
      (derivedPullback f).prod (derivedPullback f) ⋙ Functor.uncurry.obj TX.tensor :=
  letI := flatKFlatModelPairsQ_isLocalization Y
  Localization.liftNatIso (flatKFlatModelPairsQ Y) (flatKFlatModelPairsW Y) _ _ _ _
    (h₁ := ⟨Iso.refl _⟩) (h₂ := ⟨Iso.refl _⟩) (flatKFlatModelPairsTensorIso f TX TY)

/-- The isomorphism `Lf^*(K ⊗^L L) ≅ Lf^*K ⊗^L Lf^*L` on a pair of models. -/
private lemma derivedPullbackTensorIso_hom_app_modelPair
    (P : (IsKFlat (Y := Y)).FullSubcategory × (IsKFlat (Y := Y)).FullSubcategory) :
    (derivedPullbackTensorIso f TX TY).hom.app ((flatKFlatModelPairsQ Y).obj P) =
      (flatKFlatModelPairsTensorIso f TX TY).hom.app P := by
  have := flatKFlatModelPairsQ_isLocalization Y
  rw [derivedPullbackTensorIso, Localization.liftNatIso_hom, Localization.liftNatTrans_app]
  simp

/-- For K-flat complexes of flat modules, the isomorphism `Lf^*(K ⊗^L L) ≅ Lf^*K ⊗^L Lf^*L` is given
by `f^* Tot(K ⊗ L) ≅ Tot(f^*K ⊗ f^*L)`. -/
lemma derivedPullbackTensorIso_hom_app_model
    (K L : CochainComplex (SheafOfModules.{u} (ringSheaf Y.O)) ℤ)
    (hK : KFlat (sheafTensor Y.O) K) (hL : KFlat (sheafTensor Y.O) L)
    (hflatK : ∀ i : ℤ, SheafOfModules.IsFlat.{u, c', u, u} (O := Y.O) (K.X i))
    (hflatL : ∀ i : ℤ, SheafOfModules.IsFlat.{u, c', u, u} (O := Y.O) (L.X i)) :
    (derivedPullbackTensorIso f TX TY).hom.app
        (DerivedCategory.Q.obj K, DerivedCategory.Q.obj L) =
      (derivedPullbackTensorModelIso f TX TY K L hK hL hflatK hflatL).hom := by
  let P : (IsKFlat (Y := Y)).FullSubcategory × (IsKFlat (Y := Y)).FullSubcategory :=
    (⟨(HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K, ⟨hK, hflatK⟩⟩,
      ⟨(HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj L, ⟨hL, hflatL⟩⟩)
  have h := (derivedPullbackTensorIso f TX TY).hom.naturality (flatKFlatModelPairsIso Y P).hom
  rw [derivedPullbackTensorIso_hom_app_modelPair f TX TY] at h
  refine (cancel_epi ((Functor.uncurry.obj TY.tensor ⋙ derivedPullback f).mapIso
    (flatKFlatModelPairsIso Y P)).hom).1 (h.trans ?_)
  exact conj_hom_comp ((Functor.uncurry.obj TY.tensor ⋙ derivedPullback f).mapIso
      (flatKFlatModelPairsIso Y P))
    (((derivedPullback f).prod (derivedPullback f) ⋙ Functor.uncurry.obj TX.tensor).mapIso
      (flatKFlatModelPairsIso Y P))
    (derivedPullbackTensorModelIso f TX TY K L hK hL hflatK hflatL)

end DCAG.Cohomology.DerivedPullbackOfToposHom

end
