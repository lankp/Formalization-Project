/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/
DerivedPullbackProjectionFormula.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/DerivedPullbackTensorCommShift.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/
DerivedPullbackTensorFlipCommShift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; two files in one; a shorter proof
for every derived tensor product; docstrings.
-/
module

public import Preliminaries.Categories.Functor.FlipObjOfUncurryIso
public import Preliminaries.Categories.MorphismProperty.NatIsoTransport
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackTensorOfToposHom
public import Preliminaries.CohomologyOnSites.DerivedPushforward.DerivedAdjunctionCommShift
public import Preliminaries.CohomologyOnSites.DerivedTensor.ComparisonCommShift

/-!
# The derived pull-back of a derived tensor product and the shift

Let `f : X ⟶ Y` be a morphism of ringed topoi and let `L` be an object of `D(O_Y)`. The isomorphism
`Lf^*(K ⊗^L L) ≅ Lf^*K ⊗^L Lf^*L` is natural in `K` and commutes with the shift in `K`.

For the proof let `L` be the class of a K-flat complex `P` of flat modules. For such complexes `K`
the isomorphism is the class of `f^* Tot(K ⊗ P) ≅ Tot(f^*K ⊗ f^*P)`. This isomorphism, the
morphism `Lf^*K ⟶ f^*K` and the isomorphism `K ⊗^L P ≅ Tot(K ⊗ P)` commute with the shift.

## Main definitions

* `DCAG.Cohomology.DerivedPullbackOfToposHom.derivedPullbackToPullback`: the natural transformation
  `Lf^*K ⟶ f^*K` of functors of a complex `K`.
* `DCAG.SheafOfModules.DerivedTensorProduct.tensorRightIso`: the isomorphism
  `K ⊗^L P ≅ Tot(K ⊗ P)` of functors of `K`, for a K-flat complex `P`.

## Main results

* `DCAG.Cohomology.DerivedPullbackOfToposHom.derivedPullbackTensorFlipObjIso_commShift`: the
  isomorphism commutes with the shift.

## References

* [Stacks Project, Tag 03EL](https://stacks.math.columbia.edu/tag/03EL)
* [Stacks Project, Tag 07A4](https://stacks.math.columbia.edu/tag/07A4)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CochainComplex.KFlatBifunctor (KFlat)
open DCAG.Sheaves.DerivedPullback.KFlatPullbackOfToposHom (pullbackComplex)
open DCAG.SheafOfModules.Tensor (ringSheaf sheafTensor)

universe c u v w d c'

attribute [local instance 2000] CategoryTheory.Abelian.hasBinaryBiproducts

namespace DCAG.SheafOfModules.DerivedTensorProduct

variable {X : RingedSite.{u, v, w}} [HasSheafify X.J AddCommGrpCat.{w}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasDerivedCategory.{d} (RingedSite.Modules.{u, v, w} X)]
  [(sheafTensor.{u, v, w, w, w} X.O).Additive]
  [∀ M, ((sheafTensor.{u, v, w, w, w} X.O).obj M).Additive]
  [∀ K L : CochainComplex (RingedSite.Modules.{u, v, w} X) ℤ,
    HomologicalComplex.HasMapBifunctor K L (sheafTensor X.O) (ComplexShape.up ℤ)]
  (T : DerivedTensorProduct.{u, v, w, d} X)

/-- The isomorphism `K ⊗^L L ≅ Tot(K ⊗ L)` for a K-flat complex `L` is natural in `K`. -/
theorem comparisonRight_naturality_left {K K' L : CochainComplex (RingedSite.Modules.{u, v, w} X) ℤ}
    (a : K ⟶ K') (hL : IsKFlat X.O L) :
    (T.tensor.map (DerivedCategory.Q.map a)).app (DerivedCategory.Q.obj L) ≫
        (T.comparisonRight K' L hL).hom =
      (T.comparisonRight K L hL).hom ≫ DerivedCategory.Q.map
        (HomologicalComplex.mapBifunctorMap a (𝟙 L) (sheafTensor X.O) (ComplexShape.up ℤ)) := by
  simpa using T.comparisonRight_naturality a (𝟙 L) hL hL

/-- The isomorphism `K ⊗^L P ≅ Tot(K ⊗ P)` of functors of `K`, for a K-flat complex `P`. -/
def tensorRightIso {P : CochainComplex (RingedSite.Modules.{u, v, w} X) ℤ} (hP : IsKFlat X.O P) :
    DerivedCategory.Q ⋙ T.tensor.flip.obj (DerivedCategory.Q.obj P) ≅
      (sheafTensor X.O).map₂CochainComplex.flip.obj P ⋙ DerivedCategory.Q :=
  NatIso.ofComponents (fun K ↦ T.comparisonRight K P hP)
    (fun a ↦ T.comparisonRight_naturality_left a hP)

/-- The isomorphism `K ⊗^L P ≅ Tot(K ⊗ P)` commutes with the shift in `K`. -/
instance tensorRightIso_commShift {P : CochainComplex (RingedSite.Modules.{u, v, w} X) ℤ}
    (hP : IsKFlat X.O P) : NatTrans.CommShift (T.tensorRightIso hP).hom ℤ := by
  let θ : DerivedCategory.Q ⋙ T.tensor.flip.obj (DerivedCategory.Q.obj P) ⟶
      (sheafTensor X.O).map₂CochainComplex.flip.obj P ⋙ DerivedCategory.Q :=
    { app := fun K ↦ T.toTensor K P
      naturality := fun K K' a ↦ by
        simp only [T.toTensor_eq_comparisonRight _ P hP]
        exact T.comparisonRight_naturality_left a hP }
  have : NatTrans.CommShift θ ℤ := T.toTensor_commShift₂.commShift_flipApp P
  exact NatTrans.commShift_of_eq (θ := θ)
    (NatTrans.ext (funext fun K ↦ (T.toTensor_eq_comparisonRight K P hP).symm))

end DCAG.SheafOfModules.DerivedTensorProduct

namespace CategoryTheory.NatTrans

/-- Let `η : F ⟶ G` and let `γ : qG ≅ H` commute with the shift, for an essentially surjective
functor `q`. If the composite `qF ⟶ H` commutes with the shift, then so does `η`. -/
private lemma commShift_of_whiskerLeft_comp {V C D : Type*} [Category* V] [Category* C]
    [Category* D] [HasShift V ℤ] [HasShift C ℤ] [HasShift D ℤ] (q : V ⥤ C) [q.EssSurj]
    [q.CommShift ℤ] {F G : C ⥤ D} [F.CommShift ℤ] [G.CommShift ℤ] {H : V ⥤ D} [H.CommShift ℤ]
    (η : F ⟶ G) (γ : q ⋙ G ⟶ H) (hγ : ∀ K, IsIso (γ.app K)) [NatTrans.CommShift γ ℤ] (θ : q ⋙ F ⟶ H)
    [NatTrans.CommShift θ ℤ] (h : Functor.whiskerLeft q η ≫ γ = θ) : NatTrans.CommShift η ℤ := by
  have := NatIso.isIso_of_isIso_app γ
  have : NatTrans.CommShift (asIso γ).hom ℤ := ‹NatTrans.CommShift γ ℤ›
  have : NatTrans.CommShift (Functor.whiskerLeft q η) ℤ :=
    NatTrans.commShift_of_eq (θ := θ ≫ (asIso γ).inv) (by simp [← h])
  exact NatTrans.commShift_of_whiskerLeft q η this

/-- Let `μ : L(x ⊗ y) ≅ Lx ⊗ Ly` be given on models by `m : F(K ⊗ P) ⟶ FK ⊗ FP`, up to the
isomorphisms `c : QK ⊗ QFP ≅ Q(K ⊗ FP)` and `c' : Q'K ⊗ Q'P ≅ Q'(K ⊗ P)` and the morphism
`φ : LQ' ⟶ QF`. If `c`, `c'`, `φ` and `m` commute with the shift in `K`, then so does `μ` in `x`,
for every `y ≅ Q'P`. -/
private lemma commShift_flipObjIsoOfUncurryIso {A A' D D' V : Type*} [Category* A] [Category* A']
    [Category* D] [Category* D'] [Category* V] [HasShift A ℤ] [HasShift A' ℤ] [HasShift D ℤ]
    [HasShift D' ℤ] [HasShift V ℤ] {T : D ⥤ D ⥤ D} {T' : D' ⥤ D' ⥤ D'} {L : D' ⥤ D} [L.CommShift ℤ]
    [∀ x, (T.flip.obj x).CommShift ℤ] [∀ x, (T'.flip.obj x).CommShift ℤ]
    [∀ {x y : D} (g : x ⟶ y), NatTrans.CommShift (T.flip.map g) ℤ]
    [∀ {x y : D'} (g : x ⟶ y), NatTrans.CommShift (T'.flip.map g) ℤ]
    (μ : Functor.uncurry.obj T' ⋙ L ≅ L.prod L ⋙ Functor.uncurry.obj T)
    {Q : A ⥤ D} {Q' : A' ⥤ D'} {F : A' ⥤ A} [Q.CommShift ℤ] [Q'.CommShift ℤ] [F.CommShift ℤ]
    (φ : Q' ⋙ L ⟶ F ⋙ Q) [NatTrans.CommShift φ ℤ]
    {P : A'} [IsIso (φ.app P)] {t : A ⥤ A} {t' : A' ⥤ A'} [t.CommShift ℤ] [t'.CommShift ℤ]
    (m : t' ⋙ F ⟶ F ⋙ t) [NatTrans.CommShift m ℤ]
    (c : Q ⋙ T.flip.obj (Q.obj (F.obj P)) ≅ t ⋙ Q) [NatTrans.CommShift c.hom ℤ]
    (c' : Q' ⋙ T'.flip.obj (Q'.obj P) ≅ t' ⋙ Q') [NatTrans.CommShift c'.hom ℤ]
    (j : V ⥤ A') [j.CommShift ℤ] [(j ⋙ Q').EssSurj] [∀ K, IsIso (φ.app (j.obj K))]
    (h : ∀ K, μ.hom.app (Q'.obj (j.obj K), Q'.obj P) ≫
        (T.map (φ.app (j.obj K))).app (L.obj (Q'.obj P)) ≫
          (T.obj (Q.obj (F.obj (j.obj K)))).map (φ.app P) ≫ c.hom.app (F.obj (j.obj K)) =
      L.map (c'.hom.app (j.obj K)) ≫ φ.app (t'.obj (j.obj K)) ≫ Q.map (m.app (j.obj K)))
    {x : D'} (e : Q'.obj P ≅ x) :
    NatTrans.CommShift (Functor.flipObjIsoOfUncurryIso μ x).hom ℤ := by
  refine commShift_of_whiskerLeft_comp (j ⋙ Q') _
    ((Functor.associator j Q' _).hom ≫ Functor.whiskerLeft j ((Functor.associator Q' L _).inv ≫
      Functor.whiskerRight φ (T.flip.obj (L.obj x)) ≫ (Functor.associator F Q _).hom ≫
        Functor.whiskerLeft F (Functor.whiskerLeft Q (T.flip.map (L.map e.inv ≫ φ.app P)) ≫ c.hom)))
    (fun K ↦ ?_)
    ((Functor.associator j Q' _).hom ≫ Functor.whiskerLeft j ((Functor.associator Q' _ L).inv ≫
      Functor.whiskerRight (Functor.whiskerLeft Q' (T'.flip.map e.inv) ≫ c'.hom) L ≫
        (Functor.associator t' Q' L).hom ≫ Functor.whiskerLeft t' φ ≫
          (Functor.associator t' F Q).inv ≫ Functor.whiskerRight m Q ≫
            (Functor.associator F t Q).hom)) ?_
  · have : IsIso (L.map e.inv ≫ φ.app P) := IsIso.comp_isIso' inferInstance inferInstance
    simp only [NatTrans.comp_app, Functor.associator_hom_app, Functor.associator_inv_app,
      Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.flip_obj_map, Functor.flip_map_app,
      Functor.comp_obj, Functor.flip_obj_obj, Category.id_comp]
    infer_instance
  · ext K
    have h₁ : L.map ((T'.obj (Q'.obj (j.obj K))).map e.inv) ≫
        μ.hom.app (Q'.obj (j.obj K), Q'.obj P) = μ.hom.app (Q'.obj (j.obj K), x) ≫
          (T.obj (L.obj (Q'.obj (j.obj K)))).map (L.map e.inv) := by
      simpa using μ.hom.naturality (Prod.mkHom (𝟙 (Q'.obj (j.obj K))) e.inv)
    have h₂ := (T.map (φ.app (j.obj K))).naturality (L.map e.inv)
    have h₃ : (Functor.flipObjIsoOfUncurryIso μ x).hom.app (Q'.obj (j.obj K)) =
      μ.hom.app (Q'.obj (j.obj K), x) := rfl
    simp [← h, h₃, reassoc_of% h₁, reassoc_of% h₂]
end CategoryTheory.NatTrans

namespace DCAG.Cohomology.DerivedPullbackOfToposHom

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] hasLeftDerivedFunctor_pullbackOnHomotopy

variable {X : RingedTopos.{u, c, u}} {Y : RingedTopos.{u, c', u}}
  [X.J.HasSheafCompose (forget RingCat.{u})] [Y.J.HasSheafCompose (forget RingCat.{u})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{u})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{u})]
  [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify Y.J AddCommGrpCat.{u}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify X.J (Type u)] [HasSheafify Y.J (Type u)]
  (f : RingedToposHom X Y)

/-- The natural transformation `Lf^*K ⟶ f^*K` of functors of a complex `K`. -/
def derivedPullbackToPullback :
    DerivedCategory.Q ⋙ derivedPullback f ⟶ pullbackComplex f ⋙ DerivedCategory.Q :=
  Functor.whiskerRight (DerivedCategory.quotientCompQhIso _).inv (derivedPullback f) ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft (HomotopyCategory.quotient _ _) (derivedPullbackComparison f) ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (f.toModulesHom.pullbackModules.mapHomotopyCategoryFactors
      (ComplexShape.up ℤ)).hom DerivedCategory.Qh ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft (pullbackComplex f) (DerivedCategory.quotientCompQhIso _).hom

/-- The morphism `Lf^*K ⟶ f^*K` is the one of the derived functor. -/
lemma derivedPullbackToPullback_app (K : CochainComplex (SheafOfModules.{u} (ringSheaf Y.O)) ℤ) :
    (derivedPullbackToPullback f).app K =
      (derivedPullback f).map ((DerivedCategory.quotientCompQhIso
          (SheafOfModules.{u} (ringSheaf Y.O))).inv.app K) ≫
        (derivedPullbackComparison f).app
          ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K) ≫
        (DerivedCategory.quotientCompQhIso (SheafOfModules.{u} (ringSheaf X.O))).hom.app
          ((pullbackComplex f).obj K) := by
  have h := DerivedCategory.Qh.map_id ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj
    ((pullbackComplex f).obj K))
  simp only [derivedPullbackToPullback, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Category.id_comp, Functor.mapHomotopyCategoryFactors, Quotient.lift.isLift_hom,
    Functor.comp_obj]
  exact congrArg (_ ≫ _ ≫ ·) ((congrArg (· ≫ _) h).trans (Category.id_comp _))

/-- For a K-flat complex `K` of flat modules `Lf^*K ⟶ f^*K` is the isomorphism `flatPullbackIso`. -/
lemma derivedPullbackToPullback_app_eq (K : CochainComplex (SheafOfModules.{u} (ringSheaf Y.O)) ℤ)
    (hK : flatKFlatComplexes Y K) :
    (derivedPullbackToPullback f).app K = (flatPullbackIso f K hK.1 hK.2).hom :=
  derivedPullbackToPullback_app f K

/-- The natural transformation `Lf^*K ⟶ f^*K` commutes with the shift. -/
instance derivedPullbackToPullback_commShift :
    NatTrans.CommShift (derivedPullbackToPullback f) ℤ := by
  unfold derivedPullbackToPullback
  infer_instance

/-- The isomorphism `f^* Tot(K ⊗ L) ≅ Tot(f^*K ⊗ f^*L)` of functors of `K`. -/
def pullbackTensorTotalComplexFlipObjIso
    (L : CochainComplex (SheafOfModules.{u} (ringSheaf Y.O)) ℤ) :
    (sheafTensor Y.O).map₂CochainComplex.flip.obj L ⋙ pullbackComplex f ≅
      pullbackComplex f ⋙
        (sheafTensor X.O).map₂CochainComplex.flip.obj ((pullbackComplex f).obj L) :=
  NatIso.ofComponents (fun K ↦ pullbackTensorTotalComplexIso f K L) (fun a ↦
    (pullbackTensorTotalComplexIso_hom_naturality f a (𝟙 L)).trans (congrArg
      (fun g ↦ _ ≫ HomologicalComplex.mapBifunctorMap _ g (sheafTensor X.O) (ComplexShape.up ℤ))
      ((pullbackComplex f).map_id L)))

/-- The isomorphism `f^* Tot(K ⊗ L) ≅ Tot(f^*K ⊗ f^*L)` commutes with the shift in `K`. -/
instance pullbackTensorTotalComplexFlipObjIso_commShift
    (L : CochainComplex (SheafOfModules.{u} (ringSheaf Y.O)) ℤ) :
    NatTrans.CommShift (pullbackTensorTotalComplexFlipObjIso f L).hom ℤ :=
  CochainComplex.commShift_of_ιMapBifunctor f.toModulesHom.pullbackModules
    (sheafTensor Y.O) (sheafTensor X.O) L (pullbackTensorTotalComplexFlipObjIso f L).hom
    (fun a b ↦ (DCAG.SheafOfModules.pullbackTensorIso f.toModulesHom).hom.app (a, b))
    (fun K p q n h ↦
      DCAG.Sheaves.DerivedPullback.ι_pullbackTensorTotalIso_hom f.toModulesHom K L p q n h)
    (fun K n _ _ _ h ↦ DCAG.Sheaves.DerivedPullback.hom_ext_pullbackTotal f.toModulesHom K L n h)

variable (TX : DCAG.SheafOfModules.DerivedTensorProduct.{c, u, u} X.toRingedSite)
  (TY : DCAG.SheafOfModules.DerivedTensorProduct.{c', u, u} Y.toRingedSite)

/-- If `r` is `x ≫ y ≫ q⁻¹`, then `l ≫ r⁻¹ ≫ x ≫ y` is `l ≫ q`. -/
private lemma trans_symm_hom_comp {C : Type*} [Category* C] {a b c d m : C} (l : a ≅ b) (r : c ≅ b)
    (q : b ≅ d) {x : c ⟶ m} {y : m ⟶ d} (hr : r.hom = x ≫ y ≫ q.inv) :
    (l ≪≫ r.symm).hom ≫ x ≫ y = l.hom ≫ q.hom := by
  rw [← cancel_mono q.inv]
  simp [← hr]

/-- For K-flat complexes `K` and `P` of flat modules the isomorphism
`Lf^*(K ⊗^L P) ≅ Lf^*K ⊗^L Lf^*P` is the class of `f^* Tot(K ⊗ P) ≅ Tot(f^*K ⊗ f^*P)`. -/
theorem derivedPullbackTensorIso_hom_app_comp_tensorRightIso
    {K P : CochainComplex (SheafOfModules.{u} (ringSheaf Y.O)) ℤ}
    (hK : flatKFlatComplexes Y K) (hP : flatKFlatComplexes Y P) :
    (derivedPullbackTensorIso f TX TY).hom.app (DerivedCategory.Q.obj K, DerivedCategory.Q.obj P) ≫
        (TX.tensor.map ((derivedPullbackToPullback f).app K)).app
          ((derivedPullback f).obj (DerivedCategory.Q.obj P)) ≫
        (TX.tensor.obj (DerivedCategory.Q.obj ((pullbackComplex f).obj K))).map
          ((derivedPullbackToPullback f).app P) ≫
        (TX.tensorRightIso (kFlat_pullbackComplex' f P hP.1 hP.2)).hom.app
          ((pullbackComplex f).obj K) =
      (derivedPullback f).map ((TY.tensorRightIso hP.1).hom.app K) ≫
        (derivedPullbackToPullback f).app
          (((sheafTensor Y.O).map₂CochainComplex.flip.obj P).obj K) ≫
        DerivedCategory.Q.map ((pullbackTensorTotalComplexFlipObjIso f P).hom.app K) := by
  let l := derivedPullbackTensorModelLeft f TY K P hK.1 hP.1 hK.2 hP.2
  let r := derivedPullbackTensorModelRight f TX K P hK.1 hP.1 hK.2 hP.2
  have hX : (TX.tensorRightIso (kFlat_pullbackComplex' f P hP.1 hP.2)).hom.app
      ((pullbackComplex f).obj K) = (TX.comparison _ _ (kFlat_pullbackComplex' f K hK.1 hK.2)
        (kFlat_pullbackComplex' f P hP.1 hP.2)).hom :=
    congrArg Iso.hom (TX.comparisonRight_eq_comparison _ _ _ _)
  have hY : (TY.tensorRightIso hP.1).hom.app K = (TY.comparison K P hK.1 hP.1).hom :=
    congrArg Iso.hom (TY.comparisonRight_eq_comparison _ _ _ _)
  have hl : l.hom = (derivedPullback f).map (TY.comparison K P hK.1 hP.1).hom ≫
      (derivedPullbackToPullback f).app (HomologicalComplex.mapBifunctor K P _ _) :=
    congrArg (_ ≫ ·) (derivedPullbackToPullback_app f _).symm
  rw [derivedPullbackTensorIso_hom_app_model f TX TY K P hK.1 hP.1 hK.2 hP.2, hX, hY,
    derivedPullbackToPullback_app_eq f K hK, derivedPullbackToPullback_app_eq f P hP]
  refine (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans ((trans_symm_hom_comp l r
    (DerivedCategory.Q.mapIso (pullbackTensorTotalComplexIso f K P)) rfl).trans ?_)
  rw [hl]
  exact Category.assoc _ _ _

/-- **The isomorphism `Lf^*(K ⊗^L L) ≅ Lf^*K ⊗^L Lf^*L` commutes with the shift in `K`.** -/
theorem derivedPullbackTensorFlipObjIso_commShift
    (L : DerivedCategory (SheafOfModules.{u} (ringSheaf Y.O))) :
    letI := TX.commShift_left
    letI := TY.commShift_left
    NatTrans.CommShift
      (Functor.flipObjIsoOfUncurryIso (derivedPullbackTensorIso f TX TY) L).hom ℤ := by
  let := TX.commShift_left
  let := TY.commShift_left
  obtain ⟨P, hP, ⟨e⟩⟩ := exists_flatKFlatComplexes_iso L
  have : ((flatKFlatComplexes Y).ι ⋙ DerivedCategory.Q).EssSurj := ⟨fun M ↦ by
    obtain ⟨K, hK, ⟨e'⟩⟩ := exists_flatKFlatComplexes_iso M
    exact ⟨⟨K, hK⟩, ⟨e'⟩⟩⟩
  have hφ (K) (hK : flatKFlatComplexes Y K) : IsIso ((derivedPullbackToPullback f).app K) := by
    rw [derivedPullbackToPullback_app_eq f K hK]
    infer_instance
  have := hφ P hP
  have (K : (flatKFlatComplexes Y).FullSubcategory) :
      IsIso ((derivedPullbackToPullback f).app ((flatKFlatComplexes Y).ι.obj K)) := hφ _ K.property
  have := TX.tensorRightIso_commShift (kFlat_pullbackComplex' f P hP.1 hP.2)
  have := TY.tensorRightIso_commShift hP.1
  have {M N} (g : M ⟶ N) : NatTrans.CommShift (TX.tensor.flip.map g) ℤ :=
    TX.commShift₂.commShift_flip_map g
  have {M N} (g : M ⟶ N) : NatTrans.CommShift (TY.tensor.flip.map g) ℤ :=
    TY.commShift₂.commShift_flip_map g
  exact NatTrans.commShift_flipObjIsoOfUncurryIso (derivedPullbackTensorIso f TX TY)
    (derivedPullbackToPullback f) (pullbackTensorTotalComplexFlipObjIso f P).hom
    (TX.tensorRightIso (kFlat_pullbackComplex' f P hP.1 hP.2)) (TY.tensorRightIso hP.1)
    (flatKFlatComplexes Y).ι
    (fun K ↦ derivedPullbackTensorIso_hom_app_comp_tensorRightIso f TX TY K.property hP) e

/-- The isomorphism `Lf^*(K ⊗^L L) ≅ Lf^*K ⊗^L Lf^*L` commutes with the shift in `K`, for derived
tensor products and an isomorphism `e` that are equal to the given ones. -/
theorem derivedPullbackTensorFlipObjIso_commShift_of_eq
    (TX : DCAG.SheafOfModules.DerivedTensorProduct X.toRingedSite)
    (TY : DCAG.SheafOfModules.DerivedTensorProduct Y.toRingedSite)
    (hX : TX = DCAG.SheafOfModules.canonicalDerivedTensorProduct X.toRingedSite)
    (hY : TY = DCAG.SheafOfModules.canonicalDerivedTensorProduct Y.toRingedSite)
    (e : Functor.uncurry.obj TY.tensor ⋙ derivedPullback f ≅
      (derivedPullback f).prod (derivedPullback f) ⋙ Functor.uncurry.obj TX.tensor)
    (he : e = derivedPullbackTensorIso f TX TY)
    (L : DerivedCategory (SheafOfModules.{u} (ringSheaf Y.O))) :
    letI := TX.commShift_left
    letI := TY.commShift_left
    NatTrans.CommShift (Functor.flipObjIsoOfUncurryIso e L).hom ℤ := by
  subst hX hY he
  exact derivedPullbackTensorFlipObjIso_commShift f _ _ L

end DCAG.Cohomology.DerivedPullbackOfToposHom

end
