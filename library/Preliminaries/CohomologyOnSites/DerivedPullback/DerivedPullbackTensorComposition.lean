/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/
DerivedPullbackTensorComposition.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/DerivedPullbackTensorTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; joined; by a general lemma on
tensor products computed on models; docstrings.
-/
module

public import Preliminaries.Categories.Adjunction.CounitHomExt
public import Preliminaries.Categories.Localization.TensorOnModels
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaBaseChange
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackTensorModels
public import Preliminaries.CohomologyOnSites.DerivedPullback.FlatTensorPullback
public import Preliminaries.CohomologyOnSites.DerivedPullback.PullbackTensorComplexComposition
public import Preliminaries.SheavesOfModules.Duality.AffineProjectionFormula

/-!
# The derived pull-back of a tensor product along a composite

Let `f : X ⟶ Y` and `g : Y ⟶ Z` be morphisms of ringed topoi. The isomorphism
`Lh^*(K ⊗^L L) ≅ Lh^*K ⊗^L Lh^*L` for `h = gf` is the composite of those for `g` and `f`, after the
identification `Lf^* Lg^* ≅ Lh^*`. If two morphisms `φ` and `ψ` have isomorphic functors
`φ^* ≅ ψ^*`, compatible with tensor products, then `Lφ^* ≅ Lψ^*` is compatible with the derived
tensor products. Both statements hold on K-flat complexes of flat modules, so they hold in general.

## Main results

* `DCAG.Cohomology.DerivedPullbackOfToposHom.derivedPullbackTensorIso_comp`
* `DCAG.Cohomology.DerivedPullbackOfToposHom.derivedPullbackTensorIso_transport`

## References

* [Stacks Project, Tag 07A4](https://stacks.math.columbia.edu/tag/07A4)
* [Stacks Project, Tag 0D6D](https://stacks.math.columbia.edu/tag/0D6D)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open scoped CategoryTheory.Prod
open CochainComplex.KFlatBifunctor (KFlat)
open DCAG.Cohomology.DerivedPullbackCompositionOfToposHom
open DCAG.Sheaves.DerivedPullback (pullbackComplexFunctor pullbackTensorTotalIso)
open DCAG.Sheaves.DerivedPullback.KFlatPullbackOfToposHom (pullbackComplex isFlat_pullbackComplex_X)
open DCAG.SheafOfModules.Tensor (ringSheaf sheafTensor)

namespace DCAG.Cohomology.DerivedPullbackOfToposHom

universe u c c' c''

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance] hasLeftDerivedFunctor_pullbackOnHomotopy

attribute [local instance] SheafOfModules.monoidalCategorySheafTensor
  SheafOfModules.symmetricCategorySheafTensor SheafOfModules.monoidalPreadditiveSheafTensor
  CochainComplex.symmetricCategory

section Composite

variable {X : RingedTopos.{u, c, u}} {Y : RingedTopos.{u, c', u}} {Z : RingedTopos.{u, c'', u}}
  [X.J.HasSheafCompose (forget RingCat.{u})] [Y.J.HasSheafCompose (forget RingCat.{u})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{u})] [Y.J.HasSheafCompose (forget AddCommGrpCat.{u})]
  [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify Y.J AddCommGrpCat.{u}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [Z.J.HasSheafCompose (forget RingCat.{u})]
  [Z.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [Z.J.HasSheafCompose (forget AddCommGrpCat.{u})]
  [HasSheafify Z.J AddCommGrpCat.{u}] [Z.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify X.J (Type u)] [HasSheafify Y.J (Type u)] [HasSheafify Z.J (Type u)]
  (f : RingedToposHom X Y) (g : RingedToposHom Y Z)

/-- Four commutative squares give one for the composites. -/
private lemma comp_square {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {P₁ P₂ P₃ P₄ P₇ P₉ : D} {A₀ A₅ A₆ A₈ : C} {c : F.obj A₀ ⟶ P₁} {q : P₁ ⟶ P₂} {e : P₂ ⟶ P₃}
    {r : P₃ ⟶ P₄} {b : A₀ ⟶ A₅} {c' : F.obj A₅ ⟶ P₂} {a : A₅ ⟶ A₆} {e' : F.obj A₆ ⟶ P₇}
    {k : P₇ ⟶ P₃} {s : A₆ ⟶ A₈} {s' : A₈ ⟶ A₆} {r' : P₇ ⟶ P₉} {k' : P₉ ⟶ P₄}
    (h₁ : c ≫ q = F.map b ≫ c') (h₂ : c' ≫ e = F.map a ≫ e' ≫ k) (hs : s ≫ s' = 𝟙 A₆)
    (h₃ : k ≫ r = r' ≫ k') :
    c ≫ q ≫ e ≫ r = F.map (b ≫ a ≫ s) ≫ (F.map s' ≫ e' ≫ r') ≫ k' := by
  rw [reassoc_of% h₁, reassoc_of% h₂, h₃]
  simp only [Functor.map_comp, Category.assoc]
  rw [← F.map_comp_assoc s s', hs, F.map_id, Category.id_comp]

/-- For a K-flat complex `K` of flat modules, `Lf^* Lg^* K ≅ L(gf)^* K` is given by
`f^* g^* K ≅ (gf)^* K`. -/
lemma derivedPullbackCompIso_hom_app_flatPullbackIso
    (K : CochainComplex (SheafOfModules.{u} (ringSheaf Z.O)) ℤ) (hK : KFlat (sheafTensor Z.O) K)
    (hflat : ∀ i : ℤ, SheafOfModules.IsFlat.{u, c'', u, u} (O := Z.O) (K.X i)) :
    (derivedPullbackCompIso f g).hom.app (DerivedCategory.Q.obj K) ≫
        (flatPullbackIso (g.comp f) K hK hflat).hom =
      (derivedPullback f).map (flatPullbackIso g K hK hflat).hom ≫
        (flatPullbackIso f ((pullbackComplex g).obj K) (kFlat_pullbackComplex' g K hK hflat)
          (isFlat_pullbackComplex_X g K hflat)).hom ≫
        DerivedCategory.Q.map (pullbackComplexCompIso f g K).hom := by
  have h₁ := (derivedPullbackCompIso f g).hom.naturality ((DerivedCategory.quotientCompQhIso
    (SheafOfModules.{u} (ringSheaf Z.O))).inv.app K)
  have h₂ := derivedPullbackCompComparison_app_comp_derivedPullbackComparison_app f g
    ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K)
  have hs := (DerivedCategory.quotientCompQhIso (SheafOfModules.{u} (ringSheaf Y.O))).hom_inv_id_app
    ((pullbackComplex g).obj K)
  have h₃ : DerivedCategory.Qh.map ((pullbackMapHomotopyCompIso f g).hom.app
        ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K)) ≫
      (DerivedCategory.quotientCompQhIso (SheafOfModules.{u} (ringSheaf X.O))).hom.app
        ((pullbackComplex (g.comp f)).obj K) =
      (DerivedCategory.quotientCompQhIso (SheafOfModules.{u} (ringSheaf X.O))).hom.app
          ((pullbackComplex f).obj ((pullbackComplex g).obj K)) ≫
        DerivedCategory.Q.map (pullbackComplexCompIso f g K).hom :=
    (DerivedCategory.quotientCompQhIso (SheafOfModules.{u} (ringSheaf X.O))).hom.naturality
      (pullbackComplexCompIso f g K).hom
  rw [flatPullbackIso_hom_eq, flatPullbackIso_hom_eq, flatPullbackIso_hom_eq]
  exact comp_square (derivedPullback f) h₁.symm h₂ hs h₃

variable (TX : DCAG.SheafOfModules.DerivedTensorProduct.{c, u, u} X.toRingedSite)
  (TY : DCAG.SheafOfModules.DerivedTensorProduct.{c', u, u} Y.toRingedSite)
  (TZ : DCAG.SheafOfModules.DerivedTensorProduct.{c'', u, u} Z.toRingedSite)

/-- The composite `Lf^* Lg^*(K ⊗^L M) ⟶ Lf^* Lg^*K ⊗^L Lf^* Lg^*M` for K-flat complexes of flat
modules. -/
private theorem comp_tensorHom_flatQ (K M : (flatKFlatComplexes Z).FullSubcategory) :
    ((derivedPullback f).map (derivedPullbackTensorHom g TY TZ ((flatQ Z).obj K)
      ((flatQ Z).obj M)) ≫
          derivedPullbackTensorHom f TX TY _ _) ≫
        (TX.tensor.map ((derivedPullback f).map (flatPullbackQIso g K).hom ≫
          (flatPullbackQIso f _).hom)).app _ ≫
        (TX.tensor.obj _).map ((derivedPullback f).map (flatPullbackQIso g M).hom ≫
          (flatPullbackQIso f _).hom) ≫ (flatTensorQIso TX _ _).hom =
      (derivedPullback f).map ((derivedPullback g).map (flatTensorQIso TZ K M).hom) ≫
        ((derivedPullback f).map (flatPullbackQIso g _).hom ≫ (flatPullbackQIso f _).hom) ≫
          (flatQ X).map ((flatPullback f).map (flatPullbackTensor g K M) ≫
            flatPullbackTensor f _ _) :=
  TensorOnModels.comp (T₁ := TZ.tensor) (T₂ := TY.tensor) (T₃ := TX.tensor)
    (L₁ := derivedPullback g) (L₂ := derivedPullback f) (Q₁ := flatQ Z) (Q₂ := flatQ Y)
    (Q₃ := flatQ X) (G₁ := flatPullback g) (G₂ := flatPullback f) (t₁ := flatTensor Z)
    (t₂ := flatTensor Y) (t₃ := flatTensor X) (c₁ := flatTensorQIso TZ) (c₂ := flatTensorQIso TY)
    (c₃ := flatTensorQIso TX) (μ₁ := derivedPullbackTensorHom g TY TZ)
    (μ₂ := derivedPullbackTensorHom f TX TY) (φ₁ := flatPullbackQIso g) (φ₂ := flatPullbackQIso f)
    (m₁ := flatPullbackTensor g) (m₂ := flatPullbackTensor f) (flatPullbackQIso_naturality f)
    (derivedPullbackTensorHom_naturality f TX TY) (derivedPullbackTensorHom_flatQ g TY TZ)
    (derivedPullbackTensorHom_flatQ f TX TY) K M

/-- The compatibility of `F(K ⊗ M) ⟶ F(K) ⊗ F(M)` with composites passes to full subcategories. -/
private lemma subMap_comp {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E] {P : ObjectProperty C}
    {Q : ObjectProperty D} {R : ObjectProperty E} (hP : ∀ {K M}, P K → P M → P (K ⊗ M))
    (hQ : ∀ {K M}, Q K → Q M → Q (K ⊗ M)) (hR : ∀ {K M}, R K → R M → R (K ⊗ M)) (F : C ⥤ D)
    (G : D ⥤ E) (H : C ⥤ E) (hF : ∀ K, P K → Q (F.obj K)) (hG : ∀ K, Q K → R (G.obj K))
    (hH : ∀ K, P K → R (H.obj K)) (μF : ∀ K M : C, F.obj (K ⊗ M) ⟶ F.obj K ⊗ F.obj M)
    (μG : ∀ K M : D, G.obj (K ⊗ M) ⟶ G.obj K ⊗ G.obj M)
    (μH : ∀ K M : C, H.obj (K ⊗ M) ⟶ H.obj K ⊗ H.obj M) (κ : ∀ K, G.obj (F.obj K) ⟶ H.obj K)
    (h : ∀ K M : C, κ (K ⊗ M) ≫ μH K M = G.map (μF K M) ≫ μG _ _ ≫ (κ K ⊗ₘ κ M))
    (K M : P.FullSubcategory) :
    (ObjectProperty.homMk (κ (K.obj ⊗ M.obj)) :
        (subFunctor G hG).obj ((subFunctor F hF).obj (subTensor hP K M)) ⟶
          (subFunctor H hH).obj (subTensor hP K M)) ≫ subMap hP hR H hH μH K M =
      ((subFunctor G hG).map (subMap hP hQ F hF μF K M) ≫ subMap hQ hR G hG μG _ _) ≫
        (ObjectProperty.homMk (κ K.obj ⊗ₘ κ M.obj) :
          subTensor hR ((subFunctor G hG).obj ((subFunctor F hF).obj K))
              ((subFunctor G hG).obj ((subFunctor F hF).obj M)) ⟶
            subTensor hR ((subFunctor H hH).obj K) ((subFunctor H hH).obj M)) :=
  ObjectProperty.hom_ext _ ((h K.obj M.obj).trans (Category.assoc _ _ _).symm)

/-- The morphism `f^* g^* K ⟶ (gf)^* K` for K-flat complexes of flat modules. -/
private def flatPullbackComp (K : (flatKFlatComplexes Z).FullSubcategory) :
    (flatPullback g ⋙ flatPullback f).obj K ⟶ (flatPullback (g.comp f)).obj K :=
  ObjectProperty.homMk (pullbackComplexCompIso f g K.obj).hom

private theorem flatPullbackComp_flatQ (K : (flatKFlatComplexes Z).FullSubcategory) :
    (derivedPullbackCompIso f g).hom.app ((flatQ Z).obj K) ≫ (flatPullbackQIso (g.comp f) K).hom =
      ((derivedPullback f).map (flatPullbackQIso g K).hom ≫ (flatPullbackQIso f _).hom) ≫
        (flatQ X).map (flatPullbackComp f g K) :=
  (derivedPullbackCompIso_hom_app_flatPullbackIso f g K.obj K.2.1 K.2.2).trans
    (Category.assoc _ _ _).symm

omit [HasSheafify X.J (Type u)] [HasSheafify Y.J (Type u)] [HasSheafify Z.J (Type u)] in
private lemma pullbackTensorHom_comp
    (K M : CochainComplex (SheafOfModules.{u} (ringSheaf Z.O)) ℤ) :
    (pullbackComplexCompIso f g (K ⊗ M)).hom ≫ pullbackTensorHom (g.comp f) K M =
      (pullbackComplex f).map (pullbackTensorHom g K M) ≫ pullbackTensorHom f _ _ ≫
        ((pullbackComplexCompIso f g K).hom ⊗ₘ (pullbackComplexCompIso f g M).hom) :=
  pullbackTensorTotalComplexIso_comp f g K M

/-- The morphism `f^* g^* K ⟶ (gf)^* K` in the general form. -/
private abbrev modelComp (K : (flatKFlatComplexes Z).FullSubcategory) :
    (modelPullback f).obj ((modelPullback g).obj K) ⟶ (modelPullback (g.comp f)).obj K :=
  ObjectProperty.homMk (pullbackComplexCompIso f g K.obj).hom

/-- The morphism `flatPullbackComp ⊗ flatPullbackComp` in the general form. -/
private abbrev modelCompTensor (K M : (flatKFlatComplexes Z).FullSubcategory) :
    modelTensor X ((modelPullback f).obj ((modelPullback g).obj K))
        ((modelPullback f).obj ((modelPullback g).obj M)) ⟶
      modelTensor X ((modelPullback (g.comp f)).obj K) ((modelPullback (g.comp f)).obj M) :=
  ObjectProperty.homMk
    ((pullbackComplexCompIso f g K.obj).hom ⊗ₘ (pullbackComplexCompIso f g M.obj).hom)

private lemma flatPullbackComp_tensor_left (K M : (flatKFlatComplexes Z).FullSubcategory) :
    flatPullbackComp f g (flatTensor Z K M) ≫ flatPullbackTensor (g.comp f) K M =
      modelComp f g (modelTensor Z K M) ≫ modelMap (g.comp f) K M :=
  rfl

private lemma flatPullbackComp_tensor_right (K M : (flatKFlatComplexes Z).FullSubcategory) :
    ((flatPullback f).map (flatPullbackTensor g K M) ≫ flatPullbackTensor f _ _) ≫
        (ObjectProperty.homMk ((flatPullbackComp f g K).hom ⊗ₘ (flatPullbackComp f g M).hom) :
          flatTensor X _ _ ⟶ flatTensor X _ _) =
      ((modelPullback f).map (modelMap g K M) ≫
          modelMap f ((modelPullback g).obj K) ((modelPullback g).obj M)) ≫
        modelCompTensor f g K M :=
  rfl

private lemma modelComp_tensor (K M : (flatKFlatComplexes Z).FullSubcategory) :
    modelComp f g (modelTensor Z K M) ≫ modelMap (g.comp f) K M =
      ((modelPullback f).map (modelMap g K M) ≫
          modelMap f ((modelPullback g).obj K) ((modelPullback g).obj M)) ≫
        modelCompTensor f g K M :=
  subMap_comp (P := flatKFlatComplexes Z) (Q := flatKFlatComplexes Y) (R := flatKFlatComplexes X)
    (flatKFlatComplexes_tensor Z) (flatKFlatComplexes_tensor Y) (flatKFlatComplexes_tensor X)
    (pullbackComplex g) (pullbackComplex f) (pullbackComplex (g.comp f))
    (flatKFlatComplexes_pullback g) (flatKFlatComplexes_pullback f)
    (flatKFlatComplexes_pullback (g.comp f)) (pullbackTensorHom g) (pullbackTensorHom f)
    (pullbackTensorHom (g.comp f)) (fun K ↦ (pullbackComplexCompIso f g K).hom)
    (pullbackTensorHom_comp f g) K M

private theorem flatPullbackComp_tensor (K M : (flatKFlatComplexes Z).FullSubcategory) :
    flatPullbackComp f g (flatTensor Z K M) ≫ flatPullbackTensor (g.comp f) K M =
      ((flatPullback f).map (flatPullbackTensor g K M) ≫ flatPullbackTensor f _ _) ≫
        (ObjectProperty.homMk ((flatPullbackComp f g K).hom ⊗ₘ (flatPullbackComp f g M).hom) :
          flatTensor X _ _ ⟶ flatTensor X _ _) :=
  (flatPullbackComp_tensor_left f g K M).trans
    ((modelComp_tensor f g K M).trans (flatPullbackComp_tensor_right f g K M).symm)

/-- The compatibility with composites for K-flat complexes of flat modules. -/
private theorem comp_flatQ (K M : (flatKFlatComplexes Z).FullSubcategory) :
    (derivedPullbackCompIso f g).hom.app
          ((TZ.tensor.obj ((flatQ Z).obj K)).obj ((flatQ Z).obj M)) ≫
        derivedPullbackTensorHom (g.comp f) TX TZ ((flatQ Z).obj K) ((flatQ Z).obj M) =
      ((derivedPullback f).map (derivedPullbackTensorHom g TY TZ _ _) ≫
          derivedPullbackTensorHom f TX TY _ _) ≫
        (TX.tensor.map ((derivedPullbackCompIso f g).hom.app _)).app _ ≫
          (TX.tensor.obj _).map ((derivedPullbackCompIso f g).hom.app _) :=
  TensorOnModels.transformation (t := flatTensor Z) (t' := flatTensor X) TZ.tensor TX.tensor
    (flatQ Z) (flatTensorQIso TZ) (L₁ := derivedPullback g ⋙ derivedPullback f)
    (derivedPullbackCompIso f g).hom (Q' := flatQ X) (G₁ := flatPullback g ⋙ flatPullback f)
    (G₂ := flatPullback (g.comp f)) (flatTensorQIso TX)
    (fun A B ↦ (derivedPullback f).map (derivedPullbackTensorHom g TY TZ A B) ≫
      derivedPullbackTensorHom f TX TY _ _)
    (derivedPullbackTensorHom (g.comp f) TX TZ)
    (fun K ↦ (derivedPullback f).mapIso (flatPullbackQIso g K) ≪≫ flatPullbackQIso f _)
    (flatPullbackQIso (g.comp f))
    (fun K M ↦ (flatPullback f).map (flatPullbackTensor g K M) ≫ flatPullbackTensor f _ _)
    (flatPullbackTensor (g.comp f)) (comp_tensorHom_flatQ f g TX TY TZ)
    (derivedPullbackTensorHom_flatQ (g.comp f) TX TZ) (flatPullbackComp f g)
    (flatPullbackComp_flatQ f g) (fun g h ↦ ObjectProperty.homMk (g.hom ⊗ₘ h.hom))
    (flatTensorQIso_naturality TX) (flatPullbackComp_tensor f g) K M

/-- For `h = gf`, the isomorphism `Lh^*(K ⊗^L L) ≅ Lh^*K ⊗^L Lh^*L` is the composite of those for
`g` and `f`, after the identification `Lf^* Lg^* ≅ Lh^*`. -/
theorem derivedPullbackTensorIso_comp :
    Functor.whiskerLeft (Functor.uncurry.obj TZ.tensor) (derivedPullbackCompIso f g).hom ≫
        (derivedPullbackTensorIso (g.comp f) TX TZ).hom =
      Functor.whiskerRight (derivedPullbackTensorIso g TY TZ).hom (derivedPullback f) ≫
        Functor.whiskerLeft ((derivedPullback g).prod (derivedPullback g))
          (derivedPullbackTensorIso f TX TY).hom ≫
        Functor.whiskerRight
          (NatTrans.prod (derivedPullbackCompIso f g).hom (derivedPullbackCompIso f g).hom)
          (Functor.uncurry.obj TX.tensor) :=
  TensorOnModels.natTrans_ext₂ (flatQ Z) _ _ fun K M ↦
    (comp_flatQ f g TX TY TZ K M).trans (Category.assoc _ _ _)

end Composite

section Transport

variable {X : RingedTopos.{u, c, u}} {Y : RingedTopos.{u, c', u}}
  [X.J.HasSheafCompose (forget RingCat.{u})] [Y.J.HasSheafCompose (forget RingCat.{u})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{u})] [Y.J.HasSheafCompose (forget AddCommGrpCat.{u})]
  [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify Y.J AddCommGrpCat.{u}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify X.J (Type u)] [HasSheafify Y.J (Type u)]
  {φ ψ : RingedToposHom X Y}
  (θ : φ.toModulesHom.pullbackModules ≅ ψ.toModulesHom.pullbackModules)

/-- Two commutative squares give one for the composites. -/
private lemma transport_square {C D : Type*} [Category* C] [Category* D] {F G : C ⥤ D}
    (t : F ⟶ G) {A₀ A₁ : C} {P₂ P₃ P₄ P₅ : D} (q : A₀ ⟶ A₁) {a : G.obj A₁ ⟶ P₂}
    {b : F.obj A₁ ⟶ P₃} {m : P₃ ⟶ P₂} {r : P₂ ⟶ P₄} {s : P₃ ⟶ P₅} {k : P₅ ⟶ P₄}
    (h₁ : t.app A₁ ≫ a = b ≫ m) (h₂ : m ≫ r = s ≫ k) :
    t.app A₀ ≫ G.map q ≫ a ≫ r = (F.map q ≫ b ≫ s) ≫ k := by
  rw [← reassoc_of% (t.naturality q), reassoc_of% h₁, h₂]
  simp only [Category.assoc]

/-- For a K-flat complex `K` of flat modules, `Lφ^* K ≅ Lψ^* K` is given by `φ^* K ≅ ψ^* K`. -/
lemma derivedPullbackIsoOfPullbackModulesIso_hom_app_flatPullbackIso
    (K : CochainComplex (SheafOfModules.{u} (ringSheaf Y.O)) ℤ) (hK : KFlat (sheafTensor Y.O) K)
    (hflat : ∀ i : ℤ, SheafOfModules.IsFlat.{u, c', u, u} (O := Y.O) (K.X i)) :
    (derivedPullbackIsoOfPullbackModulesIso θ).hom.app (DerivedCategory.Q.obj K) ≫
        (flatPullbackIso ψ K hK hflat).hom =
      (flatPullbackIso φ K hK hflat).hom ≫ DerivedCategory.Q.map
        ((NatTrans.mapHomologicalComplex θ.hom (ComplexShape.up ℤ)).app K) := by
  rw [flatPullbackIso_hom_eq, flatPullbackIso_hom_eq]
  exact transport_square (derivedPullbackIsoOfPullbackModulesIso θ).hom _
    (derivedPullbackIsoOfPullbackModulesIso_hom_app θ
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K))
    ((DerivedCategory.quotientCompQhIso (SheafOfModules.{u} (ringSheaf X.O))).hom.naturality
      ((NatTrans.mapHomologicalComplex θ.hom (ComplexShape.up ℤ)).app K))

variable (TX : DCAG.SheafOfModules.DerivedTensorProduct.{c, u, u} X.toRingedSite)
  (TY : DCAG.SheafOfModules.DerivedTensorProduct.{c', u, u} Y.toRingedSite)
  (hθ : ∀ A B : SheafOfModules.{u} (ringSheaf Y.O),
    θ.hom.app ((Functor.uncurry.obj (sheafTensor Y.O)).obj (A, B)) ≫
        (DCAG.SheafOfModules.pullbackTensorIso ψ.toModulesHom).hom.app (A, B) =
      (DCAG.SheafOfModules.pullbackTensorIso φ.toModulesHom).hom.app (A, B) ≫
        ((sheafTensor X.O).map (θ.hom.app A)).app (φ.toModulesHom.pullbackModules.obj B) ≫
          ((sheafTensor X.O).obj (ψ.toModulesHom.pullbackModules.obj A)).map (θ.hom.app B))

include hθ in
/-- The compatibility with `φ^* ≅ ψ^*` for K-flat complexes of flat modules. -/
private theorem transport_flatQ (K M : (flatKFlatComplexes Y).FullSubcategory) :
    (derivedPullbackIsoOfPullbackModulesIso θ).hom.app
          ((TY.tensor.obj ((flatQ Y).obj K)).obj ((flatQ Y).obj M)) ≫
        derivedPullbackTensorHom ψ TX TY ((flatQ Y).obj K) ((flatQ Y).obj M) =
      derivedPullbackTensorHom φ TX TY _ _ ≫
        (TX.tensor.map ((derivedPullbackIsoOfPullbackModulesIso θ).hom.app _)).app _ ≫
          (TX.tensor.obj _).map ((derivedPullbackIsoOfPullbackModulesIso θ).hom.app _) :=
  TensorOnModels.transformation TY.tensor TX.tensor (flatQ Y) (flatTensorQIso TY)
    (derivedPullbackIsoOfPullbackModulesIso θ).hom (flatTensorQIso TX)
    (derivedPullbackTensorHom φ TX TY) (derivedPullbackTensorHom ψ TX TY)
    (flatPullbackQIso φ) (flatPullbackQIso ψ) (flatPullbackTensor φ) (flatPullbackTensor ψ)
    (derivedPullbackTensorHom_flatQ φ TX TY) (derivedPullbackTensorHom_flatQ ψ TX TY)
    (fun K ↦ ObjectProperty.homMk
      ((NatTrans.mapHomologicalComplex θ.hom (ComplexShape.up ℤ)).app K.obj))
    (fun K ↦ derivedPullbackIsoOfPullbackModulesIso_hom_app_flatPullbackIso θ K.obj K.2.1 K.2.2)
    (fun g h ↦ ObjectProperty.homMk (g.hom ⊗ₘ h.hom)) (flatTensorQIso_naturality TX)
    (fun K M ↦ ObjectProperty.hom_ext _
      (DCAG.Sheaves.DerivedPullback.pullbackTensorTotalIso_transport φ.toModulesHom
        ψ.toModulesHom θ hθ K.obj M.obj)) K M

include hθ in
/-- If `θ : φ^* ≅ ψ^*` is compatible with tensor products, then `Lφ^* ≅ Lψ^*` is compatible with the
isomorphisms `Lh^*(K ⊗^L L) ≅ Lh^*K ⊗^L Lh^*L` for `h = φ` and `h = ψ`. -/
theorem derivedPullbackTensorIso_transport :
    Functor.whiskerLeft (Functor.uncurry.obj TY.tensor)
          (derivedPullbackIsoOfPullbackModulesIso θ).hom ≫
        (derivedPullbackTensorIso ψ TX TY).hom =
      (derivedPullbackTensorIso φ TX TY).hom ≫
        Functor.whiskerRight (NatTrans.prod (derivedPullbackIsoOfPullbackModulesIso θ).hom
          (derivedPullbackIsoOfPullbackModulesIso θ).hom) (Functor.uncurry.obj TX.tensor) :=
  TensorOnModels.natTrans_ext₂ (flatQ Y) _ _ (transport_flatQ θ TX TY hθ)

end Transport

end DCAG.Cohomology.DerivedPullbackOfToposHom

end
