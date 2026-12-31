/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/TrivialDualityRing/Ext.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Mathlib.CategoryTheory.Abelian.Refinements
public import Preliminaries.DerivedCategories.DerivedCategory.ProjectiveCorepresents
import Preliminaries.DerivedCategories.TopDegreeBaseChange.TopSingleProjection
import Preliminaries.HomologicalAlgebra.Abelian.Basic
public import Preliminaries.MoreOnAlgebra.Dualizing.TrivialDualityRing.Basic

/-!
# The cohomology of derived Hom is Ext

Let `f : A → B` be a homomorphism of commutative rings and `RHom(B, -) : D(A) ⥤ D(B)` a right
derived functor of the coextension of scalars.  Then `H^q(RHom(B, K)) ≅ Ext^q_A(B, K)` as
`A`-modules, naturally in `K`.  A morphism `g : B[-q] ⟶ K` corresponds to the
image of the identity of `B` under
`H^q(RHom(B, g))`.

## Main results

* `Dualizing.homologyExtComparison_nonempty`: the isomorphism exists
* `Dualizing.derivedCoextendScalarsHomologyLinearEquivExt`: the isomorphism

## References

* [Stacks Project, Tag 0A71](https://stacks.math.columbia.edu/tag/0A71)
-/

@[expose] public section

open CategoryTheory

universe u v wA wB

/-- Let `G` be left adjoint to `F`. The unit on an object `P` in one degree is the unit on `P`. -/
private theorem CategoryTheory.Adjunction.mapHomologicalComplex_unit_app_single
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D] {G : C ⥤ D} {F : D ⥤ C}
    [G.Additive] [F.Additive] (adj : G ⊣ F) (q : ℤ) (P : C) :
    (adj.mapHomologicalComplex (.up ℤ)).unit.app ((HomologicalComplex.single C (.up ℤ) q).obj P) ≫
        (F.mapHomologicalComplex (.up ℤ)).map
          ((HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) q).hom.app P) =
      (HomologicalComplex.single C (.up ℤ) q).map (adj.unit.app P) ≫
        (HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) q).inv.app (G.obj P) := by
  refine HomologicalComplex.from_single_hom_ext ?_
  have h (K : CochainComplex C ℤ) :
      ((adj.mapHomologicalComplex (.up ℤ)).unit.app K).f q = adj.unit.app (K.X q) := rfl
  have h' : (HomologicalComplex.singleObjXSelf (.up ℤ) q P).hom ≫ adj.unit.app P =
      adj.unit.app _ ≫ F.map (G.map (HomologicalComplex.singleObjXSelf (.up ℤ) q P).hom) :=
    adj.unit.naturality _
  simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f, h,
    HomologicalComplex.singleMapHomologicalComplex_hom_app_self, Functor.comp_obj, Functor.id_obj,
    HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
    HomologicalComplex.single_map_f_self, Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc,
    ← reassoc_of% h']

namespace Dualizing

noncomputable section

variable {A B : Type u} [CommRing A] [CommRing B]
  [HasDerivedCategory.{wA} (ModuleCat.{max v u} A)]
  [HasDerivedCategory.{wB} (ModuleCat.{max v u} B)]

/-- A `B`-linear category is `A`-linear along a homomorphism `A → B`. -/
@[instance_reducible]
private def linearAlong {A B : Type*} [CommRing A] [CommRing B] {C : Type*} [Category* C]
    [Preadditive C] [Linear B C] (f : A →+* B) : Linear A C where
  homModule X Y := Module.compHom (X ⟶ Y) f
  smul_comp X Y Z r g h := Linear.smul_comp X Y Z (f r) g h
  comp_smul X Y Z g r h := Linear.comp_smul X Y Z g (f r) h

variable (f : A →+* B)
  (RF : DerivedCategory (ModuleCat.{max v u} A) ⥤
    DerivedCategory (ModuleCat.{max v u} B))
  (α : coextendScalarsToDerivedCategory f ⟶ DerivedCategory.Qh ⋙ RF)
  [RF.IsRightDerivedFunctor α (HomotopyCategory.quasiIso (ModuleCat.{max v u} A) (.up ℤ))]

include α in
/-- The derived coextension of scalars is `A`-linear. -/
private theorem derivedCoextendScalars_map_smul {K L : DerivedCategory (ModuleCat.{max v u} A)}
    (r : A) (g : K ⟶ L) : RF.map (r • g) = f r • RF.map g := by
  let : Linear A (ModuleCat.{max v u} B) := linearAlong f
  let : Linear A (HomotopyCategory (ModuleCat.{max v u} B) (.up ℤ)) := inferInstance
  let : Linear A (DerivedCategory (ModuleCat.{max v u} B)) := inferInstance
  have : (ModuleCat.restrictScalars.{max v u} f).Linear A := ⟨fun _ _ ↦ rfl⟩
  let adj := restrictScalarsDerivedAdjunction.{u, v} f RF α
  change RF.map (r • g) = r • RF.map g
  apply (adj.homEquiv _ _).symm.injective
  simp [Adjunction.homEquiv_counit, Functor.map_smul]

/-- The free `B`-module of rank one, in the larger universe. It is an abbreviation, since it is a
module of Mathlib. -/
private abbrev freeModule (B : Type u) [CommRing B] : ModuleCat.{max v u} B :=
  ModuleCat.of B (ULift.{v} B)

/-- The free `B`-module of rank one is projective. -/
private instance : Projective (freeModule.{u, v} B) :=
  have : Module.Projective B (ULift.{v} B) := .of_equiv' ULift.moduleEquiv.symm
  ModuleCat.projective_of_categoryTheory_projective _

/-- The morphisms `B[-q] ⟶ X` are the elements of `H^q(X)`. -/
private def homSingleFreeEquiv (X : DerivedCategory (ModuleCat.{max v u} B)) (q : ℤ) :
    ((DerivedCategory.singleFunctor _ q).obj (freeModule.{u, v} B) ⟶ X) ≃ₗ[B]
      (DerivedCategory.homologyFunctor (ModuleCat.{max v u} B) q).obj X :=
  DerivedCategory.homologyFromSingleLinearEquiv _ X q B ≪≫ₗ ModuleCat.homLinearEquiv ≪≫ₗ
    ULift.moduleEquiv.congrLeft _ B ≪≫ₗ LinearMap.ringLmapEquivSelf B B _

/-- The image of the identity of `B` in `H^q(RHom(B, B[-q]))`. -/
private def unitClass (q : ℤ) :
    (DerivedCategory.homologyFunctor (ModuleCat.{max v u} B) q).obj
      (RF.obj ((DerivedCategory.singleFunctor (ModuleCat.{max v u} A) q).obj
        ((ModuleCat.restrictScalars f).obj (freeModule.{u, v} B)))) :=
  coextendSingleUnit f RF α _ q
    ((ModuleCat.restrictCoextendScalarsAdj.{v, u, u} f).unit.app (freeModule.{u, v} B) (ULift.up 1))

/-- The restriction of scalars of `B[-q]`. -/
private def restrictSingleIso (q : ℤ) :
    (ModuleCat.restrictScalars.{max v u} f).mapDerivedCategory.obj
      ((DerivedCategory.singleFunctor (ModuleCat.{max v u} B) q).obj (freeModule.{u, v} B)) ≅
    (DerivedCategory.singleFunctor (ModuleCat.{max v u} A) q).obj
      ((ModuleCat.restrictScalars f).obj (freeModule.{u, v} B)) :=
  ((ModuleCat.restrictScalars.{max v u} f).mapDerivedCategorySingleFunctor q).app _

/-- The restriction of scalars of `B[-q]` on complexes. -/
private theorem restrictSingleIso_hom (q : ℤ) :
    (restrictSingleIso.{u, v} f q).hom =
      (ModuleCat.restrictScalars.{max v u} f).mapDerivedCategoryFactors.hom.app
        ((CochainComplex.singleFunctor (ModuleCat.{max v u} B) q).obj (freeModule.{u, v} B)) ≫
      DerivedCategory.Q.map ((HomologicalComplex.singleMapHomologicalComplex
        (ModuleCat.restrictScalars.{max v u} f) (.up ℤ) q).hom.app (freeModule.{u, v} B)) := by
  simp only [restrictSingleIso, Functor.mapDerivedCategorySingleFunctor,
    DerivedCategory.singleFunctorIsoCompQ, Functor.isoWhiskerRight_refl,
    Functor.isoWhiskerLeft_refl, Iso.refl_symm, Iso.refl_trans, NatIso.trans_app, Iso.trans_hom,
    Iso.app_hom, Functor.associator_hom_app, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
    Iso.symm_hom, Functor.associator_inv_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, Iso.refl_hom, NatTrans.id_app, Category.id_comp]
  exact (Category.id_comp _).trans (congrArg (_ ≫ ·) (Category.comp_id _))

/-- The isomorphism `M ≅ H^q(M[-q])` on complexes. -/
private theorem singleFunctorCompHomologyFunctorIso_inv_app (M : ModuleCat.{max v u} B) (q : ℤ) :
    (DerivedCategory.singleFunctorCompHomologyFunctorIso _ q).inv.app M =
      (HomologicalComplex.singleObjHomologySelfIso (.up ℤ) q _).inv ≫
        (DerivedCategory.homologyFunctorFactors _ q).inv.app
          ((HomologicalComplex.single _ (.up ℤ) q).obj M) := by
  rw [← cancel_mono ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ q).hom.app _),
    Iso.inv_hom_id_app, DCAG.TopSingleProjection.singleFunctorCompHomologyFunctorIso_hom_app]
  exact ((HomologicalComplex.singleObjHomologySelfIso (.up ℤ) q _).symm ≪≫
    ((DerivedCategory.homologyFunctorFactors _ q).app _).symm).hom_inv_id.symm

omit [RF.IsRightDerivedFunctor α (HomotopyCategory.quasiIso (ModuleCat.{max v u} A) (.up ℤ))] in
/-- The map `coextendSingleUnit` is the unit of the derived functor on the complex `M[-q]`. -/
private theorem coextendSingleUnit_eq (M : ModuleCat.{max v u} A) (q : ℤ) :
    coextendSingleUnit f RF α M q =
      (HomologicalComplex.singleObjHomologySelfIso (.up ℤ) q _).inv ≫
        HomologicalComplex.homologyMap ((HomologicalComplex.singleMapHomologicalComplex
          (ModuleCat.coextendScalars.{u, u, max v u} f) (.up ℤ) q).inv.app M) q ≫
        (DerivedCategory.homologyFunctorFactors _ q).inv.app _ ≫
        (DerivedCategory.homologyFunctor _ q).map
          ((DCAG.SmallDerivedCategory.rightDerivedComparisonQ α).app
            ((CochainComplex.singleFunctor (ModuleCat.{max v u} A) q).obj M)) :=
  congrArg (fun k ↦ _ ≫ _ ≫ _ ≫ k)
    (by simp [DCAG.SmallDerivedCategory.rightDerivedComparisonQ_app])

/-- The unit of the derived adjunction on `B[-q]` is given by `coextendSingleUnit`. -/
private theorem unit_app_single (q : ℤ) :
    (DerivedCategory.singleFunctorCompHomologyFunctorIso _ q).inv.app (freeModule.{u, v} B) ≫
      (DerivedCategory.homologyFunctor _ q).map
        ((restrictScalarsDerivedAdjunction.{u, v} f RF α).unit.app _ ≫
          RF.map (restrictSingleIso f q).hom) =
      (ModuleCat.restrictCoextendScalarsAdj.{v, u, u} f).unit.app (freeModule.{u, v} B) ≫
        coextendSingleUnit f RF α _ q := by
  let G := ModuleCat.restrictScalars.{max v u} f
  let S := (CochainComplex.singleFunctor (ModuleCat.{max v u} B) q).obj (freeModule.{u, v} B)
  let mG := (HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) q).hom.app
    (freeModule.{u, v} B)
  let mF := (HomologicalComplex.singleMapHomologicalComplex
    (ModuleCat.coextendScalars.{u, u, max v u} f) (.up ℤ) q).inv.app (G.obj (freeModule.{u, v} B))
  let η := (ModuleCat.restrictCoextendScalarsAdj.{v, u, u} f).unit.app (freeModule.{u, v} B)
  have h : (restrictScalarsDerivedAdjunction.{u, v} f RF α).unit.app (DerivedCategory.Q.obj S) ≫
      RF.map (restrictSingleIso f q).hom =
      DerivedCategory.Q.map ((CochainComplex.singleFunctor _ q).map η ≫ mF) ≫
        (DCAG.SmallDerivedCategory.rightDerivedComparisonQ α).app _ := by
    rw [restrictSingleIso_hom, Functor.map_comp,
      reassoc_of% restrictScalarsDerivedAdjunction_unit_app_Q]
    refine Eq.trans (congrArg _
      ((DCAG.SmallDerivedCategory.rightDerivedComparisonQ α).naturality mG).symm) ?_
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
    exact (DerivedCategory.Q.map_comp _ _).symm.trans (congrArg _
      (Adjunction.mapHomologicalComplex_unit_app_single _ q (freeModule.{u, v} B)))
  rw [coextendSingleUnit_eq]
  refine Eq.trans (congrArg (fun k ↦ _ ≫ (DerivedCategory.homologyFunctor _ q).map k) h) ?_
  have hn := (DerivedCategory.homologyFunctorFactors (ModuleCat.{max v u} B) q).inv.naturality
    ((CochainComplex.singleFunctor _ q).map η ≫ mF)
  have hη := HomologicalComplex.singleObjHomologySelfIso_inv_naturality (.up ℤ) q η
  rw [singleFunctorCompHomologyFunctorIso_inv_app, Functor.map_comp]
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·)
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hn.symm))).trans ?_
  rw [Functor.map_comp]
  simp only [Category.assoc]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hη).trans (Category.assoc _ _ _))

/-- The image of the identity of `B` under a morphism from `B[-q]`. -/
private def unitImage (K : DerivedCategory (ModuleCat.{max v u} A)) (q : ℤ) :
    ((DerivedCategory.singleFunctor (ModuleCat.{max v u} A) q).obj
      ((ModuleCat.restrictScalars f).obj (freeModule.{u, v} B)) ⟶ K) →ₗ[A]
    (ModuleCat.restrictScalars f).obj
      ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} B) q).obj (RF.obj K)) where
  toFun g := (DerivedCategory.homologyFunctor _ q).map (RF.map g) (unitClass f RF α q)
  map_add' g h := by
    have := (restrictScalarsDerivedAdjunction.{u, v} f RF α).right_adjoint_additive
    let F := RF ⋙ DerivedCategory.homologyFunctor (ModuleCat.{max v u} B) q
    exact congr((ModuleCat.Hom.hom $(F.map_add (f := g) (g := h))) (unitClass f RF α q))
  map_smul' r g := by
    have := DerivedCategory.homologyFunctor_linear (C := ModuleCat.{max v u} B) B q
    have h := (congrArg (DerivedCategory.homologyFunctor _ q).map
      (derivedCoextendScalars_map_smul f RF α r g)).trans (Functor.map_smul _ _ _)
    exact congr($h (unitClass f RF α q))

/-- Every element of `H^q(RHom(B, K))` is the image of the identity of `B` under exactly one
morphism `B[-q] ⟶ K`. -/
private theorem unitImage_bijective (K : DerivedCategory (ModuleCat.{max v u} A)) (q : ℤ) :
    Function.Bijective (unitImage f RF α K q) := by
  let adj := restrictScalarsDerivedAdjunction.{u, v} f RF α
  let e := ((restrictSingleIso f q).homFromEquiv (Z := K)).symm.trans
    ((adj.homEquiv _ K).trans (homSingleFreeEquiv (RF.obj K) q).toEquiv)
  have h₂ (g : (DerivedCategory.singleFunctor (ModuleCat.{max v u} A) q).obj _ ⟶ K) :
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ q).inv.app _ ≫
      (DerivedCategory.homologyFunctor _ q).map
        (adj.unit.app _ ≫ RF.map (restrictSingleIso f q).hom)) ≫
      (RF ⋙ DerivedCategory.homologyFunctor (ModuleCat.{max v u} B) q).map g =
      (DerivedCategory.singleFunctorCompHomologyFunctorIso _ q).inv.app (freeModule.{u, v} B) ≫
      (DerivedCategory.homologyFunctor _ q).map
        (adj.unit.app _ ≫ RF.map ((restrictSingleIso f q).hom ≫ g)) := by simp
  have h (g) : unitImage f RF α K q g = e g := by
    have h₁ := congr((RF ⋙ DerivedCategory.homologyFunctor (ModuleCat.{max v u} B) q).map g
      (ModuleCat.Hom.hom $(unit_app_single f RF α q) (ULift.up 1)))
    exact h₁.symm.trans congr(ModuleCat.Hom.hom $(h₂ g) (ULift.up 1))
  exact ⟨fun a b hab ↦ e.injective ((h a).symm.trans (hab.trans (h b))),
    fun y ↦ let ⟨a, ha⟩ := e.surjective y; ⟨a, (h a).trans ha⟩⟩

/-- The morphisms `M[-q] ⟶ K` are the classes in `Ext^q(M, K)`. -/
private def homSingleEquivExt (M : ModuleCat.{max v u} A)
    (K : DerivedCategory (ModuleCat.{max v u} A)) (q : ℤ) :
    ((DerivedCategory.singleFunctor (ModuleCat.{max v u} A) q).obj M ⟶ K) ≃ₗ[A]
      DerivedCategory.Ext ((DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).obj M) K q :=
  LinearEquiv.ofBijective
    { toFun g := ((DerivedCategory.singleFunctors _).shiftIso q 0 q (by simp)).inv.app M ≫
        (shiftFunctor _ q).map g
      map_add' g h := by simp [Functor.map_add]
      map_smul' r g := by simp [Functor.map_smul] }
    (((DerivedCategory.singleFunctors _).shiftIso q 0 q (by simp)).app
      M |>.homFromEquiv.bijective.comp ⟨(shiftFunctor _ q).map_injective,
        (shiftFunctor _ q).map_surjective⟩)

/-- The class of a morphism `M[-q] ⟶ K`. -/
private theorem homSingleEquivExt_apply {M : ModuleCat.{max v u} A}
    {K : DerivedCategory (ModuleCat.{max v u} A)} {q : ℤ}
    (g : (DerivedCategory.singleFunctor (ModuleCat.{max v u} A) q).obj M ⟶ K) :
    homSingleEquivExt M K q g =
      ((DerivedCategory.singleFunctors _).shiftIso q 0 q (by simp)).inv.app M ≫
        (shiftFunctor _ q).map g := rfl

/-- The isomorphism `H^q(RHom(B, K)) ≅ Ext^q_A(B, K)` exists. -/
theorem homologyExtComparison_nonempty : Nonempty (HomologyExtComparison f RF α) := by
  let e K q := LinearEquiv.ofBijective _ (unitImage_bijective f RF α K q)
  refine ⟨{
    linearEquiv K q := (e K q).symm ≪≫ₗ homSingleEquivExt _ K q
    naturality {K L} g q x := ?_
    unit_app K q g := ?_ }⟩
  · obtain ⟨y, rfl⟩ := (e K q).surjective x
    have h : (DerivedCategory.homologyFunctor _ q).map (RF.map g) (e K q y) = e L q (y ≫ g) :=
      congr(ModuleCat.Hom.hom $((RF ⋙ DerivedCategory.homologyFunctor _ q).map_comp y g)
        (unitClass f RF α q)).symm
    rw [h]
    change homSingleEquivExt _ L q ((e L q).symm (e L q _)) =
      homSingleEquivExt _ K q ((e K q).symm (e K q y)) ≫ _
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    simp [homSingleEquivExt_apply]
  · exact congrArg (homSingleEquivExt _ K q) ((e K q).symm_apply_apply g)

/-- The isomorphism `H^q(RHom(B, K)) ≅ Ext^q_A(B, K)`, for every right derived functor `RHom(B, -)`
of the coextension of scalars. -/
@[stacks 0A71 "for every right derived functor of the coextension of scalars"]
def derivedCoextendScalarsHomologyLinearEquivExt : HomologyExtComparison f RF α :=
  Classical.choice (homologyExtComparison_nonempty f RF α)

end

end Dualizing
