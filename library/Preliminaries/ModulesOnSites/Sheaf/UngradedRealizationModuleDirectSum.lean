/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/UngradedRealizationModuleDirectSum.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.SheafifiedDirectSum
public import Preliminaries.ModulesOnSites.Sheaf.UngradedRealizationModule

/-!
# The module of a graded module is the direct sum of its pieces
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe v u w

namespace DCAG

namespace GradedModule

section Comparison

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}
  {ι : Type} [DecidableEq ι] [AddCommMonoid ι] {P : ι → PresheafOfModules.{w} R.obj}
  {A : GradedAlgebra P} [A.IsCommutative] {Q : ι → PresheafOfModules.{w} R.obj}
  (M : GradedModule A Q) {T : Sheaf J RingCat.{w}} (σ : R ⟶ T)
  (β : A.totalPresheaf ⟶ T.obj) (N : SheafOfModules.{w} T)
  (γ : M.totalPresheafMod ⟶
    (PresheafOfModules.restrictScalars β).obj ((SheafOfModules.forget T).obj N))

/-- A morphism from the direct sum of `M` to `N`, on sections. -/
noncomputable def totalSections (X : Cᵒᵖ) (m : M.Total X) : (N.val.obj X : Type w) :=
  (γ.app X).hom m

/-- `totalSections` is additive. -/
lemma totalSections_add (X : Cᵒᵖ) (m m' : M.Total X) :
    M.totalSections β N γ X (m + m') =
      M.totalSections β N γ X m + M.totalSections β N γ X m' :=
  map_add (γ.app X).hom m m'

/-- `totalSections` is semilinear over the base ring. -/
lemma totalSections_smul (fac : A.structureHom ≫ β = σ.hom) (X : Cᵒᵖ) (r : R.obj.obj X)
    (m : M.Total X) :
    M.totalSections β N γ X (r • m) =
      (σ.hom.app X).hom r • M.totalSections β N γ X m := by
  have hr : (β.app X).hom (A.structureMap X r) = (σ.hom.app X).hom r :=
    congrArg (fun f : R.obj ⟶ T.obj ↦ (f.app X).hom r) fac
  have hm : M.totalSections β N γ X (A.structureMap X r • m) =
      (β.app X).hom (A.structureMap X r) • M.totalSections β N γ X m :=
    (γ.app X).hom.map_smul (A.structureMap X r) m
  rw [← M.structureMap_smul r m, hm, hr]

/-- `totalSections` commutes with restriction. -/
lemma totalSections_naturality {X Y : Cᵒᵖ} (f : X ⟶ Y) (m : M.Total X) :
    M.totalSections β N γ Y (M.totalRestrict f m) =
      N.val.map f (M.totalSections β N γ X m) :=
  PresheafOfModules.naturality_apply γ f m

/-- The morphism of `R`-modules from the direct sum of the pieces to `N`. -/
noncomputable def directSumHom (fac : A.structureHom ≫ β = σ.hom) :
    directSum Q ⟶ ((SheafOfModules.restrictScalars.{w} σ).obj N).val where
  app X := ModuleCat.ofHom
      (Y := (ModuleCat.restrictScalars (σ.hom.app X).hom).obj (N.val.obj X))
    { toFun := fun z ↦ M.totalSections β N γ X z
      map_add' := fun z z' ↦ M.totalSections_add β N γ X z z'
      map_smul' := fun r z ↦ M.totalSections_smul σ β N γ fac X r z }
  naturality {X Y} f := by
    refine ModuleCat.hom_ext (LinearMap.ext fun z ↦ ?_)
    exact M.totalSections_naturality β N γ f z

/-- `directSumHom` is locally injective if the given morphism is. -/
lemma isLocallyInjective_toPresheaf_map_directSumHom (fac : A.structureHom ≫ β = σ.hom)
    (hγ : Presheaf.IsLocallyInjective J ((PresheafOfModules.toPresheaf A.totalPresheaf).map γ)) :
    Presheaf.IsLocallyInjective J
      ((PresheafOfModules.toPresheaf R.obj).map (M.directSumHom σ β N γ fac)) :=
  have := hγ
  ⟨fun x y h ↦
    Presheaf.equalizerSieve_mem J ((PresheafOfModules.toPresheaf A.totalPresheaf).map γ) x y h⟩

/-- `directSumHom` is locally surjective if the given morphism is. -/
lemma isLocallySurjective_toPresheaf_map_directSumHom (fac : A.structureHom ≫ β = σ.hom)
    (hγ : Presheaf.IsLocallySurjective J ((PresheafOfModules.toPresheaf A.totalPresheaf).map γ)) :
    Presheaf.IsLocallySurjective J
      ((PresheafOfModules.toPresheaf R.obj).map (M.directSumHom σ β N γ fac)) :=
  have := hγ
  ⟨fun s ↦
    Presheaf.imageSieve_mem J ((PresheafOfModules.toPresheaf A.totalPresheaf).map γ) s⟩

end Comparison

end GradedModule

end DCAG

namespace SheafOfModules

open DCAG

section Ungraded

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}
  [HasSheafify J RingCat.{w}] [J.WEqualsLocallyBijective RingCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {A : GradedAlgebra.{w, w} R} [A.IsCommutative] (M : GradedModule.{w, w, w} A)

/-- The morphism from the direct sum to its sheafification is locally injective. -/
lemma GradedModule.isLocallyInjective_toUngradedSheaf :
    Presheaf.IsLocallyInjective J
      ((PresheafOfModules.toPresheaf A.toPresheafGradedAlgebra.totalPresheaf).map
        M.toUngradedSheaf) :=
  inferInstanceAs (Presheaf.IsLocallyInjective J (CategoryTheory.toSheafify J
    M.toPresheafGradedModule.totalPresheafMod.presheaf))

/-- The morphism from the direct sum to its sheafification is locally surjective. -/
lemma GradedModule.isLocallySurjective_toUngradedSheaf :
    Presheaf.IsLocallySurjective J
      ((PresheafOfModules.toPresheaf A.toPresheafGradedAlgebra.totalPresheaf).map
        M.toUngradedSheaf) :=
  inferInstanceAs (Presheaf.IsLocallySurjective J (CategoryTheory.toSheafify J
    M.toPresheafGradedModule.totalPresheafMod.presheaf))

omit [J.WEqualsLocallyBijective RingCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [A.IsCommutative] in
/-- The structure morphism of the sheaf of rings of `A` comes from that of the presheaf. -/
theorem GradedModule.structureHom_comp_toTotalSheaf :
    A.toPresheafGradedAlgebra.structureHom ≫ A.toPresheafGradedAlgebra.toTotalSheaf J =
      A.ungradedStructureMap.hom :=
  rfl

/-- The morphism from the direct sum of the pieces of nonnegative degree to the module of `M`. -/
noncomputable def GradedModule.coprodDirectSumHom :
    (DCAG.directSum fun n : ℕ ↦ (M.piece (n : ℤ)).val) ⟶
      ((SheafOfModules.restrictScalars.{w} A.ungradedStructureMap).obj M.ungradedSheaf).val :=
  DCAG.directSumNatToInt (fun n : ℤ ↦ (M.piece n).val) ≫
    M.toPresheafGradedModule.directSumHom A.ungradedStructureMap
      (A.toPresheafGradedAlgebra.toTotalSheaf J) M.ungradedSheaf M.toUngradedSheaf
      (GradedModule.structureHom_comp_toTotalSheaf (A := A) (J := J))

omit [HasSheafify J RingCat.{w}] [J.WEqualsLocallyBijective RingCat.{w}] [A.IsCommutative] in
/-- The pieces in nonnegative degrees of a graded module have a coproduct. -/
theorem GradedModule.hasCoproduct_natCast_piece : HasCoproduct fun n : ℕ ↦ M.piece (n : ℤ) :=
  have : HasColimitsOfShape (Discrete ℕ) (PresheafOfModules.{w} R.obj) :=
    PresheafOfModules.hasColimitsOfShape _ _
  have : HasColimitsOfShape (Discrete ℕ) (SheafOfModules.{w} R) :=
    SheafOfModules.instHasColimitsOfShapeOfPresheafOfModulesObjFunctorOppositeRingCatIsSheaf _ _
  inferInstance

attribute [local instance] GradedModule.hasCoproduct_natCast_piece

/-- The module of a graded module in nonnegative degrees is the coproduct of its pieces. -/
noncomputable def GradedModule.coprodIsoUngradedSheaf
    (hzero : ∀ n : ℤ, n < 0 → Limits.IsZero (M.piece n)) :
    (∐ fun n : ℕ ↦ M.piece (n : ℤ)) ≅
      (SheafOfModules.restrictScalars.{w} A.ungradedStructureMap).obj M.ungradedSheaf :=
  (DCAG.sheafifyDirectSumIso (fun n : ℕ ↦ M.piece (n : ℤ))).symm ≪≫
    DCAG.sheafifyIsoOfLocallyBijective (M.coprodDirectSumHom)
      (DCAG.isLocallyInjective_toPresheaf_map_comp _ _ _
        (DCAG.isLocallyInjective_directSumNatToInt _ _
          fun n hn U ↦ DCAG.subsingleton_of_isZero (hzero n hn) U)
        (M.toPresheafGradedModule.isLocallyInjective_toPresheaf_map_directSumHom _ _ _ _ _
          (M.isLocallyInjective_toUngradedSheaf)))
      (DCAG.isLocallySurjective_toPresheaf_map_comp _ _ _
        (DCAG.isLocallySurjective_directSumNatToInt _ _
          fun n hn U ↦ DCAG.subsingleton_of_isZero (hzero n hn) U)
        (M.toPresheafGradedModule.isLocallySurjective_toPresheaf_map_directSumHom _ _ _ _ _
          (M.isLocallySurjective_toUngradedSheaf)))

end Ungraded

end SheafOfModules
