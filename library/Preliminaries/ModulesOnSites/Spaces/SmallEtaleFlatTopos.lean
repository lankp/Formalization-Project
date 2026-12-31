/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleFlatTopos.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStalkStructureMap
public import Preliminaries.CommutativeAlgebra.Algebra.DirectLimit.Descent.Finite
public import Preliminaries.ModulesOnSites.FlatMorphisms.RingedTopoi
public import Preliminaries.ModulesOnSites.Sheaf.StalkTensorComparisonWeak
public import Preliminaries.SitesAndSheaves.LocallyBijective
public import Preliminaries.SitesAndSheaves.LocallyBijectiveUniverse
public import Preliminaries.SitesAndSheaves.Point.UniverseChange
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.EtaleLocalHom
public import SchemeTheory.MoreOnMorphisms.LocusOpen
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Flat
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricRepresentative
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStalkExactness

/-!
# Flat morphisms of algebraic spaces and of their small étale topoi

## References

* [Stacks Project, Tag 073C](https://stacks.math.columbia.edu/tag/073C)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.SheafOfModules (IsFlat)

attribute [local instance] FinallySmall.preservesColimitsOfShape_of_isFiltered

universe w' w v₁ u₁ v' u' v u

namespace DCAG

open AlgebraicGeometry.SheafOfModules

section RingULift

variable {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C}

/-- The lift of rings to a larger universe preserves filtered colimits. -/
private theorem preservesColimit_commRingCatULift {D : Type u₁} [Category.{v₁} D] [IsFiltered D]
    [LocallySmall.{u} D] [FinallySmall.{u} D] (R : D ⥤ CommRingCat.{u}) :
    PreservesColimit R commRingCatULift.{u, u + 1} := by
  let : PreservesColimitsOfShape D (forget CommRingCat.{u}) :=
    FinallySmall.preservesColimitsOfShape_of_isFiltered.{u} D _
  let : PreservesFilteredColimitsOfSize.{u, u} (forget CommRingCat.{u + 1}) :=
    preservesFilteredColimitsOfSize_of_univLE.{u + 1, u + 1, u, u} _
  let : HasColimitsOfSize.{u, u} CommRingCat.{u + 1} :=
    hasColimitsOfSizeShrink.{u, u, u + 1, u + 1} _
  let : PreservesColimitsOfShape D (forget CommRingCat.{u + 1}) :=
    FinallySmall.preservesColimitsOfShape_of_isFiltered.{u} D _
  let : HasColimitsOfShape D CommRingCat.{u + 1} :=
    hasColimitsOfShape_of_finallySmall.{u} D _
  let : PreservesColimit R (commRingCatULift.{u, u + 1} ⋙ forget CommRingCat.{u + 1}) := by
    change PreservesColimit R (forget CommRingCat.{u} ⋙ uliftFunctor.{u + 1, u})
    infer_instance
  let : ReflectsColimit (R ⋙ commRingCatULift.{u, u + 1})
      (forget CommRingCat.{u + 1}) := reflectsColimit_of_reflectsIsomorphisms _ _
  exact preservesColimit_of_reflects_of_preserves (K := R)
    commRingCatULift.{u, u + 1} (forget CommRingCat.{u + 1})

/-- The lift of rings to a larger universe preserves filtered colimits. -/
alias preservesColimit_commRingCatULift' := preservesColimit_commRingCatULift

/-- The stalk of the lift of a presheaf of rings is the lift of the stalk. -/
noncomputable def uliftRingFiberIso' (Φ : J.Point.{u}) (R : Cᵒᵖ ⥤ CommRingCat.{u}) :
    ((Φ.ulift.{u + 1}).presheafFiber (A := CommRingCat.{u + 1})).obj
        (R ⋙ commRingCatULift.{u, u + 1}) ≅
      commRingCatULift.{u, u + 1}.obj
        ((Φ.presheafFiber (A := CommRingCat.{u})).obj R) := by
  let e := (Functor.Elements.uliftEquiv.{u + 1} Φ.fiber).symm.op
  let π := (Functor.Elements.π Φ.fiber).op
  letI : HasColimitsOfSize.{u, u} CommRingCat.{u + 1} :=
    hasColimitsOfSizeShrink.{u, u, u + 1, u + 1} _
  letI : HasColimitsOfShape Φ.fiber.Elementsᵒᵖ CommRingCat.{u + 1} :=
    hasColimitsOfShape_of_finallySmall.{u} _ _
  letI := preservesColimit_commRingCatULift' (π ⋙ R)
  exact Functor.Final.colimitIso e.functor (π ⋙ R ⋙ commRingCatULift.{u, u + 1}) ≪≫
    (preservesColimitIso commRingCatULift.{u, u + 1} (π ⋙ R)).symm

/-- `uliftRingFiberIso'` takes the germ of the lift of a section to the lift of its germ. -/
theorem uliftRingFiberIso'_germ (Φ : J.Point.{u}) (R : Cᵒᵖ ⥤ CommRingCat.{u}) (U : C)
    (x : Φ.fiber.obj U) :
    (Φ.ulift.{u + 1}).toPresheafFiber U (ULift.up x) (R ⋙ commRingCatULift.{u, u + 1}) ≫
        (uliftRingFiberIso' Φ R).hom =
      commRingCatULift.{u, u + 1}.map (Φ.toPresheafFiber U x R) := by
  let E := (Functor.Elements.uliftEquiv.{u + 1} Φ.fiber).symm.op.functor
  let π := (Functor.Elements.π Φ.fiber).op
  let L := commRingCatULift.{u, u + 1}
  let : HasColimitsOfSize.{u, u} CommRingCat.{u + 1} :=
    hasColimitsOfSizeShrink.{u, u, u + 1, u + 1} _
  let := preservesColimit_commRingCatULift' (π ⋙ R)
  have h := Functor.Final.ι_colimitIso_hom E (π ⋙ R ⋙ L)
    (Opposite.op ((Φ.fiber ⋙ uliftFunctor.{u + 1}).elementsMk U (ULift.up x)))
  change colimit.ι _ _ ≫ (Functor.Final.colimitIso E (π ⋙ R ⋙ L)).hom ≫
    (preservesColimitIso L (π ⋙ R)).inv = _
  rw [← Category.assoc]
  exact (h =≫ (preservesColimitIso L (π ⋙ R)).inv).trans
    (ι_preservesColimitIso_inv L (π ⋙ R) (Opposite.op (Φ.fiber.elementsMk U x)))

/-- `uliftRingFiberIso'` is natural. -/
theorem uliftRingFiberIso'_naturality (Φ : J.Point.{u})
    {R T : Cᵒᵖ ⥤ CommRingCat.{u}} (g : R ⟶ T) :
    (Φ.ulift.{u + 1}).presheafFiber.map
        (Functor.whiskerRight g commRingCatULift.{u, u + 1}) ≫
        (uliftRingFiberIso' Φ T).hom =
      (uliftRingFiberIso' Φ R).hom ≫
        commRingCatULift.{u, u + 1}.map (Φ.presheafFiber.map g) := by
  apply (Φ.ulift.{u + 1}).presheafFiber_hom_ext
  rintro U ⟨x⟩
  rw [← Category.assoc, (Φ.ulift.{u + 1}).toPresheafFiber_naturality
      (Functor.whiskerRight g commRingCatULift.{u, u + 1}) U (ULift.up x), Category.assoc,
    uliftRingFiberIso'_germ Φ T U x, ← Category.assoc, uliftRingFiberIso'_germ Φ R U x,
    ← Functor.map_comp, Φ.toPresheafFiber_naturality]
  rfl

/-- A morphism of presheaves of rings has a flat stalk map if and only if its lift does. -/
theorem uliftPresheafFiber_map_flat_iff (Φ : J.Point.{u})
    {R T : Cᵒᵖ ⥤ CommRingCat.{u}} (g : R ⟶ T) :
    (((Φ.ulift.{u + 1}).presheafFiber (A := CommRingCat.{u + 1})).map
        (Functor.whiskerRight g commRingCatULift.{u, u + 1})).hom.Flat ↔
      ((Φ.presheafFiber (A := CommRingCat.{u})).map g).hom.Flat :=
  (RingHom.Flat.respectsIso.arrow_mk_iso_iff (Arrow.isoMk
    (uliftRingFiberIso' Φ R) (uliftRingFiberIso' Φ T)
    (uliftRingFiberIso'_naturality Φ g).symm)).trans RingHom.Flat.ulift_iff

end RingULift

section FlatRingMapStalk

variable {C : Type u} [Category.{v} C] [LocallySmall.{w} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]

/-- The target of a morphism of sheaves of rings as a module over the source. -/
noncomputable def ringMapAsModule {O O' : Sheaf J CommRingCat.{w}} (g : O ⟶ O') :
    SheafOfModules.{w} (commRingSheafToRingSheaf O) :=
  (SheafOfModules.restrictScalars
      ((sheafCompose J (forget₂ CommRingCat.{w} RingCat.{w})).map g)).obj
    (SheafOfModules.unit (commRingSheafToRingSheaf O'))

variable (Φ : J.Point.{w}) {O O' : Sheaf J CommRingCat.{w}} (g : O ⟶ O')

/-- The stalk of `ringMapAsModule g` is that of the target, as a group. -/
noncomputable def ringMapAsModuleColimitAddEquiv :
    PresheafOfModules.ModuleColimit
        (Φ.isColimitPresheafFiberCocone (commRingSheafToRingSheaf O).obj)
        (colimit.isColimit ((PresheafOfModules.pushforward
          (F := Functor.Elements.π Φ.fiber) (𝟙 _)).obj (ringMapAsModule g).val).presheaf) ≃+
      (Φ.presheafFiber (A := RingCat.{w})).obj (commRingSheafToRingSheaf O').obj := by
  let H := (PresheafOfModules.pushforward
    (F := Functor.Elements.π Φ.fiber) (𝟙 _)).obj (ringMapAsModule g).val
  let hcM := colimit.isColimit H.presheaf
  let hcT := Φ.isColimitPresheafFiberCocone (commRingSheafToRingSheaf O').obj
  let hcTAdd := isColimitOfPreserves (forget₂ RingCat.{w} AddCommGrpCat.{w}) hcT
  let e := IsColimit.coconePointUniqueUpToIso hcM hcTAdd
  exact AddEquiv.ofBijective (ConcreteCategory.hom e.hom)
    (ConcreteCategory.bijective_of_isIso e.hom)

/-- The group isomorphism takes the germ of a section to its germ in the stalk of the target. -/
private theorem ringMapAsModuleColimitAddEquiv_ιM (U : (Functor.Elements Φ.fiber)ᵒᵖ)
    (z : ((PresheafOfModules.pushforward (F := Functor.Elements.π Φ.fiber) (𝟙 _)).obj
      (ringMapAsModule g).val).obj U) :
    ringMapAsModuleColimitAddEquiv Φ g (PresheafOfModules.ModuleColimit.ιM z) =
      ((Φ.presheafFiberCocone (commRingSheafToRingSheaf O').obj).ι.app U).hom z := by
  let hcM := colimit.isColimit ((PresheafOfModules.pushforward
    (F := Functor.Elements.π Φ.fiber) (𝟙 _)).obj (ringMapAsModule g).val).presheaf
  let hcT := isColimitOfPreserves (forget₂ RingCat.{w} AddCommGrpCat.{w})
    (Φ.isColimitPresheafFiberCocone (commRingSheafToRingSheaf O').obj)
  exact ConcreteCategory.congr_hom (hcM.comp_coconePointUniqueUpToIso_hom hcT U) z

omit [LocallySmall.{w} C] in
/-- The stalk map of `g` takes the germ of `a` to the germ of `g(a)`. -/
private theorem presheafFiber_map_germ (U : (Functor.Elements Φ.fiber)ᵒᵖ)
    (a : (commRingSheafToRingSheaf O).obj.obj (Opposite.op U.unop.obj)) :
    ((Φ.presheafFiber (A := RingCat.{w})).map
        (Functor.whiskerRight g.hom (forget₂ CommRingCat.{w} RingCat.{w}))).hom
        (((Φ.presheafFiberCocone (commRingSheafToRingSheaf O).obj).ι.app U).hom a) =
      ((Φ.presheafFiberCocone (commRingSheafToRingSheaf O').obj).ι.app U).hom
        ((Functor.whiskerRight g.hom
          (forget₂ CommRingCat.{w} RingCat.{w})).app (Opposite.op U.unop.obj) a) :=
  ConcreteCategory.congr_hom (Φ.toPresheafFiber_naturality
    (Functor.whiskerRight g.hom (forget₂ CommRingCat.{w} RingCat.{w}))
    U.unop.obj U.unop.val) a

/-- The stalk of `ringMapAsModule g` is that of the target, as a module. -/
noncomputable def ringMapAsModuleColimitLinearEquiv :
    let hcR := Φ.isColimitPresheafFiberCocone (commRingSheafToRingSheaf O).obj
    let H := (PresheafOfModules.pushforward
      (F := Functor.Elements.π Φ.fiber) (𝟙 _)).obj (ringMapAsModule g).val
    let hcM := colimit.isColimit H.presheaf
    let A := (Φ.presheafFiberCocone (commRingSheafToRingSheaf O).obj).pt
    let B := (Φ.presheafFiber (A := RingCat.{w})).obj (commRingSheafToRingSheaf O').obj
    let ψ : A →+* B := ((Φ.presheafFiber (A := RingCat.{w})).map
      (Functor.whiskerRight g.hom (forget₂ CommRingCat.{w} RingCat.{w}))).hom
    letI : Module B B := (RingHom.id B).toModule
    letI : Module A B := Module.compHom B ψ
    PresheafOfModules.ModuleColimit hcR hcM ≃ₗ[A] B := by
  let cR := Φ.presheafFiberCocone (commRingSheafToRingSheaf O).obj
  let H := (PresheafOfModules.pushforward
    (F := Functor.Elements.π Φ.fiber) (𝟙 _)).obj (ringMapAsModule g).val
  let e := ringMapAsModuleColimitAddEquiv Φ g
  let B := (Φ.presheafFiber (A := RingCat.{w})).obj (commRingSheafToRingSheaf O').obj
  let ψ : cR.pt →+* B := ((Φ.presheafFiber (A := RingCat.{w})).map
    (Functor.whiskerRight g.hom (forget₂ CommRingCat.{w} RingCat.{w}))).hom
  letI : Module B B := (RingHom.id B).toModule
  letI : Module cR.pt B := Module.compHom B ψ
  let cT := Φ.presheafFiberCocone (commRingSheafToRingSheaf O').obj
  exact
    { e with
      map_smul' := by
        intro r m
        obtain ⟨U, a, x, rfl, rfl⟩ :=
          PresheafOfModules.ModuleColimit.jointly_surjective₂ r m
        change e (PresheafOfModules.ModuleColimit.ιR cR a •
          PresheafOfModules.ModuleColimit.ιM x) =
            ψ ((cR.ι.app U).hom a) * e (PresheafOfModules.ModuleColimit.ιM x)
        have hψ : ψ ((cR.ι.app U).hom a) = _ := presheafFiber_map_germ Φ g U a
        rw [PresheafOfModules.ModuleColimit.smul_eq, ringMapAsModuleColimitAddEquiv_ιM,
          ringMapAsModuleColimitAddEquiv_ιM, hψ]
        change (cT.ι.app U).hom (((g.hom.app _).hom a) *
          (show O'.obj.obj ((Functor.Elements.π Φ.fiber).op.obj U) from x)) = _
        exact map_mul _ _ _ }

/-- The two stalk maps of a morphism of sheaves of commutative rings agree. -/
theorem commRingSheafFiberIso_inv_comp :
    (commRingSheafFiberIso Φ O).inv ≫
        (Φ.presheafFiber (A := RingCat.{w})).map
          (Functor.whiskerRight g.hom (forget₂ CommRingCat.{w} RingCat.{w})) ≫
        (commRingSheafFiberIso Φ O').hom =
      (forget₂ CommRingCat.{w} RingCat.{w}).map
        ((Φ.presheafFiber (A := CommRingCat.{w})).map g.hom) := by
  rw [Iso.inv_comp_eq]
  apply Φ.presheafFiber_hom_ext
  intro X x
  change Φ.toPresheafFiber X x (O.obj ⋙ forget₂ CommRingCat.{w} RingCat.{w}) ≫
      (Φ.presheafFiber (A := RingCat.{w})).map
        (Functor.whiskerRight g.hom (forget₂ CommRingCat.{w} RingCat.{w})) ≫
        (Φ.presheafFiberCompIso (forget₂ CommRingCat.{w} RingCat.{w})).hom.app O'.obj =
    Φ.toPresheafFiber X x (O.obj ⋙ forget₂ CommRingCat.{w} RingCat.{w}) ≫
      (Φ.presheafFiberCompIso (forget₂ CommRingCat.{w} RingCat.{w})).hom.app O.obj ≫
      (forget₂ CommRingCat.{w} RingCat.{w}).map
        ((Φ.presheafFiber (A := CommRingCat.{w})).map g.hom)
  simp only [Φ.toPresheafFiber_naturality_assoc,
    Φ.toPresheafFiber_presheafFiberCompIso_hom_app,
    Φ.toPresheafFiber_presheafFiberCompIso_hom_app_assoc, Functor.whiskerRight_app,
    ← Functor.map_comp, Φ.toPresheafFiber_naturality]

/-- The stalk of `ringMapAsModule g` is that of the target, as a module over the stalk of the
source. -/
noncomputable def moduleStalkRingMapEquiv :
    let R' := (Φ.presheafFiber (A := CommRingCat.{w})).obj O.obj
    let T' := (Φ.presheafFiber (A := CommRingCat.{w})).obj O'.obj
    letI : Module R' T' := ((Φ.presheafFiber (A := CommRingCat.{w})).map g.hom).hom.toModule
    let M := moduleStalk Φ O (ringMapAsModule g)
    letI : Module R' M := M.isModule
    M ≃ₗ[R'] T' := by
  let c := forget₂ CommRingCat.{w} RingCat.{w}
  let R' := (Φ.presheafFiber (A := CommRingCat.{w})).obj O.obj
  let T' := (Φ.presheafFiber (A := CommRingCat.{w})).obj O'.obj
  let φ := ((Φ.presheafFiber (A := CommRingCat.{w})).map g.hom).hom
  letI : Module R' T' := φ.toModule
  let M := moduleStalk Φ O (ringMapAsModule g)
  letI : Module R' M := M.isModule
  let A := (Φ.presheafFiberCocone (commRingSheafToRingSheaf O).obj).pt
  let B := (Φ.presheafFiber (A := RingCat.{w})).obj (commRingSheafToRingSheaf O').obj
  let ψ : A →+* B := ((Φ.presheafFiber (A := RingCat.{w})).map
    (Functor.whiskerRight g.hom c)).hom
  let ρ : R' →+* A := (commRingSheafFiberIso Φ O).inv.hom
  letI : Module B B := (RingHom.id B).toModule
  letI : Module A B := Module.compHom B ψ
  let Mc := PresheafOfModules.ModuleColimit
    (Φ.isColimitPresheafFiberCocone (commRingSheafToRingSheaf O).obj)
    (colimit.isColimit ((PresheafOfModules.pushforward
      (F := Functor.Elements.π Φ.fiber) (𝟙 _)).obj (ringMapAsModule g).val).presheaf)
  let e : Mc ≃ₗ[A] B := ringMapAsModuleColimitLinearEquiv Φ g
  refine { (e.toAddEquiv.trans
    (commRingSheafFiberIso Φ O').ringCatIsoToRingEquiv.toAddEquiv) with
    map_smul' := ?_ }
  intro r m
  have hsmul : e (show Mc from r • m) = ψ (ρ r) * e (show Mc from m) :=
    e.map_smul (ρ r) (show Mc from m)
  change (commRingSheafFiberIso Φ O').hom.hom (e (show Mc from r • m)) =
    φ r * (show T' from (commRingSheafFiberIso Φ O').hom.hom (e (show Mc from m)))
  rw [hsmul, map_mul]
  congr 1
  exact ConcreteCategory.congr_hom (commRingSheafFiberIso_inv_comp Φ g) r

/-- The stalk of `ringMapAsModule g` is flat if and only if the stalk map of `g` is. -/
theorem isFlatModuleStalk_ringMapAsModule_iff :
    IsFlatModuleStalk Φ O (ringMapAsModule g) ↔
      ((Φ.presheafFiber (A := CommRingCat.{w})).map g.hom).hom.Flat := by
  let R' := (Φ.presheafFiber (A := CommRingCat.{w})).obj O.obj
  let T' := (Φ.presheafFiber (A := CommRingCat.{w})).obj O'.obj
  let φ := ((Φ.presheafFiber (A := CommRingCat.{w})).map g.hom).hom
  let : Module R' T' := φ.toModule
  let M := moduleStalk Φ O (ringMapAsModule g)
  let : Module R' M := M.isModule
  exact Module.Flat.equiv_iff (moduleStalkRingMapEquiv Φ g)

end FlatRingMapStalk

section FlatMapStalks

variable {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C}

/-- A morphism of sheaves of rings is flat if and only if the stalks of its target at a conservative
family of points are flat over those of its source. -/
theorem isFlatMapULift_iff_forall_isFlatModuleStalk {t : Type*} (p : t → J.Point.{u + 1})
    (hp : (ObjectProperty.ofObj p).IsConservativeFamilyOfPoints)
    {O O' : Sheaf J CommRingCat.{u}} (g : O ⟶ O') :
    AlgebraicGeometry.SheafOfModules.IsFlatMapULift.{u, u + 1, u} g ↔
      ∀ i, IsFlatModuleStalk (p i) ((sheafULift.{u, u + 1, u} J).obj O)
        (ringMapAsModule.{u + 1, u, u + 1} ((sheafULift.{u, u + 1, u} J).map g)) := by
  let : HasSheafify J AddCommGrpCat.{u + 1} :=
    GrothendieckTopology.hasSheafify_addCommGrpCat.{u + 1, u, u + 1} J
  let : J.WEqualsLocallyBijective AddCommGrpCat.{u + 1} :=
    wEqualsLocallyBijective_addCommGrpCat.{u + 1, u + 1, u} J
  have h : AlgebraicGeometry.SheafOfModules.IsFlatMapULift.{u, u + 1, u} g ↔
      IsFlat
        (ringMapAsModule.{u + 1, u, u + 1} ((sheafULift.{u, u + 1, u} J).map g)) := Iff.rfl
  exact h.trans (isFlat_iff_forall_isFlatModuleStalk_of_weakSheafify p hp _ _)

/-- A morphism of sheaves of rings is flat if and only if its stalk maps at a conservative family of
points are. -/
theorem isFlatMapULift_iff_forall_flat {t : Type*} (p : t → J.Point.{u})
    (hp : (ObjectProperty.ofObj (fun i ↦ (p i).ulift.{u + 1})).IsConservativeFamilyOfPoints)
    {O O' : Sheaf J CommRingCat.{u}} (g : O ⟶ O') :
    AlgebraicGeometry.SheafOfModules.IsFlatMapULift.{u, u + 1, u} g ↔
      ∀ i, (((p i).presheafFiber (A := CommRingCat.{u})).map g.hom).hom.Flat := by
  rw [isFlatMapULift_iff_forall_isFlatModuleStalk _ hp]
  exact forall_congr' fun i ↦
    (isFlatModuleStalk_ringMapAsModule_iff.{u + 1, u, u + 1} ((p i).ulift.{u + 1})
      ((sheafULift.{u, u + 1, u} J).map g)).trans
    (uliftPresheafFiber_map_flat_iff (p i) g.hom)

end FlatMapStalks

end DCAG

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

section Conservative

variable (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hX : IsAlgebraicSpace B S hS X)

/-- The geometric points are a conservative family for sheaves in a larger universe. -/
theorem isConservativeFamilyOfPoints_uliftEtaleSitePoint :
    ObjectProperty.IsConservativeFamilyOfPoints
      (ObjectProperty.ofObj (fun x : GeometricPoint B S hS X ↦
        (etaleSitePoint B S hS X x hX).ulift.{u + 1})) := by
  apply ObjectProperty.IsConservativeFamilyOfPoints.mk'
  intro U R hR
  apply smallEtale_sieve_of_pointwise_covering B S hS X U R
  intro z
  obtain ⟨x, p, z', hz⟩ := exists_geo_lift_at_chart_point B S hS X U z
  obtain ⟨V, g, hg, q, hq⟩ := hR ⟨(etaleSitePoint B S hS X x hX).ulift.{u + 1},
    ObjectProperty.ofObj_apply
      (fun y : GeometricPoint B S hS X ↦ (etaleSitePoint B S hS X y hX).ulift.{u + 1}) x⟩
    (ULift.up p)
  refine ⟨V, g, hg, (BigFppfOver.toScheme B S hS).map q.down.val z', ?_⟩
  rwa [← Scheme.Hom.comp_apply, ← Functor.map_comp,
    show q.down.val ≫ (SmallEtale.toOver B S hS X).map g = p.val from
      congrArg Subtype.val (congrArg ULift.down hq)]

end Conservative

section FlatTopos

variable {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)

/-- The morphism of small étale ringed topoi is flat if and only if its stalk maps at the geometric
points are. -/
theorem smallEtaleRingedToposHom_isFlat_iff :
    RingedToposHom.IsFlat (smallEtaleRingedToposHom B S hS f) ↔
      ∀ x : GeometricPoint B S hS X.1,
        (((etaleSitePoint B S hS X.1 x X.2).presheafFiber (A := CommRingCat.{u})).map
          (smallEtaleRingedToposHom B S hS f).fSharpInverseImage.hom).hom.Flat :=
  DCAG.isFlatMapULift_iff_forall_flat _
    (isConservativeFamilyOfPoints_uliftEtaleSitePoint B S hS X.1 X.2) _

/-- A morphism of algebraic spaces is flat if and only if its maps of étale local rings are. -/
theorem isFlat_iff_forall_etaleLocalRingMap_flat :
    IsFlat B S hS f.hom ↔
      ∀ x : GeometricPoint B S hS X.1, (etaleLocalRingMap X.2 f.hom x).Flat := by
  refine ((isFlat_tfae B S hS X.2 Y.2 f.hom).out 1 2).trans ?_
  constructor
  · intro hf x
    exact (isFlatAt_iff_etaleLocalRingMap_flat X.2 Y.2 f.hom x).mp (hf x.image)
  · intro hf x
    obtain ⟨x, rfl⟩ := exists_geometricRepresentative B S hS X.1 x
    exact (isFlatAt_iff_etaleLocalRingMap_flat X.2 Y.2 f.hom x).mpr (hf x)

variable (x : GeometricPoint B S hS X.1)

/-- The map of étale local rings as one of stalks of the structure sheaves. -/
noncomputable def etaleLocalRingMapAsStalkMap :
    ((etaleSitePoint B S hS Y.1 (geometricPointMap f.hom x) Y.2).presheafFiber
        (A := CommRingCat.{u})).obj (smallEtaleRingedTopos B S hS Y).O.obj ⟶
      ((etaleSitePoint B S hS X.1 x X.2).presheafFiber (A := CommRingCat.{u})).obj
        (smallEtaleRingedTopos B S hS X).O.obj :=
  CommRingCat.ofHom
    ((pointStalkRingEquiv B S hS X x).symm.toRingHom.comp
      ((etaleLocalRingMap X.2 f.hom x).comp
        (pointStalkRingEquiv B S hS Y (geometricPointMap f.hom x)).toRingHom))

variable {B S hS f x}

/-- The conjugation of a ring homomorphism by isomorphisms is undone by their inverses. -/
private theorem ringHom_conj_symm {A A' L M : Type*} [CommRing A] [CommRing A'] [CommRing L]
    [CommRing M] (eA : A ≃+* L) (eB : A' ≃+* M) (c : A' →+* A) (φ : M →+* L)
    (hφ : (eA.toRingHom.comp c).comp eB.symm.toRingHom = φ) :
    eA.symm.toRingHom.comp (φ.comp eB.toRingHom) = c := by
  subst hφ
  ext
  simp

/-- The map of étale local rings is the stalk map of the structure sheaves. -/
theorem etaleLocalRingMapAsStalkMap_eq :
    etaleLocalRingMapAsStalkMap B S hS f x = stalkStructureMap B S hS f x :=
  CommRingCat.hom_ext
    (ringHom_conj_symm (pointStalkRingEquiv B S hS X x)
      (pointStalkRingEquiv B S hS Y (geometricPointMap f.hom x))
      (stalkStructureMap B S hS f x).hom
      (etaleLocalRingMap X.2 f.hom x)
      (stalkStructureMapAsEtaleLocalRingMap_eq B S hS f x))

/-- The map of étale local rings is flat if and only if the stalk map of the structure sheaves is.
-/
theorem etaleLocalRingMap_flat_iff_stalkRingMap_flat :
    (etaleLocalRingMap X.2 f.hom x).Flat ↔
      (((etaleSitePoint B S hS X.1 x X.2).presheafFiber (A := CommRingCat.{u})).map
        (smallEtaleRingedToposHom B S hS f).fSharpInverseImage.hom).hom.Flat := by
  set e := (smallEtaleInverseImageFiberRingIso B S hS f x).app
    (smallEtaleRingedTopos B S hS Y).O
  have hsplit : ((etaleSitePoint B S hS X.1 x X.2).presheafFiber
      (A := CommRingCat.{u})).map
        (smallEtaleRingedToposHom B S hS f).fSharpInverseImage.hom =
      e.inv ≫ etaleLocalRingMapAsStalkMap B S hS f x := by
    rw [etaleLocalRingMapAsStalkMap_eq]
    exact (e.inv_hom_id_assoc _).symm
  rw [hsplit]
  have h1 : ((etaleLocalRingMapAsStalkMap B S hS f x).hom.comp
        (CommRingCat.Hom.hom e.inv)).Flat ↔
      ((pointStalkRingEquiv B S hS X x).symm.toRingHom.comp
        ((etaleLocalRingMap X.2 f.hom x).comp
          (pointStalkRingEquiv B S hS Y (geometricPointMap f.hom x)).toRingHom)).Flat :=
    RingHom.Flat.comp_iff_of_bijective_right (ConcreteCategory.bijective_of_isIso e.inv)
  have h2 := RingHom.Flat.comp_iff_of_bijective_left
    (f := (etaleLocalRingMap X.2 f.hom x).comp
      (pointStalkRingEquiv B S hS Y (geometricPointMap f.hom x)).toRingHom)
    (g := (pointStalkRingEquiv B S hS X x).symm.toRingHom)
    (pointStalkRingEquiv B S hS X x).symm.bijective
  have h3 := RingHom.Flat.comp_iff_of_bijective_right
    (f := etaleLocalRingMap X.2 f.hom x)
    (g := (pointStalkRingEquiv B S hS Y (geometricPointMap f.hom x)).toRingHom)
    (pointStalkRingEquiv B S hS Y (geometricPointMap f.hom x)).bijective
  exact (h1.trans (h2.trans h3)).symm

variable (B S hS f)

/-- A morphism of algebraic spaces is flat if and only if its morphism of small étale ringed topoi
is. -/
@[stacks 073C]
theorem isFlat_iff_smallEtaleRingedToposHom_isFlat :
    IsFlat B S hS f.hom ↔
      RingedToposHom.IsFlat (smallEtaleRingedToposHom B S hS f) := by
  rw [isFlat_iff_forall_etaleLocalRingMap_flat, smallEtaleRingedToposHom_isFlat_iff]
  exact forall_congr' fun x ↦ etaleLocalRingMap_flat_iff_stalkRingMap_flat

end FlatTopos

end AlgebraicGeometry.Space
