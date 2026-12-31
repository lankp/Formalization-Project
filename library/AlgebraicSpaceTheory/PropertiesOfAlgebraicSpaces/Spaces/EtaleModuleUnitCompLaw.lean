/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleModuleUnitCompLaw.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackUnitChain
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackUnitComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackUnitSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FreeModuleSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleChartCorrespondence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackSpellingBridge
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafOfDifferentialsComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleInverseImageIsoComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackAssoc
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackCompIsoEtaleRestriction
public import Mathlib.RingTheory.Etale.Finite

/-!
# The unit of étale restriction of modules and of sheaves of sets

Let `f : D ⟶ A` be an étale morphism of algebraic spaces over `S` and let `M` be an `𝒪_A`-module.
The unit `M ⟶ f_*(M|_D)` of étale restriction of modules (Stacks 03LU, 03LW) has on sections the
values of the unit of étale restriction of sheaves of sets (Stacks 03LQ). Both are decomposed over
the adjunction of the small étale topoi.

## Main results

* `AlgebraicGeometry.Space.etaleModulePullbackAdjunction_unit_val_app_decomp`: the decomposition for
  modules.
* `AlgebraicGeometry.Space.smallEtaleSetRestrictionAdjunction_unit_app_eq_smallToposMorphismTypeU`:
  the decomposition for sheaves of sets.
* `AlgebraicGeometry.Space.etaleModulePullbackAdjunction_unit_val_app_eq_setRestriction`: the
  comparison.

## References

* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03LQ](https://stacks.math.columbia.edu/tag/03LQ)
* [Stacks Project, Tag 03LW](https://stacks.math.columbia.edu/tag/03LW)
* [Stacks Project, Tag 03D3](https://stacks.math.columbia.edu/tag/03D3)
* [Stacks Project, Tag 03D7](https://stacks.math.columbia.edu/tag/03D7)
* [Stacks Project, Tag 04W6](https://stacks.math.columbia.edu/tag/04W6)
-/
@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward
open DCAG.Sheaves.RingedToposModules

universe u

namespace CategoryTheory.Adjunction

universe v₁ v₂ u₁ u₂

variable {CC : Type u₁} [Category.{v₁} CC] {DD : Type u₂} [Category.{v₂} DD]

/-- The unit of an adjunction transported along an isomorphism of the left adjoint. -/
theorem ofNatIsoLeft_unit_app {F F' : CC ⥤ DD} {G : DD ⥤ CC} (adj : F ⊣ G) (iso : F ≅ F')
    (X : CC) :
    (adj.ofNatIsoLeft iso).unit.app X = adj.unit.app X ≫ G.map (iso.hom.app X) := by
  rw [ofNatIsoLeft_unit, NatTrans.comp_app, Functor.whiskerRight_app]

end CategoryTheory.Adjunction

namespace CategoryTheory.Sheaf

universe w v₁ u₁

variable {CC : Type u₁} [Category.{v₁} CC] {JJ : GrothendieckTopology CC}

/-- The value of a composite of morphisms of sheaves of sets on a section. -/
theorem comp_hom_app_apply {P Q R : Sheaf JJ (Type w)} (a : P ⟶ Q) (b : Q ⟶ R) (W : CCᵒᵖ)
    (x : P.obj.obj W) : (a ≫ b).hom.app W x = b.hom.app W (a.hom.app W x) := rfl

universe w' v₂ u₂

variable {DD : Type u₂} [Category.{v₂} DD] {KK : GrothendieckTopology DD}

/-- The value on a section of the image of a composite under a functor of sheaves of sets, from the
values for the two factors. -/
theorem map_comp_hom_app_apply (F : Sheaf JJ (Type w) ⥤ Sheaf KK (Type w'))
    {P Q R : Sheaf JJ (Type w)} (a : P ⟶ Q) (b : Q ⟶ R) (W : DDᵒᵖ) (x : (F.obj P).obj.obj W)
    {y : (F.obj Q).obj.obj W} (ha : (F.map a).hom.app W x = y) {t : (F.obj R).obj.obj W}
    (hb : (F.map b).hom.app W y = t) :
    (F.map (a ≫ b)).hom.app W x = t := by
  rw [F.map_comp, comp_hom_app_apply, ha, hb]

/-- Equal morphisms of sheaves of sets have images under a functor that agree on sections. -/
theorem map_hom_app_congr (F : Sheaf JJ (Type w) ⥤ Sheaf KK (Type w'))
    {P Q : Sheaf JJ (Type w)} {a b : P ⟶ Q} (h : a = b) (W : DDᵒᵖ)
    (x : (F.obj P).obj.obj W) :
    (F.map a).hom.app W x = (F.map b).hom.app W x := by rw [h]

/-- A morphism of sheaves of sets has equal values on equal sections. -/
theorem hom_app_apply_congr {P Q : Sheaf JJ (Type w)} (a : P ⟶ Q) (W : CCᵒᵖ)
    {x y : P.obj.obj W} (h : x = y) : a.hom.app W x = a.hom.app W y := by rw [h]

end CategoryTheory.Sheaf

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable {A C D : AlgebraicSpaces B S hS}

/-- The unit for inverse and direct image of modules (Stacks 03D7) is composed from the unit for
sheaves of modules over the inverse image of the structure sheaf (Stacks 03D3) and the unit of the
extension of scalars. -/
theorem pullbackAdjPushforwardModules_unit_app (f : D ⟶ A)
    (M : Modules.{u, u} B S hS A.1 A.2) :
    (pullbackAdjPushforwardModules (X := smallEtaleRingedTopos B S hS D)
        (Y := smallEtaleRingedTopos B S hS A)
        (smallEtaleRingedToposModulesHom B S hS f)).unit.app M =
      (inverseImageAdjDirectImageModules (smallEtaleRingedToposHom B S hS f).toToposHom
            (structureRingSheaf B S hS A)).unit.app M ≫
        (directImageModules (smallEtaleRingedToposHom B S hS f).toToposHom
            (structureRingSheaf B S hS A)).map
          ((extendScalarsFSharpAdjunction B S hS f).unit.app
            ((inverseImageModules (smallEtaleRingedToposHom B S hS f).toToposHom
              (structureRingSheaf B S hS A)).obj M)) :=
  rfl

/-- On the underlying sheaves of sets, the unit of the extension of scalars followed by the
isomorphism `f^*M ≅ M|_D` is the isomorphism `f⁻¹M ≅ M|_D` of the inverse image with étale
restriction. -/
theorem moduleSheafFunctor_map_extendScalarsFSharpAdjunction_unit_app_comp (f : D ⟶ A)
    (hf : IsEtale B S hS f.hom) (M : Modules.{u, u} B S hS A.1 A.2) :
    (Sheaf.moduleSheafFunctor (inverseImageRingSheaf.{u, u, u, u + 1, u, u + 1}
            (smallEtaleRingedToposHom B S hS f).toToposHom
            (structureRingSheaf B S hS A))).map
          ((extendScalarsFSharpAdjunction B S hS f).unit.app
            ((inverseImageModules (smallEtaleRingedToposHom B S hS f).toToposHom
              (structureRingSheaf B S hS A)).obj M)) ≫
        (Sheaf.moduleSheafFunctor (structureRingSheaf B S hS D)).map
          ((modulePullbackIsoEtaleModulePullback B S hS f hf).hom.app M) =
      (smallToposMorphismTypeUInverseImageIso B S hS f hf).hom.app
        ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS A)).obj M) :=
  Sheaf.hom_ext_sections fun U m ↦
    modulePullbackIsoEtaleModulePullback_unit_app B S hS f hf M U m

/-- The direct image of modules over `f⁻¹𝒪_A` to modules over `𝒪_A`, on underlying sheaves of sets,
is the direct image of the small étale topoi. -/
theorem moduleSheafFunctor_map_directImageModules_map' (f : D ⟶ A)
    {N N' : SheafOfModules.{u} (inverseImageRingSheaf.{u, u, u, u + 1, u, u + 1}
      (smallEtaleRingedToposHom B S hS f).toToposHom (structureRingSheaf B S hS A))}
    (ψ : N ⟶ N') :
    (Sheaf.moduleSheafFunctor (structureRingSheaf B S hS A)).map
        ((directImageModules (smallEtaleRingedToposHom B S hS f).toToposHom
          (structureRingSheaf B S hS A)).map ψ) =
      (smallEtaleDirectImage B S hS f).map
        ((Sheaf.moduleSheafFunctor (inverseImageRingSheaf.{u, u, u, u + 1, u, u + 1}
          (smallEtaleRingedToposHom B S hS f).toToposHom
          (structureRingSheaf B S hS A))).map ψ) :=
  moduleSheafFunctor_map_directImageModules_map
    (smallEtaleRingedToposHom B S hS f).toToposHom (structureRingSheaf B S hS A) ψ

/-- The unit `M ⟶ f_*f⁻¹M` of the inverse and direct image of modules, on underlying sheaves of
sets, is the unit of the small étale topoi. -/
theorem moduleSheafFunctor_map_inverseImageAdj_unit_app (f : D ⟶ A)
    (M : Modules.{u, u} B S hS A.1 A.2) :
    (Sheaf.moduleSheafFunctor (structureRingSheaf B S hS A)).map
        ((inverseImageAdjDirectImageModules (smallEtaleRingedToposHom B S hS f).toToposHom
          (structureRingSheaf B S hS A)).unit.app M) =
      (smallToposMorphismTypeU B S hS f).adj.unit.app
        ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS A)).obj M) :=
  moduleSheafFunctor_map_inverseImageAdjDirectImageModules_unit_app
    (smallEtaleRingedToposHom B S hS f).toToposHom (structureRingSheaf B S hS A) M

/-! ### The unit on sections -/

/-- The value of the unit of étale restriction on a section: the unit `M ⟶ f_*f⁻¹M`, then the direct
image of the unit of the extension of scalars, then the direct image of the isomorphism
`f^*M ≅ M|_D`. -/
theorem etaleModulePullbackAdjunction_unit_val_app_decomp (f : D ⟶ A) (hf : IsEtale B S hS f.hom)
    (M : Modules.{u, u} B S hS A.1 A.2) (W : (SmallEtale B S hS A.1)ᵒᵖ) (s : M.val.obj W) :
    ((etaleModulePullbackAdjunction B S hS f hf).unit.app M).val.app W s =
      ((modulePushforward B S hS f).map
          ((modulePullbackIsoEtaleModulePullback B S hS f hf).hom.app M)).val.app W
        (((directImageModules (smallEtaleRingedToposHom B S hS f).toToposHom
              (structureRingSheaf B S hS A)).map
            ((extendScalarsFSharpAdjunction B S hS f).unit.app
              ((inverseImageModules (smallEtaleRingedToposHom B S hS f).toToposHom
                (structureRingSheaf B S hS A)).obj M))).val.app W
          (((inverseImageAdjDirectImageModules (smallEtaleRingedToposHom B S hS f).toToposHom
            (structureRingSheaf B S hS A)).unit.app M).val.app W s)) :=
  (modulesHom_val_app_congr (etaleModulePullbackAdjunction_unit_app B S hS f hf M) W s).trans
    ((SheafOfModules.comp_val_app_apply _ _ W s).trans
      (congrArg
        (fun z ↦ ((modulePushforward B S hS f).map
            ((modulePullbackIsoEtaleModulePullback B S hS f hf).hom.app M)).val.app W z)
        ((modulePullbackAdjunction_unit_val_app B S hS f M W s).trans
          ((modulesHom_val_app_congr (pullbackAdjPushforwardModules_unit_app B S hS f M) W s).trans
            (SheafOfModules.comp_val_app_apply _ _ W s)))))

/-- The value on a section of the direct image of a morphism of modules over `f⁻¹𝒪_A`, in terms of
the underlying sheaves of sets. -/
theorem smallEtaleDirectImage_map_moduleSheafFunctor_hom_app (f : D ⟶ A)
    {N N' : SheafOfModules.{u} (inverseImageRingSheaf.{u, u, u, u + 1, u, u + 1}
      (smallEtaleRingedToposHom B S hS f).toToposHom (structureRingSheaf B S hS A))}
    (ψ : N ⟶ N') (W : (SmallEtale B S hS A.1)ᵒᵖ)
    (y : ((directImageModules (smallEtaleRingedToposHom B S hS f).toToposHom
      (structureRingSheaf B S hS A)).obj N).val.obj W) :
    ((smallEtaleDirectImage B S hS f).map
        ((Sheaf.moduleSheafFunctor (inverseImageRingSheaf.{u, u, u, u + 1, u, u + 1}
          (smallEtaleRingedToposHom B S hS f).toToposHom
          (structureRingSheaf B S hS A))).map ψ)).hom.app W y =
      ((directImageModules (smallEtaleRingedToposHom B S hS f).toToposHom
        (structureRingSheaf B S hS A)).map ψ).val.app W y :=
  (Sheaf.hom_congr_app_apply
    (moduleSheafFunctor_map_directImageModules_map' B S hS f ψ).symm W y).trans
    (moduleSheafFunctor_map_hom_app _ W y)

/-- The value on a section of the direct image of a morphism of modules, in terms of the underlying
sheaves of sets. -/
theorem smallEtaleDirectImage_map_moduleSheafFunctor_modulePushforward_hom_app (f : D ⟶ A)
    {N N' : Modules.{u, u} B S hS D.1 D.2} (φ : N ⟶ N') (W : (SmallEtale B S hS A.1)ᵒᵖ)
    (y : ((modulePushforward B S hS f).obj N).val.obj W) :
    ((smallEtaleDirectImage B S hS f).map
        ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS D)).map φ)).hom.app W y =
      ((modulePushforward B S hS f).map φ).val.app W y :=
  (Sheaf.hom_congr_app_apply
    (moduleSheafFunctor_map_modulePushforward_map B S hS f φ).symm W y).trans
    (moduleSheafFunctor_map_hom_app _ W y)

/-- The unit of étale restriction of sheaves of sets is the unit of the small étale topoi followed
by the direct image of the isomorphism of the inverse image with étale restriction. -/
theorem smallEtaleSetRestrictionAdjunction_unit_app_eq_smallToposMorphismTypeU (f : D ⟶ A)
    (hf : IsEtale B S hS f.hom) (M : Modules.{u, u} B S hS A.1 A.2) :
    (smallEtaleSetRestrictionAdjunction B S hS f hf).unit.app
          (moduleSetSheaf B S hS A M) =
      (smallToposMorphismTypeU B S hS f).adj.unit.app (moduleSetSheaf B S hS A M) ≫
        (smallEtaleDirectImage B S hS f).map
          ((smallToposMorphismTypeUInverseImageIso B S hS f hf).hom.app
            (moduleSetSheaf B S hS A M)) :=
  (Adjunction.unit_leftAdjointUniq_hom_app (smallToposMorphismTypeU B S hS f).adj
    (smallEtaleSetRestrictionAdjunction B S hS f hf) (moduleSetSheaf B S hS A M)).symm

/-- The unit `M ⟶ f_*f⁻¹M` of modules and that of the small étale topoi have the same value on a
section. -/
theorem inverseImageAdj_unit_val_app (f : D ⟶ A)
    (M : Modules.{u, u} B S hS A.1 A.2) (W : (SmallEtale B S hS A.1)ᵒᵖ) (s : M.val.obj W) :
    ((smallToposMorphismTypeU B S hS f).adj.unit.app
        (moduleSetSheaf B S hS A M)).hom.app W s =
      (((inverseImageAdjDirectImageModules (smallEtaleRingedToposHom B S hS f).toToposHom
        (structureRingSheaf B S hS A)).unit.app M).val.app W s) :=
  (Sheaf.hom_congr_app_apply (moduleSheafFunctor_map_inverseImageAdj_unit_app B S hS f M).symm
      W s).trans
    (moduleSheafFunctor_map_hom_app _ W s)

/-! ### The direct image of the comparison of inverse image and étale restriction, on a section -/

section SetStep

variable (f : D ⟶ A) (hf : IsEtale B S hS f.hom) (M : Modules.{u, u} B S hS A.1 A.2)
  (W : (SmallEtale B S hS A.1)ᵒᵖ)

/-- The value on a section of the direct image of the isomorphism `f⁻¹M ≅ M|_D`: the direct image of
the unit of the extension of scalars followed by that of the isomorphism `f^*M ≅ M|_D`. -/
theorem smallEtaleDirectImage_map_inverseImageIso_hom_app
    (z : ((smallEtaleDirectImage B S hS f).obj
      ((Sheaf.moduleSheafFunctor (inverseImageRingSheaf.{u, u, u, u + 1, u, u + 1}
            (smallEtaleRingedToposHom B S hS f).toToposHom
            (structureRingSheaf B S hS A))).obj
        ((inverseImageModules (smallEtaleRingedToposHom B S hS f).toToposHom
          (structureRingSheaf B S hS A)).obj M))).obj.obj W) :
    ((smallEtaleDirectImage B S hS f).map
        ((smallToposMorphismTypeUInverseImageIso B S hS f hf).hom.app
          ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS A)).obj M))).hom.app W z =
      ((modulePushforward B S hS f).map
          ((modulePullbackIsoEtaleModulePullback B S hS f hf).hom.app M)).val.app W
        (((directImageModules (smallEtaleRingedToposHom B S hS f).toToposHom
              (structureRingSheaf B S hS A)).map
            ((extendScalarsFSharpAdjunction B S hS f).unit.app
              ((inverseImageModules (smallEtaleRingedToposHom B S hS f).toToposHom
                (structureRingSheaf B S hS A)).obj M))).val.app W z) :=
  (Sheaf.map_hom_app_congr (smallEtaleDirectImage B S hS f)
    (moduleSheafFunctor_map_extendScalarsFSharpAdjunction_unit_app_comp B S hS f hf M).symm W
      z).trans
    (Sheaf.map_comp_hom_app_apply (smallEtaleDirectImage B S hS f) _ _ W z
      (smallEtaleDirectImage_map_moduleSheafFunctor_hom_app B S hS f _ W z)
      (smallEtaleDirectImage_map_moduleSheafFunctor_modulePushforward_hom_app B S hS f _ W _))

/-- The unit of étale restriction of modules and the unit of étale restriction of sheaves of sets
have the same value on a section. -/
theorem etaleModulePullbackAdjunction_unit_val_app_eq_setRestriction (s : M.val.obj W) :
    ((etaleModulePullbackAdjunction B S hS f hf).unit.app M).val.app W s =
      ((smallEtaleSetRestrictionAdjunction B S hS f hf).unit.app
        (moduleSetSheaf B S hS A M)).hom.app W s :=
  ((Sheaf.hom_congr_app_apply
        (smallEtaleSetRestrictionAdjunction_unit_app_eq_smallToposMorphismTypeU
          B S hS f hf M) W s).trans
    ((Sheaf.comp_hom_app_apply
          ((smallToposMorphismTypeU B S hS f).adj.unit.app (moduleSetSheaf B S hS A M))
          ((smallEtaleDirectImage B S hS f).map
            ((smallToposMorphismTypeUInverseImageIso B S hS f hf).hom.app
              (moduleSetSheaf B S hS A M))) W s).trans
      ((Sheaf.hom_app_apply_congr
            ((smallEtaleDirectImage B S hS f).map
              ((smallToposMorphismTypeUInverseImageIso B S hS f hf).hom.app
                (moduleSetSheaf B S hS A M))) W
            (inverseImageAdj_unit_val_app B S hS f M W s)).trans
        ((smallEtaleDirectImage_map_inverseImageIso_hom_app B S hS f hf M W _).trans
          (etaleModulePullbackAdjunction_unit_val_app_decomp B S hS f hf M W s).symm)))).symm

end SetStep

end AlgebraicGeometry.Space

end
