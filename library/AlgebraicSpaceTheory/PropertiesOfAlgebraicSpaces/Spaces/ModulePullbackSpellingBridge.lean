/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModulePullbackSpellingBridge.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackSectionGenerators
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraUnitEssentiallySmall

/-!
# Two constructions of the direct image of modules

The direct image of modules along a morphism $f$ of ringed topoi has two constructions: restrict
scalars along $f^{-1}𝒪_Y → 𝒪_X$ and then push forward, or push forward and then restrict scalars
along $𝒪_Y → f_*𝒪_X$. The comparison isomorphism between them is the identity on sections. For a
morphism of algebraic spaces the units of the two adjunctions, and the two pullbacks of a section
over a chart, agree.

## Main results

* `AlgebraicGeometry.RingedToposHom.moduleSheafFunctor_map_pushforwardModulesIso`: the comparison of
  the two direct images is the identity on sheaves of sets.
* `AlgebraicGeometry.Space.modulePushforwardIso_hom_app_val_app`: the comparison is the identity on
  sections, for a morphism of algebraic spaces.
* `AlgebraicGeometry.Space.modulePullbackAdjunction_unit_val_app`: the units of the two adjunctions
  agree on sections.
* `AlgebraicGeometry.Space.modulePullbackUnitSection_eq_modulePullbackChartSection`: the two
  pullbacks of a section over a chart are equal.

## References

* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03D7](https://stacks.math.columbia.edu/tag/03D7)
* [Stacks Project, Tag 01D3](https://stacks.math.columbia.edu/tag/01D3)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Sheaf Opposite
open DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward

universe w v u v' u'

namespace CategoryTheory.Adjunction

/-- The unit of an adjunction with its right adjoint replaced by an isomorphic functor is the unit
followed by the isomorphism. -/
theorem unit_app_ofNatIsoRight {C : Type u} [Category.{v} C] {D : Type w} [Category.{v} D]
    {F : C ⥤ D} {G H : D ⥤ C} (adj : F ⊣ G) (iso : G ≅ H) (Z : C) :
    (adj.ofNatIsoRight iso).unit.app Z = adj.unit.app Z ≫ iso.hom.app (F.obj Z) := by
  rw [← Adjunction.homEquiv_id, Adjunction.homEquiv_ofNatIsoRight_apply,
    Adjunction.homEquiv_id]

end CategoryTheory.Adjunction

namespace DCAG.Sheaves.RingedToposModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}

/-- A morphism of sheaves of modules and its morphism of sheaves of sets agree on sections. -/
theorem moduleSheafFunctor_map_hom_app {M₁ M₂ : SheafOfModules.{w} R} (a : M₁ ⟶ M₂)
    (W : Cᵒᵖ) (x : M₁.val.obj W) :
    ((Sheaf.moduleSheafFunctor R).map a).hom.app W x = a.val.app W x :=
  rfl

/-- The identity of a sheaf of sets is the identity on sections. -/
theorem id_hom_app_apply (P : Sheaf J (Type w)) (W : Cᵒᵖ) (x : P.obj.obj W) :
    (CategoryStruct.id P).hom.app W x = x :=
  rfl

/-- The composite of two natural isomorphisms of functors to sheaves of modules, on a section. -/
theorem isoTrans_hom_app_val_app {A : Type u'} [Category.{v'} A]
    {F G H : A ⥤ SheafOfModules.{w} R} (α : F ≅ G) (β : G ≅ H) (N : A) (W : Cᵒᵖ)
    (x : (F.obj N).val.obj W) :
    ((α ≪≫ β).hom.app N).val.app W x
      = (β.hom.app N).val.app W ((α.hom.app N).val.app W x) :=
  rfl

/-- The isomorphism given by an equality of functors to sheaves of modules is a cast on sections. -/
theorem eqToIso_hom_app_val_app {A : Type u'} [Category.{v'} A]
    {P Q : A ⥤ SheafOfModules.{w} R} (h : P = Q) (N : A) (W : Cᵒᵖ)
    (y : (P.obj N).val.obj W) :
    ((eqToIso h).hom.app N).val.app W y
      = cast (congrArg
          (fun T : A ⥤ SheafOfModules.{w} R ↦ ((T.obj N).val.obj W : Type w)) h) y := by
  cases h
  rfl

/-- The morphism of sheaves of sets of the isomorphism given by an equality of functors to sheaves
of modules is given by an equality. -/
theorem moduleSheafFunctor_map_eqToIso_hom_app {A : Type u'} [Category.{v'} A]
    {P Q : A ⥤ SheafOfModules.{w} R} (h : P = Q) (N : A) :
    (Sheaf.moduleSheafFunctor R).map ((eqToIso h).hom.app N)
      = eqToHom (congrArg
          (fun T : A ⥤ SheafOfModules.{w} R ↦
            (Sheaf.moduleSheafFunctor R).obj (T.obj N)) h) := by
  cases h
  exact CategoryTheory.Functor.map_id _ _

end DCAG.Sheaves.RingedToposModules

namespace AlgebraicGeometry.RingedToposHom

open DCAG.Sheaves.RingedToposModules DCAG.Sheaves.GradedAlgebraEssentiallySmall

variable {X Y : AlgebraicGeometry.RingedTopos}
  [X.J.HasSheafCompose (CategoryTheory.forget RingCat)]
  [Y.J.HasSheafCompose (CategoryTheory.forget RingCat)]
  [X.J.HasSheafCompose (CategoryTheory.forget₂ CommRingCat RingCat)]
  [Y.J.HasSheafCompose (CategoryTheory.forget₂ CommRingCat RingCat)]
  [X.J.HasSheafCompose (CategoryTheory.forget AddCommGrpCat)]
  [Y.J.HasSheafCompose (CategoryTheory.forget AddCommGrpCat)]
  (f : AlgebraicGeometry.RingedToposHom X Y)

/-- The comparison of the two direct images is the comparison of the pushforwards of sheaves of
rings followed by an equality of functors. -/
theorem pushforwardModulesIso_hom_app_comp
    (N : SheafOfModules (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) :
    f.pushforwardModulesIso.hom.app N
      = (CategoryTheory.Functor.isoWhiskerRight
          (pullbackRestrictScalarsIso f.toToposHom.pushforward f.ringFsharpInverseImage)
          (SheafOfModules.restrictScalars
            (ringUnit f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)))).hom.app N ≫
        (eqToIso f.pushforwardModules_eq).hom.app N :=
  NatTrans.comp_app _ _ N

/-- The isomorphism given by the equality of the two direct images is the identity on sheaves of
sets. -/
theorem moduleSheafFunctor_map_eqToIso_pushforwardModules_eq
    (N : SheafOfModules (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) :
    (Sheaf.moduleSheafFunctor (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).map
        ((eqToIso f.pushforwardModules_eq).hom.app N)
      = CategoryStruct.id
        (f.toToposHom.pushforward.obj
          (Sheaf.moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.O) N)) :=
  (moduleSheafFunctor_map_eqToIso_hom_app f.pushforwardModules_eq N).trans
    (eqToHom_refl _ _)

/-- On sheaves of sets the comparison of the two direct images is the composite of its two factors.
-/
private theorem moduleSheafFunctor_map_pushforwardModulesIso_comp
    (N : SheafOfModules (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) :
    (Sheaf.moduleSheafFunctor (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).map
        (f.pushforwardModulesIso.hom.app N)
      = (Sheaf.moduleSheafFunctor (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).map
          ((CategoryTheory.Functor.isoWhiskerRight
            (pullbackRestrictScalarsIso f.toToposHom.pushforward f.ringFsharpInverseImage)
            (SheafOfModules.restrictScalars
              (ringUnit f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)))).hom.app N) ≫
        (Sheaf.moduleSheafFunctor (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).map
          ((eqToIso f.pushforwardModules_eq).hom.app N) :=
  (congrArg (Sheaf.moduleSheafFunctor (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).map
      (pushforwardModulesIso_hom_app_comp f N)).trans
    ((Sheaf.moduleSheafFunctor (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).map_comp _ _)

/-- On sheaves of sets the first factor is the identity. -/
private theorem moduleSheafFunctor_map_whiskered_comp
    (N : SheafOfModules (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) :
    (Sheaf.moduleSheafFunctor (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).map
        ((CategoryTheory.Functor.isoWhiskerRight
            (pullbackRestrictScalarsIso f.toToposHom.pushforward f.ringFsharpInverseImage)
            (SheafOfModules.restrictScalars
              (ringUnit f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)))).hom.app N) ≫
        (Sheaf.moduleSheafFunctor (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).map
          ((eqToIso f.pushforwardModules_eq).hom.app N)
      = CategoryStruct.id
          (f.toToposHom.pushforward.obj
            (Sheaf.moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.O) N)) ≫
        (Sheaf.moduleSheafFunctor (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).map
          ((eqToIso f.pushforwardModules_eq).hom.app N) :=
  congrArg
    (fun p ↦ p ≫ (Sheaf.moduleSheafFunctor (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).map
      ((eqToIso f.pushforwardModules_eq).hom.app N))
    (moduleSheafFunctor_map_pullbackRestrictScalarsIso_hom_app
      f.toToposHom.pushforward f.ringFsharpInverseImage
      (ringUnit f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) N)

/-- On sheaves of sets the second factor is the identity. -/
private theorem id_comp_moduleSheafFunctor_map_eqToIso
    (N : SheafOfModules (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) :
    CategoryStruct.id
          (f.toToposHom.pushforward.obj
            (Sheaf.moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.O) N)) ≫
        (Sheaf.moduleSheafFunctor (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).map
          ((eqToIso f.pushforwardModules_eq).hom.app N)
      = CategoryStruct.id
        (f.toToposHom.pushforward.obj
          (Sheaf.moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.O) N)) :=
  (Category.id_comp _).trans (moduleSheafFunctor_map_eqToIso_pushforwardModules_eq f N)

/-- The comparison of the two direct images of sheaves of modules is the identity on sheaves of
sets. -/
theorem moduleSheafFunctor_map_pushforwardModulesIso
    (N : SheafOfModules (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) :
    (Sheaf.moduleSheafFunctor (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).map
        (f.pushforwardModulesIso.hom.app N)
      = CategoryStruct.id
        (f.toToposHom.pushforward.obj
          (Sheaf.moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.O) N)) :=
  (moduleSheafFunctor_map_pushforwardModulesIso_comp f N).trans
    ((moduleSheafFunctor_map_whiskered_comp f N).trans (id_comp_moduleSheafFunctor_map_eqToIso f N))

end AlgebraicGeometry.RingedToposHom

namespace AlgebraicGeometry.Space

open DCAG.Sheaves.RingedToposModules

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)

/-! ### The unit of the adjunction -/

/-- The unit $M → f_*f^*M$ for the second construction of $f_*$ is the unit for the first one
followed by the comparison. -/
theorem unit_modulePullbackAdjunction_app (M : Modules.{u, u} B S hS Y.1 Y.2) :
    (modulePullbackAdjunction B S hS f).unit.app M
      = (pullbackAdjPushforwardModules
            (smallEtaleRingedToposModulesHom B S hS f)).unit.app M ≫
        (modulePushforwardIso B S hS f).hom.app ((modulePullback B S hS f).obj M) := by
  rw [modulePullbackAdjunction]
  exact Adjunction.unit_app_ofNatIsoRight _ _ M

/-! ### The comparison on sections -/

/-- The comparison of the two direct images of modules along a morphism of algebraic spaces is the
comparison for ringed topoi followed by an identification of restrictions of scalars. -/
theorem modulePushforwardIso_eq :
    modulePushforwardIso B S hS f
      = (smallEtaleRingedToposHom B S hS f).pushforwardModulesIso ≪≫
        pushforwardModulesIsoModulePushforward B S hS f :=
  rfl

/-- The comparison for ringed topoi is the identity on sections, for a morphism of algebraic spaces.
-/
theorem pushforwardModulesIso_hom_app_val_app (N : Modules.{u, u} B S hS X.1 X.2)
    (W : (SmallEtale B S hS Y.1)ᵒᵖ)
    (y : ((modulePushforward B S hS f).obj N).val.obj W) :
    ((smallEtaleRingedToposHom B S hS f).pushforwardModulesIso.hom.app N).val.app W y = y :=
  (moduleSheafFunctor_map_hom_app
      ((smallEtaleRingedToposHom B S hS f).pushforwardModulesIso.hom.app N) W y).symm.trans
    ((congrArg (fun m ↦ m.hom.app W y)
        (AlgebraicGeometry.RingedToposHom.moduleSheafFunctor_map_pushforwardModulesIso
          (smallEtaleRingedToposHom B S hS f) N)).trans
      (id_hom_app_apply
        ((smallEtaleDirectImage B S hS f).obj (moduleSetSheaf B S hS X N)) W y))

/-- The isomorphism given by the equality of the two direct images is the identity on sections. -/
theorem eqToIso_pushforwardModules_hom_app_val_app (N : Modules.{u, u} B S hS X.1 X.2)
    (W : (SmallEtale B S hS Y.1)ᵒᵖ)
    (y : ((modulePushforward B S hS f).obj N).val.obj W) :
    ((eqToIso (pushforwardModules_eq_modulePushforward B S hS f)).hom.app N).val.app W y = y :=
  (eqToIso_hom_app_val_app (pushforwardModules_eq_modulePushforward B S hS f) N W y).trans rfl

/-- The identification of the two restrictions of scalars is the isomorphism given by the equality
of the two functors. -/
theorem pushforwardModulesIsoModulePushforward_eq_eqToIso :
    pushforwardModulesIsoModulePushforward B S hS f =
      eqToIso (pushforwardModules_eq_modulePushforward B S hS f) := by
  apply Iso.ext
  apply NatTrans.ext
  funext N
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.Hom.ext
  funext W
  apply ModuleCat.Hom.ext
  ext y
  exact (pushforwardModulesIsoModulePushforward_hom_app_val_app B S hS f N W y).trans
    (eqToIso_pushforwardModules_hom_app_val_app B S hS f N W y).symm

/-- The comparison of the two direct images is the comparison for ringed topoi followed by the
isomorphism given by an equality of functors. -/
theorem modulePushforwardIso_eq_eqToIso :
    modulePushforwardIso B S hS f
      = (smallEtaleRingedToposHom B S hS f).pushforwardModulesIso ≪≫
        eqToIso (pushforwardModules_eq_modulePushforward B S hS f) :=
  (modulePushforwardIso_eq B S hS f).trans
    (congrArg
      (fun e : (smallEtaleRingedToposHom B S hS f).pushforwardModules ≅
          modulePushforward B S hS f ↦
        (smallEtaleRingedToposHom B S hS f).pushforwardModulesIso ≪≫ e)
      (pushforwardModulesIsoModulePushforward_eq_eqToIso B S hS f))

/-- The comparison of the two direct images of modules along a morphism of algebraic spaces is the
identity on sections. -/
theorem modulePushforwardIso_hom_app_val_app (N : Modules.{u, u} B S hS X.1 X.2)
    (W : (SmallEtale B S hS Y.1)ᵒᵖ)
    (y : ((modulePushforward B S hS f).obj N).val.obj W) :
    ((modulePushforwardIso B S hS f).hom.app N).val.app W y = y :=
  (isoTrans_hom_app_val_app (smallEtaleRingedToposHom B S hS f).pushforwardModulesIso
      (pushforwardModulesIsoModulePushforward B S hS f) N W y).trans
    ((congrArg
        (fun z ↦ ((pushforwardModulesIsoModulePushforward B S hS f).hom.app N).val.app W z)
        (pushforwardModulesIso_hom_app_val_app B S hS f N W y)).trans
      (pushforwardModulesIsoModulePushforward_hom_app_val_app B S hS f N W y))

/-! ### The two units on sections -/

/-- The units of the two adjunctions between pullback and direct image of modules agree on sections.
-/
theorem modulePullbackAdjunction_unit_val_app (M : Modules.{u, u} B S hS Y.1 Y.2)
    (W : (SmallEtale B S hS Y.1)ᵒᵖ) (s : M.val.obj W) :
    ((modulePullbackAdjunction B S hS f).unit.app M).val.app W s
      = ((pullbackAdjPushforwardModules
          (smallEtaleRingedToposModulesHom B S hS f)).unit.app M).val.app W s :=
  (congrArg
    (fun m : M ⟶ (modulePushforward B S hS f).obj ((modulePullback B S hS f).obj M) ↦
      m.val.app W s)
    (unit_modulePullbackAdjunction_app B S hS f M)).trans
    ((SheafOfModules.comp_val_app_apply _ _ W s).trans
      (modulePushforwardIso_hom_app_val_app B S hS f _ W _))

/-- The pullbacks of a section over a chart that the two adjunctions give are equal. -/
theorem modulePullbackUnitSection_eq_modulePullbackChartSection
    (M : Modules.{u, u} B S hS Y.1 Y.2) (d : ChartDiagram B S hS X.1 Y.1 f.hom)
    (s : M.val.obj (op d.V)) :
    modulePullbackUnitSection B S hS f M d s = modulePullbackChartSection B S hS f M d s :=
  congrArg
    ((moduleChartProjection B S hS f d.V (indexOfChartDiagram B S hS f d)).app
      (moduleSetSheaf B S hS X ((modulePullback B S hS f).obj M)))
    (modulePullbackAdjunction_unit_val_app B S hS f M (op d.V) s)

end AlgebraicGeometry.Space

end
