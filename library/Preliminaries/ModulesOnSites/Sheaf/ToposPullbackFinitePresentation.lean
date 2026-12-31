/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposPullbackFinitePresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.BaseChangeUnitor
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleFinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackFree
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackLocalGeneration
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackProperties

/-!
# The pullback of a sheaf of modules with a finite presentation

Let `f` be a morphism of ringed topoi.

## Main definitions

* `DCAG.Sheaves.FinitePresentation.pullbackModulesUnitIso`: the pullback of the structure sheaf is
  the structure sheaf.
* `DCAG.Sheaves.FinitePresentation.presentationPullbackModules`: the pullback of a presentation.

## Main results

* `DCAG.SheafOfModules.isFinitePresentation_of_locally_presented`: a sheaf of modules with finite
  presentations on a covering of every object is of finite presentation.
* `DCAG.Sheaves.FinitePresentation.isFinitePresentation_pullbackModules_of_inverseImage_local`: the
  pullback of `F` is of finite presentation if the inverse image of `F` has finite presentations on
  a covering of every object.

## References

* [Stacks Project, Tag 03DO](https://stacks.math.columbia.edu/tag/03DO)
* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 03D6](https://stacks.math.columbia.edu/tag/03D6)
* [Stacks Project, Tag 03D7](https://stacks.math.columbia.edu/tag/03D7)
* [Stacks Project, Tag 03CZ](https://stacks.math.columbia.edu/tag/03CZ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.SheafOfModules

/-! ### The local criterion for finite presentation -/

section Local

universe u v u₁

variable {C : Type u₁} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  [∀ V : C, HasWeakSheafify (J.over V) AddCommGrpCat.{u}]
  [∀ V : C, (J.over V).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- A sheaf of modules is of finite presentation if every object has a covering on whose members the
module has a finite presentation. -/
theorem isFinitePresentation_of_locally_presented (M : _root_.SheafOfModules.{u} R)
    (hM : ∀ U : C, ∃ T : J.Cover U, ∀ (V : C) (g : V ⟶ U), T g →
      ∃ P : (M.over V).Presentation, P.IsFinite) :
    M.IsFinitePresentation :=
  isFinitePresentation_of_coversTop
    (Subtype.val (p := fun V : C => ∃ P : (M.over V).Presentation, P.IsFinite))
    (fun U => by
      obtain ⟨T, hT⟩ := hM U
      exact J.superset_covering (fun Z g hg => ⟨⟨Z, hT Z g hg⟩, ⟨𝟙 Z⟩⟩) T.2)
    (fun i => i.2)

end Local

end DCAG.SheafOfModules

namespace DCAG.Sheaves.FinitePresentation

/-! ### Pullback along a morphism of ringed topoi: the global statement -/

section RingedTopos

open AlgebraicGeometry DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward
open DCAG.Sheaves.RingedToposModules

universe v u v' u' w w'

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [X.J.HasSheafCompose (forget RingCat.{w})]
  [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]
  [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify Y.J AddCommGrpCat.{w'}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}]
  (f : RingedToposHom X Y)

/-- The inverse image of the structure sheaf of the target, viewed as a module over the
inverse-image sheaf of rings, is the structure sheaf of that ring. -/
noncomputable def inverseImageModulesUnitIso :
    _root_.SheafOfModules.unit
        (inverseImageRingSheaf f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) ≅
      (inverseImageModules f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).obj
        (_root_.SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) :=
  let _ := f.toToposHom.preservesFiniteLimits
  pullbackModuleUnitIso X.J f.toToposHom.inverseImage (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)

/-- Extension of scalars along the inverse-image form of the structure map carries the
structure sheaf of `f⁻¹O_D` to the structure sheaf `O_C`. -/
noncomputable def extendScalarsFSharpUnitIso :
    (extendScalarsFSharp f).obj (_root_.SheafOfModules.unit
        (inverseImageRingSheaf f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))) ≅
      _root_.SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O) :=
  DCAG.SheafOfModules.ChangeOfRings.baseChangeUnitor _
    (extendRestrictScalarsAdjunction X.J (fSharpCommRing f)
      (inverseImageRingSheaf f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).property
      (DCAG.SheafOfModules.Tensor.ringSheaf X.O).property)

/-- The structure sheaf is its own pullback. The pullback of `O_D`, viewed as a module over itself,
along a morphism of ringed topoi is `O_C`. -/
noncomputable def pullbackModulesUnitIso :
    _root_.SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O) ≅
      (f.pullbackModules).obj
        (_root_.SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) :=
  (extendScalarsFSharpUnitIso f).symm ≪≫
    (extendScalarsFSharp f).mapIso (inverseImageModulesUnitIso f)

omit [HasWeakSheafify Y.J AddCommGrpCat.{w'}]
  [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}] in
/-- Pullback along a morphism of ringed topoi preserves colimits, being a left adjoint. -/
instance preservesColimitsOfSize_pullbackModules :
    PreservesColimitsOfSize.{w, w} (f.pullbackModules) :=
  (pullbackAdjPushforwardModules f).leftAdjoint_preservesColimits

end RingedTopos

/-! ### Extension of scalars of presentations on a slice -/

section ExtendScalarsOver

open DCAG.Sheaves.RingedToposModules DCAG.Sheaves.LocalGeneration

universe v u w

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {A₁ A₂ : Cᵒᵖ ⥤ CommRingCat.{w}} (θ : A₁ ⟶ A₂)
  (h₁ : Presheaf.IsSheaf J (DCAG.PresheafOfModules.ChangeOfRings.ringPresheaf A₁))
  (h₂ : Presheaf.IsSheaf J (DCAG.PresheafOfModules.ChangeOfRings.ringPresheaf A₂))
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [∀ V : C, HasWeakSheafify (J.over V) AddCommGrpCat.{w}]
  [∀ V : C, (J.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- Extension of scalars of sheaves of modules on the slice over `V`. -/
noncomputable def extendScalarsOver (V : C) :
    _root_.SheafOfModules.{w} ((commRingSheaf J A₁ h₁).over V) ⥤
      _root_.SheafOfModules.{w} ((commRingSheaf J A₂ h₂).over V) :=
  extendScalars (J.over V) (Functor.whiskerLeft (Over.forget V).op θ)
    ((commRingSheaf J A₁ h₁).over V).property
    ((commRingSheaf J A₂ h₂).over V).property

/-- Extension of scalars on the slice site over `V` is left adjoint to restriction of
scalars. -/
noncomputable def extendScalarsOverAdj (V : C) :
    extendScalarsOver θ h₁ h₂ V ⊣ _root_.SheafOfModules.restrictScalars
      (commRingSheafMap (J.over V) (Functor.whiskerLeft (Over.forget V).op θ)
        ((commRingSheaf J A₁ h₁).over V).property
        ((commRingSheaf J A₂ h₂).over V).property) :=
  extendRestrictScalarsAdjunction (J.over V) (Functor.whiskerLeft (Over.forget V).op θ)
    ((commRingSheaf J A₁ h₁).over V).property
    ((commRingSheaf J A₂ h₂).over V).property

omit [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- Extension of scalars on a slice site preserves colimits, being a left adjoint. -/
instance preservesColimitsOfSize_extendScalarsOver (V : C) :
    PreservesColimitsOfSize.{w, w} (extendScalarsOver θ h₁ h₂ V) :=
  (extendScalarsOverAdj θ h₁ h₂ V).leftAdjoint_preservesColimits

/-- Extension of scalars on a slice site carries the structure sheaf to the structure
sheaf. -/
noncomputable def extendScalarsOverUnitIso (V : C) :
    _root_.SheafOfModules.unit ((commRingSheaf J A₂ h₂).over V) ≅
      (extendScalarsOver θ h₁ h₂ V).obj
        (_root_.SheafOfModules.unit ((commRingSheaf J A₁ h₁).over V)) :=
  (DCAG.SheafOfModules.ChangeOfRings.baseChangeUnitor _
    (extendScalarsOverAdj θ h₁ h₂ V)).symm

/-- Extension of scalars commutes with restriction to the slice over `V`, for the functor
`extendScalarsOver`. -/
noncomputable def extendScalarsOverObjIso
    (M : _root_.SheafOfModules.{w} (commRingSheaf J A₁ h₁)) (V : C) :
    (extendScalarsOver θ h₁ h₂ V).obj (M.over V) ≅
      ((extendScalars J θ h₁ h₂).obj M).over V :=
  extendScalarsOverIso θ h₁ h₂ V M

/-- Extension of scalars transports a presentation through restriction to a slice site. -/
noncomputable def presentationExtendScalarsOver
    (M : _root_.SheafOfModules.{w} (commRingSheaf J A₁ h₁)) (V : C)
    (P : (M.over V).Presentation) :
    (((extendScalars J θ h₁ h₂).obj M).over V).Presentation :=
  let _ : ∀ W : C, HasSheafify (J.over W) AddCommGrpCat.{w} :=
    fun _ => AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  (P.map (extendScalarsOver θ h₁ h₂ V) (extendScalarsOverUnitIso θ h₁ h₂ V)).ofIsIso
    (extendScalarsOverObjIso θ h₁ h₂ M V).hom

/-- The presentation transported by `presentationExtendScalarsOver` is finite when `P` is; the
finiteness of `P` is taken as an explicit hypothesis `hP`. -/
theorem isFinite_presentationExtendScalarsOver
    (M : _root_.SheafOfModules.{w} (commRingSheaf J A₁ h₁)) (V : C)
    (P : (M.over V).Presentation) (hP : P.IsFinite) :
    (presentationExtendScalarsOver θ h₁ h₂ M V P).IsFinite :=
  let _ : ∀ W : C, HasSheafify (J.over W) AddCommGrpCat.{w} :=
    fun _ => AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  let _ := hP
  inferInstanceAs (_root_.SheafOfModules.Presentation.ofIsIso
    (extendScalarsOverObjIso θ h₁ h₂ M V).hom
    (P.map (extendScalarsOver θ h₁ h₂ V) (extendScalarsOverUnitIso θ h₁ h₂ V))).IsFinite

end ExtendScalarsOver

/-! ### Pullback along a morphism of ringed topoi: the global case -/

section Global

open AlgebraicGeometry DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward
open DCAG.Sheaves.RingedToposModules

universe v u v' u' w

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [X.J.HasSheafCompose (forget RingCat.{w})]
  [Y.J.HasSheafCompose (forget RingCat.{w})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify Y.J AddCommGrpCat.{w}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (f : RingedToposHom X Y)

/-- A global presentation of a sheaf of `O_D`-modules `F` transports along the pullback to a
global presentation of `f^*F`, with the *same* index types for generators and relations. -/
noncomputable def presentationPullbackModules
    {F : _root_.SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)}
    (P : F.Presentation) :
    ((f.pullbackModules).obj F).Presentation :=
  let _ : HasSheafify X.J AddCommGrpCat.{w} :=
    AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  let _ : HasSheafify Y.J AddCommGrpCat.{w} :=
    AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  P.map (f.pullbackModules) (pullbackModulesUnitIso f)

/-- The presentation transported along the pullback is finite when the original is, with the
same index types. -/
instance presentationPullbackModules_isFinite
    {F : _root_.SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)}
    (P : F.Presentation) [P.IsFinite] :
    (presentationPullbackModules f P).IsFinite := by
  let _ : HasSheafify X.J AddCommGrpCat.{w} :=
    AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  let _ : HasSheafify Y.J AddCommGrpCat.{w} :=
    AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  exact inferInstanceAs (P.map (f.pullbackModules) (pullbackModulesUnitIso f)).IsFinite

end Global

/-! ### Pullback along a morphism of ringed topoi: reduction of the local case -/

section Reduction

open AlgebraicGeometry DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward
open DCAG.Sheaves.RingedToposModules

universe v u v' u' w

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [X.J.HasSheafCompose (forget RingCat.{w})]
  [Y.J.HasSheafCompose (forget RingCat.{w})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [∀ U : X.C, HasWeakSheafify (X.J.over U) AddCommGrpCat.{w}]
  [∀ U : X.C, (X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
  (f : RingedToposHom X Y)

omit [X.J.HasSheafCompose (forget AddCommGrpCat.{w})] in
/-- Pullback preserves finite presentation, given the inverse-image factor. -/
theorem isFinitePresentation_pullbackModules_of_inverseImage_local
    (F : _root_.SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
    (hF : ∀ U : X.C, ∃ T : X.J.Cover U, ∀ (V : X.C) (g : V ⟶ U), T g →
      ∃ P : (((inverseImageModules f.toToposHom
          (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).obj F).over V).Presentation,
        P.IsFinite) :
    ((f.pullbackModules).obj F).IsFinitePresentation := by
  refine DCAG.SheafOfModules.isFinitePresentation_of_locally_presented _ fun U => ?_
  obtain ⟨T, hT⟩ := hF U
  refine ⟨T, fun V g hg => ?_⟩
  obtain ⟨P, hP⟩ := hT V g hg
  exact ⟨presentationExtendScalarsOver (fSharpCommRing f)
      (inverseImageRingSheaf f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).property
      (DCAG.SheafOfModules.Tensor.ringSheaf X.O).property
      ((inverseImageModules f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).obj F) V P,
    isFinite_presentationExtendScalarsOver (fSharpCommRing f) _ _ _ V P hP⟩

end Reduction

end DCAG.Sheaves.FinitePresentation

end
