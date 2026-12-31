/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/StalkPullbackAtAPointPair.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.SitePointStalkBaseChange
public import Preliminaries.ModulesOnSites.Sheaf.SitePointStalkTensorSheafifyLocallySmall
public import Preliminaries.MoreOnAlgebra.ExtendScalars.Composition
public import Preliminaries.SitesAndSheaves.Category.ModuleCat.Sheaf.StalkInverseImageModules

/-!
# The stalk of a pullback of sheaves of modules

The stalk of `f^* M` at `Φ` is the extension of scalars of the stalk of `M` at the image `Ψ` of `Φ`.

## References

* [Stacks Project, Tag 05V5](https://stacks.math.columbia.edu/tag/05V5)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.Sheaves.RingedToposModules DCAG.Sheaves.ToposPushforward
open DCAG.Sheaves.StalkInverseImage

attribute [local instance] MorphismOfTopoi.preservesFiniteLimits

noncomputable section

universe w v u v' u'

namespace DCAG.Sheaves.StalkPullback

/-! ### The two generic inputs, with the universes of the site left free -/

section Generic

open DCAG.PresheafOfModules.ChangeOfRings

variable {C : Type u} [Category.{v} C] [LocallySmall.{w} C] {J : GrothendieckTopology C}
  (Φ : J.Point.{w}) [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The stalk functor at `Φ` on sheaves of modules, over a presheaf of commutative rings. -/
abbrev sheafStalk (A : Cᵒᵖ ⥤ CommRingCat.{w}) (h : Presheaf.IsSheaf J (ringPresheaf A)) :
    SheafOfModules.{w} (commRingSheaf J A h) ⥤ ModuleCat.{w} (DCAG.ringFiber Φ A) :=
  SheafOfModules.forget (commRingSheaf J A h) ⋙ DCAG.presheafModuleFiberOfCommRing Φ A

/-- Stalks of sheaves of modules commute with extension of scalars. -/
def extendScalarsSheafStalkNatIso {A₁ A₂ : Cᵒᵖ ⥤ CommRingCat.{w}} (θ : A₁ ⟶ A₂)
    (h₁ : Presheaf.IsSheaf J (ringPresheaf A₁)) (h₂ : Presheaf.IsSheaf J (ringPresheaf A₂)) :
    DCAG.Sheaves.RingedToposModules.extendScalars J θ h₁ h₂ ⋙ sheafStalk Φ A₂ h₂ ≅
      sheafStalk Φ A₁ h₁ ⋙ ModuleCat.extendScalars (SitePointBaseChange.stalkRingHom θ Φ) :=
  Functor.isoWhiskerRight
      (Functor.isoWhiskerLeft (SheafOfModules.forget (commRingSheaf J A₁ h₁) ⋙ changeOfRings θ)
        (DCAG.SheafOfModules.SitePointStalkSheafify.LocallySmall.fiberSheafifyNatIso Φ
          (commRingSheaf J A₂ h₂)).symm)
      (ModuleCat.restrictScalars.{w} (DCAG.toRingFiber Φ A₂)) ≪≫
    Functor.isoWhiskerLeft (SheafOfModules.forget (commRingSheaf J A₁ h₁))
      (SitePointBaseChange.extendScalarsStalkNatIso θ Φ).symm

end Generic

/-! ### The comparison at a matched pair of points -/

section Pair

variable {X : AlgebraicGeometry.RingedTopos.{v, u, w}}
  {Y : AlgebraicGeometry.RingedTopos.{v', u', w}}
  [LocallySmall.{w} X.C] [LocallySmall.{w} Y.C]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (f : RingedToposHom X Y) (Φ : X.J.Point.{w}) (Ψ : Y.J.Point.{w})
  (e : Ψ.sheafFiber (A := Type w) ≅
    f.toToposHom.inverseImage ⋙ Φ.sheafFiber (A := Type w))

/-- The presheaf of rings `f⁻¹ O'`. -/
abbrev inverseImageStructure : X.Cᵒᵖ ⥤ CommRingCat.{w} := inverseImageStructureCommRing f

/-- The sheaf of rings `f⁻¹ O'`. -/
abbrev inverseImageStructureRing : Sheaf X.J RingCat.{w} :=
  inverseImageRingSheaf f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)

/-- The inverse image `f⁻¹` of sheaves of modules. -/
abbrev inverseImageFunctor :
    SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) ⥤
      SheafOfModules.{w} (inverseImageStructureRing f) :=
  inverseImageModules f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)

/-- The stalk functor at `Φ` on sheaves of `f⁻¹ O'`-modules. -/
abbrev inverseImageStalkFunctor := DCAG.sheafModuleFiber Φ (inverseImageStructureRing f)

/-- The isomorphism of the two stalk rings of `f⁻¹ O'`. -/
abbrev toInverseImageStalkRing := DCAG.toRingFiber Φ (inverseImageStructure f)

/-- The isomorphism of the two stalk rings of `O'`. -/
abbrev toTargetStalkRing := DCAG.toRingFiber Ψ Y.O.obj

/-- The stalk of `f♯ : f⁻¹ O' ⟶ O`. -/
abbrev fSharpStalk := SitePointBaseChange.stalkRingHom (fSharpCommRing f) Φ

/-- The two germs of a section correspond. -/
private theorem commRingPresheafFiberIso_ringStalkComparison_germ
    {D : Type u'} [Category.{v'} D] [LocallySmall.{w} D] {K : GrothendieckTopology D}
    (Φ : K.Point.{w})
    [K.HasSheafCompose (forget RingCat.{w})] [K.HasSheafCompose (forget AddCommGrpCat.{w})]
    (A : Dᵒᵖ ⥤ CommRingCat.{w})
    (hA : Presheaf.IsSheaf K (A ⋙ forget₂ CommRingCat RingCat.{w}))
    (W : D) (u : Φ.fiber.obj W) (t : A.obj (Opposite.op W)) :
    (DCAG.commRingPresheafFiberIso Φ A).hom.hom
        (DCAG.Sheaves.StalkTransport.ringStalkComparison Φ
          ⟨A ⋙ forget₂ CommRingCat RingCat, hA⟩
          (Φ.toPresheafFiber W u
            ((sheafCompose K (forget RingCat.{w})).obj
              ⟨A ⋙ forget₂ CommRingCat RingCat, hA⟩).obj t)) =
      Φ.toPresheafFiber W u A t :=
  (congrArg _ (DCAG.Sheaves.StalkTransport.ringStalkComparison_germ Φ
    ⟨A ⋙ forget₂ CommRingCat RingCat, hA⟩ W u t)).trans
    (ConcreteCategory.congr_hom
      (Φ.toPresheafFiber_presheafFiberCompIso_hom_app
        (F := forget₂ CommRingCat.{w} RingCat.{w}) W u A) t)

omit [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [LocallySmall.{w} Y.C] in
/-- The two stalks of `f♯` correspond. -/
theorem fSharpStalk_commRingPresheafFiberIso_ringStalkComparison
    (z : (Φ.sheafFiber (A := Type w)).obj
      ((sheafCompose X.J (forget RingCat.{w})).obj (inverseImageStructureRing f))) :
    fSharpStalk f Φ
        ((DCAG.commRingPresheafFiberIso Φ (inverseImageStructure f)).hom.hom
          (DCAG.Sheaves.StalkTransport.ringStalkComparison Φ
            (inverseImageStructureRing f) z)) =
      (DCAG.commRingPresheafFiberIso Φ X.O.obj).hom.hom
        (DCAG.Sheaves.StalkTransport.ringStalkComparison Φ
          (DCAG.SheafOfModules.Tensor.ringSheaf X.O)
          ((Φ.sheafFiber (A := Type w)).map
            ((sheafCompose X.J (forget RingCat.{w})).map f.fSharpInverseImage) z)) := by
  obtain ⟨W, u, t, rfl⟩ := Φ.toPresheafFiber_jointly_surjective
    (P := ((sheafCompose X.J (forget RingCat.{w})).obj (inverseImageStructureRing f)).obj) z
  have hleft : fSharpStalk f Φ
        ((DCAG.commRingPresheafFiberIso Φ (inverseImageStructure f)).hom.hom
          (DCAG.Sheaves.StalkTransport.ringStalkComparison Φ (inverseImageStructureRing f)
            (Φ.toPresheafFiber W u
              ((sheafCompose X.J (forget RingCat.{w})).obj
                (inverseImageStructureRing f)).obj t))) =
      Φ.toPresheafFiber W u X.O.obj ((fSharpCommRing f).app (Opposite.op W) t) :=
    (congrArg (fSharpStalk f Φ) (commRingPresheafFiberIso_ringStalkComparison_germ Φ
      (inverseImageStructure f) (inverseImageStructureRing f).property W u t)).trans
      (Φ.toPresheafFiber_naturality_apply (fSharpCommRing f) W u t)
  have hright : (DCAG.commRingPresheafFiberIso Φ X.O.obj).hom.hom
        (DCAG.Sheaves.StalkTransport.ringStalkComparison Φ
          (DCAG.SheafOfModules.Tensor.ringSheaf X.O)
          (Φ.presheafFiber.map
            ((sheafCompose X.J (forget RingCat.{w})).map f.fSharpInverseImage).hom
            (Φ.toPresheafFiber W u
              ((sheafCompose X.J (forget RingCat.{w})).obj
                (inverseImageStructureRing f)).obj t))) =
      Φ.toPresheafFiber W u X.O.obj ((fSharpCommRing f).app (Opposite.op W) t) :=
    (congrArg (fun y ↦ (DCAG.commRingPresheafFiberIso Φ X.O.obj).hom.hom
      (DCAG.Sheaves.StalkTransport.ringStalkComparison Φ
        (DCAG.SheafOfModules.Tensor.ringSheaf X.O) y))
      (Φ.toPresheafFiber_naturality_apply
        ((sheafCompose X.J (forget RingCat.{w})).map f.fSharpInverseImage).hom W u t)).trans
      (commRingPresheafFiberIso_ringStalkComparison_germ Φ X.O.obj
        (DCAG.SheafOfModules.Tensor.ringSheaf X.O).property W u _)
  exact hleft.trans hright.symm

/-- The isomorphism `O'_Ψ ≅ (f⁻¹ O')_Φ`. -/
def commRingStalkEquiv :
    DCAG.ringFiber Ψ Y.O.obj ≃+* DCAG.ringFiber Φ (inverseImageStructure f) :=
  (((DCAG.commRingPresheafFiberIso Ψ Y.O.obj).ringCatIsoToRingEquiv.symm.trans
        (stalkRingEquiv f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) Φ Ψ e)).trans
    (DCAG.commRingPresheafFiberIso Φ (inverseImageStructure f)).ringCatIsoToRingEquiv)

/-- The homomorphism `O'_Ψ → O_Φ`. -/
def stalkRingMap : DCAG.ringFiber Ψ Y.O.obj →+* DCAG.ringFiber Φ X.O.obj :=
  (fSharpStalk f Φ).comp (commRingStalkEquiv f Φ Ψ e).toRingHom

omit [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w})] [HasWeakSheafify X.J AddCommGrpCat.{w}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- The isomorphisms of the stalk rings are compatible. -/
theorem toInverseImageStalkRing_comp_commRingStalkEquiv :
    (toInverseImageStalkRing f Φ).comp (commRingStalkEquiv f Φ Ψ e).toRingHom =
      (stalkRingEquiv f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)
          Φ Ψ e).toRingHom.comp
        (toTargetStalkRing Ψ) :=
  RingHom.ext fun _ ↦ RingEquiv.symm_apply_apply
    (DCAG.commRingPresheafFiberIso Φ (inverseImageStructure f)).ringCatIsoToRingEquiv _

/-- The stalk of `f^* M` at `Φ` is the extension of scalars of that of `f⁻¹ M`. -/
def stalkIsoStepOne :
    f.pullbackModules ⋙ DCAG.sheafModuleFiberOfCommRing Φ X.O ≅
      inverseImageFunctor f ⋙ inverseImageStalkFunctor f Φ ⋙
        ModuleCat.restrictScalars (toInverseImageStalkRing f Φ) ⋙
          ModuleCat.extendScalars (fSharpStalk f Φ) :=
  Functor.isoWhiskerLeft (inverseImageFunctor f)
    (extendScalarsSheafStalkNatIso Φ (fSharpCommRing f)
      (inverseImageStructureRing f).property (DCAG.SheafOfModules.Tensor.ringSheaf X.O).property)

/-- The extension of scalars along the stalk of `f♯` is that along `O'_Ψ → O_Φ`. -/
def stalkIsoStepTwo :
    inverseImageFunctor f ⋙ inverseImageStalkFunctor f Φ ⋙
        ModuleCat.restrictScalars (toInverseImageStalkRing f Φ) ⋙
          ModuleCat.extendScalars (fSharpStalk f Φ) ≅
      inverseImageFunctor f ⋙ inverseImageStalkFunctor f Φ ⋙
        ModuleCat.restrictScalars ((toInverseImageStalkRing f Φ).comp
            (commRingStalkEquiv f Φ Ψ e).toRingHom) ⋙
          ModuleCat.extendScalars (stalkRingMap f Φ Ψ e) :=
  Functor.isoWhiskerLeft (inverseImageFunctor f ⋙ inverseImageStalkFunctor f Φ)
    (ModuleCat.restrictExtendScalarsCompIso (toInverseImageStalkRing f Φ)
      (fSharpStalk f Φ) (commRingStalkEquiv f Φ Ψ e)).symm

/-- The restriction of scalars along a composition of isomorphisms of stalk rings. -/
def stalkIsoStepThree :
    inverseImageFunctor f ⋙ inverseImageStalkFunctor f Φ ⋙
        ModuleCat.restrictScalars ((toInverseImageStalkRing f Φ).comp
            (commRingStalkEquiv f Φ Ψ e).toRingHom) ⋙
          ModuleCat.extendScalars (stalkRingMap f Φ Ψ e) ≅
      inverseImageFunctor f ⋙ inverseImageStalkFunctor f Φ ⋙
        (ModuleCat.restrictScalars
              (stalkRingEquiv f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)
                Φ Ψ e).toRingHom ⋙
            ModuleCat.restrictScalars (toTargetStalkRing Ψ)) ⋙
          ModuleCat.extendScalars (stalkRingMap f Φ Ψ e) :=
  Functor.isoWhiskerLeft (inverseImageFunctor f ⋙ inverseImageStalkFunctor f Φ)
    (Functor.isoWhiskerRight
      (ModuleCat.restrictScalarsComp' (toTargetStalkRing Ψ)
        (stalkRingEquiv f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) Φ Ψ e).toRingHom _
        (toInverseImageStalkRing_comp_commRingStalkEquiv f Φ Ψ e))
      (ModuleCat.extendScalars (stalkRingMap f Φ Ψ e)))

/-- The stalk of `f⁻¹ M` at `Φ` is that of `M` at `Ψ`. -/
def stalkIsoStepFour :
    inverseImageFunctor f ⋙ inverseImageStalkFunctor f Φ ⋙
        (ModuleCat.restrictScalars
              (stalkRingEquiv f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)
                Φ Ψ e).toRingHom ⋙
            ModuleCat.restrictScalars (toTargetStalkRing Ψ)) ⋙
          ModuleCat.extendScalars (stalkRingMap f Φ Ψ e) ≅
      DCAG.sheafModuleFiberOfCommRing Ψ Y.O ⋙
        ModuleCat.extendScalars (stalkRingMap f Φ Ψ e) :=
  (Functor.isoWhiskerRight
    (stalkNatIso f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) Φ Ψ e)
    (ModuleCat.restrictScalars (toTargetStalkRing Ψ) ⋙
      ModuleCat.extendScalars (stalkRingMap f Φ Ψ e))).symm

/-- The stalk of `f^* M` at `Φ` is the extension of scalars of the stalk of `M` at `Ψ`. -/
@[stacks 05V5 "the formula `(f^*G)_Φ ≅ G_Ψ ⊗_{O'_Ψ} O_Φ`, naturally in the `O'`-module `G`, for
a morphism of ringed topoi together with a point `Ψ` of the target site whose stalk functor on
sheaves of sets is the inverse image followed by the stalk functor at `Φ`"]
def stalkFunctorIso :
    f.pullbackModules ⋙ DCAG.sheafModuleFiberOfCommRing Φ X.O ≅
      DCAG.sheafModuleFiberOfCommRing Ψ Y.O ⋙
        ModuleCat.extendScalars (stalkRingMap f Φ Ψ e) :=
  stalkIsoStepOne f Φ ≪≫ stalkIsoStepTwo f Φ Ψ e ≪≫ stalkIsoStepThree f Φ Ψ e ≪≫
    stalkIsoStepFour f Φ Ψ e

end Pair

end DCAG.Sheaves.StalkPullback
