/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Deformation/ToposThickening/PushforwardComparison/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.PushforwardFullyFaithful.Basic
public import Preliminaries.ModulesOnSites.ToposThickening.Trivialization.AdjunctionForget
public import Preliminaries.SitesAndSheaves.RingedLocalization.RingedToposHomModules

/-!
# The two constructions of the direct image along a morphism of ringed topoi

The direct image of sheaves of modules along a morphism of ringed topoi restricts scalars along the
structure map `O_D ⟶ f_*O_C`. It can also be constructed from the adjoint form `f⁻¹O_D ⟶ O_C` of the
structure map.

## Main definitions

* `AlgebraicGeometry.RingedToposHom.pushforwardModulesIso`: the two direct images are isomorphic.
* `DCAG.Sheaves.ToposPullback.pullbackRestrictScalarsIso`: the inverse image of sheaves of modules
  commutes with restriction of scalars.

## References

* [Stacks Project, Tag 01D3](https://stacks.math.columbia.edu/tag/01D3)
* [Stacks Project, Tag 03D6](https://stacks.math.columbia.edu/tag/03D6)
* [Stacks Project, Tag 03D7](https://stacks.math.columbia.edu/tag/03D7)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf
open DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward
open DCAG.Sheaves.RingedToposModules

universe w w' v u v' u'

namespace DCAG.Sheaves.ToposPullback

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget RingCat.{w})] [K.HasSheafCompose (forget RingCat.{w'})]
  [J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [K.HasSheafCompose (forget AddCommGrpCat.{w'})]
  (Φ : Sheaf K (Type w') ⥤ Sheaf J (Type w)) [PreservesFiniteProducts Φ]
  {S R : Sheaf K RingCat.{w'}} (α : S ⟶ R)

/-- The scalar multiplication of the inverse image of a restriction of scalars is the restriction of
that of the inverse image. -/
theorem moduleSMulHom_pullbackModuleObj_restrictScalars (M : SheafOfModules.{w'} R) :
    Sheaf.moduleSMulHom (pullbackRingSheaf J Φ S)
        (pullbackModuleObj J Φ S ((SheafOfModules.restrictScalars α).obj M)) =
      Limits.prod.map ((sheafCompose J (forget RingCat.{w})).map (pullbackRingSheafMap J Φ α))
          (𝟙 (Φ.obj (Sheaf.moduleSheaf R M))) ≫
        Sheaf.moduleSMulHom (pullbackRingSheaf J Φ R) (pullbackModuleObj J Φ R M) := by
  have hres : Sheaf.moduleSMulHom S ((SheafOfModules.restrictScalars α).obj M) =
      Limits.prod.map ((sheafCompose K (forget RingCat.{w'})).map α)
          (𝟙 (Sheaf.moduleSheaf S ((SheafOfModules.restrictScalars α).obj M))) ≫
        Sheaf.moduleSMulHom R M := moduleSMulHom_restrictScalars α M
  have hnat : Φ.map (Limits.prod.map ((sheafCompose K (forget RingCat.{w'})).map α)
        (𝟙 (Sheaf.moduleSheaf R M))) ≫
        prodComparison Φ (Sheaf.ringSheaf R) (Sheaf.moduleSheaf R M) =
      prodComparison Φ (Sheaf.ringSheaf S) (Sheaf.moduleSheaf R M) ≫
        Limits.prod.map ((sheafCompose J (forget RingCat.{w})).map (pullbackRingSheafMap J Φ α))
          (𝟙 (Φ.obj (Sheaf.moduleSheaf R M))) := by
    rw [prodComparison_natural, CategoryTheory.Functor.map_id]
    exact congrArg (fun t ↦ _ ≫ Limits.prod.map t _)
      (ringSheafMap_pullbackRingSheafMap ..).symm
  refine (cancel_epi (prodComparison Φ (Sheaf.ringSheaf S) (Sheaf.moduleSheaf R M))).mp ?_
  refine (moduleSMul_map_aux' J Φ S ((SheafOfModules.restrictScalars α).obj M)).symm.trans ?_
  refine ((congrArg Φ.map hres).trans (Φ.map_comp _ _)).trans ?_
  refine (congrArg (fun m => Φ.map (Limits.prod.map
    ((sheafCompose K (forget RingCat.{w'})).map α)
    (𝟙 (Sheaf.moduleSheaf R M))) ≫ m) (moduleSMul_map_aux' J Φ R M)).trans ?_
  exact ((Category.assoc _ _ _).symm.trans
    (congrArg (fun m => m ≫ Sheaf.moduleSMulHom (pullbackRingSheaf J Φ R)
      (pullbackModuleObj J Φ R M)) hnat)).trans (Category.assoc _ _ _)

/-- The morphism from the inverse image of a restriction of scalars to the restriction of scalars of
the inverse image, the identity on sheaves of sets. -/
noncomputable def pullbackRestrictScalarsHom (M : SheafOfModules.{w'} R) :
    (pullbackModuleFunctor J Φ S).obj ((SheafOfModules.restrictScalars α).obj M) ⟶
      (SheafOfModules.restrictScalars (pullbackRingSheafMap J Φ α)).obj
        ((pullbackModuleFunctor J Φ R).obj M) :=
  homEquivSubtype.symm ⟨𝟙 (Φ.obj (Sheaf.moduleSheaf R M)),
    (Category.comp_id (Sheaf.moduleAddHom (pullbackRingSheaf J Φ S)
        (pullbackModuleObj J Φ S ((SheafOfModules.restrictScalars α).obj M)))).trans
      ((Category.id_comp (Sheaf.moduleAddHom (pullbackRingSheaf J Φ S)
            ((SheafOfModules.restrictScalars (pullbackRingSheafMap J Φ α)).obj
              (pullbackModuleObj J Φ R M)))).symm.trans
        (congrArg (fun m => m ≫ Sheaf.moduleAddHom (pullbackRingSheaf J Φ S)
            ((SheafOfModules.restrictScalars (pullbackRingSheafMap J Φ α)).obj
              (pullbackModuleObj J Φ R M)))
          (Limits.prod.map_id_id (X := Φ.obj (Sheaf.moduleSheaf R M))
            (Y := Φ.obj (Sheaf.moduleSheaf R M))).symm)),
    (Category.comp_id (Sheaf.moduleSMulHom (pullbackRingSheaf J Φ S)
        (pullbackModuleObj J Φ S ((SheafOfModules.restrictScalars α).obj M)))).trans
      ((moduleSMulHom_pullbackModuleObj_restrictScalars Φ α M).trans
        (prodMap_moduleSMulHom_restrictScalars
          (M := pullbackModuleObj J Φ S ((SheafOfModules.restrictScalars α).obj M))
          (N' := pullbackModuleObj J Φ R M) (pullbackRingSheafMap J Φ α)
          (𝟙 (Φ.obj (Sheaf.moduleSheaf R M)))).symm)⟩

/-- The comparison is an isomorphism: its underlying morphism of sheaves of sets is the identity,
and the underlying-sheaf functor on sheaves of modules reflects isomorphisms. -/
instance isIso_pullbackRestrictScalarsHom (M : SheafOfModules.{w'} R) :
    IsIso (pullbackRestrictScalarsHom Φ α M) := by
  have h : IsIso ((Sheaf.moduleSheafFunctor (pullbackRingSheaf J Φ S)).map
      (pullbackRestrictScalarsHom Φ α M)) := by
    have hid : (Sheaf.moduleSheafFunctor (pullbackRingSheaf J Φ S)).map
        (pullbackRestrictScalarsHom Φ α M) = 𝟙 (Φ.obj (Sheaf.moduleSheaf R M)) := rfl
    rw [hid]
    exact IsIso.id _
  exact isIso_of_reflects_iso (pullbackRestrictScalarsHom Φ α M)
    (Sheaf.moduleSheafFunctor (pullbackRingSheaf J Φ S))

/-- The inverse image of sheaves of modules commutes with restriction of scalars. -/
noncomputable def pullbackRestrictScalarsIso :
    SheafOfModules.restrictScalars α ⋙ pullbackModuleFunctor J Φ S ≅
      pullbackModuleFunctor J Φ R ⋙
        SheafOfModules.restrictScalars (pullbackRingSheafMap J Φ α) :=
  NatIso.ofComponents (fun M => asIso (pullbackRestrictScalarsHom Φ α M))
    (fun {_M _N} _φ => hom_ext_moduleSheafFunctor
      ((((Sheaf.moduleSheafFunctor (pullbackRingSheaf J Φ S)).map_comp _ _).trans
        (Category.comp_id _)).trans
        ((Category.id_comp _).trans
          (((Sheaf.moduleSheafFunctor (pullbackRingSheaf J Φ S)).map_comp _ _).symm))))

end DCAG.Sheaves.ToposPullback

namespace AlgebraicGeometry.RingedToposHom

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  [X.J.HasSheafCompose (forget RingCat.{w})]
  [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  (f : RingedToposHom X Y)

/-- The two forms of the structure map as a morphism of sheaves of rings are equal. -/
theorem ringFsharp_eq_structureRingMap : f.ringFsharp = f.structureRingMap := by
  refine (sheafCompose Y.J (forget RingCat.{w'})).map_injective ?_
  have hadjunct : f.toToposHom.adj.homEquiv (Y.forgetRing.obj Y.O) (X.forgetRing.obj X.O)
      ((sheafCompose X.J (forget RingCat.{w})).map f.ringFsharpInverseImage) =
      Y.forgetRing.map f.fSharp :=
    (congrArg (f.toToposHom.adj.homEquiv (Y.forgetRing.obj Y.O) (X.forgetRing.obj X.O))
      (fSharpInverseImage_forget_homEquiv f)).trans (Equiv.apply_symm_apply _ _)
  exact (ringSheafMap_ringFsharp f).trans hadjunct

/-- The composite of the unit `O_D ⟶ f_*f⁻¹O_D` with the direct image of the inverse-image form
of the structure map is the direct-image form of the structure map, at the level of sheaves of
rings. -/
theorem ringUnit_comp_pullbackRingSheafMap_ringFsharpInverseImage :
    ringUnit f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) ≫
        pullbackRingSheafMap Y.J f.toToposHom.pushforward f.ringFsharpInverseImage =
      f.structureRingMap :=
  (ringImageAdjunction_homEquiv_apply f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)
      (DCAG.SheafOfModules.Tensor.ringSheaf X.O)
      f.ringFsharpInverseImage).symm.trans f.ringFsharp_eq_structureRingMap

variable [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]

omit [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})] in
/-- The direct image constructed from the adjoint form of the structure map is equal to that
constructed from the structure map. -/
theorem pushforwardModules_eq :
    (pullbackModuleFunctor Y.J f.toToposHom.pushforward
          (DCAG.SheafOfModules.Tensor.ringSheaf X.O) ⋙
          SheafOfModules.restrictScalars
            (pullbackRingSheafMap Y.J f.toToposHom.pushforward f.ringFsharpInverseImage)) ⋙
        SheafOfModules.restrictScalars
          (ringUnit f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) =
      f.pushforwardModules := by
  change pullbackModuleFunctor Y.J f.toToposHom.pushforward
        (DCAG.SheafOfModules.Tensor.ringSheaf X.O) ⋙
      SheafOfModules.restrictScalars
        (ringUnit f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) ≫
          pullbackRingSheafMap Y.J f.toToposHom.pushforward f.ringFsharpInverseImage) =
    f.pushforwardModules
  exact congrArg
    (fun φ => pullbackModuleFunctor Y.J f.toToposHom.pushforward
        (DCAG.SheafOfModules.Tensor.ringSheaf X.O) ⋙
      SheafOfModules.restrictScalars φ)
    f.ringUnit_comp_pullbackRingSheafMap_ringFsharpInverseImage

/-- The direct image constructed from the adjoint form of the structure map is isomorphic to
`pushforwardModules`. -/
noncomputable def pushforwardModulesIso :
    DCAG.Sheaves.RingedToposModules.pushforwardModules f.toRingedToposModulesHom ≅
      f.pushforwardModules :=
  CategoryTheory.Functor.isoWhiskerRight
      (pullbackRestrictScalarsIso f.toToposHom.pushforward f.ringFsharpInverseImage)
      (SheafOfModules.restrictScalars
        (ringUnit f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))) ≪≫
    eqToIso f.pushforwardModules_eq

/-- The pullback of sheaves of modules is left adjoint to `pushforwardModules`, for the pullback
constructed from the adjoint form of the structure map. -/
noncomputable def pullbackAdjPushforwardModulesViaComparison
    [HasWeakSheafify X.J AddCommGrpCat.{w}]
    [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}] :
    f.toRingedToposModulesHom.pullbackModules ⊣
      f.pushforwardModules :=
  Adjunction.ofNatIsoRight
    (DCAG.Sheaves.RingedToposModules.pullbackAdjPushforwardModules
      f.toRingedToposModulesHom)
    f.pushforwardModulesIso

end AlgebraicGeometry.RingedToposHom

end
