/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PushforwardColimits/Unit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.PushforwardColimits.Free

/-!
# The unit and the counit at modules with a presentation

Let `f : X ⟶ S` be an affine morphism of schemes. The unit and the counit of the adjunction between
`f_* 𝒪_X`-modules and `𝒪_X`-modules are isomorphisms at free modules, hence at modules with a
presentation.

## Main results

* `DCAG.AlgebraicGeometry.PushforwardColimits.isIso_app_of_isColimit`: a natural transformation that
  is an isomorphism at the objects of a diagram is one at a colimit that both functors preserve.
* `DCAG.AlgebraicGeometry.PushforwardColimits.isIso_unit_app_of_presentation`,
  `DCAG.AlgebraicGeometry.PushforwardColimits.isIso_counit_app_of_presentation`: the unit and the
  counit are isomorphisms at a module with a presentation.

## References

* [Stacks Project, Tag 01SB](https://stacks.math.columbia.edu/tag/01SB)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

universe v₂ u₂ u

noncomputable section

namespace DCAG.AlgebraicGeometry.PushforwardColimits

open DCAG.AlgebraicGeometry.AffineQcohPushforward
open DCAG.AlgebraicGeometry.AffineQcohEquivalence
open DCAG.AlgebraicGeometry.QcohUnitCounit

/-! ### Invertibility of a natural transformation at a preserved colimit -/

/-- A natural transformation `η : F ⟶ G` that is an isomorphism at the objects of a diagram is an
isomorphism at the vertex of a cocone that `F` and `G` send to colimit cocones. -/
theorem isIso_app_of_isColimit {K : Type u₂} [Category.{v₂} K] {C D : Type*} [Category C]
    [Category D] {F G : C ⥤ D} (η : F ⟶ G) {E : K ⥤ C} {c : Cocone E}
    (hF : IsColimit (F.mapCocone c)) (hG : IsColimit (G.mapCocone c))
    (h : ∀ k, IsIso (η.app (E.obj k))) : IsIso (η.app c.pt) := by
  have hw : IsIso (Functor.whiskerLeft E η) := by
    rw [NatTrans.isIso_iff_isIso_app]
    exact fun k ↦ h k
  have key : η.app c.pt =
      (hF.coconePointsIsoOfNatIso hG (asIso (Functor.whiskerLeft E η))).hom := by
    refine hF.hom_ext fun k ↦ ?_
    rw [IsColimit.comp_coconePointsIsoOfNatIso_hom]
    exact η.naturality (c.ι.app k)
  rw [key]
  infer_instance

/-! ### The unit at a free module -/

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- The left adjoint of the direct image sends `f_* 𝒪_X` to a quasi-coherent `𝒪_X`-module. -/
theorem isQuasicoherent_pullbackModules_unit :
    ((pullbackModules f).obj
      (SheafOfModules.unit (pushforwardRing f.base X.ringCatSheaf))).IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    (asIso (SheafOfModules.pullbackObjUnitToUnit (idPushforwardRing f))).symm
    (isQuasicoherent_unit X)

/-- For an affine morphism, the unit is an isomorphism at free modules. -/
theorem isIso_unit_app_free [IsAffineHom f] (I : Type u) :
    IsIso ((pullbackPushforwardAdjunction f).unit.app
      (SheafOfModules.free.{u} (R := pushforwardRing f.base X.ringCatSheaf) I)) := by
  have hE : ∀ k : Discrete I,
      (((Discrete.functor fun _ : I ↦
          SheafOfModules.unit (pushforwardRing f.base X.ringCatSheaf)) ⋙
        pullbackModules f).obj k).IsQuasicoherent :=
    fun _ ↦ isQuasicoherent_pullbackModules_unit f
  have _hp2 : PreservesColimit
      ((Discrete.functor fun _ : I ↦
        SheafOfModules.unit (pushforwardRing f.base X.ringCatSheaf)) ⋙ pullbackModules f)
      (pushforwardModules.{u} f.base X.ringCatSheaf) :=
    preservesColimit_pushforwardModules f hE
  have hp : PreservesColimit
      (Discrete.functor fun _ : I ↦
        SheafOfModules.unit (pushforwardRing f.base X.ringCatSheaf))
      (pullbackModules f ⋙ pushforwardModules.{u} f.base X.ringCatSheaf) :=
    inferInstance
  exact isIso_app_of_isColimit ((pullbackPushforwardAdjunction f).unit)
    (isColimitOfPreserves (𝟭 (SheafOfModules.{u} (pushforwardRing f.base X.ringCatSheaf)))
      (SheafOfModules.isColimitFreeCofan I))
    (hp.preserves (SheafOfModules.isColimitFreeCofan I)).some
    fun _ ↦ isIso_unit_app_unit f

/-- For an affine morphism, the unit is an isomorphism at modules with a presentation. -/
theorem isIso_unit_app_of_presentation [IsAffineHom f]
    (G : SheafOfModules.{u} (pushforwardRing f.base X.ringCatSheaf)) (P : G.Presentation) :
    IsIso ((pullbackPushforwardAdjunction f).unit.app G) := by
  have hE : ∀ k, ((parallelPair ((SheafOfModules.freeHomEquiv _).symm P.relations.s ≫
      kernel.ι P.generators.π) 0 ⋙ pullbackModules f).obj k).IsQuasicoherent := by
    intro k
    obtain _ | _ := k
    · exact isQuasicoherent_pullbackModules_free f P.relations.I
    · exact isQuasicoherent_pullbackModules_free f P.generators.I
  have _hp2 : PreservesColimit (parallelPair ((SheafOfModules.freeHomEquiv _).symm P.relations.s ≫
      kernel.ι P.generators.π) 0 ⋙ pullbackModules f)
      (pushforwardModules.{u} f.base X.ringCatSheaf) :=
    preservesColimit_pushforwardModules f hE
  have hp : PreservesColimit (parallelPair ((SheafOfModules.freeHomEquiv _).symm P.relations.s ≫
      kernel.ι P.generators.π) 0)
      (pullbackModules f ⋙ pushforwardModules.{u} f.base X.ringCatSheaf) :=
    inferInstance
  have hfree : ∀ k, IsIso ((pullbackPushforwardAdjunction f).unit.app
      ((parallelPair ((SheafOfModules.freeHomEquiv _).symm P.relations.s ≫
        kernel.ι P.generators.π) 0).obj k)) := by
    intro k
    obtain _ | _ := k
    · exact isIso_unit_app_free f P.relations.I
    · exact isIso_unit_app_free f P.generators.I
  exact isIso_app_of_isColimit ((pullbackPushforwardAdjunction f).unit)
    (isColimitOfPreserves (𝟭 (SheafOfModules.{u} (pushforwardRing f.base X.ringCatSheaf)))
      P.isColimit)
    (hp.preserves P.isColimit).some hfree

/-- For an affine morphism, the counit is an isomorphism at free modules. -/
theorem isIso_counit_app_free [IsAffineHom f] (I : Type u) :
    IsIso ((pullbackPushforwardAdjunction f).counit.app
      (SheafOfModules.free.{u} (R := X.ringCatSheaf) I)) :=
  @IsIso.of_isIso_fac_left _ _ _ _ _ _ _ _
    (Functor.map_isIso (pushforwardModules.{u} f.base X.ringCatSheaf ⋙ pullbackModules f)
      (pullbackModulesObjFreeIso f I).hom)
    (@IsIso.comp_isIso _ _ _ _ _ _ _
      (isIso_counit_app_pullbackModules f _ (isIso_unit_app_free f I))
      (Functor.map_isIso (𝟭 (SheafOfModules.{u} X.ringCatSheaf))
        (pullbackModulesObjFreeIso f I).hom))
    ((pullbackPushforwardAdjunction f).counit.naturality (pullbackModulesObjFreeIso f I).hom)

/-- For an affine morphism, the counit is an isomorphism at modules with a presentation. -/
theorem isIso_counit_app_of_presentation [IsAffineHom f] (M : SheafOfModules.{u} X.ringCatSheaf)
    (P : M.Presentation) :
    IsIso ((pullbackPushforwardAdjunction f).counit.app M) := by
  have hE : ∀ k, ((parallelPair ((SheafOfModules.freeHomEquiv _).symm P.relations.s ≫
      kernel.ι P.generators.π) 0).obj k).IsQuasicoherent := by
    intro k
    obtain _ | _ := k
    · exact QuasicoherentColimits.isQuasicoherent_sigma _
    · exact QuasicoherentColimits.isQuasicoherent_sigma _
  have _hp2 : PreservesColimit (parallelPair ((SheafOfModules.freeHomEquiv _).symm P.relations.s ≫
      kernel.ι P.generators.π) 0) (pushforwardModules.{u} f.base X.ringCatSheaf) :=
    preservesColimit_pushforwardModules f hE
  have hp : PreservesColimit (parallelPair ((SheafOfModules.freeHomEquiv _).symm P.relations.s ≫
      kernel.ι P.generators.π) 0)
      (pushforwardModules.{u} f.base X.ringCatSheaf ⋙ pullbackModules f) :=
    inferInstance
  have hfree : ∀ k, IsIso ((pullbackPushforwardAdjunction f).counit.app
      ((parallelPair ((SheafOfModules.freeHomEquiv _).symm P.relations.s ≫
        kernel.ι P.generators.π) 0).obj k)) := by
    intro k
    obtain _ | _ := k
    · exact isIso_counit_app_free f P.relations.I
    · exact isIso_counit_app_free f P.generators.I
  exact isIso_app_of_isColimit ((pullbackPushforwardAdjunction f).counit)
    (hp.preserves P.isColimit).some
    (isColimitOfPreserves (𝟭 (SheafOfModules.{u} X.ringCatSheaf)) P.isColimit) hfree

end DCAG.AlgebraicGeometry.PushforwardColimits

end
