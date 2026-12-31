/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FinitePresentationGeneration/Glue.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FinitePresentationGeneration.GlueStalk
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.ElementaryDistinguishedSquareSndLifts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FinitePresentationGeneration.GlueAbstract
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.ExtensionByZeroConservative
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleShriekStalkMap

/-!
# Gluing modules along an elementary distinguished square

Let `(U ⊆ W, j_V : V ⟶ W)` be an elementary distinguished square of algebraic spaces over a scheme
`S`, with `P = U ×_W V` and the projection `q : P ⟶ V`. Let `F` be an `𝒪_W`-module, `G_U` and `H`
modules on `U` and `V` with morphisms to `F|_U` and `F|_V`, and `θ : H|_P ≅ G_U|_P` an isomorphism
compatible with them. The module `G` on `W` glued from `G_U` and `H` is the pushout of
`j_{V!}q_!(H|_P) ⟶ j_{U!}G_U` and `j_{V!}q_!(H|_P) ⟶ j_{V!}H`.

## Main results

* `AlgebraicGeometry.Space.isIso_edsGlueαU`, `AlgebraicGeometry.Space.isIso_edsGlueαV`: the
  morphisms `G_U ⟶ G|_U` and `H ⟶ G|_V` are isomorphisms
* `AlgebraicGeometry.Space.exists_glue_hom_of_isElementaryDistinguishedSquare`: the gluing with its
  morphism to `F`

## References

* [Stacks Project, Tag 08GT](https://stacks.math.columbia.edu/tag/08GT)
* [Stacks Project, Tag 08GU](https://stacks.math.columbia.edu/tag/08GU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {W : AlgebraicSpaces B S hS} {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
  {Uo : Subfunctor W.1} {fV : V ⟶ W.1}
  (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV)

section Construction

variable (GU : Modules.{u, u} B S hS (edsOpen B S hS hsq).1 (edsOpen B S hS hsq).2)
  (H : Modules.{u, u} B S hS (edsEtale B S hS hsq).1 (edsEtale B S hS hsq).2)
  (θ : (etaleModulePullback.{u, u} B S hS (edsSnd B S hS hsq) (isEtale_edsSnd B S hS hsq)).obj H ≅
      (etaleModulePullback.{u, u} B S hS (edsFst B S hS hsq) (isEtale_edsFst B S hS hsq)).obj GU)

/-- The morphism `j_{V!}q_!(H|_P) ⟶ j_{U!}G_U` of the gluing pushout, adjoint to `θ`. An
abbreviation, so that the lemmas on `CategoryTheory.GlueSquare.glueLeft` apply. -/
abbrev edsGlueLeft :=
  GlueSquare.glueLeft
    (etaleModulePullback.{u, u} B S hS (edsOpenHom B S hS hsq) (isEtale_edsOpenHom B S hS hsq))
    (etaleModulePullback.{u, u} B S hS (edsEtaleHom B S hS hsq) (isEtale_edsEtaleHom B S hS hsq))
    (etaleModulePullback.{u, u} B S hS (edsFst B S hS hsq) (isEtale_edsFst B S hS hsq))
    (etaleModulePullback.{u, u} B S hS (edsSnd B S hS hsq) (isEtale_edsSnd B S hS hsq))
    (etaleModulePullback.{u, u} B S hS (edsInterHom B S hS hsq) (isEtale_edsInterHom B S hS hsq))
    (edsFactorIsoOpen B S hS hsq) (edsFactorIsoEtale B S hS hsq)
    (etaleModuleLowerShriekAdjunction B S hS (edsOpenHom B S hS hsq)
      (isEtale_edsOpenHom B S hS hsq))
    (etaleModuleLowerShriekAdjunction B S hS (edsEtaleHom B S hS hsq)
      (isEtale_edsEtaleHom B S hS hsq))
    (etaleModuleLowerShriekAdjunction B S hS (edsSnd B S hS hsq) (isEtale_edsSnd B S hS hsq))
    GU H θ

/-- The morphism `j_{V!}q_!(H|_P) ⟶ j_{V!}H` of the gluing pushout, the extension by zero of the
counit of `q_!`. An abbreviation, so that the lemmas on `CategoryTheory.GlueSquare.glueRight` apply.
-/
abbrev edsGlueRight :=
  GlueSquare.glueRight
    (LV := etaleModuleLowerShriek B S hS (edsEtaleHom B S hS hsq) (isEtale_edsEtaleHom B S hS hsq))
    (etaleModulePullback.{u, u} B S hS (edsSnd B S hS hsq) (isEtale_edsSnd B S hS hsq))
    (etaleModuleLowerShriekAdjunction B S hS (edsSnd B S hS hsq) (isEtale_edsSnd B S hS hsq)) H

/-- The morphism `G_U ⟶ G|_U` to the restriction of the glued module. An abbreviation, so that the
lemmas on `CategoryTheory.GlueSquare.glueαU` apply. -/
abbrev edsGlueαU :=
  GlueSquare.glueαU
    (etaleModulePullback.{u, u} B S hS (edsOpenHom B S hS hsq) (isEtale_edsOpenHom B S hS hsq))
    (etaleModulePullback.{u, u} B S hS (edsEtaleHom B S hS hsq) (isEtale_edsEtaleHom B S hS hsq))
    (etaleModulePullback.{u, u} B S hS (edsFst B S hS hsq) (isEtale_edsFst B S hS hsq))
    (etaleModulePullback.{u, u} B S hS (edsSnd B S hS hsq) (isEtale_edsSnd B S hS hsq))
    (etaleModulePullback.{u, u} B S hS (edsInterHom B S hS hsq) (isEtale_edsInterHom B S hS hsq))
    (edsFactorIsoOpen B S hS hsq) (edsFactorIsoEtale B S hS hsq)
    (etaleModuleLowerShriekAdjunction B S hS (edsOpenHom B S hS hsq)
      (isEtale_edsOpenHom B S hS hsq))
    (etaleModuleLowerShriekAdjunction B S hS (edsEtaleHom B S hS hsq)
      (isEtale_edsEtaleHom B S hS hsq))
    (etaleModuleLowerShriekAdjunction B S hS (edsSnd B S hS hsq) (isEtale_edsSnd B S hS hsq))
    GU H θ

/-- The morphism `H ⟶ G|_V` to the restriction of the glued module. An abbreviation, so that the
lemmas on `CategoryTheory.GlueSquare.glueαV` apply. -/
abbrev edsGlueαV :=
  GlueSquare.glueαV
    (etaleModulePullback.{u, u} B S hS (edsOpenHom B S hS hsq) (isEtale_edsOpenHom B S hS hsq))
    (etaleModulePullback.{u, u} B S hS (edsEtaleHom B S hS hsq) (isEtale_edsEtaleHom B S hS hsq))
    (etaleModulePullback.{u, u} B S hS (edsFst B S hS hsq) (isEtale_edsFst B S hS hsq))
    (etaleModulePullback.{u, u} B S hS (edsSnd B S hS hsq) (isEtale_edsSnd B S hS hsq))
    (etaleModulePullback.{u, u} B S hS (edsInterHom B S hS hsq) (isEtale_edsInterHom B S hS hsq))
    (edsFactorIsoOpen B S hS hsq) (edsFactorIsoEtale B S hS hsq)
    (etaleModuleLowerShriekAdjunction B S hS (edsOpenHom B S hS hsq)
      (isEtale_edsOpenHom B S hS hsq))
    (etaleModuleLowerShriekAdjunction B S hS (edsEtaleHom B S hS hsq)
      (isEtale_edsEtaleHom B S hS hsq))
    (etaleModuleLowerShriekAdjunction B S hS (edsSnd B S hS hsq) (isEtale_edsSnd B S hS hsq))
    GU H θ

/-- The morphism `j_{V!}q_!(H|_P) ⟶ j_{V!}H` is an isomorphism on the stalks at the geometric points
of `U`. -/
theorem isIso_sheafFiber_edsGlueRight_of_mem (x : GeometricPoint B S hS W.1)
    (hx : x.image ∈ Set.range (pointsMap B S hS Uo.toFunctor Uo.ι)) :
    IsIso ((etaleSitePoint B S hS W.1 x W.2).sheafFiber.map
      ((SheafOfModules.toSheaf (structureRingSheaf B S hS W)).map (edsGlueRight B S hS hsq H))) :=
  isIso_sheafFiber_toSheaf_etaleModuleShriek_map_of_lifts B S hS (edsEtaleHom B S hS hsq)
    (isEtale_edsEtaleHom B S hS hsq) x _ fun t ↦ by
      have := uniqueGeometricPointLiftEdsSnd B S hS hsq
        (liftGeometricPoint B S hS (edsEtaleHom B S hS hsq) t)
        (by rw [geometricPointMap_liftGeometricPoint]; exact hx)
      exact isIso_sheafFiber_etaleModuleCounit_of_unique B S hS (edsSnd B S hS hsq)
        (isEtale_edsSnd B S hS hsq) (liftGeometricPoint B S hS (edsEtaleHom B S hS hsq) t) H

/-- The stalk of `j_{V!}q_!(H|_P)` at a geometric point of `W` outside `U` is zero. -/
theorem isZero_edsModuleStalk_edsGlueSource_of_notMem (x : GeometricPoint B S hS W.1)
    (hx : x.image ∉ Set.range (pointsMap B S hS Uo.toFunctor Uo.ι)) :
    IsZero ((edsModuleStalk B S hS x).obj
      ((etaleModuleLowerShriek B S hS (edsEtaleHom B S hS hsq)
          (isEtale_edsEtaleHom B S hS hsq)).obj
        ((etaleModuleLowerShriek B S hS (edsSnd B S hS hsq) (isEtale_edsSnd B S hS hsq)).obj
          ((etaleModulePullback.{u, u} B S hS (edsSnd B S hS hsq)
            (isEtale_edsSnd B S hS hsq)).obj H)))) := by
  have := isEmpty_geometricPointLift_edsInterHom_of_notMem B S hS hsq x hx
  let adj : etaleModuleLowerShriek B S hS (edsSnd B S hS hsq) (isEtale_edsSnd B S hS hsq) ⋙
        etaleModuleLowerShriek B S hS (edsEtaleHom B S hS hsq)
          (isEtale_edsEtaleHom B S hS hsq) ⊣
      etaleModulePullback.{u, u} B S hS (edsInterHom B S hS hsq)
        (isEtale_edsInterHom B S hS hsq) :=
    ((etaleModuleLowerShriekAdjunction B S hS (edsSnd B S hS hsq)
      (isEtale_edsSnd B S hS hsq)).comp
      (etaleModuleLowerShriekAdjunction B S hS (edsEtaleHom B S hS hsq)
        (isEtale_edsEtaleHom B S hS hsq))).ofNatIsoRight (edsFactorIsoEtale B S hS hsq)
  refine IsZero.of_iso ?_ ((edsModuleStalk B S hS x).mapIso
    ((Adjunction.leftAdjointUniq adj (etaleModuleLowerShriekAdjunction B S hS
      (edsInterHom B S hS hsq) (isEtale_edsInterHom B S hS hsq))).app
        ((etaleModulePullback.{u, u} B S hS (edsSnd B S hS hsq)
          (isEtale_edsSnd B S hS hsq)).obj H)))
  exact isZero_edsModuleStalk_of_isZero_sheafFiber B S hS _ x
    (isZero_sheafFiber_etaleModuleShriek_of_isEmpty B S hS (edsInterHom B S hS hsq)
      (isEtale_edsInterHom B S hS hsq) x _)

/-- The stalk of `j_{U!}G_U` at a geometric point of `W` outside `U` is zero. -/
theorem isZero_edsModuleStalk_edsOpen_shriek_obj_of_notMem (x : GeometricPoint B S hS W.1)
    (hx : x.image ∉ Set.range (pointsMap B S hS Uo.toFunctor Uo.ι)) :
    IsZero ((edsModuleStalk B S hS x).obj
      ((etaleModuleLowerShriek B S hS (edsOpenHom B S hS hsq)
        (isEtale_edsOpenHom B S hS hsq)).obj GU)) := by
  have := isEmpty_geometricPointLift_edsOpenHom_of_notMem B S hS hsq x hx
  exact isZero_edsModuleStalk_of_isZero_sheafFiber B S hS _ x
    (isZero_sheafFiber_etaleModuleShriek_of_isEmpty B S hS (edsOpenHom B S hS hsq)
      (isEtale_edsOpenHom B S hS hsq) x _)

/-- The morphism `j_{U!}G_U ⟶ G` to the glued module is an isomorphism on the stalks at the
geometric points of `U`. -/
theorem isIso_sheafFiber_edsGlue_inl_of_mem (x : GeometricPoint B S hS W.1)
    (hx : x.image ∈ Set.range (pointsMap B S hS Uo.toFunctor Uo.ι)) :
    IsIso ((etaleSitePoint B S hS W.1 x W.2).sheafFiber.map
      ((SheafOfModules.toSheaf (structureRingSheaf B S hS W)).map
        (pushout.inl (edsGlueLeft B S hS hsq GU H θ) (edsGlueRight B S hS hsq H)))) := by
  obtain ⟨_, _⟩ := (exactFunctor_iff _).mp
    (DCAG.exactFunctor_sheafModuleFiber (etaleSitePoint B S hS W.1 x W.2)
      (structureRingSheaf B S hS W))
  have hp := (IsPushout.of_hasPushout (edsGlueLeft B S hS hsq GU H θ)
    (edsGlueRight B S hS hsq H)).map (edsModuleStalk B S hS x)
  have : IsIso ((edsModuleStalk B S hS x).map (edsGlueRight B S hS hsq H)) :=
    isIso_edsModuleStalk_of_isIso_sheafFiber B S hS _ x
      (isIso_sheafFiber_edsGlueRight_of_mem B S hS hsq H x hx)
  exact isIso_sheafFiber_of_isIso_edsModuleStalk B S hS _ x hp.isIso_inl_of_isIso

/-- The morphism `j_{V!}H ⟶ G` to the glued module is an isomorphism on the stalks at the geometric
points of `W` outside `U`. -/
theorem isIso_sheafFiber_edsGlue_inr_of_notMem (x : GeometricPoint B S hS W.1)
    (hx : x.image ∉ Set.range (pointsMap B S hS Uo.toFunctor Uo.ι)) :
    IsIso ((etaleSitePoint B S hS W.1 x W.2).sheafFiber.map
      ((SheafOfModules.toSheaf (structureRingSheaf B S hS W)).map
        (pushout.inr (edsGlueLeft B S hS hsq GU H θ) (edsGlueRight B S hS hsq H)))) := by
  obtain ⟨_, _⟩ := (exactFunctor_iff _).mp
    (DCAG.exactFunctor_sheafModuleFiber (etaleSitePoint B S hS W.1 x W.2)
      (structureRingSheaf B S hS W))
  have hp := (IsPushout.of_hasPushout (edsGlueLeft B S hS hsq GU H θ)
    (edsGlueRight B S hS hsq H)).map (edsModuleStalk B S hS x)
  have : IsIso ((edsModuleStalk B S hS x).map (edsGlueLeft B S hS hsq GU H θ)) :=
    isIso_of_source_target_iso_zero _
      (isZero_edsModuleStalk_edsGlueSource_of_notMem B S hS hsq H x hx).isoZero
      (isZero_edsModuleStalk_edsOpen_shriek_obj_of_notMem B S hS hsq GU x hx).isoZero
  exact isIso_sheafFiber_of_isIso_edsModuleStalk B S hS _ x hp.isIso_inr_of_isIso

/-- Let `ȳ` be a geometric point of `X` that is the only lift of its image `x̄` along an étale
morphism `f : X ⟶ Y`. If `g : f_!M ⟶ N` is an isomorphism on the stalk at `x̄`, the adjoint morphism
`M ⟶ N|_X` is one on the stalk at `ȳ`. -/
private theorem isIso_sheafFiber_unit_comp_pullback_map {X Y : AlgebraicSpaces B S hS}
    (f : X ⟶ Y) (hf : IsEtale B S hS f.hom) (y : GeometricPoint B S hS X.1)
    [Unique (GeometricPointLift B S hS f.hom (geometricPointMap f.hom y))]
    (M : Modules.{u, u} B S hS X.1 X.2) {N : Modules.{u, u} B S hS Y.1 Y.2}
    (g : (etaleModuleLowerShriek B S hS f hf).obj M ⟶ N)
    (hg : IsIso ((etaleSitePoint B S hS Y.1 (geometricPointMap f.hom y) Y.2).sheafFiber.map
      ((SheafOfModules.toSheaf (structureRingSheaf B S hS Y)).map g))) :
    IsIso ((etaleSitePoint B S hS X.1 y X.2).sheafFiber.map
      ((SheafOfModules.toSheaf (structureRingSheaf B S hS X)).map
        ((etaleModuleLowerShriekAdjunction B S hS f hf).unit.app M ≫
          (etaleModulePullback.{u, u} B S hS f hf).map g))) := by
  have h₁ := isIso_sheafFiber_etaleModuleUnit_of_unique B S hS f hf _
    (tautologicalGeometricPointLift B S hS f y) M
  have h₂ := (isIso_sheafFiber_etaleModulePullback_map_iff B S hS f hf
    (tautologicalGeometricPointLift B S hS f y) g).2 hg
  have e := (SheafOfModules.toSheaf (structureRingSheaf B S hS X) ⋙
    (etaleSitePoint B S hS X.1 y X.2).sheafFiber (A := AddCommGrpCat.{u})).map_comp
    ((etaleModuleLowerShriekAdjunction B S hS f hf).unit.app M)
    ((etaleModulePullback.{u, u} B S hS f hf).map g)
  exact e ▸ IsIso.comp_isIso' h₁ h₂

/-- The morphism `G_U ⟶ G|_U` to the restriction of the glued module is an isomorphism. -/
theorem isIso_edsGlueαU : IsIso (edsGlueαU B S hS hsq GU H θ) := by
  refine isIso_of_isIso_geometricModuleStalk B S hS _ (edsOpen B S hS hsq).2
    (structureRingSheaf B S hS (edsOpen B S hS hsq)) _ fun y ↦ ?_
  refine isIso_edsModuleStalk_of_isIso_sheafFiber B S hS _ y ?_
  have hx : (geometricPointMap (edsOpenHom B S hS hsq).hom y).image ∈
      Set.range (pointsMap B S hS Uo.toFunctor Uo.ι) :=
    (nonempty_geometricPointLift_ι_iff_mem_range_pointsMap B S hS W.2 Uo hsq.isOpenSubspace
      _).1 ⟨tautologicalGeometricPointLift B S hS (edsOpenHom B S hS hsq) y⟩
  have := uniqueGeometricPointLiftEdsOpenHom B S hS hsq _ hx
  exact isIso_sheafFiber_unit_comp_pullback_map B S hS (edsOpenHom B S hS hsq)
    (isEtale_edsOpenHom B S hS hsq) y GU _
    (isIso_sheafFiber_edsGlue_inl_of_mem B S hS hsq GU H θ _ hx)

/-- The morphism `H ⟶ G|_V` to the restriction of the glued module is an isomorphism. -/
theorem isIso_edsGlueαV : IsIso (edsGlueαV B S hS hsq GU H θ) := by
  have hU := isIso_edsGlueαU B S hS hsq GU H θ
  have hP : IsIso ((etaleModulePullback.{u, u} B S hS (edsSnd B S hS hsq)
      (isEtale_edsSnd B S hS hsq)).map (edsGlueαV B S hS hsq GU H θ)) := by
    rw [GlueSquare.r₂_map_glueαV]
    infer_instance
  let Ψ : Modules.{u, u} B S hS (edsInter B S hS hsq).1 (edsInter B S hS hsq).2 ⥤ _ :=
    SheafOfModules.toSheaf (structureRingSheaf B S hS (edsInter B S hS hsq))
  have hP' := Functor.map_isIso Ψ
    ((etaleModulePullback.{u, u} B S hS (edsSnd B S hS hsq)
      (isEtale_edsSnd B S hS hsq)).map (edsGlueαV B S hS hsq GU H θ))
  refine isIso_of_isIso_geometricModuleStalk B S hS _ (edsEtale B S hS hsq).2
    (structureRingSheaf B S hS (edsEtale B S hS hsq)) _ fun y ↦ ?_
  refine isIso_edsModuleStalk_of_isIso_sheafFiber B S hS _ y ?_
  by_cases hx : (geometricPointMap (edsEtaleHom B S hS hsq).hom y).image ∈
      Set.range (pointsMap B S hS Uo.toFunctor Uo.ι)
  · have := uniqueGeometricPointLiftEdsSnd B S hS hsq y hx
    exact (isIso_sheafFiber_etaleModulePullback_map_iff B S hS (edsSnd B S hS hsq)
      (isEtale_edsSnd B S hS hsq) (default : GeometricPointLift B S hS (edsSnd B S hS hsq).hom y)
      (edsGlueαV B S hS hsq GU H θ)).1
        inferInstance
  · have := uniqueGeometricPointLiftEdsEtaleHom B S hS hsq _ hx
    exact isIso_sheafFiber_unit_comp_pullback_map B S hS (edsEtaleHom B S hS hsq)
      (isEtale_edsEtaleHom B S hS hsq) y H _
      (isIso_sheafFiber_edsGlue_inr_of_notMem B S hS hsq GU H θ _ hx)

end Construction

/-- Let `F` be an `𝒪_W`-module, let `G_U ⟶ F|_U` and `H ⟶ F|_V` be morphisms of modules on `U` and
`V`, and let `θ : H|_P ≅ G_U|_P` be an isomorphism compatible with them. There is an `𝒪_W`-module
`G` with a morphism to `F` whose restrictions to `U` and `V` are `G_U ⟶ F|_U` and `H ⟶ F|_V`. -/
theorem exists_glue_hom_of_isElementaryDistinguishedSquare
    (F : Modules.{u, u} B S hS W.1 W.2)
    (GU : Modules.{u, u} B S hS (edsOpen B S hS hsq).1 (edsOpen B S hS hsq).2)
    (H : Modules.{u, u} B S hS (edsEtale B S hS hsq).1 (edsEtale B S hS hsq).2)
    (ψU : GU ⟶ (etaleModulePullback.{u, u} B S hS (edsOpenHom B S hS hsq)
      (isEtale_edsOpenHom B S hS hsq)).obj F)
    (ψV : H ⟶ (etaleModulePullback.{u, u} B S hS (edsEtaleHom B S hS hsq)
      (isEtale_edsEtaleHom B S hS hsq)).obj F)
    (θ : (etaleModulePullback.{u, u} B S hS (edsSnd B S hS hsq) (isEtale_edsSnd B S hS hsq)).obj H ≅
      (etaleModulePullback.{u, u} B S hS (edsFst B S hS hsq) (isEtale_edsFst B S hS hsq)).obj GU)
    (hθ : θ.hom ≫ (etaleModulePullback.{u, u} B S hS (edsFst B S hS hsq)
          (isEtale_edsFst B S hS hsq)).map ψU ≫ (edsFactorIsoOpen B S hS hsq).hom.app F =
      (etaleModulePullback.{u, u} B S hS (edsSnd B S hS hsq) (isEtale_edsSnd B S hS hsq)).map ψV ≫
        (edsFactorIsoEtale B S hS hsq).hom.app F) :
    ∃ (G : Modules.{u, u} B S hS W.1 W.2) (ψ : G ⟶ F)
      (αU : GU ⟶ (etaleModulePullback.{u, u} B S hS (edsOpenHom B S hS hsq)
        (isEtale_edsOpenHom B S hS hsq)).obj G)
      (αV : H ⟶ (etaleModulePullback.{u, u} B S hS (edsEtaleHom B S hS hsq)
        (isEtale_edsEtaleHom B S hS hsq)).obj G),
      IsIso αU ∧ IsIso αV ∧
        αU ≫ (etaleModulePullback.{u, u} B S hS (edsOpenHom B S hS hsq)
          (isEtale_edsOpenHom B S hS hsq)).map ψ = ψU ∧
        αV ≫ (etaleModulePullback.{u, u} B S hS (edsEtaleHom B S hS hsq)
          (isEtale_edsEtaleHom B S hS hsq)).map ψ = ψV :=
  ⟨_, _, edsGlueαU B S hS hsq GU H θ, edsGlueαV B S hS hsq GU H θ,
    isIso_edsGlueαU B S hS hsq GU H θ, isIso_edsGlueαV B S hS hsq GU H θ,
    GlueSquare.glueαU_comp_map_glueDesc _ _ _ _ _ _ _ _ _ _ GU H θ F ψU ψV hθ,
    GlueSquare.glueαV_comp_map_glueDesc _ _ _ _ _ _ _ _ _ _ GU H θ F ψU ψV hθ⟩

end AlgebraicGeometry.Space

end
