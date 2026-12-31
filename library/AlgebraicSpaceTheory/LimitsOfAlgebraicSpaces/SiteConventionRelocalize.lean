/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/SiteConventionRelocalize.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SeparatedDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteEtaleAtlasQuasiSeparated
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic

/-!
# The convention on limits in the site is independent of the base

[Stacks Project, Tag 07SD] assumes that every ring considered has its spectrum in the big fppf site.
For an inverse system of presheaves on the big fppf site of `S` this is
`AlgebraicGeometry.Space.SiteContainsBaseChangeLimits`. If the system satisfies it, then so does the
system viewed over `S'` along a morphism `S ⟶ S'` of the site.

## Main definitions

* `AlgebraicGeometry.Space.relocalizeStageBaseChangeIso`: the relocalization along `k` of the
  diagram of base changes along `σ` of the stages over `i₀` is the diagram of base changes of the
  relocalized stages along `φ ≫ Λ σ`.

## Main results

* `AlgebraicGeometry.BigFppfOver.LimitInSite.of_iso`: if two cofiltered diagrams of objects of big
  fppf sites, possibly over different bases, have isomorphic underlying diagrams of schemes, then
  the limit of one lies in the site if the limit of the other does.
* `AlgebraicGeometry.Space.SiteContainsBaseChangeLimits.relocalize`: if an inverse system `D` of
  presheaves on the big fppf site of `S` with affine transition morphisms satisfies the site
  convention, then so does its relocalization along a morphism `k : S ⟶ S'` of the site.
* `AlgebraicGeometry.Space.DescentSituation.siteContainsBaseChangeLimits_viewOverIntegers`: if the
  system of a descent situation satisfies the site convention, then so does the system of its view
  over the terminal scheme.

## References

* [Stacks Project, Tag 07SD](https://stacks.math.columbia.edu/tag/07SD)
* [Stacks Project, Tag 07SF](https://stacks.math.columbia.edu/tag/07SF)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry

/-- If two cofiltered diagrams of objects of big fppf sites, possibly over different bases, have
isomorphic underlying diagrams of schemes, then the limit of one lies in the site if the limit of
the other does. -/
theorem BigFppfOver.LimitInSite.of_iso {B : BigFppfSite.{u}} {S S' : Scheme.{u}}
    {hS : B.Contains S} {hS' : B.Contains S'} {J : Type u} [Category.{u} J]
    {V : J ⥤ BigFppfOver B S hS} {V' : J ⥤ BigFppfOver B S' hS'}
    (e : underlyingDiagram V ≅ underlyingDiagram V') (hV' : BigFppfOver.LimitInSite V') :
    BigFppfOver.LimitInSite V := fun c hc ↦
  hV' ((Cone.postcompose e.hom).obj c) ((IsLimit.postcomposeHomEquiv e c).symm hc)

namespace Space

variable {B : BigFppfSite.{u}} {S S' : Scheme.{u}} {hS : B.Contains S} {hS' : B.Contains S'}
  (k : B.obj hS ⟶ B.obj hS')

section BaseChange

variable {I : Type u} [Category.{u} I] (i₀ : I) (D : I ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
  (Z : BigAffineFppf B S hS)
  (σ : yoneda.obj ((BigAffineFppf.inclusion B S hS).obj Z) ⟶ D.obj i₀)
  (Z' : BigAffineFppf B S' hS')
  (φ : yoneda.obj ((BigAffineFppf.inclusion B S' hS').obj Z') ≅
    (OverShriek.relocalizePresheafFunctor k).obj
      (yoneda.obj ((BigAffineFppf.inclusion B S hS).obj Z)))

/-- The relocalization of the base change along `σ` of a stage over `i₀` is a base change of the
relocalized stage along `φ ≫ Λ σ`. -/
theorem isPullback_relocalize_stageBaseChange (j : Over i₀) :
    IsPullback
      ((OverShriek.relocalizePresheafFunctor k).map (stageBaseChangeFst B S hS i₀ D Z σ j))
      ((OverShriek.relocalizePresheafFunctor k).map (stageBaseChangeSnd B S hS i₀ D Z σ j) ≫
        φ.inv)
      ((OverShriek.relocalizePresheafFunctor k).map (D.map j.hom))
      (φ.hom ≫ (OverShriek.relocalizePresheafFunctor k).map σ) := by
  refine ((isPullback_stageBaseChange B S hS i₀ D Z σ j).map
    (OverShriek.relocalizePresheafFunctor k)).of_iso (Iso.refl _) (Iso.refl _) φ.symm
    (Iso.refl _) (by simp) (by simp) (by simp) (by simp)

/-- The comparison of a relocalized base change with the base change of the relocalized stage, at
one stage over `i₀`. -/
def relocalizeStageBaseChangeIsoApp (j : Over i₀) :
    (OverShriek.relocalizePresheafFunctor k).obj ((stageBaseChangeDiagram B S hS i₀ D Z σ).obj j) ≅
      (stageBaseChangeDiagram B S' hS' i₀ (D ⋙ OverShriek.relocalizePresheafFunctor k) Z'
        (φ.hom ≫ (OverShriek.relocalizePresheafFunctor k).map σ)).obj j :=
  have h := isPullback_relocalize_stageBaseChange k i₀ D Z σ Z' φ j
  haveI := h.hasPullback
  h.isoPullback

/-- The comparison at a stage lies over the relocalized stage. -/
theorem relocalizeStageBaseChangeIsoApp_hom_fst (j : Over i₀) :
    (relocalizeStageBaseChangeIsoApp k i₀ D Z σ Z' φ j).hom ≫
        stageBaseChangeFst B S' hS' i₀ (D ⋙ OverShriek.relocalizePresheafFunctor k) Z'
          (φ.hom ≫ (OverShriek.relocalizePresheafFunctor k).map σ) j =
      (OverShriek.relocalizePresheafFunctor k).map (stageBaseChangeFst B S hS i₀ D Z σ j) := by
  have h := isPullback_relocalize_stageBaseChange k i₀ D Z σ Z' φ j
  have := h.hasPullback
  exact h.isoPullback_hom_fst

/-- The comparison at a stage lies over the scheme-valued point. -/
theorem relocalizeStageBaseChangeIsoApp_hom_snd (j : Over i₀) :
    (relocalizeStageBaseChangeIsoApp k i₀ D Z σ Z' φ j).hom ≫
        stageBaseChangeSnd B S' hS' i₀ (D ⋙ OverShriek.relocalizePresheafFunctor k) Z'
          (φ.hom ≫ (OverShriek.relocalizePresheafFunctor k).map σ) j =
      (OverShriek.relocalizePresheafFunctor k).map (stageBaseChangeSnd B S hS i₀ D Z σ j) ≫
        φ.inv := by
  have h := isPullback_relocalize_stageBaseChange k i₀ D Z σ Z' φ j
  have := h.hasPullback
  exact h.isoPullback_hom_snd

/-- The relocalization along `k` of the diagram of base changes along `σ` of the stages over `i₀` is
the diagram of base changes of the relocalized stages along `φ ≫ Λ σ`. -/
def relocalizeStageBaseChangeIso :
    stageBaseChangeDiagram B S hS i₀ D Z σ ⋙ OverShriek.relocalizePresheafFunctor k ≅
      stageBaseChangeDiagram B S' hS' i₀ (D ⋙ OverShriek.relocalizePresheafFunctor k) Z'
        (φ.hom ≫ (OverShriek.relocalizePresheafFunctor k).map σ) :=
  NatIso.ofComponents (relocalizeStageBaseChangeIsoApp k i₀ D Z σ Z' φ)
    (fun {j j'} m ↦ by
      refine (isPullback_stageBaseChange B S' hS' i₀ _ Z' _ j').hom_ext ?_ ?_
      · rw [Category.assoc, Category.assoc, stageBaseChangeDiagram_map_comp_fst,
          relocalizeStageBaseChangeIsoApp_hom_fst, ← Category.assoc,
          relocalizeStageBaseChangeIsoApp_hom_fst]
        exact ((Functor.map_comp (OverShriek.relocalizePresheafFunctor k) _ _).symm.trans
          (congrArg (OverShriek.relocalizePresheafFunctor k).map
            (stageBaseChangeDiagram_map_comp_fst B S hS i₀ D Z σ m))).trans
          (Functor.map_comp _ _ _)
      · rw [Category.assoc, Category.assoc, stageBaseChangeDiagram_map_comp_snd,
          relocalizeStageBaseChangeIsoApp_hom_snd, relocalizeStageBaseChangeIsoApp_hom_snd,
          Functor.comp_map, ← Category.assoc, ← Functor.map_comp,
          stageBaseChangeDiagram_map_comp_snd])

end BaseChange

/-- If an inverse system `D` of presheaves on the big fppf site of `S` with affine transition
morphisms satisfies the site convention, then so does its relocalization along a morphism
`k : S ⟶ S'` of the site. -/
theorem SiteContainsBaseChangeLimits.relocalize {I : Type u} [Category.{u} I] [IsCofiltered I]
    {D : I ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hAffine : ∀ {i j : I} (f : i ⟶ j), IsAffineHom B S hS (D.map f))
    (hconv : SiteContainsBaseChangeLimits B S hS D) :
    SiteContainsBaseChangeLimits B S' hS' (D ⋙ OverShriek.relocalizePresheafFunctor k) := by
  intro i Z' g W iso
  obtain ⟨ψ, h, σ, hg⟩ := OverShriek.exists_eq_relocalizeYonedaFactorIso_comp k g
  have haff : IsAffine ((BigFppfOver.toScheme B S hS).obj (Over.mk ψ)) := Z'.property
  set Z : BigAffineFppf B S hS := ⟨Over.mk ψ, haff⟩ with hZdef
  set C := affineChartSystem B S hS i D Z σ hAffine with hC
  have hL : BigFppfOver.LimitInSite C.siteDiagram := hconv i Z σ C.diagram C.iso
  set φ := OverShriek.relocalizeYonedaFactorIso k h with hφ
  -- the two diagrams of presheaves over `S'`
  have ey : (W ⋙ BigAffineFppf.inclusion B S' hS') ⋙ yoneda ≅
      (C.siteDiagram ⋙ Over.map k) ⋙ yoneda :=
    iso ≪≫ eqToIso (by rw [hg]) ≪≫
      (relocalizeStageBaseChangeIso k i D Z σ Z' φ).symm ≪≫
      Functor.isoWhiskerRight C.iso.symm (OverShriek.relocalizePresheafFunctor k) ≪≫
      Functor.isoWhiskerLeft C.siteDiagram (OverShriek.relocalizeYonedaIso k)
  have e : W ⋙ BigAffineFppf.inclusion B S' hS' ≅ C.siteDiagram ⋙ Over.map k :=
    (Functor.FullyFaithful.whiskeringRight (Functor.FullyFaithful.ofFullyFaithful yoneda)
      _).preimageIso ey
  exact BigFppfOver.LimitInSite.of_iso (V' := C.siteDiagram)
    (Functor.isoWhiskerRight e (BigFppfOver.toScheme B S' hS')) hL

/-- If the system of a descent situation satisfies the site convention, then so does the system of
its view over the terminal scheme. -/
theorem DescentSituation.siteContainsBaseChangeLimits_viewOverIntegers
    {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)]
    (D : DescentSituation B S hS I) (hconv : SiteContainsBaseChangeLimits B S hS D.system) :
    SiteContainsBaseChangeLimits B (⊤_ Scheme.{u}) B.contains_terminal
      (D.viewOverIntegers B S hS).system :=
  have : Nonempty I := ⟨D.base⟩
  SiteContainsBaseChangeLimits.relocalize (integersMap B S hS)
    (fun f ↦ D.transition_affine f) hconv

end Space

end AlgebraicGeometry
