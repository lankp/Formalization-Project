/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Support/CompatibleEtaleCharts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Topology.Sober.Defs
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleCharts

/-!
# Étale charts of a fibre product

## Main results

* `AlgebraicGeometry.Space.exists_compatible_etale_charts`: a fibre product of algebraic spaces has
  surjective étale charts `U ⟶ X ×_Y V`, `V'` and `U' ⟶ U ×_V V'` that are compatible with the
  projections.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- For morphisms `a : U ⟶ V ×_Y X` and `b : V' ⟶ V ×_Y Y'`, the morphism `U ×_V V' ⟶ X ×_Y Y'` has
every property of `v : V ⟶ Y`, `a` and `b` that is stable under base change and composition. -/
private theorem exists_hom_pullback_of_isPullback {C : Type*} [Category C] [HasPullbacks C]
    {X Y Y' U V U' V' : C} {f : X ⟶ Y} {g : Y' ⟶ Y} {v : V ⟶ Y} {p : U ⟶ V} {q : V' ⟶ V}
    {pU : U' ⟶ U} {pV' : U' ⟶ V'} (h : IsPullback pU pV' p q) {a : U ⟶ pullback v f}
    {b : V' ⟶ pullback v g} (ha : a ≫ pullback.fst v f = p) (hb : b ≫ pullback.fst v g = q) :
    ∃ c : U' ⟶ pullback f g,
      c ≫ pullback.fst f g = pU ≫ a ≫ pullback.snd v f ∧
      c ≫ pullback.snd f g = pV' ≫ b ≫ pullback.snd v g ∧
      ∀ P : MorphismProperty C, P.IsStableUnderBaseChange → P.IsStableUnderComposition →
        P v → P a → P b → P c := by
  subst ha hb
  let d := b ≫ pullback.snd v g
  have hW := IsPullback.of_hasPullback (pullback.snd f g) d
  have hA := (IsPullback.of_hasPullback v f).flip
  have hX := hW.paste_horiz (IsPullback.of_hasPullback f g)
  have hd : d ≫ g = (b ≫ pullback.fst v g) ≫ v := by
    simp only [d, Category.assoc, pullback.condition]
  rw [hd] at hX
  let k := hA.lift _ _ (hX.w.trans (Category.assoc _ _ _).symm)
  have hk : IsPullback k (pullback.snd (pullback.snd f g) d) (pullback.fst v f)
      (b ≫ pullback.fst v g) :=
    IsPullback.of_right (by rwa [hA.lift_fst]) (hA.lift_snd _ _ _) hA
  let r := hk.flip.lift pV' (pU ≫ a) (by rw [Category.assoc, h.w])
  have hrV : r ≫ pullback.snd (pullback.snd f g) d = pV' := hk.flip.lift_fst _ _ _
  have hrk : r ≫ k = pU ≫ a := hk.flip.lift_snd _ _ _
  have hr : IsPullback r pU k a := IsPullback.of_right (by rw [hrV]; exact h.flip) hrk hk.flip
  refine ⟨r ≫ pullback.fst (pullback.snd f g) d, ?_, ?_, fun P _ _ hv ha hb ↦ ?_⟩
  · rw [Category.assoc, ← hA.lift_fst _ _ (hX.w.trans (Category.assoc _ _ _).symm),
      ← Category.assoc, hrk, Category.assoc]
  · rw [Category.assoc, pullback.condition, reassoc_of% hrV]
  · exact P.comp_mem _ _ (P.of_isPullback hr.flip ha) (P.of_isPullback hW.flip
      (P.comp_mem _ _ hb (P.of_isPullback (IsPullback.of_hasPullback v g) hv)))

/-- A fibre product of algebraic spaces has surjective étale charts `U ⟶ X ×_Y V`, `V'` and `U' ⟶ U
×_V V'` that are compatible with the projections. -/
theorem exists_compatible_etale_charts
    {X Y Y' : AlgebraicSpaces B S hS} (f : X ⟶ Y) (g : Y' ⟶ Y) :
    ∃ (U V U' V' : BigFppfOver B S hS)
      (p : U ⟶ V) (q : V' ⟶ V)
      (pU : U' ⟶ U) (pV' : U' ⟶ V')
      (v : yoneda.obj V ⟶ Y.1)
      (a : yoneda.obj U ⟶ pullback v f.hom)
      (b : yoneda.obj V' ⟶ pullback v g.hom)
      (c : yoneda.obj U' ⟶ pullback f.hom g.hom),
      IsPullback
        ((BigFppfOver.toScheme B S hS).map pU)
        ((BigFppfOver.toScheme B S hS).map pV')
        ((BigFppfOver.toScheme B S hS).map p)
        ((BigFppfOver.toScheme B S hS).map q) ∧
      a ≫ pullback.fst v f.hom = yoneda.map p ∧
      b ≫ pullback.fst v g.hom = yoneda.map q ∧
      c ≫ pullback.fst f.hom g.hom =
        yoneda.map pU ≫ a ≫ pullback.snd v f.hom ∧
      c ≫ pullback.snd f.hom g.hom =
        yoneda.map pV' ≫ b ≫ pullback.snd v g.hom ∧
      (MorphismProperty.inverseImage
        (@Surjective.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf v ∧
      (MorphismProperty.inverseImage
        (@Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf v ∧
      (MorphismProperty.inverseImage
        (@Surjective.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf a ∧
      (MorphismProperty.inverseImage
        (@Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf a ∧
      (MorphismProperty.inverseImage
        (@Surjective.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf b ∧
      (MorphismProperty.inverseImage
        (@Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf b ∧
      (MorphismProperty.inverseImage
        (@Surjective.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf c ∧
      (MorphismProperty.inverseImage
        (@Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf c := by
  let C := BigFppfOver.toScheme B S hS
  let PS := MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u}) C
  let PE := MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u}) C
  let : PS.IsStableUnderBaseChange :=
    inverseImage_isStableUnderBaseChange B S hS inferInstance
  let : PE.IsStableUnderBaseChange :=
    inverseImage_isStableUnderBaseChange B S hS inferInstance
  let : PS.IsStableUnderComposition :=
    inverseImage_isStableUnderComposition B S hS surjective_isStableUnderComposition
  let : PE.IsStableUnderComposition :=
    inverseImage_isStableUnderComposition B S hS AlgebraicGeometry.etale_isStableUnderComposition
  obtain ⟨V, v, hvS, hvE⟩ := Y.property.exists_atlas
  have hV := isAlgebraicSpace_yoneda B S hS V
  obtain ⟨U, a, haS, haE⟩ :=
    (isAlgebraicSpace_pullback B S hS v f.hom hV X.property Y.property).exists_atlas
  obtain ⟨V', b, hbS, hbE⟩ :=
    (isAlgebraicSpace_pullback B S hS v g.hom hV Y'.property Y.property).exists_atlas
  let p : U ⟶ V := yoneda.preimage (a ≫ pullback.fst v f.hom)
  let q : V' ⟶ V := yoneda.preimage (b ≫ pullback.fst v g.hom)
  have hp : a ≫ pullback.fst v f.hom = yoneda.map p := (yoneda.map_preimage _).symm
  have hq : b ≫ pullback.fst v g.hom = yoneda.map q := (yoneda.map_preimage _).symm
  have h : IsPullback (pullback.snd q p) (pullback.fst q p) p q :=
    (IsPullback.of_hasPullback q p).flip
  obtain ⟨c, hcX, hcY, hc⟩ := exists_hom_pullback_of_isPullback (h.map yoneda) hp hq
  exact ⟨U, V, _, V', p, q, _, _, v, a, b, c, h.map C, hp, hq, hcX, hcY, hvS, hvE, haS, haE, hbS,
    hbE, hc PS.presheaf (MorphismProperty.relative_isStableUnderBaseChange PS)
      (MorphismProperty.relative_isStableUnderComposition PS) hvS haS hbS,
    hc PE.presheaf (MorphismProperty.relative_isStableUnderBaseChange PE)
      (MorphismProperty.relative_isStableUnderComposition PE) hvE haE hbE⟩

end AlgebraicGeometry.Space

end
