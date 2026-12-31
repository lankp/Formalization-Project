/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeAmpleBaseChange/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import SchemeTheory.MorphismsOfSchemes.RelativeAmple.LocalOnBase
public import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# Base change of a relatively ample module

Let `f : X ⟶ S` and `g : S' ⟶ S` be morphisms of schemes and `ℒ` an invertible `𝒪_X`-module that is
ample relative to `f`.

## Main definitions

* `DCAG.RelativeAmpleBaseChange.chartIso`: for opens `U` of `S` and `W' ≤ g⁻¹U` of `S'`, the
  isomorphism of `f⁻¹U ×_U W'` with the preimage of `W'` in `X ×_S S'`.

## Main results

* `DCAG.RelativeAmpleBaseChange.isAmple_modulePullback_preimage_snd`: for `U` and `W'` affine, the
  pullback of `ℒ` is ample on the preimage of `W'`.
* `DCAG.RelativeAmpleBaseChange.isRelativelyAmple_modulePullback_of_isAffine`: for `S` affine, the
  pullback of `ℒ` to `X ×_S S'` is ample relative to `S'`.

## References

* [Stacks Project, Tag 0893](https://stacks.math.columbia.edu/tag/0893)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open RingedSpaceModuleAdjunction
open DCAG.Ample

universe u

namespace DCAG.RelativeAmpleBaseChange

/-! ### Pullbacks of modules -/

/-- The isomorphism `(a ≫ b)^* ℒ ≅ a^* b^* ℒ`. -/
def pullbackModuleCompIso {A B C : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ C) (L : C.Modules) :
    DCAG.AmpleLocallyClosed.pullbackModule (a ≫ b) L ≅
      DCAG.AmpleLocallyClosed.pullbackModule a
        (DCAG.AmpleLocallyClosed.pullbackModule b L) :=
  (DCAG.PullbackPseudofunctor.modulePullbackCompIso b.toLRSHom.toShHom
    a.toLRSHom.toShHom).app L

/-- The isomorphism `a^* ℒ ≅ b^* ℒ` for `a = b`. -/
def pullbackModuleCongr {A B : Scheme.{u}} {a b : A ⟶ B} (h : a = b) (L : B.Modules) :
    DCAG.AmpleLocallyClosed.pullbackModule a L ≅
      DCAG.AmpleLocallyClosed.pullbackModule b L :=
  eqToIso (congrArg (fun m : A ⟶ B ↦ DCAG.AmpleLocallyClosed.pullbackModule m L) h)

/-! ### Charts of a fibre product -/

section Chart

variable {X S S' : Scheme.{u}} (f : X ⟶ S) (g : S' ⟶ S) {U : S.Opens} {W' : S'.Opens}
  (hle : W' ≤ g ⁻¹ᵁ U)

/-- The fibre product `f⁻¹U ×_U W'`. -/
abbrev chart : Scheme.{u} :=
  pullback (f.resLE U (f ⁻¹ᵁ U) le_rfl) (g.resLE U W' hle)

/-- The morphism `f⁻¹U ×_U W' ⟶ X ×_S S'`. -/
def chartMap : chart f g hle ⟶ pullback f g :=
  pullback.map _ _ f g (f ⁻¹ᵁ U).ι W'.ι U.ι
    (Scheme.Hom.resLE_comp_ι f le_rfl) (Scheme.Hom.resLE_comp_ι g hle)

/-- The morphism `f⁻¹U ×_U W' ⟶ X ×_S S'` is an open immersion. -/
instance isOpenImmersion_chartMap : IsOpenImmersion (chartMap f g hle) := by
  delta chartMap
  infer_instance

/-- The morphism `f⁻¹U ×_U W' ⟶ X ×_S S'` commutes with the projections to `X`. -/
theorem chartMap_comp_fst :
    chartMap f g hle ≫ pullback.fst f g
      = pullback.fst (f.resLE U (f ⁻¹ᵁ U) le_rfl) (g.resLE U W' hle) ≫ (f ⁻¹ᵁ U).ι :=
  pullback.lift_fst _ _ _

include hle in
/-- The preimage of `W'` in `X ×_S S'` is contained in the preimage of `f⁻¹U`. -/
theorem preimage_snd_le_preimage_fst :
    pullback.snd f g ⁻¹ᵁ W' ≤ pullback.fst f g ⁻¹ᵁ (f ⁻¹ᵁ U) := by
  intro z hz
  have h : f (pullback.fst f g z) = g (pullback.snd f g z) := by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.condition]
  have hmem : g (pullback.snd f g z) ∈ U := hle hz
  rwa [← h] at hmem

/-- The image of `f⁻¹U ×_U W'` in `X ×_S S'` is the preimage of `W'`. -/
theorem range_chartMap :
    Set.range (chartMap f g hle) = Set.range (pullback.snd f g ⁻¹ᵁ W').ι := by
  rw [Scheme.Opens.range_ι, chartMap, Scheme.Pullback.range_map, Scheme.Opens.range_ι,
    Scheme.Opens.range_ι]
  exact Set.inter_eq_right.mpr fun z hz ↦ preimage_snd_le_preimage_fst f g hle hz

/-- The isomorphism of `f⁻¹U ×_U W'` with the preimage of `W'` in `X ×_S S'`. -/
def chartIso : chart f g hle ≅ (pullback.snd f g ⁻¹ᵁ W').toScheme :=
  IsOpenImmersion.isoOfRangeEq (chartMap f g hle) (pullback.snd f g ⁻¹ᵁ W').ι
    (range_chartMap f g hle)

/-- The isomorphism `chartIso` is compatible with the morphisms to `X ×_S S'`. -/
theorem chartIso_hom_comp_ι :
    (chartIso f g hle).hom ≫ (pullback.snd f g ⁻¹ᵁ W').ι = chartMap f g hle :=
  IsOpenImmersion.isoOfRangeEq_hom_fac (chartMap f g hle) (pullback.snd f g ⁻¹ᵁ W').ι
    (range_chartMap f g hle)

/-- For `U` and `W'` affine, the projection `f⁻¹U ×_U W' ⟶ f⁻¹U` is affine. -/
theorem isAffineHom_fst_chart (hU : IsAffineOpen U) (hW' : IsAffineOpen W') :
    IsAffineHom (pullback.fst (f.resLE U (f ⁻¹ᵁ U) le_rfl) (g.resLE U W' hle)) := by
  have hUa : IsAffine U.toScheme := hU
  have hW'a : IsAffine W'.toScheme := hW'
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom)
    (IsPullback.of_hasPullback _ _).flip inferInstance

end Chart

/-! ### Ampleness over an affine open -/

section Local

variable {X S S' : Scheme.{u}} (f : X ⟶ S) (g : S' ⟶ S) (L : X.Modules)
  [IsInvertibleModule X L] {U : S.Opens} {W' : S'.Opens} (hle : W' ≤ g ⁻¹ᵁ U)

/-- The pullbacks of `ℒ` to `f⁻¹U ×_U W'` through `f⁻¹U` and through `X ×_S S'` are isomorphic. -/
def chartModuleIso :
    DCAG.AmpleLocallyClosed.pullbackModule
        (pullback.fst (f.resLE U (f ⁻¹ᵁ U) le_rfl) (g.resLE U W' hle))
        (DCAG.AmpleLocallyClosed.pullbackModule (f ⁻¹ᵁ U).ι L) ≅
      DCAG.AmpleLocallyClosed.pullbackModule (chartIso f g hle).hom
        (DCAG.AmpleLocallyClosed.pullbackModule (pullback.snd f g ⁻¹ᵁ W').ι
          (DCAG.AmpleLocallyClosed.pullbackModule (pullback.fst f g) L)) :=
  (pullbackModuleCompIso (pullback.fst (f.resLE U (f ⁻¹ᵁ U) le_rfl) (g.resLE U W' hle))
      (f ⁻¹ᵁ U).ι L).symm ≪≫
    pullbackModuleCongr (by
      rw [← chartMap_comp_fst f g hle, ← chartIso_hom_comp_ι f g hle, Category.assoc]) L ≪≫
    pullbackModuleCompIso (chartIso f g hle).hom
      ((pullback.snd f g ⁻¹ᵁ W').ι ≫ pullback.fst f g) L ≪≫
    (modulePullback (chartIso f g hle).hom.toLRSHom.toShHom).mapIso
      (pullbackModuleCompIso (pullback.snd f g ⁻¹ᵁ W').ι (pullback.fst f g) L)

include hle in
/-- Let `U` and `W' ≤ g⁻¹U` be affine opens of `S` and `S'`. If `ℒ` is ample on `f⁻¹U`, then its
pullback is ample on the preimage of `W'` in `X ×_S S'`. -/
theorem isAmple_modulePullback_preimage_snd (hU : IsAffineOpen U) (hW' : IsAffineOpen W')
    (hA : IsAmple (f ⁻¹ᵁ U).toScheme (DCAG.AmpleLocallyClosed.pullbackModule (f ⁻¹ᵁ U).ι L)) :
    IsAmple (pullback.snd f g ⁻¹ᵁ W').toScheme
      (DCAG.AmpleLocallyClosed.pullbackModule (pullback.snd f g ⁻¹ᵁ W').ι
        (DCAG.AmpleLocallyClosed.pullbackModule (pullback.fst f g) L)) := by
  have := isAffineHom_fst_chart f g hle hU hW'
  exact DCAG.RelativeAmpleAffineBase.isAmple_of_isAmple_modulePullback (chartIso f g hle).hom _
    ((DCAG.RelativeVeryAmple.isAmple_congr _ _ (chartModuleIso f g L hle)).mp
      (DCAG.AmplePullback.isAmple_modulePullback_of_isAffineHom _ _ hA))

end Local

/-! ### Relative ampleness -/

section BaseChange

variable {X S S' : Scheme.{u}} (f : X ⟶ S) (g : S' ⟶ S) (L : X.Modules)
  [IsInvertibleModule X L]

/-- Let `ℒ` be ample relative to `f`. If `g` takes every affine open of `S'` into an affine open of
`S`, then the pullback of `ℒ` to `X ×_S S'` is ample relative to `S'`. -/
theorem isRelativelyAmple_modulePullback_of_forall_exists_affine
    (hga : ∀ V' : S'.Opens, IsAffineOpen V' → ∃ U : S.Opens, IsAffineOpen U ∧ V' ≤ g ⁻¹ᵁ U)
    (hL : DCAG.RelativeAmple.IsRelativelyAmple f L) :
    DCAG.RelativeAmple.IsRelativelyAmple (pullback.snd f g)
      (DCAG.AmpleLocallyClosed.pullbackModule (pullback.fst f g) L) := by
  have := hL.quasiCompact
  refine ⟨inferInstance, fun V' hV' ↦ ?_⟩
  obtain ⟨U, hU, hV'U⟩ := hga V' hV'
  exact isAmple_modulePullback_preimage_snd f g L hV'U hU hV' (hL.2 U hU)

/-- Let `S` be affine and `ℒ` ample relative to `f`. The pullback of `ℒ` to `X ×_S S'` is ample
relative to `S'`. -/
theorem isRelativelyAmple_modulePullback_of_isAffine [IsAffine S]
    (hL : DCAG.RelativeAmple.IsRelativelyAmple f L) :
    DCAG.RelativeAmple.IsRelativelyAmple (pullback.snd f g)
      (DCAG.AmpleLocallyClosed.pullbackModule (pullback.fst f g) L) :=
  isRelativelyAmple_modulePullback_of_forall_exists_affine f g L
    (fun _ _ ↦ ⟨⊤, isAffineOpen_top S, le_top⟩) hL

end BaseChange

end DCAG.RelativeAmpleBaseChange
