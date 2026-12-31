/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ClosedPushforward/ChartUnit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.EffectiveEpimorphic
public import SchemeTheory.ConstructionsOfSchemes.ClosedPushforward.RestrictUnit
public import SchemeTheory.Descent.EffectiveEpi.QuasicoherentSections

/-!
# Restriction of sections to a subscheme on a chart

Let `i : Z ⟶ X` be a morphism and `c : Y ⟶ X` an open immersion. For sections of a module `M` over
opens in the range of `c`, the unit `M ⟶ i_* i^* M` is the unit for the base change `Z ×_X Y ⟶ Y` of
`i`. Hence a section vanishes on `Z` if and only if its restriction to `Y` vanishes on `Z ×_X Y`.

## Main definitions

* `DCAG.AlgebraicGeometry.ChartUnit.chartRestrictIso`: pullback along `i` commutes with restriction
  to the chart.

## Main results

* `DCAG.AlgebraicGeometry.ChartUnit.unit_chartRestrictIso`
* `DCAG.AlgebraicGeometry.ChartUnit.app_unit_eq_zero_iff`
* `DCAG.AlgebraicGeometry.ChartUnit.pullbackGlobalSections_restrict_eq_zero_iff`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.ChartUnit

variable {X Y Z : Scheme.{u}} (i : Z ⟶ X) (c : Y ⟶ X) [IsOpenImmersion c]

/-! ### The two adjunctions -/

/-- Pullback along `i` followed by restriction to `Z ×_X Y` is left adjoint to the direct image
along `Z ×_X Y ⟶ X`. -/
def pullbackChartAdjunction :
    Scheme.Modules.pullback i ⋙ Scheme.Modules.restrictFunctor (pullback.fst i c) ⊣
      Scheme.Modules.pushforward (pullback.fst i c ≫ i) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction i).comp
      (Scheme.Modules.restrictAdjunction (pullback.fst i c))).ofNatIsoRight
    (Scheme.Modules.pushforwardComp (pullback.fst i c) i)

/-- Restriction to `Y` followed by pullback to `Z ×_X Y` is left adjoint to the direct image along
`Z ×_X Y ⟶ X`. -/
def chartPullbackAdjunction :
    Scheme.Modules.restrictFunctor c ⋙ Scheme.Modules.pullback (pullback.snd i c) ⊣
      Scheme.Modules.pushforward (pullback.snd i c ≫ c) :=
  ((Scheme.Modules.restrictAdjunction c).comp
      (Scheme.Modules.pullbackPushforwardAdjunction (pullback.snd i c))).ofNatIsoRight
    (Scheme.Modules.pushforwardComp (pullback.snd i c) c)

/-- The restriction to `Z ×_X Y` of the pullback along `i` is the pullback of the restriction to
`Y`. -/
def chartRestrictIso :
    Scheme.Modules.pullback i ⋙ Scheme.Modules.restrictFunctor (pullback.fst i c) ≅
      Scheme.Modules.restrictFunctor c ⋙ Scheme.Modules.pullback (pullback.snd i c) :=
  (pullbackChartAdjunction i c).leftAdjointUniq
    ((chartPullbackAdjunction i c).ofNatIsoRight
      (Scheme.Modules.pushforwardCongr (pullback.condition (f := i) (g := c)).symm))

/-- The isomorphism `chartRestrictIso i c` is compatible with the units of the two adjunctions. -/
theorem unit_chartRestrictIso (M : X.Modules) :
    (pullbackChartAdjunction i c).unit.app M ≫
        (Scheme.Modules.pushforward (pullback.fst i c ≫ i)).map
          ((chartRestrictIso i c).hom.app M) =
      ((chartPullbackAdjunction i c).ofNatIsoRight
        (Scheme.Modules.pushforwardCongr
          (pullback.condition (f := i) (g := c)).symm)).unit.app M :=
  Adjunction.unit_leftAdjointUniq_hom_app _ _ M

/-! ### The two units on sections -/

/-- The unit of `pullbackChartAdjunction i c` on sections. -/
theorem pullbackChartAdjunction_unit_app_app (M : X.Modules) (W : X.Opens) :
    ((pullbackChartAdjunction i c).unit.app M).app W =
      ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M).app W ≫
        ((Scheme.Modules.restrictAdjunction (pullback.fst i c)).unit.app
          ((Scheme.Modules.pullback i).obj M)).app (i ⁻¹ᵁ W) ≫
        ((Scheme.Modules.pushforwardComp (pullback.fst i c) i).hom.app
          ((Scheme.Modules.restrictFunctor (pullback.fst i c)).obj
            ((Scheme.Modules.pullback i).obj M))).app W := by
  rw [pullbackChartAdjunction, Adjunction.ofNatIsoRight_unit]
  simp only [Adjunction.comp_unit_app, NatTrans.comp_app, Functor.whiskerLeft_app,
    Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app, Functor.comp_obj,
    Category.assoc]
  rfl

/-- The unit of `chartPullbackAdjunction i c` on sections. -/
theorem chartPullbackAdjunction_unit_app_app (M : X.Modules) (W : X.Opens) :
    (((chartPullbackAdjunction i c).ofNatIsoRight
        (Scheme.Modules.pushforwardCongr
          (pullback.condition (f := i) (g := c)).symm)).unit.app M).app W =
      ((Scheme.Modules.restrictAdjunction c).unit.app M).app W ≫
        ((Scheme.Modules.pullbackPushforwardAdjunction (pullback.snd i c)).unit.app
          ((Scheme.Modules.restrictFunctor c).obj M)).app (c ⁻¹ᵁ W) ≫
        ((Scheme.Modules.pushforwardCongr
            (pullback.condition (f := i) (g := c)).symm).hom.app
          ((Scheme.Modules.pullback (pullback.snd i c)).obj
            ((Scheme.Modules.restrictFunctor c).obj M))).app W := by
  rw [chartPullbackAdjunction, Adjunction.ofNatIsoRight_unit, Adjunction.ofNatIsoRight_unit]
  simp [Adjunction.comp_unit_app]

/-! ### The comparison on sections -/

/-- The unit of `pullbackChartAdjunction i c` and `M ⟶ i_* i^* M` have the same kernel on sections
over an open in the range of `c`. -/
theorem app_pullbackChartAdjunction_unit_eq_zero_iff (M : X.Modules) {W : X.Opens}
    (hW : W ≤ c.opensRange) (a : Γ(M, W)) :
    ((pullbackChartAdjunction i c).unit.app M).app W a = 0 ↔
      ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M).app W a = 0 := by
  have hη : IsIso (((Scheme.Modules.restrictAdjunction (pullback.fst i c)).unit.app
      ((Scheme.Modules.pullback i).obj M)).app (i ⁻¹ᵁ W)) :=
    RestrictUnit.isIso_restrictAdjunction_unit_app_app (pullback.fst i c) _
      (by rw [Scheme.Hom.opensRange_pullbackFst]; exact fun x hx ↦ hW hx)
  have hpc : IsIso (((Scheme.Modules.pushforwardComp (pullback.fst i c) i).hom.app
      ((Scheme.Modules.restrictFunctor (pullback.fst i c)).obj
        ((Scheme.Modules.pullback i).obj M))).app W) :=
    RestrictUnit.isIso_iso_hom_app
      ((Scheme.Modules.pushforwardComp (pullback.fst i c) i).app _) W
  have hc := ((ConcreteCategory.congr_hom
      (pullbackChartAdjunction_unit_app_app i c M W) a).trans
    (ConcreteCategory.comp_apply _ _ a)).trans (ConcreteCategory.comp_apply _ _ _)
  rw [hc]
  exact (RestrictUnit.apply_eq_zero_iff_of_isIso _ hpc _).trans
    (RestrictUnit.apply_eq_zero_iff_of_isIso _ hη _)

/-- The unit of `chartPullbackAdjunction i c` vanishes on a section if and only if the restriction
of the section to `Y` vanishes on `Z ×_X Y`. -/
theorem app_chartPullbackAdjunction_unit_eq_zero_iff (M : X.Modules) (W : X.Opens)
    (a : Γ(M, W)) :
    (((chartPullbackAdjunction i c).ofNatIsoRight
        (Scheme.Modules.pushforwardCongr
          (pullback.condition (f := i) (g := c)).symm)).unit.app M).app W a = 0 ↔
      ((Scheme.Modules.pullbackPushforwardAdjunction (pullback.snd i c)).unit.app
          ((Scheme.Modules.restrictFunctor c).obj M)).app (c ⁻¹ᵁ W)
        (((Scheme.Modules.restrictAdjunction c).unit.app M).app W a) = 0 := by
  have hτ : IsIso (((Scheme.Modules.pushforwardCongr
      (pullback.condition (f := i) (g := c)).symm).hom.app
      ((Scheme.Modules.pullback (pullback.snd i c)).obj
        ((Scheme.Modules.restrictFunctor c).obj M))).app W) :=
    RestrictUnit.isIso_iso_hom_app
      ((Scheme.Modules.pushforwardCongr
        (pullback.condition (f := i) (g := c)).symm).app _) W
  have hc := ((ConcreteCategory.congr_hom
      (chartPullbackAdjunction_unit_app_app i c M W) a).trans
    (ConcreteCategory.comp_apply _ _ a)).trans (ConcreteCategory.comp_apply _ _ _)
  rw [hc]
  exact RestrictUnit.apply_eq_zero_iff_of_isIso _ hτ _

/-- Composition with `chartRestrictIso i c` does not change the kernel on sections. -/
theorem app_comp_chartRestrictIso_eq_zero_iff (M : X.Modules) (W : X.Opens) (a : Γ(M, W)) :
    ((pullbackChartAdjunction i c).unit.app M ≫
          (Scheme.Modules.pushforward (pullback.fst i c ≫ i)).map
            ((chartRestrictIso i c).hom.app M)).app W a = 0 ↔
      ((pullbackChartAdjunction i c).unit.app M).app W a = 0 := by
  have hθ : IsIso (((Scheme.Modules.pushforward (pullback.fst i c ≫ i)).map
      ((chartRestrictIso i c).hom.app M)).app W) :=
    RestrictUnit.isIso_iso_hom_app
      ((Scheme.Modules.pushforward (pullback.fst i c ≫ i)).mapIso
        ((chartRestrictIso i c).app M)) W
  have hc := (ConcreteCategory.congr_hom (Scheme.Modules.Hom.comp_app
      ((pullbackChartAdjunction i c).unit.app M)
      ((Scheme.Modules.pushforward (pullback.fst i c ≫ i)).map
        ((chartRestrictIso i c).hom.app M)) (U := W)) a).trans
    (ConcreteCategory.comp_apply _ _ a)
  rw [hc]
  exact RestrictUnit.apply_eq_zero_iff_of_isIso _ hθ _

/-- A section of `M` over an open in the range of `c` vanishes on `Z` if and only if its restriction
to `Y` vanishes on `Z ×_X Y`. -/
theorem app_unit_eq_zero_iff (M : X.Modules) {W : X.Opens} (hW : W ≤ c.opensRange)
    (a : Γ(M, W)) :
    ((Scheme.Modules.pullbackPushforwardAdjunction (pullback.snd i c)).unit.app
          ((Scheme.Modules.restrictFunctor c).obj M)).app (c ⁻¹ᵁ W)
        (((Scheme.Modules.restrictAdjunction c).unit.app M).app W a) = 0 ↔
      ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M).app W a = 0 := by
  rw [← app_chartPullbackAdjunction_unit_eq_zero_iff i c M W a,
    ← unit_chartRestrictIso i c M, app_comp_chartRestrictIso_eq_zero_iff i c M W a,
    app_pullbackChartAdjunction_unit_eq_zero_iff i c M hW a]

/-! ### Global sections on the chart -/

/-- The pullback of a global section is zero if and only if its image under the unit of the
adjunction is zero. -/
theorem pullbackGlobalSections_eq_zero_iff {P T : Scheme.{u}} (p : P ⟶ T) (F : T.Modules)
    (s : Γ(F, ⊤)) :
    pullbackGlobalSections p F s = 0 ↔
      ((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app F).app ⊤ s = 0 := by
  have e : (⊤ : P.Opens) = p ⁻¹ᵁ ⊤ := by simp
  have hdef : pullbackGlobalSections p F =
      ((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app F).app ⊤ ≫
        ((Scheme.Modules.pullback p).obj F).presheaf.map (eqToHom e).op := rfl
  have hiso : IsIso (((Scheme.Modules.pullback p).obj F).presheaf.map (eqToHom e).op) :=
    RestrictUnit.isIso_presheaf_map_of_eq _ _ (congrArg op e.symm)
  rw [(ConcreteCategory.congr_hom hdef s).trans (ConcreteCategory.comp_apply _ _ s)]
  exact RestrictUnit.apply_eq_zero_iff_of_isIso _ hiso _

/-- The statement on the kernel of the unit over `⊤`, in terms of the open `c ⁻¹ᵁ (c ''ᵁ ⊤)`. -/
private theorem app_unit_top_eq_zero_iff (M : X.Modules)
    (hle : c ⁻¹ᵁ (c ''ᵁ (⊤ : Y.Opens)) ≤ ⊤) (a : Γ(M, c ''ᵁ ⊤)) :
    ((Scheme.Modules.pullbackPushforwardAdjunction (pullback.snd i c)).unit.app
          (Scheme.Modules.restrict M c)).app (c ⁻¹ᵁ (c ''ᵁ (⊤ : Y.Opens)))
        (((Scheme.Modules.restrictAdjunction c).unit.app M).app (c ''ᵁ (⊤ : Y.Opens)) a) = 0 ↔
      ((Scheme.Modules.pullbackPushforwardAdjunction (pullback.snd i c)).unit.app
          (Scheme.Modules.restrict M c)).app ⊤ a = 0 := by
  have hnat := ConcreteCategory.congr_hom
      (((Scheme.Modules.pullbackPushforwardAdjunction (pullback.snd i c)).unit.app
        (Scheme.Modules.restrict M c)).mapPresheaf.naturality (homOfLE hle).op) a
  have hstep := (ConcreteCategory.comp_apply _ _ a).symm.trans
    (hnat.trans (ConcreteCategory.comp_apply _ _ a))
  have hstep2 : ((Scheme.Modules.pullbackPushforwardAdjunction (pullback.snd i c)).unit.app
          (Scheme.Modules.restrict M c)).app (c ⁻¹ᵁ (c ''ᵁ (⊤ : Y.Opens)))
        (((Scheme.Modules.restrictAdjunction c).unit.app M).app (c ''ᵁ (⊤ : Y.Opens)) a) =
      ((Scheme.Modules.pullback (pullback.snd i c) ⋙
            Scheme.Modules.pushforward (pullback.snd i c)).obj
          (Scheme.Modules.restrict M c)).presheaf.map (homOfLE hle).op
        (((Scheme.Modules.pullbackPushforwardAdjunction (pullback.snd i c)).unit.app
          (Scheme.Modules.restrict M c)).app ⊤ a) := hstep
  rw [hstep2]
  exact RestrictUnit.apply_eq_zero_iff_of_isIso _
    (RestrictUnit.isIso_presheaf_map_of_eq _ _ (congrArg op (c.preimage_image_eq ⊤).symm)) _

/-- A section of `M` over the range of `c` pulls back to zero on `Z ×_X Y` if and only if it
vanishes on `Z`. -/
theorem pullbackGlobalSections_restrict_eq_zero_iff (M : X.Modules) (a : Γ(M, c ''ᵁ ⊤)) :
    pullbackGlobalSections (pullback.snd i c) (Scheme.Modules.restrict M c) a = 0 ↔
      ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M).app (c ''ᵁ ⊤) a = 0 := by
  have hW : c ''ᵁ (⊤ : Y.Opens) ≤ c.opensRange := by
    rw [Scheme.Hom.image_top_eq_opensRange]
  exact (pullbackGlobalSections_eq_zero_iff (pullback.snd i c)
      (Scheme.Modules.restrict M c) a).trans
    ((app_unit_top_eq_zero_iff i c M le_top a).symm.trans (app_unit_eq_zero_iff i c M hW a))

end DCAG.AlgebraicGeometry.ChartUnit

end
