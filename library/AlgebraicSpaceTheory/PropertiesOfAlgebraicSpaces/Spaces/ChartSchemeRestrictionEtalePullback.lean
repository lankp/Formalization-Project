/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartSchemeRestrictionEtalePullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.MorphismsOfSchemes.ClosedImmersionFinitePresentation.Basic
public import SchemeTheory.Divisors.NormInvertible.Cocycle
public import SchemeTheory.Divisors.NormAmple.Nonvanishing
public import SchemeTheory.Divisors.FiniteTrivialize.TargetCover
public import Preliminaries.SheavesOfModules.PicardGroup.Descent
public import Preliminaries.SheavesOfModules.InvertiblePullbackFlat.SectionGenerator
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealOrderIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartOpenRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSchemeRestrictionBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackQuasicoherentFromChartDiagrams

/-!
# The restriction of a module to the scheme of a chart and étale pullback

The restriction of a module on an algebraic space `X` to the scheme of an étale chart `V` equals the
restriction of its pullback to the algebraic space `V` along the identity chart. So the restrictions
to the schemes of charts are compatible with base change.

## Main results

* `AlgebraicGeometry.Space.restrictToChartScheme_etaleModulePullback_idEtaleChart`: the equality of
  the two restrictions.
* `AlgebraicGeometry.Space.isQuasicoherentOnSite_etaleModulePullback_chartToSpace`: the pullback of
  a quasi-coherent module to a chart is quasi-coherent.
* `AlgebraicGeometry.Space.nonempty_restrictToChartScheme_chartBaseChange`: base change along a
  morphism of charts.

## References

* [Stacks Project, Tag 03GA](https://stacks.math.columbia.edu/tag/03GA)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03LW](https://stacks.math.columbia.edu/tag/03LW)
* [Stacks Project, Tag 060S](https://stacks.math.columbia.edu/tag/060S)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace

universe w m t v₁ v₂ v₃ u₁ u₂ u₃ u

namespace DCAG.SheafOfModules

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {E : Type u₃} [Category.{v₃} E]
    {K : GrothendieckTopology D} {L : GrothendieckTopology E}
    {G : D ⥤ E} [hcont : G.IsContinuous K L]
    {R : CategoryTheory.Sheaf L RingCat.{w}}
    {F : C ⥤ D} {RC : Cᵒᵖ ⥤ RingCat.{w}}

/-- The pushforward along `F` of the direct image along `G`, with sections lifted to a larger
universe, is the pushforward along `F ⋙ G`. -/
theorem pushforward_ulift_pushforward_id
    (ρ : RC ⟶ (F ⋙ G).op ⋙ R.obj) (N : _root_.SheafOfModules.{m} R) :
    (PresheafOfModules.pushforward (F := F) ρ).obj
        (_root_.SheafOfModules.uliftForPresentation.{u₂, v₂, w, m, t}
          ((_root_.SheafOfModules.pushforward.{m}
            (𝟙 ((G.sheafPushforwardContinuous RingCat.{w} K L).obj R))).obj N)).val
      = (PresheafOfModules.pushforward (F := F ⋙ G) ρ).obj
          (_root_.SheafOfModules.uliftForPresentation.{u₃, v₃, w, m, t} N).val := rfl

end DCAG.SheafOfModules

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The restriction of a module to the scheme of a chart `V` equals the restriction along the
identity chart of its pullback to `V`. -/
theorem restrictToChartScheme_etaleModulePullback_idEtaleChart
    (X : AlgebraicSpaces B S hS) (M : Modules.{u, m} B S hS X.1 X.2)
    (V : SmallEtale B S hS X.1) :
    restrictToChartScheme B S hS (chartSpace B S hS X V).1 (chartSpace B S hS X V).2
        ((etaleModulePullback B S hS (chartToSpace B S hS X V)
          (isEtale_chartToSpace B S hS X V)).obj M)
        (idEtaleChart B S hS (chartFppfObject B S hS X V))
      = restrictToChartScheme B S hS X.1 X.2 M V := by
  have key :
      (PresheafOfModules.pushforward (chartSchemeRestrictionRingHom B S hS
            (chartSpace B S hS X V).1
            (idEtaleChart B S hS (chartFppfObject B S hS X V)))).obj
          (_root_.SheafOfModules.uliftForPresentation
            ((etaleModulePullback B S hS (chartToSpace B S hS X V)
              (isEtale_chartToSpace B S hS X V)).obj M)).val
        = (PresheafOfModules.pushforward (chartSchemeRestrictionRingHom B S hS X.1 V)).obj
            (_root_.SheafOfModules.uliftForPresentation M).val :=
    DCAG.SheafOfModules.pushforward_ulift_pushforward_id
      (F := openChartFunctor B S hS (chartSpace B S hS X V).1
        (idEtaleChart B S hS (chartFppfObject B S hS X V)))
      (G := smallEtalePostcomp B S hS (chartToSpace B S hS X V)
        (isEtale_chartToSpace B S hS X V))
      (K := (smallEtaleRingedSite B S hS (chartSpace B S hS X V).1
        (chartSpace B S hS X V).2).J)
      (L := (smallEtaleRingedSite B S hS X.1 X.2).J)
      (R := (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O))
      (hcont := smallEtaleRingedSite_isContinuous_smallEtalePostcomp B S hS
        (chartToSpace B S hS X V) (isEtale_chartToSpace B S hS X V))
      (chartSchemeRestrictionRingHom B S hS X.1 V) M
  let : HasSheafify (Opens.grothendieckTopology (chartScheme V)) AddCommGrpCat.{max u m} :=
    hasSheafifyEssentiallySmallSite _ _
  let : (Opens.grothendieckTopology (chartScheme V)).WEqualsLocallyBijective
      AddCommGrpCat.{max u m} :=
    GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall _
  exact congrArg
    (PresheafOfModules.sheafification (𝟙 (chartScheme V).ringCatSheaf.obj)).obj key

/-- The pullback of a quasi-coherent module to an étale chart is quasi-coherent. -/
theorem isQuasicoherentOnSite_etaleModulePullback_chartToSpace
    (X : AlgebraicSpaces B S hS) (M : Modules.{u, u} B S hS X.1 X.2)
    (hM : M.IsQuasicoherentOnSite) (V : SmallEtale B S hS X.1) :
    ((etaleModulePullback B S hS (chartToSpace B S hS X V)
      (isEtale_chartToSpace B S hS X V)).obj M).IsQuasicoherentOnSite :=
  SheafOfModules.IsQuasicoherentOnSite.of_iso
    ((modulePullbackIsoEtaleModulePullback B S hS (chartToSpace B S hS X V)
      (isEtale_chartToSpace B S hS X V)).app M)
    (isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite B S hS
      (chartToSpace B S hS X V) M hM)

/-- For a morphism of charts `V' ⟶ V`, the pullback to `V'` of the pullback of `M` to `V` is the
pullback of `M` to `V'`. -/
def modulePullbackChartMapEtaleModulePullbackIso
    (X : AlgebraicSpaces B S hS) (M : Modules.{u, u} B S hS X.1 X.2)
    {V' V : SmallEtale B S hS X.1} (g : V' ⟶ V) :
    (modulePullback B S hS (chartMap B S hS X g)).obj
        ((etaleModulePullback B S hS (chartToSpace B S hS X V)
          (isEtale_chartToSpace B S hS X V)).obj M) ≅
      (etaleModulePullback B S hS (chartToSpace B S hS X V')
        (isEtale_chartToSpace B S hS X V')).obj M :=
  (modulePullback B S hS (chartMap B S hS X g)).mapIso
      ((modulePullbackIsoEtaleModulePullback B S hS (chartToSpace B S hS X V)
        (isEtale_chartToSpace B S hS X V)).app M).symm ≪≫
    (modulePullbackCompIso B S hS (chartMap B S hS X g)
      (chartToSpace B S hS X V)).app M ≪≫
    eqToIso (congrArg (fun k ↦ (modulePullback B S hS k).obj M)
      (chartMap_comp_chartToSpace B S hS X g)) ≪≫
    (modulePullbackIsoEtaleModulePullback B S hS (chartToSpace B S hS X V')
      (isEtale_chartToSpace B S hS X V')).app M

/-- An isomorphism of the pullback of `G|_V` along a morphism `U ⟶ V` of charts with `N|_U` gives
one of the restrictions to the schemes of the charts. -/
private theorem nonempty_restrictToChartScheme_of_iso_etaleModulePullback
    {X Y : AlgebraicSpaces B S hS} (G : Modules.{u, u} B S hS Y.1 Y.2)
    (hG : G.IsQuasicoherentOnSite) (U : SmallEtale B S hS X.1) (V : SmallEtale B S hS Y.1)
    (ψ : (chartFppfObject B S hS X U) ⟶ (chartFppfObject B S hS Y V))
    (N : Modules.{u, u} B S hS X.1 X.2)
    (e : (modulePullback B S hS (representedSpaceMap B S hS ψ)).obj
        ((etaleModulePullback B S hS (chartToSpace B S hS Y V)
          (isEtale_chartToSpace B S hS Y V)).obj G) ≅
      (etaleModulePullback B S hS (chartToSpace B S hS X U)
        (isEtale_chartToSpace B S hS X U)).obj N) :
    Nonempty (restrictToChartScheme B S hS X.1 X.2 N U ≅
      (Scheme.Modules.pullback ((BigFppfOver.toScheme B S hS).map ψ)).obj
        (restrictToChartScheme B S hS Y.1 Y.2 G V)) := by
  obtain ⟨e'⟩ := nonempty_restrictToChartScheme_baseChange_of_isQuasicoherent ψ
    ((etaleModulePullback B S hS (chartToSpace B S hS Y V)
      (isEtale_chartToSpace B S hS Y V)).obj G)
    (isQuasicoherentOnSite_etaleModulePullback_chartToSpace B S hS Y G hG V)
  rw [← restrictToChartScheme_etaleModulePullback_idEtaleChart B S hS Y G V,
    ← restrictToChartScheme_etaleModulePullback_idEtaleChart B S hS X N U]
  exact ⟨((restrictToChartSchemeFunctor B S hS (chartSpace B S hS X U).1
      (chartSpace B S hS X U).2
      (idEtaleChart B S hS (chartFppfObject B S hS X U))).mapIso e).symm ≪≫ e'⟩

/-- For a quasi-coherent module `M` and a morphism `V' ⟶ V` of étale charts, the pullback of the
restriction of `M` to the scheme of `V` is the restriction to the scheme of `V'`. -/
theorem nonempty_restrictToChartScheme_chartBaseChange
    (X : AlgebraicSpaces B S hS) (M : Modules.{u, u} B S hS X.1 X.2)
    (hM : M.IsQuasicoherentOnSite) {V' V : SmallEtale B S hS X.1} (g : V' ⟶ V) :
    Nonempty ((Scheme.Modules.pullback (chartSchemeMap g)).obj
        (restrictToChartScheme B S hS X.1 X.2 M V) ≅
      restrictToChartScheme B S hS X.1 X.2 M V') := by
  obtain ⟨e⟩ := nonempty_restrictToChartScheme_of_iso_etaleModulePullback B S hS M hM V' V
    ((SmallEtale.toOver B S hS X.1).map g) M
    (modulePullbackChartMapEtaleModulePullbackIso B S hS X M g)
  exact ⟨e.symm⟩

end AlgebraicGeometry.Space
