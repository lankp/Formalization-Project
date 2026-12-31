/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ProperHigherDirectImageCoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoproductSheaf
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.PresentationSizeBounds
public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.GenericRationalFunctions
public import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Spaces.Chow.IntegralClosedImage
public import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Spaces.Chow.ProperPullbackSquare
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentChartSectionsFinite
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentNoetherian
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentSubmoduleColimitNoetherian
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.HigherDirectImageQuasicoherent
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ModuleFlatBaseChangeQuasicoherent
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ProperModuleCohomologyFinite
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.DominantGenericPoint
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FieldFibreFiniteDecent
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.RepresentedPoints
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.ModulesOnSpaces
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Thickening
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatOpenOnPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleCover
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalkExactness
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Presentation.Points
public import Preliminaries.CommutativeAlgebra.Localization.LocalizedModuleTwoStep
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.Algebraization
public import SchemeTheory.MoreOnMorphisms.Topologies.Etale.FiniteFreeDominationAffine
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Coherence of the higher direct images along a proper morphism

Let `f : X ⟶ Y` be a proper morphism of algebraic spaces with `Y` locally Noetherian. For a coherent
module `F` on `X`, the modules `R^i f_* F` are coherent.

## Main results

* `AlgebraicGeometry.Space.isCoherent_higherDirectImage_of_isProper`: the higher direct images of a
  coherent module along a proper morphism are coherent.

## References

* [Stacks Project, Tag 08AR](https://stacks.math.columbia.edu/tag/08AR)
* [Stacks Project, Tag 0720](https://stacks.math.columbia.edu/tag/0720)
* [Stacks Project, Tag 07UB](https://stacks.math.columbia.edu/tag/07UB)
* [Stacks Project, Tag 03LX](https://stacks.math.columbia.edu/tag/03LX)
* [Stacks Project, Tag 08EX](https://stacks.math.columbia.edu/tag/08EX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

attribute [local instance 5000] SheafOfModules.instAbelian

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

attribute [local instance 5000] enoughInjectives_modules

/-- Let `f : X ⟶ Y` be proper with `Y` locally Noetherian, and `V` an étale chart of `Y`. The
restriction of a coherent module on `X` to `X ×_Y V` is coherent. -/
theorem isCoherent_chartBaseChangeModulePullback {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hf : IsProper B S hS f.hom)
    (hY : HasEtaleLocalProperty B S hS Y.1 (fun V : Scheme.{u} ↦ IsLocallyNoetherian V))
    (V : SmallEtale B S hS Y.1) (F : Modules.{u, u} B S hS X.1 X.2)
    (hF : IsCoherent B S hS X.1 X.2 F) :
    IsCoherent B S hS _ _ ((chartBaseChangeModulePullback B S hS f V).obj F) := by
  have : IsLocallyNoetherian
      ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS Y.1).obj V)) :=
    isLocallyNoetherian_chart B S hS hY V
  have hf' : IsProper B S hS (chartBaseChangeProjection B S hS f V).hom :=
    isProper_of_isPullback B S hS (chartBaseChangeSpace B S hS f V).2 X.2
      (isAlgebraicSpace_yoneda B S hS ((SmallEtale.toOver B S hS Y.1).obj V)) Y.2
      (isPullback_chartBaseChangeProjection B S hS f V).flip hf
  have : Fact (HasEtaleLocalProperty B S hS (chartBaseChangeSpace B S hS f V).1
      (fun T : Scheme.{u} ↦ IsLocallyNoetherian T)) :=
    ⟨isLocallyNoetherian_of_isLocallyOfFiniteType B S hS (chartBaseChangeSpace B S hS f V).2
      (isAlgebraicSpace_yoneda B S hS ((SmallEtale.toOver B S hS Y.1).obj V))
      (chartBaseChangeProjection B S hS f V).hom hf'.2.1.1
      (hasEtaleLocalProperty_of_representable B S hS _ _ _ (Iso.refl _) inferInstance)⟩
  exact isCoherent_of_iso B S hS _
    ((modulePullbackIsoEtaleModulePullback B S hS (chartBaseChangeInclusion B S hS f V)
      (isEtale_chartBaseChangeInclusion B S hS f V)).app F)
    (isCoherent_modulePullback B S hS (chartBaseChangeInclusion B S hS f V) F hF)

/-- Let `f : X ⟶ Y` be proper and `V` an affine étale chart of `Y`. If the restriction of a module
`F` to `X ×_Y V` is quasi-coherent and has finite cohomology along `X ×_Y V ⟶ V`, then the sections
of `R^i f_* F` over `V` form a finite module. -/
theorem moduleFinite_higherDirectImage_val_obj {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hf : IsProper B S hS f.hom) (V : SmallEtale B S hS Y.1) (hV : IsAffine (chartScheme V))
    (F : Modules.{u, u} B S hS X.1 X.2)
    [((chartBaseChangeModulePullback B S hS f V).obj F).IsQuasicoherentOnSite]
    (h : HasFiniteCohomologyOver B S hS ((SmallEtale.toOver B S hS Y.1).obj V)
      (chartBaseChangeProjection B S hS f V) ((chartBaseChangeModulePullback B S hS f V).obj F))
    (i : ℕ) :
    have := hasInjectiveResolutions_modules B S hS X.1 X.2
    Module.Finite (chartRing B S hS Y.1 Y.2 V)
      ((((modulePushforward B S hS f).rightDerived i).obj F).val.obj (op V)) := by
  have := hasInjectiveResolutions_modules B S hS X.1 X.2
  have := hasInjectiveResolutions_modules B S hS (chartBaseChangeSpace B S hS f V).1
    (chartBaseChangeSpace B S hS f V).2
  let T := ((SmallEtale.toOver B S hS Y.1).obj V)
  let Ts : AlgebraicSpaces B S hS := ⟨yoneda.obj T, isAlgebraicSpace_yoneda B S hS T⟩
  let g : chartBaseChangeSpace B S hS f V ⟶ Ts := chartBaseChangeProjection B S hS f V
  let E := SheafOfModules.evaluation (DCAG.SheafOfModules.Tensor.ringSheaf
    (smallEtaleRingedSite B S hS Ts.1 Ts.2).O) (op (idEtaleChart B S hS T))
  have hg : IsProper B S hS g.hom :=
    isProper_of_isPullback B S hS (chartBaseChangeSpace B S hS f V).2 X.2 Ts.2 Y.2
      (isPullback_chartBaseChangeProjection B S hS f V).flip hf
  have := modulePushforward_additive B S hS g
  have : E.Additive := ⟨fun {_ _ _ _} ↦ rfl⟩
  let e : ((modulePushforward B S hS g ⋙ E).rightDerived i).obj
      ((chartBaseChangeModulePullback B S hS f V).obj F) ≅
      E.obj ((etaleModulePullback B S hS (chartToSpace B S hS Y V)
        (isEtale_chartToSpace B S hS Y V)).obj
          (((modulePushforward B S hS f).rightDerived i).obj F)) :=
    evaluationRightDerivedIso B S hS (isTerminalIdEtaleChart B S hS T) g _
      (fun q n hn ↦ isZero_rightDerived_evaluation_of_isAffineChart B S hS _ _ _
        (isQuasicoherentOnSite_rightDerived_modulePushforward' B S hS g hg.2.1.2
          (isQuasiSeparated_of_isSeparated B S hS hg.1) _ q) (idEtaleChart B S hS T) hV n hn) i ≪≫
      E.mapIso ((moduleHigherPushforwardEtaleBaseChangeIso B S hS
        (chartBaseChangeInclusion B S hS f V) g f (chartToSpace B S hS Y V)
        (isPullback_chartBaseChangeInclusion B S hS f V)
        (isEtale_chartToSpace B S hS Y V) i).app F)
  exact (Module.Finite.equiv_iff e.toLinearEquiv).1 (h i)

/-- Let `f : X ⟶ Y` be a proper morphism of algebraic spaces with `Y` locally Noetherian, and `F` a
coherent module on `X`. Then `R^i f_* F` is coherent for every `i`. -/
@[stacks 08AR, ega "III 3.2.1" "more general"]
theorem isCoherent_higherDirectImage_of_isProper {X Y : AlgebraicSpaces B S hS}
    (f : X ⟶ Y) (hf : IsProper B S hS f.hom)
    (hY : HasEtaleLocalProperty B S hS Y.1 (fun V : Scheme.{u} ↦ IsLocallyNoetherian V))
    (F : Modules.{u, u} B S hS X.1 X.2) (hF : IsCoherent B S hS X.1 X.2 F) (i : ℕ) :
    have := hasInjectiveResolutions_modules B S hS X.1 X.2
    IsCoherent B S hS Y.1 Y.2 (((modulePushforward B S hS f).rightDerived i).obj F) := by
  have := hasInjectiveResolutions_modules B S hS X.1 X.2
  have : F.IsQuasicoherentOnSite := hF.toIsQuasicoherentOnSite
  refine isCoherent_of_isQuasicoherentOnSite_of_forall_affine_moduleFinite B S hS Y.1 Y.2 hY _
    (isQuasicoherentOnSite_rightDerived_modulePushforward' B S hS f hf.2.1.2
      (isQuasiSeparated_of_isSeparated B S hS hf.1) F i) (fun V hV ↦ ?_)
  have : IsLocallyNoetherian
      ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS Y.1).obj V)) :=
    isLocallyNoetherian_chart B S hS hY V
  have hG := isCoherent_chartBaseChangeModulePullback B S hS f hf hY V F hF
  have := hG.toIsQuasicoherentOnSite
  exact moduleFinite_higherDirectImage_val_obj B S hS f hf V hV F
    (hasFiniteCohomologyOver_of_isProper B S hS ((SmallEtale.toOver B S hS Y.1).obj V) hV
      (chartBaseChangeProjection B S hS f V)
      (isProper_of_isPullback B S hS (chartBaseChangeSpace B S hS f V).2 X.2
        (isAlgebraicSpace_yoneda B S hS ((SmallEtale.toOver B S hS Y.1).obj V)) Y.2
        (isPullback_chartBaseChangeProjection B S hS f V).flip hf) _ hG) i

end AlgebraicGeometry.Space

end
