/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/HigherPushforwardQuasicoherentReduction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Descent.AffineHomFpqcLocal
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteTypeQuasicoherentSubobjects
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasicoherentPushforwardReduction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleHigherPushforwardEtaleBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDerivedCategory
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDerivedEtaleLocal

/-!
# Reduction of the quasi-coherence of higher direct images to an affine base

Let `f : X ⟶ Y` be a quasi-compact and quasi-separated morphism of algebraic spaces, and let `F` be
a quasi-coherent module on `X`. If the higher direct images of `F` along the base changes of `f` to
all affine étale charts of `Y` are quasi-coherent, then so are the higher direct images of `F` along
`f`.

## References

* [Stacks Project, Tag 0720](https://stacks.math.columbia.edu/tag/0720)
* [Stacks Project, Tag 03M9](https://stacks.math.columbia.edu/tag/03M9)
* [Stacks Project, Tag 03M0](https://stacks.math.columbia.edu/tag/03M0)
* [Stacks Project, Tag 03LX](https://stacks.math.columbia.edu/tag/03LX)
* [Stacks Project, Tag 071Z](https://stacks.math.columbia.edu/tag/071Z)
* [Stacks Project, Tag 03F3](https://stacks.math.columbia.edu/tag/03F3)
* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
* [Stacks Project, Tag 03HF](https://stacks.math.columbia.edu/tag/03HF)
* [Stacks Project, Tag 03KL](https://stacks.math.columbia.edu/tag/03KL)
* [Stacks Project, Tag 03H6](https://stacks.math.columbia.edu/tag/03H6)
* [Stacks Project, Tag 03M8](https://stacks.math.columbia.edu/tag/03M8)
* [Stacks Project, Tag 071N](https://stacks.math.columbia.edu/tag/071N)
* [Stacks Project, Tag 03M1](https://stacks.math.columbia.edu/tag/03M1)
* [Stacks Project, Tag 03LC](https://stacks.math.columbia.edu/tag/03LC)
* [Stacks Project, Tag 01LC](https://stacks.math.columbia.edu/tag/01LC)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 0734](https://stacks.math.columbia.edu/tag/0734)
* [Stacks Project, Tag 04CF](https://stacks.math.columbia.edu/tag/04CF)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

attribute [local instance 5000] SheafOfModules.instAbelian

attribute [local instance 5000] CategoryTheory.IsGrothendieckAbelian.enoughInjectives

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

variable {X Y : AlgebraicSpaces B S hS}

/-! ### Base change to an étale chart -/

/-- The algebraic space `V ×_Y X`, where `V` is an étale chart of `Y`. -/
noncomputable abbrev chartBaseChangeSpace (f : X ⟶ Y) (V : SmallEtale B S hS Y.1) :
    AlgebraicSpaces B S hS :=
  (SpacesEtale.toSpaces B S hS X).obj (chartBaseChange B S hS f V)

/-- The projection `V ×_Y X ⟶ X`, where `V` is an étale chart of `Y`. -/
noncomputable abbrev chartBaseChangeInclusion (f : X ⟶ Y) (V : SmallEtale B S hS Y.1) :
    chartBaseChangeSpace B S hS f V ⟶ X :=
  (chartBaseChange B S hS f V).1.hom

/-- The square of `V ×_Y X` over `f : X ⟶ Y` and an étale chart `V` is cartesian in the category of
algebraic spaces. -/
theorem isPullback_chartBaseChangeInclusion (f : X ⟶ Y) (V : SmallEtale B S hS Y.1) :
    IsPullback (chartBaseChangeInclusion B S hS f V) (chartBaseChangeProjection B S hS f V) f
      (chartToSpace B S hS Y V) :=
  ((spacesBaseChange B S hS f).isPullback ((comparisonFunctor B S hS Y).obj V)).flip

/-- The projection `V ×_Y X ⟶ X` is étale for an étale chart `V` of `Y`. -/
theorem isEtale_chartBaseChangeInclusion (f : X ⟶ Y) (V : SmallEtale B S hS Y.1) :
    IsEtale B S hS (chartBaseChangeInclusion B S hS f V).hom :=
  isEtale_of_isPullback B S hS _ _ _ _
    (isPullback_chartBaseChangeInclusion B S hS f V).flip (isEtale_chartToSpace B S hS Y V)

/-- The restriction of modules from `X` to `V ×_Y X`, where `V` is an étale chart of `Y`. -/
noncomputable abbrev chartBaseChangeModulePullback (f : X ⟶ Y) (V : SmallEtale B S hS Y.1) :
    Modules.{u, u} B S hS X.1 X.2 ⥤
      Modules.{u, u} B S hS (chartBaseChangeSpace B S hS f V).1
        (chartBaseChangeSpace B S hS f V).2 :=
  etaleModulePullback B S hS (chartBaseChangeInclusion B S hS f V)
    (isEtale_chartBaseChangeInclusion B S hS f V)

/-! ### Direct images -/

/-- Let `f : X ⟶ Y` be a morphism of algebraic spaces and `F` a module on `X`. Then `f_*F` is
quasi-coherent if and only if, for every affine étale chart `V` of `Y`, the direct image of `F|_{V
×_Y X}` along `V ×_Y X ⟶ V` is quasi-coherent. -/
theorem isQuasicoherentOnSite_modulePushforward_iff_forall_affine_chart (f : X ⟶ Y)
    (F : Modules.{u, u} B S hS X.1 X.2) :
    ((modulePushforward B S hS f).obj F).IsQuasicoherentOnSite ↔
      ∀ V : SmallEtale B S hS Y.1,
        IsAffine ((BigFppfOver.toScheme B S hS).obj
          ((SmallEtale.toOver B S hS Y.1).obj V)) →
        ((modulePushforward B S hS (chartBaseChangeProjection B S hS f V)).obj
          ((chartBaseChangeModulePullback B S hS f V).obj F)).IsQuasicoherentOnSite := by
  have e (V : SmallEtale B S hS Y.1) :=
    (modulePushforwardEtaleBaseChangeIso B S hS (chartBaseChangeInclusion B S hS f V)
      (chartBaseChangeProjection B S hS f V) f (chartToSpace B S hS Y V)
      (isPullback_chartBaseChangeInclusion B S hS f V) (isEtale_chartToSpace B S hS Y V)).app F
  refine ⟨fun h V _ ↦ ?_, fun h ↦ ?_⟩
  · exact SheafOfModules.IsQuasicoherentOnSite.of_iso (e V).symm
      (isQuasicoherentOnSite_etaleModulePullback B S hS (chartToSpace B S hS Y V)
        (isEtale_chartToSpace B S hS Y V) _ h)
  · exact isQuasicoherentOnSite_of_forall_affine_chart B S hS _ fun V hV ↦
      SheafOfModules.IsQuasicoherentOnSite.of_iso (e V) (h V hV)

/-- Let `f : X ⟶ Y` be quasi-compact and quasi-separated, and let `F` be a quasi-coherent module on
`X`. Then `f_*F` is quasi-coherent if the same holds for the base change of `f` to every affine
étale chart of `Y`. -/
theorem pushforward_isQuasicoherentOnSite_of_forall_affine_chart (f : X ⟶ Y)
    (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom)
    (F : Modules.{u, u} B S hS X.1 X.2) [F.IsQuasicoherentOnSite]
    (haffine : ∀ V : SmallEtale B S hS Y.1,
      IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS Y.1).obj V)) →
      IsQuasiCompact B S hS (chartBaseChangeProjection B S hS f V).hom →
      IsQuasiSeparated B S hS (chartBaseChangeProjection B S hS f V).hom →
      IsQuasiCompactSpace B S hS (chartBaseChangeSpace B S hS f V).1 →
      ((modulePushforward B S hS (chartBaseChangeProjection B S hS f V)).obj
        ((chartBaseChangeModulePullback B S hS f V).obj F)).IsQuasicoherentOnSite) :
    ((modulePushforward B S hS f).obj F).IsQuasicoherentOnSite :=
  (isQuasicoherentOnSite_modulePushforward_iff_forall_affine_chart B S hS f F).2 fun V hV ↦
    haffine V hV (isQuasiCompact_chartBaseChangeProjection B S hS f V hfqc)
      (isQuasiSeparated_chartBaseChangeProjection B S hS f V hfqs)
      (isQuasiCompactSpace_chartBaseChange B S hS f V hV hfqc)

/-! ### Higher direct images -/

/-- Let `f : X ⟶ Y` be quasi-compact and quasi-separated, and let `F` be a quasi-coherent module on
`X`. Then `R^n f_*F` is quasi-coherent if the same holds for the base change of `f` to every affine
étale chart of `Y`. -/
theorem isQuasicoherentOnSite_rightDerived_of_forall_affine_chart (f : X ⟶ Y)
    (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom)
    (F : Modules.{u, u} B S hS X.1 X.2) [F.IsQuasicoherentOnSite] (n : ℕ)
    (haffine : ∀ V : SmallEtale B S hS Y.1,
      IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS Y.1).obj V)) →
      IsQuasiCompact B S hS (chartBaseChangeProjection B S hS f V).hom →
      IsQuasiSeparated B S hS (chartBaseChangeProjection B S hS f V).hom →
      IsQuasiCompactSpace B S hS (chartBaseChangeSpace B S hS f V).1 →
      have := hasInjectiveResolutions_modules B S hS (chartBaseChangeSpace B S hS f V).1
        (chartBaseChangeSpace B S hS f V).2
      (((modulePushforward B S hS (chartBaseChangeProjection B S hS f V)).rightDerived n).obj
        ((chartBaseChangeModulePullback B S hS f V).obj F)).IsQuasicoherentOnSite) :
    have := hasInjectiveResolutions_modules B S hS X.1 X.2
    (((modulePushforward B S hS f).rightDerived n).obj F).IsQuasicoherentOnSite := by
  have := hasInjectiveResolutions_modules B S hS X.1 X.2
  refine isQuasicoherentOnSite_of_forall_affine_chart B S hS _ fun V hV ↦ ?_
  have := hasInjectiveResolutions_modules B S hS (chartBaseChangeSpace B S hS f V).1
    (chartBaseChangeSpace B S hS f V).2
  exact SheafOfModules.IsQuasicoherentOnSite.of_iso
    ((moduleHigherPushforwardEtaleBaseChangeIso B S hS (chartBaseChangeInclusion B S hS f V)
      (chartBaseChangeProjection B S hS f V) f (chartToSpace B S hS Y V)
      (isPullback_chartBaseChangeInclusion B S hS f V) (isEtale_chartToSpace B S hS Y V) n).app F)
    (haffine V hV (isQuasiCompact_chartBaseChangeProjection B S hS f V hfqc)
      (isQuasiSeparated_chartBaseChangeProjection B S hS f V hfqs)
      (isQuasiCompactSpace_chartBaseChange B S hS f V hV hfqc))

end AlgebraicGeometry.Space

end
