/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/HigherDirectImageFlatBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ToposModuleDerivedBaseChangeHigher
public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.Groupoids.QuasicoherentAbelian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartwiseDerivedIsomorphismDetection
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentSheavesAbelian
public import Preliminaries.Injectives.DerivedCategory.ArbitraryModel
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineChartFactorizationEnoughObjects
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.HigherDirectImageBaseChangeAffineDerived
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ToposModuleDerivedBaseChangeAffineChartwise
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ToposModuleDerivedBaseChangeEtaleSquare

/-!
# Flat base change for higher direct images

For a cartesian square with `g : Y' ⟶ Y` flat and `f : X ⟶ Y` quasi-compact and quasi-separated, and
a quasi-coherent module `𝓕` on `X`, the morphisms `g^* R^i f_* 𝓕 ⟶ R^i f'_* 𝓕'` are isomorphisms.
The question is local on `Y` and `Y'`, which reduces it to affine bases.

## References

* [Stacks Project, Tag 073K](https://stacks.math.columbia.edu/tag/073K)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] enoughInjectives_modules chartwiseLocalityHasDerivedCategory

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Flatness

variable (B S hS)

/-- A morphism of charts over a flat morphism is flat. -/
theorem isFlat_yoneda_map_of_comp_eq {Y' Y : AlgebraicSpaces B S hS} (g : Y' ⟶ Y)
    (hg : IsFlat B S hS g.hom) {V : SmallEtale B S hS Y'.obj} {W : SmallEtale B S hS Y.obj}
    (m : V.obj.left ⟶ W.obj.left) (hm : yoneda.map m ≫ W.obj.hom = V.obj.hom ≫ g.hom) :
    IsFlat B S hS (yoneda.map m) := by
  have hV : IsFlat B S hS (V.obj.hom ≫ g.hom) :=
    isFlat_comp_of_etale_chart B S hS Y'.property Y.property V.obj.hom V.property g.hom hg
  have := (isMultiplicative_presheaf_etale B S hS).toIsStableUnderComposition
  intro U U' a b h ha hb hcomm
  refine hV U U' a (b ≫ W.obj.hom) h ha (MorphismProperty.comp_mem _ _ _ hb W.property) ?_
  rw [← Category.assoc, hcomm, Category.assoc, hm]

end Flatness

section Reduction

variable {X X' Y Y' : AlgebraicSpaces B S hS}

/-- Whether the base change map is an isomorphism does not change when `g` and `g'` are replaced by
equal morphisms. -/
theorem isIso_toposModuleDerivedBaseChangeMap_app_congr (f : X ⟶ Y) (f' : X' ⟶ Y')
    {g₁ g₂ : Y' ⟶ Y} {g'₁ g'₂ : X' ⟶ X} (hg : g₁ = g₂) (hg' : g'₁ = g'₂)
    [PreservesFiniteLimits (modulePullback B S hS g₁)]
    [PreservesFiniteColimits (modulePullback B S hS g₁)]
    [PreservesFiniteLimits (modulePullback B S hS g₂)]
    [PreservesFiniteColimits (modulePullback B S hS g₂)]
    (comm₁ : g'₁ ≫ f = f' ≫ g₁) (comm₂ : g'₂ ≫ f = f' ≫ g₂)
    (M : DerivedCategory.Plus (Modules.{u, u} B S hS X.1 X.2)) :
    IsIso ((toposModuleDerivedBaseChangeMap f g₁ f' g'₁ comm₁).app M) ↔
      IsIso ((toposModuleDerivedBaseChangeMap f g₂ f' g'₂ comm₂).app M) := by
  subst hg hg'
  rfl

/-- The inverse image of modules along an étale morphism preserves finite limits. -/
theorem preservesFiniteLimits_modulePullback_of_isEtale_hom {Z W : AlgebraicSpaces B S hS}
    (k : Z ⟶ W) (hk : IsEtale B S hS k.hom) : PreservesFiniteLimits (modulePullback B S hS k) :=
  preservesFiniteLimits_modulePullback_of_isFlat_hom B S hS k (isFlat_of_isEtale B S hS hk)

/-- Let `X'_V` and `X_W` be the base changes of `X' = X ×_Y Y'` along `v : V ⟶ Y'` and of `X` along
`w : W ⟶ Y`, and let `m : V ⟶ W` lie over `g`. Then `X'_V` is the base change of `X_W` along `m`. -/
private theorem exists_isPullback_of_isPullback {C : Type*} [Category* C]
    {X X' Y Y' V W XV XW : C} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X} {v : V ⟶ Y'}
    {w : W ⟶ Y} {m : V ⟶ W} {gV : XV ⟶ X'} {fV : XV ⟶ V} {gW : XW ⟶ X} {fW : XW ⟶ W}
    (sq : IsPullback g' f' f g) (sqV : IsPullback gV fV f' v) (sqW : IsPullback gW fW f w)
    (hm : m ≫ w = v ≫ g) :
    ∃ gA : XV ⟶ XW, gA ≫ gW = gV ≫ g' ∧ IsPullback gA fV fW m := by
  have h : (gV ≫ g') ≫ f = (fV ≫ m) ≫ w := by
    simp only [Category.assoc, sq.w, hm, reassoc_of% sqV.w]
  refine ⟨sqW.lift _ _ h, sqW.lift_fst _ _ h, IsPullback.of_right ?_ (sqW.lift_snd _ _ h) sqW⟩
  rw [sqW.lift_fst, hm]
  exact sqV.paste_horiz sq

/-- For affine charts `V` of `Y'` and `W` of `Y`, a flat `m : V ⟶ W`, a quasi-compact and
quasi-separated `f : X ⟶ W` and a quasi-coherent `𝓕` on `X`, the morphism
`m^* Rf_* 𝓕 ⟶ Rf'_* (m')^* 𝓕` is an isomorphism. -/
private theorem isIso_toposModuleDerivedBaseChangeMap_app_single_of_isAffine_chart
    {V : SmallEtale B S hS Y'.obj} {W : SmallEtale B S hS Y.obj} (hW : IsAffine (chartScheme W))
    (hV : IsAffine (chartScheme V)) {f : X ⟶ chartSpace B S hS Y W}
    {m : chartSpace B S hS Y' V ⟶ chartSpace B S hS Y W} {f' : X' ⟶ chartSpace B S hS Y' V}
    {m' : X' ⟶ X} (sq : IsPullback m' f' f m) (hm : IsFlat B S hS m.hom)
    (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom)
    (F : Modules.{u, u} B S hS X.1 X.2) (hF : F.IsQuasicoherentOnSite)
    [PreservesFiniteLimits (modulePullback B S hS m)]
    [PreservesFiniteColimits (modulePullback B S hS m)] :
    IsIso ((toposModuleDerivedBaseChangeMap f m f' m' sq.w).app
      ((DerivedCategory.Plus.singleFunctor (Modules.{u, u} B S hS X.1 X.2) 0).obj F)) := by
  let D : BaseChangeDiagram B S hS :=
    { X' := X'
      X := X
      Y' := chartSpace B S hS Y' V
      Y := chartSpace B S hS Y W
      g' := m'
      f' := f'
      f := f
      g := m
      isPullback := sq
      F := F
      isQuasicoherent := hF }
  let V₀ : SmallEtale B S hS D.Y.1 := idEtaleChart B S hS ((SmallEtale.toOver B S hS Y.obj).obj W)
  let V₀' : SmallEtale B S hS D.Y'.1 :=
    idEtaleChart B S hS ((SmallEtale.toOver B S hS Y'.obj).obj V)
  have : IsIso V₀.obj.hom := inferInstanceAs (IsIso (𝟙 _))
  have : IsIso V₀'.obj.hom := inferInstanceAs (IsIso (𝟙 _))
  have : IsAffine (chartScheme V₀) := hW
  have : IsAffine (chartScheme V₀') := hV
  exact D.isIso_toposModuleDerivedBaseChangeMap_app_single_of_affine hm hfqc hfqs V₀ V₀'

/-- The base change map of `f` along `V ⟶ W ⟶ Y` is an isomorphism at a quasi-coherent module, for
affine charts `V` of `Y'` and `W` of `Y` and a flat morphism `m : V ⟶ W`. -/
private theorem isIso_toposModuleDerivedBaseChangeMap_app_single_of_isEtale_chart
    {XV XW : AlgebraicSpaces B S hS}
    {V : SmallEtale B S hS Y'.obj} {W : SmallEtale B S hS Y.obj} (hW : IsAffine (chartScheme W))
    (hV : IsAffine (chartScheme V)) {f : X ⟶ Y} {fW : XW ⟶ chartSpace B S hS Y W} {gW : XW ⟶ X}
    {fV : XV ⟶ chartSpace B S hS Y' V} {gA : XV ⟶ XW}
    {m : chartSpace B S hS Y' V ⟶ chartSpace B S hS Y W}
    (sqW : IsPullback gW fW f (chartToSpace B S hS Y W)) (sqA : IsPullback gA fV fW m)
    (hm : IsFlat B S hS m.hom) (hfqc : IsQuasiCompact B S hS f.hom)
    (hfqs : IsQuasiSeparated B S hS f.hom) (F : Modules.{u, u} B S hS X.1 X.2)
    (hF : F.IsQuasicoherentOnSite)
    [PreservesFiniteLimits (modulePullback B S hS (m ≫ chartToSpace B S hS Y W))]
    [PreservesFiniteColimits (modulePullback B S hS (m ≫ chartToSpace B S hS Y W))] :
    IsIso ((toposModuleDerivedBaseChangeMap f (m ≫ chartToSpace B S hS Y W) fV (gA ≫ gW)
      (pasteBaseComm f (chartToSpace B S hS Y W) fW gW m fV gA sqW.w sqA.w)).app
      ((DerivedCategory.Plus.singleFunctor (Modules.{u, u} B S hS X.1 X.2) 0).obj F)) := by
  have hwet := isEtale_chartToSpace B S hS Y W
  have hsqW := AlgebraicSpaces.isPullback_hom _ _ _ sqW
  have := preservesFiniteLimits_modulePullback_of_isEtale_hom (chartToSpace B S hS Y W) hwet
  have := preservesFiniteLimits_modulePullback_of_isEtale_hom gW
    (isEtale_of_isPullback B S hS _ _ _ _ sqW.flip hwet)
  have := preservesFiniteLimits_modulePullback_of_isFlat_hom B S hS m hm
  have := preservesFiniteLimits_modulePullback_of_isFlat_hom B S hS gA
    ((isFlat_isStableUnderBaseChange B S hS).of_isPullback sqA.flip hm)
  have : ∀ {Z T : AlgebraicSpaces B S hS} (k : Z ⟶ T),
      PreservesFiniteColimits (modulePullback B S hS k) :=
    fun k ↦ preservesFiniteColimits_modulePullback_smallEtale B S hS k
  exact isIso_toposModuleDerivedBaseChangeMap_app_paste f fW fV _ gW m gA sqW.w sqA.w _
    (isIso_toposModuleDerivedBaseChangeMap_app_of_isEtale sqW hwet _)
    ((NatTrans.isIso_app_iff_of_iso _
      ((DCAG.DerivedFunctor.exactSingleFunctorRightDerivedPlusIso
        (modulePullback B S hS gW) 0).app F).symm).2
      (isIso_toposModuleDerivedBaseChangeMap_app_single_of_isAffine_chart hW hV sqA hm
        (isQuasiCompact_of_isPullback B S hS hsqW hfqc)
        (isQuasiSeparated_of_isPullback B S hS hsqW hfqs) _
        (isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite B S hS gW F hF)))

/-- For a flat `g`, a quasi-compact and quasi-separated `f` and a quasi-coherent `𝓕`, the morphism
`g^* Rf_* 𝓕 ⟶ Rf'_* (g')^* 𝓕` is an isomorphism. -/
theorem isIso_toposModuleDerivedBaseChangeMap_app_single_of_isFlat {f : X ⟶ Y} {g : Y' ⟶ Y}
    {f' : X' ⟶ Y'} {g' : X' ⟶ X} (sq : IsPullback g' f' f g) (hg : IsFlat B S hS g.hom)
    (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom)
    (F : Modules.{u, u} B S hS X.1 X.2) (hF : F.IsQuasicoherentOnSite)
    [PreservesFiniteLimits (modulePullback B S hS g)]
    [PreservesFiniteColimits (modulePullback B S hS g)] :
    IsIso ((toposModuleDerivedBaseChangeMap f g f' g' sq.w).app
      ((DerivedCategory.Plus.singleFunctor (Modules.{u, u} B S hS X.1 X.2) 0).obj F)) := by
  refine isIso_toposModuleDerivedBaseChangeMap_app_of_forall_chart_of_hasEnoughObjects f g f' g'
    sq.w (hasEnoughObjects_isAffineChartFactorsThroughAffineChart B S hS g) _ ?_
  rintro V ⟨hVaff, W, m, hWaff, hm⟩
  let v := chartToSpace B S hS Y' V
  let w := chartToSpace B S hS Y W
  let mA : chartSpace B S hS Y' V ⟶ chartSpace B S hS Y W := ObjectProperty.homMk (yoneda.map m)
  have hmA : mA ≫ w = v ≫ g := ObjectProperty.hom_ext _ hm
  have hvet : IsEtale B S hS v.hom := isEtale_chartToSpace B S hS Y' V
  have sqV := IsPullback.of_hasPullback f' v
  have sqW := IsPullback.of_hasPullback f w
  obtain ⟨gA, hgA, sqA⟩ := exists_isPullback_of_isPullback sq sqV sqW hmA
  have := preservesFiniteLimits_modulePullback_of_isEtale_hom (pullback.fst f' v)
    (isEtale_of_isPullback B S hS _ _ _ _ sqV.flip hvet)
  have : PreservesFiniteLimits (modulePullback B S hS (v ≫ g)) :=
    preservesFiniteLimits_modulePullback_of_isFlat_hom B S hS (v ≫ g)
      (isFlat_comp B S hS (chartSpace B S hS Y' V).property Y'.property Y.property v.hom g.hom
        (isFlat_of_isEtale B S hS hvet) hg)
  have : PreservesFiniteLimits (modulePullback B S hS (mA ≫ w)) := by rwa [hmA]
  have : ∀ {Z T : AlgebraicSpaces B S hS} (k : Z ⟶ T),
      PreservesFiniteColimits (modulePullback B S hS k) :=
    fun k ↦ preservesFiniteColimits_modulePullback_smallEtale B S hS k
  refine ⟨pullback f' v, pullback.snd f' v, pullback.fst f' v, sqV.w, inferInstance,
    inferInstance, inferInstance, inferInstance, ?_,
    have := preservesFiniteLimits_modulePullback_of_isEtale_hom v hvet
    isIso_toposModuleDerivedBaseChangeMap_app_of_isEtale sqV hvet _⟩
  exact (isIso_toposModuleDerivedBaseChangeMap_app_congr f _ hmA hgA _ _ _).1
    (isIso_toposModuleDerivedBaseChangeMap_app_single_of_isEtale_chart hWaff hVaff sqW sqA
      (isFlat_yoneda_map_of_comp_eq B S hS g hg m hm) hfqc hfqs F hF)

end Reduction

section Registration

variable {X X' Y Y' : AlgebraicSpaces B S hS}

/-- For a cartesian square of algebraic spaces with `g : Y' ⟶ Y` flat and `f : X ⟶ Y` quasi-compact
and quasi-separated, and a quasi-coherent `𝓕` on `X` with inverse image `𝓕'` on `X'`, the morphism
`g^* R^i f_* 𝓕 ⟶ R^i f'_* 𝓕'` is an isomorphism for all `i`. -/
@[stacks 073K "part (1)"]
theorem isIso_higherDirectImageBaseChangeMap_of_isFlat {f : X ⟶ Y} {g : Y' ⟶ Y}
    {f' : X' ⟶ Y'} {g' : X' ⟶ X} (sq : IsPullback g' f' f g) (hg : IsFlat B S hS g.hom)
    (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom)
    (F : Modules.{u, u} B S hS X.1 X.2) (hF : F.IsQuasicoherentOnSite) (i : ℕ) :
    have := preservesFiniteLimits_modulePullback_of_isFlat_hom B S hS g hg
    have := preservesFiniteColimits_modulePullback_smallEtale B S hS g
    have := preservesFiniteLimits_modulePullback_of_isFlat_hom B S hS g'
      ((isFlat_isStableUnderBaseChange B S hS).of_isPullback sq.flip hg)
    have := preservesFiniteColimits_modulePullback_smallEtale B S hS g'
    IsIso ((higherDirectImageBaseChangeMap f g f' g' sq.w i).app F) := by
  intro _ _ _ _
  exact isIso_higherDirectImageBaseChangeMap_app f g f' g' sq.w F
    (isIso_toposModuleDerivedBaseChangeMap_app_single_of_isFlat sq hg hfqc hfqs F hF) i

end Registration

end AlgebraicGeometry.Space
