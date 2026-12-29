/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/DescentSituationGlobalFunctionsDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.Bootstrap.Spaces.RepresentabilityCriteria
public import AlgebraicSpaceTheory.Bootstrap.Spaces.RepresentableByAlgebraicSpaces
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ConditionComparisons
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescentSituationMorphismDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactSupport
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedTfae03KM
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SchemePointsAffineHom
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AtlasCovering

/-!
# Descending a morphism into the base change along a presentation of the global functions

In the proof of Stacks 07SQ a stage `X₀` of the descent situation of Stacks 084R is mapped to
the spectrum of a presentation `C = A[x₁, …, xₙ]/(g₁, …, gₙ)` of a `u`-model `A` of its ring of
global functions, and the morphism whose descent is wanted is one from an étale affine chart of
`X₀` into the base change

`X₀ ×_{Spec A} Spec C`.

This file discharges the hypotheses that
`AlgebraicGeometry.Space.DescentSituation.morphismDescentSystem` asks of that data, and assembles
the morphism descent system of Stacks 084W from it.

## Main results

* `AlgebraicGeometry.Space.isAffineHom_pullback_fst_schemePointsMap_Spec_map` and
  `AlgebraicGeometry.Space.isLocallyOfFinitePresentation_pullback_fst_schemePointsMap_Spec_map`:
  the base change of a presheaf along the spectrum of a ring map of finite presentation is affine
  and locally of finite presentation over it. No algebraicity is needed for these.
* `AlgebraicGeometry.Space.isAlgebraicSpace_pullback_schemePointsMap_Spec_map` and
  `AlgebraicGeometry.Space.isFinitePresentation_pullback_fst_schemePointsMap_Spec_map`: the base
  change of an algebraic space is an algebraic space, and is of finite presentation over it.
* `AlgebraicGeometry.Space.isFinitePresentation_etaleChart`: an étale chart of a quasi-separated
  algebraic space whose total scheme is quasi-compact and quasi-separated is of finite
  presentation.

## Implementation notes

*Why the base change needs no algebraicity for the first two statements.* Both come from the
relatively representable form `AlgebraicGeometry.Space.presheaf_inverseImage_schemePointsMap`,
which is stable under base change by `CategoryTheory.MorphismProperty.relative` being so, and
then from the two readings of that form: Stacks 03WG, condition (1) implies condition (2), for
affineness, and the implication of Stacks 03MJ for the chart condition. Quasi-compactness and
quasi-separatedness, by contrast, are deduced from affineness and that deduction asks its source
and target to be algebraic spaces — which the base change is, by Stacks 02YS, because it is
representable by objects of the site.

*What the morphism descent system does not assume.* Quasi-compactness and quasi-separatedness of
the two algebraic spaces over the stage are not hypotheses: finite presentation over the stage
transports both, the stage itself being quasi-compact and quasi-separated in a descent situation.
This is the reduction already made in
`AlgebraicGeometry.Space.DescentSituation.morphismDescentSystem`.

## References

* [Stacks Project, Tag 07SQ](https://stacks.math.columbia.edu/tag/07SQ)
* [Stacks Project, Tag 084R](https://stacks.math.columbia.edu/tag/084R)
* [Stacks Project, Tag 084W](https://stacks.math.columbia.edu/tag/084W)
* [Stacks Project, Tag 03WG](https://stacks.math.columbia.edu/tag/03WG)
* [Stacks Project, Tag 03MJ](https://stacks.math.columbia.edu/tag/03MJ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Cardinal Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

set_option synthInstance.maxHeartbeats 400000 in
-- instance search for `HasPullbacks` of presheaves on the big fppf site times out otherwise
/-- Pullbacks of presheaves on the big fppf site over `S` (instance search times out without
this shortcut). -/
local instance hasPullbacks_presheaf_descentSituationGlobalFunctionsDescent :
    HasPullbacks ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u) := inferInstance

local instance (priority := high) hasPullback_presheaf_descentSituationGlobalFunctionsDescent
    {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Z) (g : Y ⟶ Z) :
    HasLimit (cospan f g) :=
  HasLimitsOfShape.has_limit _

/-! ### Base change along a point of a presheaf -/

/-- The base change of the spectrum of a ring map along a point of an arbitrary presheaf, in the
relatively representable form: the property of scheme morphisms transported along the base change
of `AlgebraicGeometry.Space.presheaf_inverseImage_schemePointsMap`. -/
theorem presheaf_inverseImage_pullback_fst_schemePointsMap (Q : MorphismProperty Scheme.{u})
    [Q.IsStableUnderBaseChange] {T T' : Scheme.{u}} (f : T ⟶ T')
    [AlgebraicGeometry.IsAffineHom f] [LocallyOfFiniteType f] (hf : Q f)
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (p : F ⟶ schemePoints B S hS T') :
    (MorphismProperty.inverseImage Q (BigFppfOver.toScheme B S hS)).presheaf
      (pullback.fst p (schemePointsMap B S hS f)) := by
  have _ := BigFppfOver.isStableUnderBaseChange_inverseImage B S hS Q
  exact (MorphismProperty.relative_isStableUnderBaseChange (F := yoneda)
      (MorphismProperty.inverseImage Q (BigFppfOver.toScheme B S hS))).of_isPullback
    (IsPullback.of_hasPullback p (schemePointsMap B S hS f)).flip
    (presheaf_inverseImage_schemePointsMap B S hS Q f hf)

/-- The base change along a point of the spectrum of a finite type ring map is affine, in the
relatively representable form. -/
private theorem presheaf_isAffineHom_pullback_fst_schemePointsMap_Spec_map
    {R R' : CommRingCat.{u}} (φ : R ⟶ R') (hφ : RingHom.FiniteType φ.hom)
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (p : F ⟶ schemePoints B S hS (Spec R)) :
    (MorphismProperty.inverseImage (@AlgebraicGeometry.IsAffineHom.{u})
      (BigFppfOver.toScheme B S hS)).presheaf
      (pullback.fst p (schemePointsMap B S hS (Spec.map φ))) := by
  have _ : LocallyOfFiniteType (Spec.map φ) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType.{u})).mpr hφ
  exact presheaf_inverseImage_pullback_fst_schemePointsMap B S hS
    (@AlgebraicGeometry.IsAffineHom.{u}) (Spec.map φ) inferInstance p

/-- **The base change of a presheaf along the spectrum of a ring map of finite type is affine
over it.** -/
theorem isAffineHom_pullback_fst_schemePointsMap_Spec_map {R R' : CommRingCat.{u}} (φ : R ⟶ R')
    (hφ : RingHom.FiniteType φ.hom) {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (p : F ⟶ schemePoints B S hS (Spec R)) :
    IsAffineHom B S hS (pullback.fst p (schemePointsMap B S hS (Spec.map φ))) :=
  isAffineHom_of_presheaf (presheaf_isAffineHom_pullback_fst_schemePointsMap_Spec_map B S hS φ hφ p)

/-- **The base change of a presheaf along the spectrum of a ring map of finite presentation is
locally of finite presentation over it.** -/
theorem isLocallyOfFinitePresentation_pullback_fst_schemePointsMap_Spec_map
    {R R' : CommRingCat.{u}} (φ : R ⟶ R') (hφ : RingHom.FinitePresentation φ.hom)
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (p : F ⟶ schemePoints B S hS (Spec R)) :
    IsLocallyOfFinitePresentation B S hS
      (pullback.fst p (schemePointsMap B S hS (Spec.map φ))) := by
  have hlfp : LocallyOfFinitePresentation (Spec.map φ) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation.{u})).mpr hφ
  refine presheafImpliesHoldsOnEveryEtaleChart_of_etale_precomp B S hS _
    (fun i q hi hq => ?_) _
    (presheaf_inverseImage_pullback_fst_schemePointsMap B S hS
      (@LocallyOfFinitePresentation.{u}) (Spec.map φ) hlfp p)
  have _ : Etale i := hi
  have _ : LocallyOfFinitePresentation q := hq
  infer_instance

/-- **The base change of an algebraic space along the spectrum of a ring map of finite type is an
algebraic space.** The base change is representable by objects of the site, hence by algebraic
spaces, so Stacks 02YS applies. -/
theorem isAlgebraicSpace_pullback_schemePointsMap_Spec_map {R R' : CommRingCat.{u}} (φ : R ⟶ R')
    (hφ : RingHom.FiniteType φ.hom) {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) (p : F ⟶ schemePoints B S hS (Spec R)) :
    IsAlgebraicSpace B S hS (pullback p (schemePointsMap B S hS (Spec.map φ))) := by
  exact AlgebraicGeometry.isAlgebraicSpace_of_isRepresentableByAlgebraicSpaces B S hS
    (pullback.fst p (schemePointsMap B S hS (Spec.map φ)))
    (IsRepresentableByAlgebraicSpaces.of_relativelyRepresentable
      (presheaf_isAffineHom_pullback_fst_schemePointsMap_Spec_map B S hS φ hφ p).rep)
    hF

/-- **The base change of an algebraic space along the spectrum of a ring map of finite
presentation is of finite presentation over it.** The chart condition is the base change of the
chart condition; quasi-compactness and quasi-separatedness come from affineness, both the base
change and the algebraic space being algebraic spaces. -/
theorem isFinitePresentation_pullback_fst_schemePointsMap_Spec_map {R R' : CommRingCat.{u}}
    (φ : R ⟶ R') (hφ : RingHom.FinitePresentation φ.hom)
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hF : IsAlgebraicSpace B S hS F)
    (p : F ⟶ schemePoints B S hS (Spec R)) :
    IsFinitePresentation B S hS (pullback.fst p (schemePointsMap B S hS (Spec.map φ))) := by
  have hft := RingHom.FiniteType.of_finitePresentation hφ
  have hPB := isAlgebraicSpace_pullback_schemePointsMap_Spec_map B S hS φ hft hF p
  have haff := isAffineHom_pullback_fst_schemePointsMap_Spec_map B S hS φ hft p
  exact ⟨isLocallyOfFinitePresentation_pullback_fst_schemePointsMap_Spec_map B S hS φ hφ p,
    isQuasiCompact_of_isAffineHom' B S hS _ hPB hF haff,
    isQuasiSeparated_of_isAffineHom B S hS _ hPB hF haff⟩

/-! ### An étale chart of a quasi-separated algebraic space -/

/-- **An étale chart of a quasi-separated algebraic space with quasi-compact quasi-separated
total scheme is of finite presentation.** Étale morphisms of schemes are locally of finite
presentation, so the chart condition is Stacks 03XP read on the atlas; quasi-compactness is
Stacks 073B, part (1), and quasi-separatedness is Stacks 073B, part (2), a quasi-separated
scheme being a quasi-separated algebraic space by Stacks 03JX. -/
theorem isFinitePresentation_etaleChart (hZ : B.Contains (⊤_ Scheme.{u}))
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hF : IsAlgebraicSpace B S hS F)
    (hFqs : IsAbsolutelyQuasiSeparated B S hS hZ F) {U : BigFppfOver B S hS}
    (hUqc : CompactSpace ((BigFppfOver.toScheme B S hS).obj U))
    (hUqs : QuasiSeparatedSpace ((BigFppfOver.toScheme B S hS).obj U))
    {a : yoneda.obj U ⟶ F} (ha : IsEtale B S hS a) :
    IsFinitePresentation B S hS a :=
  ⟨isLocallyOfFinitePresentation_atlas B S hS hF ha,
    isQuasiCompact_of_isQuasiCompactSpace B S hS hZ hF hFqs
      (isQuasiCompactSpace_yoneda B S hS U hUqc) a,
    isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS hZ
      (isAlgebraicSpace_yoneda B S hS U)
      (isAbsolutelyQuasiSeparated_of_isQuasiSeparatedScheme B S hS (yoneda.obj U) hZ
        ⟨U, hUqs, ⟨Functor.RepresentableBy.yoneda U⟩⟩) a⟩

end AlgebraicGeometry.Space

end
