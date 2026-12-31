/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/DescentSituationGlobalFunctionsDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.Bootstrap.Spaces.RepresentabilityCriteria
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescentSituationMorphismDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedTfae03KM
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SchemePointsUnit
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Representatives
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLifting

/-!
# Descending a morphism into a base change along a presentation of the global functions

Let `X₀` be a stage in the situation of [Stacks Project, Tag 084R], `A` its ring of global functions
and `C` a finitely presented `A`-algebra. This file constructs from an étale affine chart of `X₀`
and its morphism over the limit to `X₀ ×_{Spec A} Spec C` the data that descend the morphism to a
stage.

## Main results

* `AlgebraicGeometry.Space.isAffineHom_pullback_fst_schemePointsMap_Spec_map`: the base change of a
  presheaf along the spectrum of a ring map of finite type is affine over it.
* `AlgebraicGeometry.Space.isAlgebraicSpace_pullback_schemePointsMap_Spec_map`: the base change of
  an algebraic space along the spectrum of a ring map of finite type is an algebraic space.
* `AlgebraicGeometry.Space.isFinitePresentation_etaleChart`: an étale chart of a quasi-separated
  algebraic space with quasi-compact quasi-separated total scheme is of finite presentation. Étale
  morphisms of schemes are locally of finite presentation, so the chart condition is [Stacks
  Project, Tag 03XP] read on the atlas; quasi-compactness is [Stacks Project, Tag 073B], part (1),
  and quasi-separatedness is [Stacks Project, Tag 073B], part (2), a quasi-separated scheme being a
  quasi-separated algebraic space by [Stacks Project, Tag 03JX].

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

/-! ### Base change along a point of a presheaf -/

/-- The base change of the spectrum of a ring map along a point of an arbitrary presheaf, in the
relatively representable form: the property of scheme morphisms transported along the base change of
`presheaf_inverseImage_schemePointsMap`. -/
theorem presheaf_inverseImage_pullback_fst_schemePointsMap (Q : MorphismProperty Scheme.{u})
    [Q.IsStableUnderBaseChange] {T T' : Scheme.{u}} (f : T ⟶ T')
    [AlgebraicGeometry.IsAffineHom f] [LocallyOfFiniteType f] (hf : Q f)
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (p : F ⟶ schemePoints B S hS T') :
    (MorphismProperty.inverseImage Q (BigFppfOver.toScheme B S hS)).presheaf
      (pullback.fst p (schemePointsMap B S hS f)) := by
  have _ := CategoryTheory.MorphismProperty.inverseImage_isStableUnderBaseChange
    (BigFppfOver.toScheme B S hS) Q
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

/-- The base change of a presheaf along the spectrum of a ring map of finite type is affine over it.
-/
theorem isAffineHom_pullback_fst_schemePointsMap_Spec_map {R R' : CommRingCat.{u}} (φ : R ⟶ R')
    (hφ : RingHom.FiniteType φ.hom) {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (p : F ⟶ schemePoints B S hS (Spec R)) :
    IsAffineHom B S hS (pullback.fst p (schemePointsMap B S hS (Spec.map φ))) :=
  isAffineHom_of_presheaf (presheaf_isAffineHom_pullback_fst_schemePointsMap_Spec_map B S hS φ hφ p)

/-- The base change of a presheaf along the spectrum of a ring map of finite presentation is locally
of finite presentation over it. -/
theorem isLocallyOfFinitePresentation_pullback_fst_schemePointsMap_Spec_map
    {R R' : CommRingCat.{u}} (φ : R ⟶ R') (hφ : RingHom.FinitePresentation φ.hom)
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (p : F ⟶ schemePoints B S hS (Spec R)) :
    IsLocallyOfFinitePresentation B S hS
      (pullback.fst p (schemePointsMap B S hS (Spec.map φ))) := by
  have hlfp : LocallyOfFinitePresentation (Spec.map φ) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation.{u})).mpr hφ
  refine presheafImpliesHoldsOnEveryEtaleChart_of_etale_precomp B S hS _
    (fun i q hi hq ↦ ?_) _
    (presheaf_inverseImage_pullback_fst_schemePointsMap B S hS
      (@LocallyOfFinitePresentation.{u}) (Spec.map φ) hlfp p)
  have _ : Etale i := hi
  have _ : LocallyOfFinitePresentation q := hq
  infer_instance

/-- The base change of an algebraic space along the spectrum of a ring map of finite type is an
algebraic space. -/
theorem isAlgebraicSpace_pullback_schemePointsMap_Spec_map {R R' : CommRingCat.{u}} (φ : R ⟶ R')
    (hφ : RingHom.FiniteType φ.hom) {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) (p : F ⟶ schemePoints B S hS (Spec R)) :
    IsAlgebraicSpace B S hS (pullback p (schemePointsMap B S hS (Spec.map φ))) := by
  exact AlgebraicGeometry.isAlgebraicSpace_of_isRepresentableByAlgebraicSpaces B S hS
    (pullback.fst p (schemePointsMap B S hS (Spec.map φ)))
    (IsRepresentableByAlgebraicSpaces.of_relativelyRepresentable
      (presheaf_isAffineHom_pullback_fst_schemePointsMap_Spec_map B S hS φ hφ p).rep)
    hF

/-- The base change of an algebraic space along the spectrum of a ring map of finite presentation is
of finite presentation over it. -/
theorem isFinitePresentation_pullback_fst_schemePointsMap_Spec_map {R R' : CommRingCat.{u}}
    (φ : R ⟶ R') (hφ : RingHom.FinitePresentation φ.hom)
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hF : IsAlgebraicSpace B S hS F)
    (p : F ⟶ schemePoints B S hS (Spec R)) :
    IsFinitePresentation B S hS (pullback.fst p (schemePointsMap B S hS (Spec.map φ))) := by
  have hft := RingHom.FiniteType.of_finitePresentation hφ
  have hPB := isAlgebraicSpace_pullback_schemePointsMap_Spec_map B S hS φ hft hF p
  have haff := isAffineHom_pullback_fst_schemePointsMap_Spec_map B S hS φ hft p
  exact ⟨isLocallyOfFinitePresentation_pullback_fst_schemePointsMap_Spec_map B S hS φ hφ p,
    isQuasiCompact_of_isAffineHom B S hS _ hPB hF haff,
    isQuasiSeparated_of_isAffineHom B S hS _ hPB hF haff⟩

/-! ### An étale chart of a quasi-separated algebraic space -/

/-- An étale chart of a quasi-separated algebraic space with quasi-compact quasi-separated total
scheme is of finite presentation. -/
theorem isFinitePresentation_etaleChart
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hF : IsAlgebraicSpace B S hS F)
    (hFqs : IsAbsolutelyQuasiSeparated B S hS F) {U : BigFppfOver B S hS}
    (hUqc : CompactSpace ((BigFppfOver.toScheme B S hS).obj U))
    (hUqs : QuasiSeparatedSpace ((BigFppfOver.toScheme B S hS).obj U))
    {a : yoneda.obj U ⟶ F} (ha : IsEtale B S hS a) :
    IsFinitePresentation B S hS a :=
  ⟨isLocallyOfFinitePresentation_atlas B S hS hF ha,
    isQuasiCompact_of_isQuasiCompactSpace B S hS hF hFqs
      (isQuasiCompact_yoneda_of_compact B S hS U hUqc) a,
    isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS
      (isAlgebraicSpace_yoneda B S hS U)
      (isAbsolutelyQuasiSeparated_of_isQuasiSeparatedScheme B S hS (yoneda.obj U)
        ⟨U, hUqs, ⟨Functor.RepresentableBy.yoneda U⟩⟩) a⟩

end AlgebraicGeometry.Space

end
