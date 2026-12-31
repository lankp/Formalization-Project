/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/StrictTransformSpaceEtaleRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; docstrings.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.QuasiAffineEtaleDescent
public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.QuasiAffineFlatChartDescent
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.QuasicoherentStructureSheaf
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SectionsWithSupportEtaleLocal
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleEquiv
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleEquiv.IdealDescent
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.LocallyPrincipalChartScheme
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.OpenComplementAffineHom
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransform
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransformEtaleRestriction
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescendingFiniteTypeLimitImage
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ChartBasicOpenLocalization
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.DefiningIdealEtaleRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleLocallyRinged
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackCompIsoEtaleRestriction
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLifting
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.SiteConverse
public import SchemeTheory.CohomologyOfSchemes.Coherent.HomColimit.IdealPowerBridge
public import SchemeTheory.CohomologyOfSchemes.IdealPowerSmul.Functoriality
public import SchemeTheory.Descent.ModuleFiniteness.FiniteType
public import SchemeTheory.Divisors.AlgebraicGeometry.StrictTransform.Basic
public import SchemeTheory.Divisors.BlowUpChartCover.Cartier
public import SchemeTheory.Divisors.EffectiveCartierStalk.Stalkwise
public import SchemeTheory.Divisors.LocallyPrincipalAffineComplement
public import SchemeTheory.MoreOnFlatness.FlatteningFunctors.FlatPullbackStalk
public import SchemeTheory.MorphismsOfSchemes.SchemeTheoreticImage.DenseOpen
public import SchemeTheory.PropertiesOfSchemes.ClosedSubschemeQuotient
public import SchemeTheory.PropertiesOfSchemes.Divisors.SupportedSections.Basic
public import SchemeTheory.PropertiesOfSchemes.IdealPowerSmul.Coherence

/-!
# The strict transform of an algebraic space and étale restriction

Let `b : A' ⟶ A` be a morphism of algebraic spaces, `E ⊆ A'` a closed subspace and `f : X ⟶ A` a
morphism.  The strict transform of `X` is the closed subspace of `X ×_A A'` whose ideal consists of
the functions supported on the inverse image of `E` (Stacks 0862).  If `E` is locally principal, for
example an effective Cartier divisor, then this ideal is quasi-coherent, so the closed subspace
exists; and it commutes with étale morphisms `U ×_V V' ⟶ X ×_A A'`.

## Main results

* `AlgebraicGeometry.Space.supportedSectionsUnit_obj_postcomp`: the ideal of functions with support
  in a set commutes with étale restriction.
* `AlgebraicGeometry.Space.isLocallyPrincipal_definingIdealSheaf_of_isEffectiveCartierDivisor`: an
  effective Cartier divisor is locally principal.
* `AlgebraicGeometry.Space.strictTransform_exists_of_isLocallyPrincipal`,
  `AlgebraicGeometry.Space.strictTransform_exists_of_isEffectiveCartierDivisor`: a closed subspace
  has the strict transform ideal as its ideal.
* `AlgebraicGeometry.Space.strictTransformSubfunctor_eq_preimage_of_isEffectiveCartierDivisor`: the
  strict transform of `U` is the inverse image of that of `X`.

## References

* [Stacks Project, Tag 0863](https://stacks.math.columbia.edu/tag/0863)
* [Stacks Project, Tag 0862](https://stacks.math.columbia.edu/tag/0862)
* [Stacks Project, Tag 0859](https://stacks.math.columbia.edu/tag/0859)
* [Stacks Project, Tag 083B](https://stacks.math.columbia.edu/tag/083B)
* [Stacks Project, Tag 083D](https://stacks.math.columbia.edu/tag/083D)
* [Stacks Project, Tag 083X](https://stacks.math.columbia.edu/tag/083X)
* [Stacks Project, Tag 0B8Q](https://stacks.math.columbia.edu/tag/0B8Q)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The ideal of supported sections under étale restriction -/

section Chartwise

variable {W W' : AlgebraicSpaces B S hS}

/-- Let `can : W' ⟶ W` be étale and `T'` the inverse image of a set `T` of points of `W`.  Then the
functions on an étale chart `V` of `W'` with support in `T'` are the functions on the chart
`V ⟶ W' ⟶ W` of `W` with support in `T`. -/
theorem supportedSectionsUnit_obj_postcomp (can : W' ⟶ W) (hcan : IsEtale B S hS can.hom)
    (T : Set (points B S hS W.1)) (T' : Set (points B S hS W'.1))
    (hT : T' = pointsMap B S hS W'.1 can.hom ⁻¹' T)
    (V : SmallEtale B S hS W'.1) :
    (supportedSectionsSubmodule B S hS W'.1 W'.2 T'
        (SheafOfModules.unit (structureRingSheaf B S hS W'))).toSubmodule.obj (op V) =
      (supportedSectionsSubmodule B S hS W.1 W.2 T
        (SheafOfModules.unit (structureRingSheaf B S hS W))).toSubmodule.obj
        (op ((smallEtalePostcomp B S hS can hcan).obj V)) := by
  subst hT
  exact SetLike.ext fun s ↦ sectionSupportedOn_abelianEtaleRestriction_iff B S hS can hcan T
    (moduleAddSheaf B S hS W.1 W.2 (SheafOfModules.unit (structureRingSheaf B S hS W))) V s

end Chartwise

/-! ### The strict transform of a space under étale restriction -/

section Restriction

variable {A X A' U V V' : AlgebraicSpaces B S hS}

/-- Let `can : U ×_V V' ⟶ X ×_A A'` be étale, and let the points over `E'` be the inverse image of
the points over `E`.  If the ideal of functions on `X ×_A A'` supported over `E` is the ideal of a
closed subspace, then the strict transform of `U` is the inverse image under `can` of the strict
transform of `X`. -/
theorem strictTransformSubfunctor_eq_preimage_of_exists_definingIdealSheaf_eq
    (f : X ⟶ A) (b : A' ⟶ A) (E : Subfunctor A'.1)
    (w : U ⟶ V) (v' : V' ⟶ V) (E' : Subfunctor V'.1)
    (can : strictTransformPullback B S hS w v' ⟶ strictTransformPullback B S hS f b)
    (hcan : IsEtale B S hS can.hom)
    (hT : exceptionalPreimageSet B S hS w v' E' =
      pointsMap B S hS (strictTransformPullback B S hS w v').1 can.hom ⁻¹'
        exceptionalPreimageSet B S hS f b E)
    (hex : ∃ Z₀ : ClosedSubspaces B S hS (strictTransformPullback B S hS f b).1,
      definingIdealSheaf B S hS (strictTransformPullback B S hS f b) Z₀ =
        strictTransformIdealSubmodule B S hS f b E) :
    strictTransformSubfunctor B S hS w v' E' =
      (strictTransformSubfunctor B S hS f b E).preimage can.hom := by
  obtain ⟨Z₀, hZ₀⟩ := hex
  have hpre : definingIdealSheaf B S hS (strictTransformPullback B S hS w v')
      ⟨Z₀.1.preimage can.hom, isClosedSubspace_preimage B S hS can.hom Z₀.1
        (strictTransformPullback B S hS f b).2
        (strictTransformPullback B S hS w v').2 Z₀.2⟩ =
      strictTransformIdealSubmodule B S hS w v' E' := by
    refine SheafOfModules.Submodule.ext (PresheafOfModules.Submodule.ext fun V₀ ↦ ?_)
    refine (definingIdealAt_preimage_eq_definingIdealAt_postcomp B S hS can hcan Z₀
      V₀.unop).trans ?_
    refine Eq.trans (congrArg (fun N ↦ N.toSubmodule.obj
      (op ((smallEtalePostcomp B S hS can hcan).obj V₀.unop))) hZ₀) ?_
    exact (supportedSectionsUnit_obj_postcomp B S hS can hcan _ _ hT V₀.unop).symm
  rw [strictTransformSubfunctor_eq_of_definingIdealSheaf_eq B S hS w v' E' _ hpre,
    strictTransformSubfunctor_eq_of_definingIdealSheaf_eq B S hS f b E Z₀ hZ₀]

end Restriction

/-! ### The strict transform is cut out by its ideal off a quasi-compact complement -/

section Existence

variable {A X A' : AlgebraicSpaces B S hS}

/-- An effective Cartier divisor on an algebraic space is locally principal. -/
theorem isLocallyPrincipal_definingIdealSheaf_of_isEffectiveCartierDivisor
    (W : AlgebraicSpaces B S hS) (D : ClosedSubspaces B S hS W.1)
    (hD : IsEffectiveCartierDivisor B S hS W D) :
    IsLocallyPrincipal B S hS W D := by
  have h₁ : HasWeakSheafify (smallEtaleRingedSite B S hS W.1 W.2).J AddCommGrpCat.{u} :=
    inferInstanceAs (HasWeakSheafify (SmallEtale.topology B S hS W.1) AddCommGrpCat.{u})
  have h₂ : (smallEtaleRingedSite B S hS W.1 W.2).J.WEqualsLocallyBijective AddCommGrpCat.{u} :=
    inferInstanceAs ((SmallEtale.topology B S hS W.1).WEqualsLocallyBijective AddCommGrpCat.{u})
  have h₃ : DCAG.SheafOfModules.IsInvertible
      (smallEtaleRingedSite B S hS W.1 W.2).O.obj
      (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS W.1 W.2).O).property
      (definingIdealSheaf B S hS W D).toSheafOfModules := hD
  have hflf := DCAG.SheafOfModules.Invertible.isFiniteLocallyFreeOfRank_one_of_locallyEitherUnit
    (smallEtaleRingedSite B S hS W.1 W.2).O
    (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS W.1 W.2).O).property
    (definingIdealSheaf B S hS W D).toSheafOfModules
    (smallEtaleRingedSite_isLocallyRinged B S hS W.1 W.2).2
  obtain ⟨q, -, hr⟩ := hflf.exists_isFiniteLocallyFreeOfRankData
  exact DCAG.SheafOfModules.isLocallyGeneratedByOnSite_of_coversTop _ 1 q.X q.coversTop
    fun i ↦ ⟨q.generators i, hr i⟩

/-- If `E` is locally principal, then the inclusion into `X ×_A A'` of the complement of the inverse
image of `E` is affine (Stacks 083D). -/
theorem isAffineHom_openComplement_exceptionalPreimage (f : X ⟶ A) (b : A' ⟶ A)
    (E : Subfunctor A'.1) (hE : IsClosedSubspace B S hS E)
    (hlp : IsLocallyPrincipal B S hS A' ⟨E, hE⟩) :
    IsAffineHom B S hS
      (openComplement B S hS (exceptionalPreimage B S hS f b E)).ι :=
  isAffineHom_ι_openComplement B S hS
    (strictTransformPullback B S hS f b)
    ⟨exceptionalPreimage B S hS f b E,
      exceptionalPreimage_isClosedSubspace B S hS f b E hE⟩
    (isLocallyPrincipal_preimage B S hS (strictTransformPullbackToBlowUp B S hS f b)
      ⟨E, hE⟩ hlp)

/-- The points of `X ×_A A'` over a closed subspace of `A'` form a closed set. -/
theorem isClosed_exceptionalPreimageSet (f : X ⟶ A) (b : A' ⟶ A) (E : Subfunctor A'.1)
    (hE : IsClosedSubspace B S hS E) : IsClosed (exceptionalPreimageSet B S hS f b E) :=
  isClosed_range_pointsMap_of_isClosedImmersion B S hS (strictTransformPullback B S hS f b).2 _
    (exceptionalPreimage_isClosedSubspace B S hS f b E hE).2

/-- If `E` is locally principal and `G` is a quasi-coherent module on `X ×_A A'`, then the submodule
of sections of `G` supported over `E` is quasi-coherent (Stacks 0859, part (3)). -/
theorem isQuasicoherentOnSite_supportedSections_exceptionalPreimage (f : X ⟶ A) (b : A' ⟶ A)
    (E : Subfunctor A'.1) (hE : IsClosedSubspace B S hS E)
    (hlp : IsLocallyPrincipal B S hS A' ⟨E, hE⟩)
    (G : Modules.{u, u} B S hS (strictTransformPullback B S hS f b).1
      (strictTransformPullback B S hS f b).2) (hG : G.IsQuasicoherentOnSite) :
    (supportedSectionsSubmodule B S hS (strictTransformPullback B S hS f b).1
        (strictTransformPullback B S hS f b).2 (exceptionalPreimageSet B S hS f b E)
        G).toSheafOfModules.IsQuasicoherentOnSite := by
  have hcl : IsClosedSubspace B S hS (exceptionalPreimage B S hS f b E) :=
    exceptionalPreimage_isClosedSubspace B S hS f b E hE
  have hO := isOpenSubspace_openComplement B S hS (strictTransformPullback B S hS f b).2 _ hcl
  exact isQuasicoherentOnSite_supportedSectionsSubmodule B S hS
    (strictTransformPullback B S hS f b).2 G hG
    (isClosed_exceptionalPreimageSet B S hS f b E hE) hO
    (range_pointsMap_ι_openComplement B S hS _)
    (isQuasiCompact_of_isAffineHom B S hS _ hO.1 (strictTransformPullback B S hS f b).2
      (isAffineHom_openComplement_exceptionalPreimage B S hS f b E hE hlp))

/-- If `E` is locally principal, then the ideal of functions on `X ×_A A'` supported over `E` is the
ideal of a closed subspace. -/
theorem strictTransform_exists_of_isLocallyPrincipal (f : X ⟶ A) (b : A' ⟶ A)
    (E : Subfunctor A'.1) (hE : IsClosedSubspace B S hS E)
    (hlp : IsLocallyPrincipal B S hS A' ⟨E, hE⟩) :
    ∃ Z : ClosedSubspaces B S hS (strictTransformPullback B S hS f b).1,
      definingIdealSheaf B S hS (strictTransformPullback B S hS f b) Z =
        strictTransformIdealSubmodule B S hS f b E :=
  strictTransform_exists_of_cartesian B S hS f b E
    ((isQuasicoherentOnSite_iff_isCartesianOnAffineCharts B S hS _ _ _).mp
      (isQuasicoherentOnSite_supportedSections_exceptionalPreimage B S hS f b E hE hlp _
        (SheafOfModules.isQuasicoherentOnSite_unit _)))

/-- If `E` is an effective Cartier divisor on `A'`, then the ideal of functions on `X ×_A A'`
supported over `E` is the ideal of a closed subspace. -/
theorem strictTransform_exists_of_isEffectiveCartierDivisor (f : X ⟶ A) (b : A' ⟶ A)
    (E : ClosedSubspaces B S hS A'.1)
    (hE : IsEffectiveCartierDivisor B S hS A' E) :
    ∃ Z : ClosedSubspaces B S hS (strictTransformPullback B S hS f b).1,
      definingIdealSheaf B S hS (strictTransformPullback B S hS f b) Z =
        strictTransformIdealSubmodule B S hS f b E.1 :=
  strictTransform_exists_of_isLocallyPrincipal B S hS f b E.1 E.2
    (isLocallyPrincipal_definingIdealSheaf_of_isEffectiveCartierDivisor B S hS A' E hE)

end Existence

/-! ### The identification under the affineness hypothesis -/

section Geometric

variable {A X A' U V V' : AlgebraicSpaces B S hS}

/-- Let `E` be an effective Cartier divisor on `A'`, `can : U ×_V V' ⟶ X ×_A A'` étale, and let the
points over `E'` be the inverse image of the points over `E`.  Then the strict transform of `U` is
the inverse image under `can` of the strict transform of `X`. -/
theorem strictTransformSubfunctor_eq_preimage_of_isEffectiveCartierDivisor
    (f : X ⟶ A) (b : A' ⟶ A) (E : ClosedSubspaces B S hS A'.1)
    (hE : IsEffectiveCartierDivisor B S hS A' E)
    (w : U ⟶ V) (v' : V' ⟶ V) (E' : Subfunctor V'.1)
    (can : strictTransformPullback B S hS w v' ⟶ strictTransformPullback B S hS f b)
    (hcan : IsEtale B S hS can.hom)
    (hT : exceptionalPreimageSet B S hS w v' E' =
      pointsMap B S hS (strictTransformPullback B S hS w v').1 can.hom ⁻¹'
        exceptionalPreimageSet B S hS f b E.1) :
    strictTransformSubfunctor B S hS w v' E' =
      (strictTransformSubfunctor B S hS f b E.1).preimage can.hom :=
  strictTransformSubfunctor_eq_preimage_of_exists_definingIdealSheaf_eq B S hS f b E.1 w v' E'
    can hcan hT (strictTransform_exists_of_isEffectiveCartierDivisor B S hS f b E hE)

end Geometric

end AlgebraicGeometry.Space

end
