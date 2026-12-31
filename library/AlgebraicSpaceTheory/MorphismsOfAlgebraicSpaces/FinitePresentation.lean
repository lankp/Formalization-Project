/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/FinitePresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Descent.AffineHomFpqcLocal
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.SmoothLocalProperties
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ApproximationSteps
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Flat
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SeparationAxioms
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentationCancellation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.LocallyNoetherianFiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeDiagonalProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedCriteria
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmoothAtlas
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.NoetherianSpaces
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.Local
public import Preliminaries.CommutativeAlgebra.Flat.ProjectiveOfIntegralFibresQuotient
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
public import Preliminaries.ModulesOnSites.IdealSubsheaf
public import Preliminaries.ModulesOnSites.Sheaf.EpiOver
public import Preliminaries.ModulesOnSites.Sheaf.UnitFinitePresentationSite
public import Preliminaries.SheavesOfModules.SheafRankOne.Basic
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.Divisors.AlgebraicGeometry.MoreMorphisms.RegularImmersion.Composition
public import SchemeTheory.Divisors.AssociatedPoints.Finiteness
public import SchemeTheory.Divisors.IdealEquality
public import SchemeTheory.Divisors.MoreMorphisms.RegularIdealSheaf.FlatBaseChange
public import SchemeTheory.Divisors.SequenceSpreadingOut
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.EtaleLocalHom
public import SchemeTheory.MoreOnFlatness.Morphisms.FlatMorphisms.EtaleBase
public import SchemeTheory.MoreOnMorphisms.LocusOpen
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import SchemeTheory.Schemes.IdealSheafAffine
public import SchemeTheory.Schemes.ModuleSpecGammaAdditive
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeNormalization
import SchemeTheory.MorphismsOfSchemes.Normalization.Scheme

/-!
# Morphisms of finite presentation

A morphism of finite presentation of algebraic spaces has a quasi-compact and quasi-separated source
if the target is so, and a Noetherian source if the target is Noetherian. Open immersions are
locally of finite presentation. Over a locally Noetherian target, local finite type and local finite
presentation agree. The diagonal of a morphism that is locally of finite type is locally of finite
presentation.

## References

* [Stacks Project, Tag 0410](https://stacks.math.columbia.edu/tag/0410)
* [Stacks Project, Tag 04R3](https://stacks.math.columbia.edu/tag/04R3)
* [Stacks Project, Tag 04ZL](https://stacks.math.columbia.edu/tag/04ZL)
* [Stacks Project, Tag 06CN](https://stacks.math.columbia.edu/tag/06CN)
* [Stacks Project, Tag 06G4](https://stacks.math.columbia.edu/tag/06G4)
* [Stacks Project, Tag 06G5](https://stacks.math.columbia.edu/tag/06G5)
* [Stacks Project, Tag 084P](https://stacks.math.columbia.edu/tag/084P)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-! ### Quasi-compact and quasi-separated source -/

/-- If `f : X ⟶ Y` is of finite presentation and `Y` is quasi-separated, then `X` is
quasi-separated. -/
theorem isAbsolutelyQuasiSeparated_of_isFinitePresentation
    {f : X ⟶ Y} (hX : IsAlgebraicSpace B S hS X)
    (hYqs : IsAbsolutelyQuasiSeparated B S hS Y)
    (hf : IsFinitePresentation B S hS f) : IsAbsolutelyQuasiSeparated B S hS X :=
  isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS hX hYqs hf.2.2

/-- If `f : X ⟶ Y` is of finite presentation and `Y` is quasi-compact and quasi-separated, then `X`
is quasi-compact and quasi-separated. -/
@[stacks 06G5]
theorem qcqs_of_isFinitePresentation {f : X ⟶ Y}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hYqc : IsQuasiCompactSpace B S hS Y)
    (hYqs : IsAbsolutelyQuasiSeparated B S hS Y)
    (hf : IsFinitePresentation B S hS f) :
    IsQuasiCompactSpace B S hS X ∧ IsAbsolutelyQuasiSeparated B S hS X :=
  ⟨isQuasiCompactSpace_of_isFinitePresentation B S hS f hY hYqc hf,
    isAbsolutelyQuasiSeparated_of_isFinitePresentation B S hS hX hYqs hf⟩

/-! ### Noetherian source -/

/-- If `f : X ⟶ Y` is of finite presentation and `Y` is Noetherian, then `X` is Noetherian. -/
@[stacks 04ZL]
theorem isNoetherian_of_isFinitePresentation (f : X ⟶ Y)
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hf : IsFinitePresentation B S hS f) (hYnoeth : IsNoetherian B S hS Y) :
    IsNoetherian B S hS X :=
  have hqcqs := qcqs_of_isFinitePresentation B S hS hX hY hYnoeth.1 hYnoeth.2.1 hf
  ⟨hqcqs.1, hqcqs.2,
    isLocallyNoetherian_of_isLocallyOfFiniteType B S hS hX hY f
      (isLocallyOfFiniteType_of_isLocallyOfFinitePresentation B S hS hf.1) hYnoeth.2.2⟩

/-! ### Open immersions -/

/-- An open immersion of algebraic spaces is locally of finite presentation. -/
@[stacks 06CN]
theorem isLocallyOfFinitePresentation_of_isOpenImmersion {f : X ⟶ Y}
    (hf : IsOpenImmersion B S hS f) : IsLocallyOfFinitePresentation B S hS f := by
  have := isMultiplicative_presheaf_etale B S hS
  intro U V a b h ha hb hsq
  have : AlgebraicGeometry.Etale ((BigFppfOver.toScheme B S hS).map h) :=
    etale_of_etale_charts B S hS (a ≫ f) b
      (MorphismProperty.comp_mem _ a f ha (presheaf_etale_of_isOpenImmersion B S hS hf)) hb h hsq
  infer_instance

/-! ### Locally Noetherian target -/

/-- A morphism that is locally of finite type and whose target is locally Noetherian is locally of
finite presentation. See also [SGA, 3 VIA 2.5.4]. -/
@[stacks 06G4 "part (1)"]
theorem isLocallyOfFinitePresentation_of_isLocallyOfFiniteType
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y)
    (hN : HasEtaleLocalProperty B S hS Y (fun T : Scheme.{u} ↦ IsLocallyNoetherian T))
    (hf : IsLocallyOfFiniteType B S hS f) :
    IsLocallyOfFinitePresentation B S hS f := by
  obtain ⟨V, q, hqSurj, hqEtale, hV⟩ := hN
  obtain ⟨U, p, α, hcomm, hpSurj, hpEtale⟩ :=
    exists_surjective_etale_presentation_lift B S hS hX hY f V q hqSurj hqEtale
  refine (holdsOnEveryEtaleChart_iff_surjectiveChart B S hS
    (@AlgebraicGeometry.LocallyOfFinitePresentation.{u} : MorphismProperty Scheme.{u})
    LocallyOfFinitePresentation.isEtaleLocalOnSourceAndTarget hX hY f).mpr
    ⟨U, V, p, q, α, hpEtale, hqEtale, hpSurj, hcomm.symm, ?_⟩
  have := hf U V p q α hpEtale hqEtale hcomm.symm
  have := hV
  infer_instance

/-- A quasi-separated morphism of finite type whose target is locally Noetherian is of finite
presentation. -/
@[stacks 06G4 "part (2)"]
theorem isFinitePresentation_of_isFiniteType
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y)
    (hN : HasEtaleLocalProperty B S hS Y (fun T : Scheme.{u} ↦ IsLocallyNoetherian T))
    (hf : IsFiniteType B S hS f) (hqs : IsQuasiSeparated B S hS f) :
    IsFinitePresentation B S hS f :=
  ⟨isLocallyOfFinitePresentation_of_isLocallyOfFiniteType B S hS hX hY f hN hf.1, hf.2, hqs⟩

/-! ### The relative diagonal -/

/-- The second projection of `X ×_Y X` is locally of finite type if `X ⟶ Y` is. -/
private theorem isLocallyOfFiniteType_pullback_snd (f : X ⟶ Y)
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hf : IsLocallyOfFiniteType B S hS f) :
    IsLocallyOfFiniteType B S hS (pullback.snd f f) := by
  let Xs : AlgebraicSpaces B S hS := ⟨X, hX⟩
  let Ys : AlgebraicSpaces B S hS := ⟨Y, hY⟩
  let fs : Xs ⟶ Ys := ObjectProperty.homMk f
  exact (isLocallyOfFiniteType_isStableUnderBaseChange B S hS).of_isPullback
    (AlgebraicSpaces.isPullback_fiberProduct B S hS fs fs) hf

/-- The diagonal of a morphism that is locally of finite type is locally of finite presentation. See
also [EGA, IV 1.4.3.1], [EGA, IV 17.4.1.2]. -/
@[stacks 084P "the local assertion"]
theorem isLocallyOfFinitePresentation_pullbackDiagonal (f : X ⟶ Y)
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hf : IsLocallyOfFiniteType B S hS f) :
    IsLocallyOfFinitePresentation B S hS (pullback.diagonal f) :=
  isLocallyOfFinitePresentation_of_comp B S hS hX
    (isAlgebraicSpace_pullback B S hS f f hX hX hY) hX (pullback.diagonal f) (pullback.snd f f)
    (by simpa using isLocallyOfFinitePresentation_of_isEtale B S hS (isEtale_id B S hS X))
    (isLocallyOfFiniteType_pullback_snd B S hS f hX hY hf)

end AlgebraicGeometry.Space

end
