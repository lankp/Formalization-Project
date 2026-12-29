/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/StrictTransformIsoNearClosure.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Divisors.AdmissibleComposition
public import SchemeTheory.Divisors.AdmissibleExtension
public import SchemeTheory.Divisors.CompositeCentre
public import SchemeTheory.MoreOnFlatness.Blowup.DominatedByBlowup
public import SchemeTheory.Divisors.StrictTransformIsoOverOpen
public import SchemeTheory.MoreOnFlatness.Compactification.NagataInputs
public import SchemeTheory.MoreOnFlatness.ExtendingFromOpen.OpenImmersion
public import SchemeTheory.Divisors.IsomorphismOffCenter.Bijective
public import SchemeTheory.Divisors.EffectiveCartierComplement
public import Mathlib.AlgebraicGeometry.Morphisms.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.Coherent
public import Preliminaries.ModulesOnSites.Sheaf.ModuleTypesUnderEquivalence
public import SchemeTheory.Divisors.Transform.AffinePushforward
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.LocalCohomology.CoherentPushforwardCriteria.ClosedImmersionCoherence
public import Mathlib.Algebra.Algebra.Basic
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.CohomologyOfSchemes.PushforwardCoherent
public import SchemeTheory.Descent.Parasitic.FinitePushforward
public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
public import SchemeTheory.MoreOnFlatness.Etale.ElementaryNeighborhood.ProjectiveSections05ID
public import SchemeTheory.MoreOnFlatness.Etale.ElementaryNeighborhood.ProjectiveSectionsFlatAtPoint
public import SchemeTheory.MoreOnFlatness.Morphisms.Flat.PointwiseOpenLocus
public import SchemeTheory.MorphismsOfSchemes.ImmersionsAndAffine.AffineSpaceImmersion
public import SchemeTheory.MorphismsOfSchemes.FiniteTypeClosedInFinitePresentation.Basic
public import SchemeTheory.Divisors.StrictTransformModule
public import SchemeTheory.MoreOnFlatness.Flattening.EtaleLocalFlatteningDescent
public import SchemeTheory.MorphismsOfSchemes.Flat.QuasicoherentCriteria
public import SchemeTheory.PropertiesOfSchemes.Scheme.QuasicoherentSubobjectGluing.FiniteTypeCover
public import SchemeTheory.MoreOnFlatness.Flattening.GenericFibreFreeBlowup0811
public import SchemeTheory.MoreOnFlatness.Flattening.StrictTransformSchemeFlattening
public import SchemeTheory.MorphismsOfSchemes.FinitePresentation.Basic
public import SchemeTheory.MorphismsOfSchemes.Flat.AffinePushforward
public import SchemeTheory.MorphismsOfSchemes.Flat.IsoTransport
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorExactnessSheafify
public import SchemeTheory.CohomologyOfSchemes.AffinePushforward.Basic
public import SchemeTheory.Divisors.AdmissibleDominating
public import SchemeTheory.MorphismsOfSchemes.ClosedImmersionTFAE.Basic
public import SchemeTheory.LimitsOfSchemes.Descent.Finiteness.ClosedImmersionIntoFinitePresentation
public import SchemeTheory.Descent.Finiteness.PushforwardFinite
public import SchemeTheory.MorphismsOfSchemes.FinitePresentation.ClosedImmersion
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.BaseChange
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.LocalAtTarget
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.Finrank
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FiniteFlat
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Flat
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeOfRank
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Finite
public import SchemeTheory.LimitsOfSchemes.ProperImageSystemModels
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.BaseChange
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.Degree
public import SchemeTheory.MoreOnFlatness.MoreMorphisms.AlmostBlowUp.IsomorphismAwayFromCenter
public import SchemeTheory.MoreOnFlatness.Morphisms.Flat.FinitePresentationFromDenseOpen
public import SchemeTheory.PropertiesOfSchemes.FiniteTypeIdealSheafOfOpen
public import SchemeTheory.Divisors.CompositionScheme
public import SchemeTheory.MoreOnFlatness.Topologies.BlowUpSquares.Shrinking
public import SchemeTheory.MoreOnFlatness.Compactification.StrictTransformOpenSubscheme
public import SchemeTheory.Divisors.ReesAlgebra.Proper
public import SchemeTheory.MorphismsOfSchemes.ImmersionsAndAffine.SchemeTheoreticImage
public import SchemeTheory.MoreOnFlatness.Blowup.Separation
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerCoherence
public import Preliminaries.ModulesOnSites.Sheaf.TensorExteriorSymmetricAlgebras
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FinitePresentationStalk
public import Preliminaries.SheavesOfModules.Perfect.ResolutionProperty
public import Mathlib.AlgebraicGeometry.AffineScheme
public import SchemeTheory.MorphismsOfSchemes.PullbackExtension.Basic
public import SchemeTheory.PropertiesOfSchemes.TensorSectionPower.Basic
public import SchemeTheory.PropertiesOfSchemes.NonvanishingOpen.Basic
public import SchemeTheory.PropertiesOfSchemes.SectionExtensionNoAmple.Annihilator
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import SchemeTheory.PropertiesOfSchemes.TensorSectionProduct.Basic
public import SchemeTheory.Divisors.SectionPowerOpen
public import SchemeTheory.Divisors.InvertibleSheafGeneral
public import SchemeTheory.ConstructionsOfSchemes.CommonDegreeTwist.AffineSectionBasis
public import SchemeTheory.PropertiesOfSchemes.AffineNonvanishing.Basic
public import SchemeTheory.PropertiesOfSchemes.Ample.Defs
public import Mathlib.Topology.Sets.OpenCover
public import SchemeTheory.MorphismsOfSchemes.RelativeVeryAmple.TensorPower
public import SchemeTheory.PropertiesOfSchemes.NonvanishingPullback.Nonvanishing
public import SchemeTheory.PropertiesOfSchemes.SectionExtension.Multiplication
public import SchemeTheory.MorphismsOfSchemes.RelativeAmple.Basic
public import SchemeTheory.MorphismsOfSchemes.QuasiAffineSource.Basic
public import SchemeTheory.LimitsOfSchemes.LimitFPObjectDescent.Approximation
public import SchemeTheory.LimitsOfSchemes.EventualLimitProperties.Basic
public import SchemeTheory.MoreOnMorphisms.Morphisms.Affine.QuasiAffineQuasiFinite
public import SchemeTheory.MorphismsOfSchemes.FinitePresentationPoint
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
public import Mathlib.AlgebraicGeometry.ResidueField
public import SchemeTheory.Schemes.BaseChange.Points
public import SchemeTheory.Schemes.ResidueFieldMapFromSpec
public import Preliminaries.SheavesOfModules.BlowupAmpleFamily.Coproduct
public import Mathlib.AlgebraicGeometry.Noetherian
public import SchemeTheory.Schemes.Limits.ReducedInducedSubscheme
public import SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.ResidueFieldMap
public import SchemeTheory.MorphismsOfSchemes.ProperComplementExtension
public import SchemeTheory.PropertiesOfSchemes.AmpleBridge.Basic
public import SchemeTheory.PropertiesOfSchemes.AmplePullback.Basic
public import SchemeTheory.Divisors.CodimOneSubscheme.ProjHeightOne
public import SchemeTheory.ConstructionsOfSchemes.ProjAmple.DegreeOneCover
public import SchemeTheory.Divisors.RelativeProjSituation.QuasiCompact
public import SchemeTheory.ConstructionsOfSchemes.TwistMapsInvertible.Absolute
public import SchemeTheory.ConstructionsOfSchemes.TwistMapsInvertible.Local
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwist
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistTransition
public import SchemeTheory.PropertiesOfSchemes.AmpleTransport.Basic
public import SchemeTheory.Divisors.DivisorFlatPullback.Basic
public import SchemeTheory.PropertiesOfSchemes.AmplePredicateBridge.Basic
public import SchemeTheory.Divisors.CanonicalSectionNonvanishing
public import SchemeTheory.Divisors.LocallyPrincipalComplementAffine
public import SchemeTheory.PropertiesOfSchemes.ExtendFiniteType.QuasiCompactOpenIdeal
public import SchemeTheory.PropertiesOfSchemes.GenericPoints
public import SchemeTheory.MoreOnFlatness.BlowUpSquare.GraphConstruction

/-!
# Tag 0F3W: a blowup making the strict transform an isomorphism near a closure

Let `f : X ⟶ Y` be a proper morphism of quasi-compact, quasi-separated schemes, let `V ⊆ Y` be a
quasi-compact open and let `T ⊆ V` be closed in `V`. If `f` is an isomorphism over an open
neighbourhood of `T` inside `V`, then there is a `V`-admissible blowup of `Y` along which the
strict transform of `f` becomes an isomorphism over an open neighbourhood of the closure of the
inverse image of `T`.

## Main results

The tag itself, under exactly the source's hypotheses, is
`AlgebraicGeometry.exists_isAdmissibleBlowup_strictTransform_isIso_near_closure`.

Along the way, and of independent use:

* `AlgebraicGeometry.exists_centre_support_eq_compl_dominating`: every `V`-admissible blowup is
  dominated by the blowup of a centre supported on *exactly* the complement of `V`, by
  multiplying its centre with one supported there ([Stacks, Tag 080A]).

## Implementation notes

The source's proof: let `T'` be the complement in `V` of the largest open over which `f` is an
isomorphism, so `T` and `T'` are disjoint closed subsets of the spectral space `V`; enlarge them
to disjoint *constructible* closed subsets; separate their closures by a `V`-admissible blowup
`b₁ : Y₁ ⟶ Y` ([Stacks, Tag 0F3V]); over `Y₀ = Y₁ ∖ closure T'` the morphism is an isomorphism
on the part lying over `V`, so [Stacks, Tag 081S] — here used through [Stacks, Tag 081T], which
packages its conclusion as a dominating blowup — gives a blowup of a quasi-compact open `K` of
`Y₁` squeezed between the closure of the inverse image of `T` and `Y₀`; [Stacks, Tag 080M]
extends that blowup of `K` to one of `Y₁`; and [Stacks, Tag 080L] composes it with `b₁`.

Where the source says "after replacing `Y` by a `V`-admissible blowup", the Lean proof keeps
`Y₁` and `Y` apart and composes at the end, which is what makes [Stacks, Tag 080L] an explicit
input here.

## References

* [Stacks Project, Tag 0F3W](https://stacks.math.columbia.edu/tag/0F3W)
* [Stacks Project, Tag 0F3V](https://stacks.math.columbia.edu/tag/0F3V)
* [Stacks Project, Tag 081T](https://stacks.math.columbia.edu/tag/081T)
* [Stacks Project, Tag 080M](https://stacks.math.columbia.edu/tag/080M)
* [Stacks Project, Tag 080L](https://stacks.math.columbia.edu/tag/080L)
* [Stacks Project, Tag 080A](https://stacks.math.columbia.edu/tag/080A)
* [Stacks Project, Tag 07ZU](https://stacks.math.columbia.edu/tag/07ZU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-! ### The strict transform over an open the blowup is dominated over -/

/-- The kernel of an open immersion is unchanged by pulling the open back along another open
immersion: both sides have the same ideal over every affine open, by
`AlgebraicGeometry.Scheme.ker_ideal_of_isPullback_of_isOpenImmersion` applied to the cartesian
square of the restriction. -/
theorem ker_comap_opens_ι {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] (U : Y.Opens)
    [QuasiCompact U.ι] : U.ι.ker.comap f = (f ⁻¹ᵁ U).ι.ker := by
  ext W
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
    Scheme.ker_ideal_of_isPullback_of_isOpenImmersion U.ι (f ⁻¹ᵁ U).ι (f ∣_ U) f
      (isPullback_morphismRestrict f U).flip]

/-- **A section of `p` identifies the scheme-theoretic closure of the inverse image of a
scheme-theoretically dense open with the closed subscheme cut out by the section.** Over such an
open `U` the morphism `p` is an isomorphism, so the inverse image of `U` factors as `U` followed
by the section; the kernel of that composite is the kernel of the section. -/
theorem ker_preimage_eq_ker_of_section {X Y : Scheme.{u}} (p : X ⟶ Y) (j : Y ⟶ X)
    (hj : j ≫ p = 𝟙 Y) (U : Y.Opens) [IsIso (p ∣_ U)] (hU : U.ι.ker = ⊥) :
    (p ⁻¹ᵁ U).ι.ker = j.ker := by
  have H := isPullback_morphismRestrict p U
  have hw : (𝟙 U.toScheme) ≫ U.ι = (U.ι ≫ j) ≫ p := by
    rw [Category.assoc, hj, Category.comp_id, Category.id_comp]
  have hq₁ : H.lift (𝟙 U.toScheme) (U.ι ≫ j) hw ≫ (p ∣_ U) = 𝟙 U.toScheme := H.lift_fst _ _ _
  have hq₂ : H.lift (𝟙 U.toScheme) (U.ι ≫ j) hw ≫ (p ⁻¹ᵁ U).ι = U.ι ≫ j := H.lift_snd _ _ _
  have hq : (p ∣_ U) ≫ H.lift (𝟙 U.toScheme) (U.ι ≫ j) hw = 𝟙 _ := by
    rw [← cancel_mono (p ∣_ U), Category.assoc, hq₁, Category.id_comp, Category.comp_id]
  have heq : (p ∣_ U) ≫ U.ι ≫ j = (p ⁻¹ᵁ U).ι := by
    rw [← hq₂, ← Category.assoc, hq, Category.id_comp]
  rw [← heq, Scheme.Hom.ker_comp_of_isIso, Scheme.Hom.ker_comp, hU,
    Scheme.IdealSheafData.map_bot]

/-- **The closed subscheme cut out by the inverse image of a scheme-theoretically dense open maps
isomorphically to the base when `p` has a section there.** Its ideal is the kernel of the
section, which is a closed immersion, so the two closed subschemes agree. -/
theorem isIso_subschemeι_comp_of_section {X Y : Scheme.{u}} (p : X ⟶ Y) (j : Y ⟶ X)
    [IsClosedImmersion j] (hj : j ≫ p = 𝟙 Y) (U : Y.Opens) [IsIso (p ∣_ U)]
    (hU : U.ι.ker = ⊥) : IsIso ((p ⁻¹ᵁ U).ι.ker.subschemeι ≫ p) := by
  have hJ : (p ⁻¹ᵁ U).ι.ker = j.ker := ker_preimage_eq_ker_of_section p j hj U hU
  have hker : (p ⁻¹ᵁ U).ι.ker.subschemeι.ker = j.ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι, hJ]
  have hle : j.ker ≤ (p ⁻¹ᵁ U).ι.ker.subschemeι.ker := hker.ge
  have hfac : IsClosedImmersion.lift j (p ⁻¹ᵁ U).ι.ker.subschemeι hle ≫ j =
      (p ⁻¹ᵁ U).ι.ker.subschemeι := IsClosedImmersion.lift_fac _ _ _
  have _ : IsIso (IsClosedImmersion.lift j (p ⁻¹ᵁ U).ι.ker.subschemeι hle) :=
    IsClosedImmersion.isIso_of_ker_eq _ j _ hfac hker
  rw [← hfac, Category.assoc, hj, Category.comp_id]
  infer_instance

/-- A morphism which has an isomorphism as a base change along an open immersion is an
isomorphism over that open. -/
theorem isIso_morphismRestrict_of_isPullback {X Y Z : Scheme.{u}} (f : X ⟶ Y) (V : Y.Opens)
    (g : Z ⟶ V.toScheme) (j : Z ⟶ X) (H : IsPullback g j V.ι f) [IsIso g] : IsIso (f ∣_ V) := by
  have h : IsIso (pullback.snd f V.ι) := by
    refine (isIso_comp_left_iff H.flip.isoPullback.hom _).mp ?_
    simpa only [IsPullback.isoPullback_hom_snd] using (inferInstance : IsIso g)
  refine (isIso_comp_left_iff (pullbackRestrictIsoRestrict f V).hom _).mp ?_
  rwa [pullbackRestrictIsoRestrict_hom_morphismRestrict]

/-- **The closed subscheme cut out by the inverse image of an open `U` is an isomorphism over an
open `V` that `p` is dominated over.** A morphism `g : V ⟶ X` with `g ≫ p = V.ι` is a section of
`p ∣_ V`, hence a closed immersion because `p` is separated; the previous lemma applies over `V`,
and the two closed subschemes form a cartesian square over the one downstairs. -/
theorem isIso_subschemeι_comp_morphismRestrict_of_section {X Y : Scheme.{u}} (p : X ⟶ Y)
    [IsSeparated p] (U V : Y.Opens) [QuasiCompact (p ⁻¹ᵁ U).ι] (g : V.toScheme ⟶ X)
    (hg : g ≫ p = V.ι) [IsIso ((p ∣_ V) ∣_ (V.ι ⁻¹ᵁ U))] (hU : (V.ι ⁻¹ᵁ U).ι.ker = ⊥) :
    IsIso (((p ⁻¹ᵁ U).ι.ker.subschemeι ≫ p) ∣_ V) := by
  have H := isPullback_morphismRestrict p V
  obtain ⟨s, hj⟩ : ∃ s : V.toScheme ⟶ (p ⁻¹ᵁ V).toScheme, s ≫ (p ∣_ V) = 𝟙 _ :=
    ⟨H.lift (𝟙 V.toScheme) g (by rw [Category.id_comp, hg]), H.lift_fst _ _ _⟩
  have _ : IsClosedImmersion (s ≫ (p ∣_ V)) := by
    rw [hj]
    infer_instance
  have _ : IsClosedImmersion s := IsClosedImmersion.of_comp s (p ∣_ V)
  -- the two kernels, downstairs on `X` and upstairs on the inverse image of `V`
  have hpre : (p ∣_ V) ⁻¹ᵁ (V.ι ⁻¹ᵁ U) = (p ⁻¹ᵁ V).ι ⁻¹ᵁ (p ⁻¹ᵁ U) := by
    rw [← Scheme.Hom.comp_preimage, morphismRestrict_ι, Scheme.Hom.comp_preimage]
  have hJ : (p ⁻¹ᵁ U).ι.ker.comap (p ⁻¹ᵁ V).ι = ((p ∣_ V) ⁻¹ᵁ (V.ι ⁻¹ᵁ U)).ι.ker := by
    rw [ker_comap_opens_ι, hpre]
  have hle : (p ⁻¹ᵁ U).ι.ker ≤ ((p ∣_ V) ⁻¹ᵁ (V.ι ⁻¹ᵁ U)).ι.ker.map (p ⁻¹ᵁ V).ι :=
    Scheme.IdealSheafData.le_map_iff_comap_le.mpr hJ.le
  have H' : IsPullback ((p ∣_ V) ⁻¹ᵁ (V.ι ⁻¹ᵁ U)).ι.ker.subschemeι
      (Scheme.IdealSheafData.subschemeMap _ _ (p ⁻¹ᵁ V).ι hle) (p ⁻¹ᵁ V).ι
      (p ⁻¹ᵁ U).ι.ker.subschemeι :=
    isPullback_of_isClosedImmersion _ _ _ _
      (Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ hle).symm
      (by simpa only [Scheme.IdealSheafData.ker_subschemeι] using hJ)
  have _ : IsIso (((p ∣_ V) ⁻¹ᵁ (V.ι ⁻¹ᵁ U)).ι.ker.subschemeι ≫ (p ∣_ V)) :=
    isIso_subschemeι_comp_of_section (p ∣_ V) s hj (V.ι ⁻¹ᵁ U) hU
  exact isIso_morphismRestrict_of_isPullback _ V _ _ (H'.paste_horiz H)

/-! ### Admissible blowups: the centre with full support -/

/-- **A `V`-admissible blowup is dominated by the blowup of a centre supported on exactly the
complement of `V`.** Multiply the centre `J` exhibiting the given blowup by a finite-type centre
`K` supported on all of `V ᶜ`: the product is finitely presented with support the union, which is
`Vᶜ`, and by [Stacks, Tag 080A] its blowup factors through the blowup in `J`.

The conclusion of [Stacks, Tag 0F3W] asks for a centre, and the proof needs its support to be
exactly `Vᶜ` so that the inverse image of `V` is precisely the complement of the exceptional
divisor. -/
theorem exists_centre_support_eq_compl_dominating {X Y : Scheme.{u}} [CompactSpace X]
    [QuasiSeparatedSpace X] (V : X.Opens) (hV : IsCompact (V : Set X)) (b : Y ⟶ X)
    (hb : DCAG.Blowup.IsAdmissibleBlowup V b) :
    ∃ I : X.IdealSheafData, FinitePresentation I.subschemeι ∧
      (I.support : Set X) = (V : Set X)ᶜ ∧
        ∃ g : blowUp I ⟶ Y, g ≫ b = blowUpToBase I := by
  obtain ⟨J, hJ, hJV, e, he⟩ := (DCAG.Blowup.isAdmissibleBlowup_iff V b).mp hb
  obtain ⟨K, hK, hKV⟩ := exists_isFiniteType_support_eq_compl X V hV
  refine ⟨J * K, finitePresentation_mul_subschemeι J K hJ hK, ?_, ?_⟩
  · rw [Scheme.IdealSheafData.support_mul, TopologicalSpace.Closeds.coe_sup, hKV]
    exact Set.union_eq_right.mpr fun x hx hVx ↦ Set.disjoint_left.mp hJV hVx hx
  · have he' : e.inv ≫ b = blowUpToBase J := by rw [← he, Iso.inv_hom_id_assoc]
    have hw : (blowUpMulIso J K).inv.left ≫
        blowUpToBase (K.comap (blowUpToBase J)) ≫ blowUpToBase J = blowUpToBase (J * K) := by
      simpa only [Over.mk_hom, Category.assoc] using Over.w (blowUpMulIso J K).inv
    refine ⟨(blowUpMulIso J K).inv.left ≫
      blowUpToBase (K.comap (blowUpToBase J)) ≫ e.inv, ?_⟩
    simpa only [Category.assoc, he'] using hw

/-! ### Tag 0F3W -/

/-- Restricting to `V` and then to the part of `V` lying over `U` is an isomorphism as soon as
the morphism is one over an open containing `V ⊓ U`: the double restriction is isomorphic, as an
arrow, to the single restriction to `V ⊓ U`. -/
theorem isIso_morphismRestrict_morphismRestrict_of_inf_le {X Y : Scheme.{u}} (f : X ⟶ Y)
    (U V W : Y.Opens) (h : V ⊓ U ≤ W) (hW : IsIso (f ∣_ W)) :
    IsIso ((f ∣_ V) ∣_ (V.ι ⁻¹ᵁ U)) := by
  refine (Arrow.isIso_iff_isIso_of_isIso (morphismRestrictRestrict f V (V.ι ⁻¹ᵁ U)).hom).mpr ?_
  refine isIso_morphismRestrict_of_le f (V := W) ?_ hW
  rintro y ⟨x, hx, rfl⟩
  exact h ⟨x.2, hx⟩

end AlgebraicGeometry

end
