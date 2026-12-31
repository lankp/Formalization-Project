/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/StrictTransformIsoNearClosure.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.DerivedPullbackOfKFlat
public import Preliminaries.CohomologyOfSheaves.MayerVietoris.ExtSequence
public import Preliminaries.CohomologyOfSheaves.Perfect.PseudoCoherentComplex.RestrictHomology
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.LocalPerfectness
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.OpcyclesFinitePresentation
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.PerfectDerivedPullback
public import Preliminaries.DerivedCategories.AdjointsForExactFunctors
public import Preliminaries.DerivedCategories.Duality.QuasiCoherentPushforwardAdjoint
public import Preliminaries.ModulesOnSites.Sheaf.EtaSheafFunctor
public import Preliminaries.ModulesOnSites.Sheaf.FlatIdealTorsionFree
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Characterization
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FiniteType
public import Preliminaries.ModulesOnSites.Sheaf.ModuleTypesUnderEquivalence
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardFullyFaithful.PullbackModuleFunctor
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposEquivalencePullback
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackModulesComp
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPushforwardComp
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceKernels
public import Preliminaries.ModulesOnSites.Sheaf.SiteFiniteTypeBridge
public import Preliminaries.ModulesOnSites.Sheaf.TensorPowerRestrictOpen
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackFiniteType
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackPresentationAssembly
public import Preliminaries.ModulesOnSites.Simplicial.ComponentRingedTopos.CommRingPullback
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.Invertible
public import Preliminaries.MoreOnAlgebra.Dualizing.LocalizationCriterion
public import Preliminaries.MoreOnAlgebra.Essential
public import Preliminaries.MoreOnAlgebra.Module.Injective.Polynomial
public import Preliminaries.MoreOnAlgebra.RelativePseudoCoherentPolynomial
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.SheavesOfModules.BlowupAmpleFamily.Coproduct
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.RankDecomposition
public import Preliminaries.SheavesOfModules.Perfect.ResolutionProperty
public import SchemeTheory.CohomologyOfSchemes.AffineVanishingQuasicoherentComplex
public import SchemeTheory.CohomologyOfSchemes.CoherentOfFiniteType
public import SchemeTheory.CohomologyOfSchemes.FiniteDirectImageCoherent.Basic
public import SchemeTheory.CohomologyOfSchemes.ProperLimitStage.NoetherianChow
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceCoordinates
public import SchemeTheory.ConstructionsOfSchemes.FiniteLocallyFree.Pullback
public import SchemeTheory.ConstructionsOfSchemes.ProjAmple.DegreeOneCover
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistTransition
public import SchemeTheory.ConstructionsOfSchemes.RestrictIso
public import SchemeTheory.Divisors.AdmissibleDominating
public import SchemeTheory.Divisors.CanonicalSectionNonvanishing
public import SchemeTheory.Divisors.CodimOneSubscheme.ProjHeightOne
public import SchemeTheory.Divisors.CompositeCentre
public import SchemeTheory.Divisors.InvertibleSheafGeneral
public import SchemeTheory.Divisors.MeromorphicQuasicoherent.Product
public import SchemeTheory.LimitsOfSchemes.AffineBaseCohomology
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Finite
public import SchemeTheory.LimitsOfSchemes.FiniteTypeClosedInFinitePresentation.Glueing
public import SchemeTheory.LimitsOfSchemes.ProperImageSystemModels
public import SchemeTheory.MoreOnFlatness.Compactification.NagataInputs
public import SchemeTheory.MoreOnFlatness.Divisors.EtaQuasicoherent
public import SchemeTheory.MoreOnFlatness.Topologies.BlowUpSquares.Shrinking
public import SchemeTheory.MoreOnMorphisms.Morphisms.Affine.QuasiAffineQuasiFinite
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.AffinePairDerivedSections
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.StandardOpenSideCondition
public import SchemeTheory.MoreOnMorphisms.PseudoCoherentMorphism.Composition
public import SchemeTheory.MorphismsOfSchemes.Birational.GenericBaseChange
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.Degree
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.Finrank
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.BaseChange
public import SchemeTheory.MorphismsOfSchemes.ProperComplementExtension
public import SchemeTheory.MorphismsOfSchemes.PullbackExtension.Basic
public import SchemeTheory.PropertiesOfSchemes.AmplePredicateBridge.Basic
public import SchemeTheory.PropertiesOfSchemes.FiniteTypeIdealSheafOfOpen
public import SchemeTheory.Varieties.ClosedCoverGlue.Sections

/-!
# Strict transforms that are isomorphisms near a section

A closed subscheme given by the inverse image of an open under a morphism `p` with a section is
isomorphic to the base. This gives opens over which the strict transform of a morphism is an
isomorphism.

## Main results

* `AlgebraicGeometry.isIso_subschemeι_comp_morphismRestrict_of_section`: the closure of the inverse
  image of `U` is isomorphic to the base over an open with a section of `p`.
* `AlgebraicGeometry.exists_centre_support_eq_compl_dominating`: every `V`-admissible blowup is
  dominated by the blowup in a center with support the complement of `V`.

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

/-! ### Morphisms with a section -/

/-- The ideal of the closure of an open commutes with restriction to an open subscheme. -/
theorem ker_comap_opens_ι {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] (U : Y.Opens)
    [QuasiCompact U.ι] : U.ι.ker.comap f = (f ⁻¹ᵁ U).ι.ker := by
  ext W
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
    Scheme.ker_ideal_of_isPullback_of_isOpenImmersion U.ι (f ⁻¹ᵁ U).ι (f ∣_ U) f
      (isPullback_morphismRestrict f U).flip]

/-- Let `j` be a section of `p` and `U` a scheme-theoretically dense open over which `p` is an
isomorphism. The closure of `p⁻¹ U` is given by the ideal of `j`. -/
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

/-- Let `j` be a section of `p`, a closed immersion, and `U` a scheme-theoretically dense open over
which `p` is an isomorphism. Then `p` maps the closure of `p⁻¹ U` isomorphically to the base. -/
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

/-- If the base change of `f` to an open is an isomorphism, then `f` is an isomorphism over that
open. -/
theorem isIso_morphismRestrict_of_isPullback {X Y Z : Scheme.{u}} (f : X ⟶ Y) (V : Y.Opens)
    (g : Z ⟶ V.toScheme) (j : Z ⟶ X) (H : IsPullback g j V.ι f) [IsIso g] : IsIso (f ∣_ V) := by
  have h : IsIso (pullback.snd f V.ι) := by
    refine (isIso_comp_left_iff H.flip.isoPullback.hom _).mp ?_
    simpa only [IsPullback.isoPullback_hom_snd] using (inferInstance : IsIso g)
  refine (isIso_comp_left_iff (pullbackRestrictIsoRestrict f V).hom _).mp ?_
  rwa [pullbackRestrictIsoRestrict_hom_morphismRestrict]

/-- Let `p` be separated with a section over an open `V`, and `U` an open whose part in `V` is
scheme-theoretically dense, with `p` an isomorphism over it. Then `p` maps the closure of `p⁻¹ U`
isomorphically to the base over `V`. -/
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

/-! ### Centers with support the complement of an open -/

/-- Let `V` be a quasi-compact open of a quasi-compact and quasi-separated scheme `X`. Every
`V`-admissible blowup is dominated by the blowup in a center of finite presentation with support the
complement of `V`. -/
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

/-- If `f` is an isomorphism over an open that contains `V ∩ U`, then its restriction to `V` is an
isomorphism over the part of `U` in `V`. -/
theorem isIso_morphismRestrict_morphismRestrict_of_inf_le {X Y : Scheme.{u}} (f : X ⟶ Y)
    (U V W : Y.Opens) (h : V ⊓ U ≤ W) (hW : IsIso (f ∣_ W)) :
    IsIso ((f ∣_ V) ∣_ (V.ι ⁻¹ᵁ U)) := by
  refine (Arrow.isIso_iff_isIso_of_isIso (morphismRestrictRestrict f V (V.ι ⁻¹ᵁ U)).hom).mpr ?_
  refine DCAG.RestrictIso.isIso_morphismRestrict_of_le f (Ω := W) ?_ hW
  rintro y ⟨x, hx, rfl⟩
  exact h ⟨x.2, hx⟩

end AlgebraicGeometry

end
