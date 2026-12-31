/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleDegreeCriterion/CurveSection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicTopology.SimplexCategory.MorphismProperty
public import Mathlib.AlgebraicTopology.SimplicialSet.Coskeletal
public import Mathlib.CategoryTheory.Bicategory.InducedBicategory
public import Mathlib.CategoryTheory.Bicategory.Modification.Lax
public import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Preliminaries.Categories.TwoFibreProductOver
public import Preliminaries.CohomologyOfSheaves.Sheaves.Functors.Module.FlatPullback
public import Preliminaries.CohomologyOnSites.HigherDirectImage.FilteredColimits
public import Preliminaries.ModulesOnSites.Sheaf.PullbackEssentiallySmall
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposEquivalencePullback
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposModulesCompIso
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposTwoMorphism
public import Preliminaries.ModulesOnSites.Sheaf.ToposCommRingForget
public import Preliminaries.ModulesOnSites.Sheaf.ToposModuleRestriction
public import Preliminaries.ModulesOnSites.Sheaf.ToposRingImageComposition
public import Preliminaries.ModulesOnSites.Sites.Cohomology.DerivedPushforward.PullbackAdjunction
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentOnSiteOfPresentation
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.QuasiCompactCoproductSections
public import Preliminaries.SitesAndSheaves.Descent.IsStack.PullbackFiberComp
public import Preliminaries.SitesAndSheaves.Gerbe.Equivalence
public import Preliminaries.SitesAndSheaves.InheritedTopology.Functoriality
public import Preliminaries.SitesAndSheaves.Topos.ToposMorphismDefs
public import SchemeTheory.CohomologyOfSchemes.AffineBaseChangeIso.Affine
public import SchemeTheory.CohomologyOfSchemes.AmpleDegreeCriterion.CohomologicalCriterion
public import SchemeTheory.CohomologyOfSchemes.ColimitsHigherDirect.HigherDirectImage
public import SchemeTheory.CohomologyOfSchemes.FlatBaseChangeCohomology.AffineDegreeZero.Modules
public import SchemeTheory.CohomologyOfSchemes.RelativeCech.Basic
public import SchemeTheory.Descent.AssociatedModule.FullOnFree
public import SchemeTheory.Descent.AssociatedModule.FullyFaithful
public import SchemeTheory.Descent.AssociatedModule.GlobalGenerators
public import SchemeTheory.Descent.AssociatedModule.UnitFree
public import SchemeTheory.Descent.FlatBaseChange.Descent
public import SchemeTheory.Descent.FlatBaseChangeComparison
public import SchemeTheory.Descent.ModuleFiniteness.FiniteType
public import SchemeTheory.Descent.Stacks.Quasicoherent.Descent.AssociatedModuleColimits
public import SchemeTheory.GroupoidSchemes.CoherentColimit
public import SchemeTheory.GroupoidSchemes.Modules.CoherentPullbackPushforward
public import SchemeTheory.GroupoidSchemes.Stabilizer.OverPullbackLeft
public import SchemeTheory.MoreOnGroupoidSchemes.GroupoidInverse
public import SchemeTheory.PropertiesOfSchemes.AlgebraFibreProductQcoh.Basic
public import SchemeTheory.PropertiesOfSchemes.AmplePredicateBridge.Basic
public import SchemeTheory.PropertiesOfSchemes.FiniteTypePullbackScheme
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeSubobjectColimit
public import SchemeTheory.TopologiesOnSchemes.Fppf.SieveToFamily
public import SchemeTheory.Varieties.AmpleDegreeCriterion.CurveInputs
public import SchemeTheory.Varieties.AmpleReducedDimensionOne.Extension
public import SchemeTheory.Varieties.Cohomology.ZeroDimensionalSupport.Vanishing

/-!
# A section of a tensor power with affine nonvanishing open

Let `X` be a proper curve over a field `k` and `𝓛` an invertible `𝒪_X`-module of positive degree.
Then some positive tensor power of `𝓛` has a global section whose nonvanishing open is nonempty and
affine. The section vanishes on the complement `Z` of an affine open subset; it exists, because the
dimension of `Γ(X, 𝓛^{⊗ n})` grows with `n`, while that of the sections of the restriction of
`𝓛^{⊗ n}` to the zero-dimensional scheme `Z` does not.

## Main definitions

The elided prefix is `AlgebraicGeometry`.

* `tensorPushforwardUnitIsoPushforwardPullback`: the isomorphism `(i_*𝒪_Z) ⊗ 𝒫 ≅ i_*i^*𝒫` for a
  closed immersion `i : Z ⟶ X`.

## Main results

* `isCoherent_pushforward_unit`: `i_*𝒪_Z` is coherent if `X` is locally Noetherian.
* `topologicalKrullDim_supp_pushforward_le`: the support of `i_*𝒢` has at most the dimension of the
  image of `i`.
* `isCoherent_pushforward_pullback`: `i_*i^*𝒫` is coherent for `𝒫` invertible.
* `finrank_cohomologyOverField_zero_pushforward_pullback_eq`: `dim_k Γ(X, i_*i^*𝒫)` does not
  depend on the invertible module `𝒫` if the image of `i` has dimension at most zero.
* `exists_ne_zero_unit_app_top_eq_zero`: if `dim_k Γ(X, i_*i^*𝒫) < dim_k Γ(X, 𝒫)`, then `𝒫` has a
  nonzero global section that vanishes on `Z`.
* `hasAffinePowerOfDegreePos_of_isCurve`: the section of a positive tensor power of `𝓛`.

## References

* [Stacks Project, Tag 0B5X](https://stacks.math.columbia.edu/tag/0B5X)
* [Stacks Project, Tag 0AYT](https://stacks.math.columbia.edu/tag/0AYT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.SheafOfModules (nonvanishingLocus nonvanishingOpen sectionsOfTop)
open DCAG.SheafOfModules.TensorPower (tensorPower isInvertible_tensorPower)

universe u

namespace AlgebraicGeometry

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-! ### The direct image of the structure sheaf of a closed subscheme -/

/-- The direct image of `𝒪_Z` along a closed immersion `Z ⟶ X` into a locally Noetherian scheme is
coherent. -/
theorem isCoherent_pushforward_unit [IsLocallyNoetherian X] {Z : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] :
    _root_.SheafOfModules.IsCoherent
      ((Scheme.Modules.pushforward i).obj (SheafOfModules.unit Z.ringCatSheaf)) :=
  have _ : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian i
  have _ : _root_.SheafOfModules.IsCoherent (SheafOfModules.unit Z.ringCatSheaf) :=
    DCAG.AlgebraicGeometry.CoherenceCriteria.structureSheaf_isCoherent Z
  DCAG.AlgebraicGeometry.FiniteDirectImageCoherent.isCoherent_pushforward_of_isFinite i _

/-- The support of the direct image of a module along a closed immersion has at most the dimension
of the image of the immersion. -/
theorem topologicalKrullDim_supp_pushforward_le {Z : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] (G : Z.Modules) :
    topologicalKrullDim
        (_root_.SheafOfModules.supp ((Scheme.Modules.pushforward i).obj G)) ≤
      topologicalKrullDim (Set.range i.base) := by
  refine _root_.topologicalKrullDim_le_of_subset ?_
  rw [supp_pushforward_of_isClosedImmersion]
  exact Set.image_subset_range _ _

/-! ### The projection formula at the structure sheaf -/

/-- The projection formula for the structure sheaf: the isomorphism `(i_*𝒪_Z) ⊗ 𝒫 ≅ i_*i^*𝒫` for a
closed immersion `i : Z ⟶ X` and an `𝒪_X`-module `𝒫`. -/
def tensorPushforwardUnitIsoPushforwardPullback {Z : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] (P : X.Modules) :
    (((DCAG.SheafOfModules.Tensor.sheafTensor
      ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).obj
      (((Scheme.Modules.pushforward i).obj (SheafOfModules.unit Z.ringCatSheaf)))).obj (P)) ≅
      (Scheme.Modules.pullback i ⋙ Scheme.Modules.pushforward i).obj P :=
  DCAG.AffineProjectionFormula.closedImmersionProjectionFormulaIso i
      (SheafOfModules.unit Z.ringCatSheaf) P ≪≫
    (Scheme.Modules.pushforward i).mapIso
      (DCAG.SheafOfModules.Invertible.tensorProductLeftUnitor Z.presheaf Z.ringCatSheaf.2
        ((Scheme.Modules.pullback i).obj P))

/-- Let `i : Z ⟶ X` be a closed immersion into a locally Noetherian scheme and let `𝒫` be an
invertible `𝒪_X`-module. Then `i_*i^*𝒫` is coherent. -/
theorem isCoherent_pushforward_pullback [IsLocallyNoetherian X] {Z : Scheme.{u}}
    (i : Z ⟶ X) [IsClosedImmersion i] (P : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 P] :
    _root_.SheafOfModules.IsCoherent
      ((Scheme.Modules.pullback i ⋙ Scheme.Modules.pushforward i).obj P) :=
  have _ := isCoherent_pushforward_unit i
  GroupoidScheme.isCoherent_of_iso (tensorPushforwardUnitIsoPushforwardPullback i P)
    (SheafOfModules.isCoherent_tensorSheaf_of_isInvertible X _ P)

/-! ### The global sections of `i_*i^*𝒫` do not grow -/

/-- Let `X` be proper over a field `k` and let `i : Z ⟶ X` be a closed immersion whose image has
dimension at most zero. Then `dim_k Γ(X, i_*i^*𝒫) = dim_k Γ(X, i_*𝒪_Z)` for every invertible
`𝒪_X`-module `𝒫`. -/
theorem finrank_cohomologyOverField_zero_pushforward_pullback_eq [IsProper f]
    [IsLocallyNoetherian X] {Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    (hdim0 : topologicalKrullDim (Set.range i.base) ≤ 0) (P : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 P] :
    Module.finrank k (cohomologyOverField k f
        ((Scheme.Modules.pullback i ⋙ Scheme.Modules.pushforward i).obj P) 0) =
      Module.finrank k (cohomologyOverField k f
        ((Scheme.Modules.pushforward i).obj (SheafOfModules.unit Z.ringCatSheaf)) 0) := by
  have _ := isCoherent_pushforward_unit i
  have hsuppW := le_trans (topologicalKrullDim_supp_pushforward_le i
    (SheafOfModules.unit Z.ringCatSheaf)) hdim0
  have _ := DCAG.SheafRankOne.isFiniteLocallyFreeOfRank_one_of_isInvertible_scheme X P
  obtain ⟨hWP, hchi⟩ := exists_eulerCharacteristic_tensorSheaf_eq_rank_mul k f
    ((Scheme.Modules.pushforward i).obj (SheafOfModules.unit Z.ringCatSheaf)) hsuppW P 1
  have hsuppWP := le_of_eq_of_le
    (congrArg (fun S : Set X ↦ topologicalKrullDim S)
      (_root_.SheafOfModules.supp_eq_of_iso (tensorPushforwardUnitIsoPushforwardPullback i P)))
    (le_trans (topologicalKrullDim_supp_pushforward_le i
      ((Scheme.Modules.pullback i).obj P)) hdim0)
  refine (finrank_cohomologyOverField_eq_of_iso k f
    (tensorPushforwardUnitIsoPushforwardPullback i P) 0).symm.trans
    (Nat.cast_injective (R := ℤ) ?_)
  rw [← @eulerCharacteristic_eq_finrank_cohomologyOverField_zero_of_supp_le_zero k _ X f _ _ hWP
      hsuppWP,
    hchi, Nat.cast_one, one_mul,
    @eulerCharacteristic_eq_finrank_cohomologyOverField_zero_of_supp_le_zero k _ X f _ _
      (isCoherent_pushforward_unit i) hsuppW]

/-! ### A section whose nonvanishing open is affine -/

/-- The reduced closed subscheme on the complement of an open has that complement as image. -/
theorem range_subschemeι_vanishingIdeal_compl (U : X.Opens) :
    Set.range (Scheme.IdealSheafData.vanishingIdeal
      (⟨(↑U : Set X)ᶜ, U.isOpen.isClosed_compl⟩ : Closeds X)).subschemeι.base =
      (↑U : Set X)ᶜ :=
  (Scheme.IdealSheafData.range_subschemeι _).trans
    (Scheme.IdealSheafData.coe_support_vanishingIdeal _)

/-- Let `X` be proper over a field `k`, let `i : Z ⟶ X` be a closed immersion and let `𝒫` be an
invertible `𝒪_X`-module. If `dim_k Γ(X, i_*i^*𝒫) < dim_k Γ(X, 𝒫)`, then the unit `𝒫 ⟶ i_*i^*𝒫` maps
some nonzero global section of `𝒫` to zero. -/
theorem exists_ne_zero_unit_app_top_eq_zero [IsProper f] [IsLocallyNoetherian X]
    {Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] (P : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 P]
    (hlt : Module.finrank k (cohomologyOverField k f
        ((Scheme.Modules.pullback i ⋙ Scheme.Modules.pushforward i).obj P) 0) <
      Module.finrank k (cohomologyOverField k f P 0)) :
    ∃ c : Γ(P, ⊤), c ≠ 0 ∧ (ConcreteCategory.hom (Scheme.Modules.Hom.app
      ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app P) ⊤)) c = 0 := by
  have _ : FiniteDimensional k (cohomologyOverField k f
      ((Scheme.Modules.pullback i ⋙ Scheme.Modules.pushforward i).obj P) 0) :=
    forall_finiteDimensional_cohomologyOverField_of_isProper k f _
      (isCoherent_pushforward_pullback i P) 0
  set u := (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app P
  have hninj : ¬ Function.Injective (ModuleCat.Hom.hom (cohomologyOverFieldMap k f u 0)) :=
    fun hinj ↦ absurd hlt (not_lt.mpr (LinearMap.finrank_le_finrank_of_injective hinj))
  obtain ⟨a₁, a₂, hA, hane⟩ := Function.not_injective_iff.mp hninj
  set c₁ := cohomologyOverFieldZeroEquivSections k f ((𝟭 X.Modules).obj P) a₁
  set c₂ := cohomologyOverFieldZeroEquivSections k f ((𝟭 X.Modules).obj P) a₂
  have happ : (ConcreteCategory.hom (Scheme.Modules.Hom.app u ⊤)) c₁ =
      (ConcreteCategory.hom (Scheme.Modules.Hom.app u ⊤)) c₂ :=
    (cohomologyOverFieldZeroEquivSections_cohomologyOverFieldMap k f u a₁).symm.trans
      ((congrArg (cohomologyOverFieldZeroEquivSections k f
        ((Scheme.Modules.pullback i ⋙ Scheme.Modules.pushforward i).obj P)) hA).trans
        (cohomologyOverFieldZeroEquivSections_cohomologyOverFieldMap k f u a₂))
  refine ⟨c₁ - c₂, sub_ne_zero.mpr fun h ↦
    hane ((cohomologyOverFieldZeroEquivSections k f ((𝟭 X.Modules).obj P)).injective h), ?_⟩
  rw [map_sub, happ, sub_self]

/-- Let `c` be a nonzero global section of an invertible module on an integral scheme. If the
nonvanishing open of `c` lies in an affine open subset, then it is nonempty and affine. -/
theorem nonempty_and_isAffineOpen_nonvanishingOpen_of_le [IsIntegral X] (P : X.Modules)
    [hP : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 P] {U : X.Opens}
    (hU : IsAffineOpen U) (c : Γ(P, ⊤)) (hc : c ≠ 0)
    (hsub : nonvanishingOpen (X := X.toRingedSpace) P (sectionsOfTop P c) ≤ U) :
    (∃ x : X, x ∈ nonvanishingLocus (X := X.toRingedSpace) P (sectionsOfTop P c)) ∧
      IsAffineOpen (nonvanishingOpen (X := X.toRingedSpace) P (sectionsOfTop P c)) := by
  refine ⟨@nonempty_nonvanishingLocus_of_eval_top_ne_zero X _ P hP _ fun hz ↦
    hc ((DCAG.SheafOfModules.sectionsOfTop_eval_top (X := X.toRingedSpace) P c).symm.trans hz),
    ?_⟩
  have hbridge : nonvanishingOpen (X := X.toRingedSpace) P (sectionsOfTop P c) =
      DCAG.NonvanishingOpen.nonvanishingOpen X P c :=
    Opens.ext ((DCAG.AmplePredicateBridge.coe_nonvanishingOpen_sectionsOfTop X P c).trans
      (DCAG.NonvanishingOpen.coe_nonvanishingOpen X P c).symm)
  rw [hbridge] at hsub ⊢
  exact DCAG.NonvanishingAffineIntersection.isAffineOpen_of_le_affineOpen P c hU hsub

/-- On a proper curve over a field, the dimension of `Γ(X, ℒ^{⊗ N})` exceeds every bound, for `ℒ`
invertible of positive degree. -/
private theorem exists_lt_finrank_tensorPower [IsCurve k f] [IsProper f]
    (hdim : topologicalKrullDim X ≤ 1)
    (L : X.Modules) [DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hdeg : 0 < invertibleCurveDegree k f hdim L) (c : ℕ) :
    ∃ N : ℕ, 1 ≤ N ∧ c < Module.finrank k (cohomologyOverField k f
      (tensorPower X.toRingedSpace.presheaf (structureSheafRing X.toRingedSpace).property L
        (N : ℤ)) 0) := by
  set a := Module.finrank k (cohomologyOverField k f (SheafOfModules.unit X.ringCatSheaf) 0)
  set b := Module.finrank k (cohomologyOverField k f (SheafOfModules.unit X.ringCatSheaf) 1)
  obtain ⟨N, hN, hNge⟩ : ∃ N : ℕ, 1 ≤ N ∧ (c : ℤ) - a + b + 1 ≤ N :=
    ⟨((c : ℤ) - a + b).toNat + 1, Nat.le_add_left 1 _, by push_cast; lia⟩
  have hmul : (N : ℤ) ≤ (N : ℤ) * invertibleCurveDegree k f hdim L :=
    le_mul_of_one_le_right (Int.natCast_nonneg N) (Int.add_one_le_iff.mpr hdeg)
  exact ⟨N, hN, Int.ofNat_lt.mp (lt_of_lt_of_le (by linarith)
    (le_finrank_cohomologyOverField_zero_tensorPower k f hdim L (N : ℤ)))⟩

/-- An invertible module of positive degree on a proper curve over a field has a positive tensor
power with a global section whose nonvanishing open is nonempty and affine. This is a step in the
proof of [Stacks, Tag 0B5X]. -/
theorem hasAffinePowerOfDegreePos_of_isCurve [IsCurve k f] [IsProper f]
    (hdim : topologicalKrullDim X ≤ 1) (L : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] :
    0 < invertibleCurveDegree k f hdim L →
      ∃ n : ℕ, 1 ≤ n ∧ ∃ s : (tensorPower X.toRingedSpace.presheaf
          (structureSheafRing X.toRingedSpace).property L (n : ℤ)).sections,
        (∃ x : X, x ∈ nonvanishingLocus (X := X.toRingedSpace)
            (tensorPower X.toRingedSpace.presheaf
              (structureSheafRing X.toRingedSpace).property L (n : ℤ)) s) ∧
          IsAffineOpen (nonvanishingOpen (X := X.toRingedSpace)
            (tensorPower X.toRingedSpace.presheaf
              (structureSheafRing X.toRingedSpace).property L (n : ℤ)) s) := by
  intro hdeg
  have _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  obtain ⟨x⟩ : Nonempty X := inferInstance
  obtain ⟨U, hUaff, hxU, -⟩ :=
    Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens (Opens.mem_top x)
  have hrange := range_subschemeι_vanishingIdeal_compl U
  set I := Scheme.IdealSheafData.vanishingIdeal
    (⟨(↑U : Set X)ᶜ, U.isOpen.isClosed_compl⟩ : TopologicalSpace.Closeds X)
  have hdim0 : topologicalKrullDim (Set.range I.subschemeι.base) ≤ 0 := by
    rw [hrange]
    exact topologicalKrullDim_le_zero_of_isClosed_of_ne_univ hdim _ U.isOpen.isClosed_compl
      (Set.compl_ne_univ.mpr ⟨x, hxU⟩)
  obtain ⟨N, hN, hlt⟩ := exists_lt_finrank_tensorPower k f hdim L hdeg
    (Module.finrank k (cohomologyOverField k f ((Scheme.Modules.pushforward I.subschemeι).obj
      (SheafOfModules.unit (I.subscheme).ringCatSheaf)) 0))
  refine ⟨N, hN, ?_⟩
  set P := tensorPower X.toRingedSpace.presheaf
    (structureSheafRing X.toRingedSpace).property L (N : ℤ)
  have _ : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 P :=
    DCAG.SheafOfModules.TensorPower.isInvertible_tensorPower X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property L (N : ℤ)
  obtain ⟨c, hc, hzero⟩ := exists_ne_zero_unit_app_top_eq_zero k f I.subschemeι P
    ((finrank_cohomologyOverField_zero_pushforward_pullback_eq k f I.subschemeι hdim0 P).trans_lt
      hlt)
  refine ⟨_, nonempty_and_isAffineOpen_nonvanishingOpen_of_le P hUaff c hc fun y hy ↦ ?_⟩
  by_contra hyU
  obtain ⟨z, rfl⟩ : y ∈ Set.range I.subschemeι.base := hrange.symm ▸ hyU
  exact DCAG.AmpleReducedDimensionOne.notMem_nonvanishingLocus_of_unit_app_top_eq_zero
    I.subschemeι P c hzero z hy

end AlgebraicGeometry
