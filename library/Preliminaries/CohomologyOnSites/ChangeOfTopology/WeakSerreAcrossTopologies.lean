/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/ChangeOfTopology/WeakSerreAcrossTopologies.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/ChangeOfTopology/CoarseningDerivedEquivalence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; the first conclusion of the tag
from two files; the exactness of the direct image is proved and no hypothesis; a shorter proof with
composable arrows; docstrings.
-/
module

public import Mathlib.Algebra.Category.MonCat.Shrink
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import Mathlib.CategoryTheory.Limits.Preserves.Yoneda
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Maps.Proper.UniversallyClosed
public import Mathlib.Topology.SeparatedMap
public import Mathlib.Topology.Separation.CompletelyRegular
public import Mathlib.Topology.Sheaves.Abelian
public import Preliminaries.CohomologyOfSheaves.CompactSubset.CompactSections
public import Preliminaries.CohomologyOnSites.HigherDirectImage.ModuleHigherDirectImageSheafification
public import Preliminaries.CohomologyOnSites.Sites.LeftKanExtensionOfFlatFunctors
public import Preliminaries.DerivedCategories.DerivedCategory.AcyclicPreservesHomology
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedBelowSerreImage
public import Preliminaries.DerivedCategories.DerivedCategory.CompositionOfRightDerivedFunctors
public import Preliminaries.DerivedCategories.DerivedCategory.InverseLimitHelpers
public import Preliminaries.ModulesOnSites.InverseImage.AbelianSheaf
public import Preliminaries.SetTheory.Cardinal.SizeBound
public import Preliminaries.SitesAndSheaves.Cocontinuous.MorphismsOfTopoi
public import Preliminaries.SitesAndSheaves.CoverLifting
public import Preliminaries.SitesAndSheaves.MorphismOfSitesLimits
public import Preliminaries.SitesAndSheaves.Presheaf.Functoriality.StructuredArrowCompletion
public import Preliminaries.SitesAndSheaves.Pretopology.EquivalenceComparison
public import Preliminaries.SitesAndSheaves.Pretopology.SmallSubsite
public import Preliminaries.SitesAndSheaves.Topos.ToposMorphismDefs
public import Preliminaries.Topology.Compact.LocallyQuasiCompact
import Preliminaries.Tags.StacksAttribute

/-!
# A weak Serre subcategory of modules for a coarser topology

Let `J' ≤ J` be two topologies on a category `C` and `R` a sheaf of rings for `J`. Reading a sheaf
of modules for `J` as one for `J'` is the direct image `ε_*` along the morphism of ringed sites `ε`
that the identity of `C` defines, and its left adjoint `ε^*` is the sheafification for `J`. Let `A`
be a weak Serre subcategory of the sheaves of `R`-modules for `J`. Suppose that every object of `C`
has a `J'`-covering by objects in a set `B` over which the modules in `A` have no higher cohomology.
Then the essential image `ε_* A` is a weak Serre subcategory of the sheaves of modules for `J'`.

## Main definitions

* `DCAG.Cohomology.CompareTopologies.imageOfLE`: the class `ε_* A`.

## Main results

* `DCAG.Cohomology.CompareTopologies.isEquivalence_liftPushforward`: `ε_*` is an equivalence
  `A ⟶ ε_* A`.
* `DCAG.Cohomology.CompareTopologies.isWeakSerreClass_imageOfLE`: `ε_* A` is a weak Serre
  subcategory.

## References

* [Stacks Project, Tag 07A8](https://stacks.math.columbia.edu/tag/07A8)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits DCAG.Cohomology.ModuleHigherDirectImage

namespace DCAG.Cohomology.CompareTopologies

universe u v r m

variable {C : Type u} [Category.{v} C] {J J' : GrothendieckTopology C} (h : J' ≤ J)
  (R : Sheaf J RingCat.{r})

/-! ### The inverse image -/

section Pullback

variable [J.WEqualsLocallyBijective AddCommGrpCat.{m}] [HasSheafify J AddCommGrpCat.{m}]

/-- The functor `ε_*` preserves finite limits. -/
instance preservesFiniteLimits_pushforward :
    PreservesFiniteLimits (SheafOfModules.ofLE.{u, v, r, m} h R) :=
  have : PreservesLimitsOfSize.{0, 0} (SheafOfModules.ofLE.{u, v, r, m} h R) :=
    (SheafOfModules.sheafifyOfLEAdjunction.{u, v, r, m} h R).rightAdjoint_preservesLimits
  inferInstance

/-- The functor `ε^*` preserves finite limits. -/
instance preservesFiniteLimits_pullback :
    PreservesFiniteLimits (SheafOfModules.sheafifyOfLE.{u, v, r, m} h R) :=
  have : PreservesFiniteLimits (SheafOfModules.forgetOfLE.{u, v, r, m} h R) :=
    inferInstanceAs (PreservesFiniteLimits (SheafOfModules.forget.{m} (R.ofLE h)))
  comp_preservesFiniteLimits (SheafOfModules.forgetOfLE.{u, v, r, m} h R)
    (PresheafOfModules.sheafification.{m} (𝟙 R.obj))

/-- The functor `ε^*` preserves finite colimits. -/
instance preservesFiniteColimits_pullback :
    PreservesFiniteColimits (SheafOfModules.sheafifyOfLE.{u, v, r, m} h R) :=
  have : PreservesColimitsOfSize.{0, 0} (SheafOfModules.sheafifyOfLE.{u, v, r, m} h R) :=
    (SheafOfModules.sheafifyOfLEAdjunction.{u, v, r, m} h R).leftAdjoint_preservesColimits
  inferInstance

/-- The functor `ε^*` is additive. -/
instance additive_pullback : (SheafOfModules.sheafifyOfLE.{u, v, r, m} h R).Additive :=
  (SheafOfModules.sheafifyOfLEAdjunction.{u, v, r, m} h R).left_adjoint_additive

end Pullback

/-! ### The class of direct images -/

variable (A : ObjectProperty (SheafOfModules.{m} R))

/-- The sheaves of modules for the coarser topology that are isomorphic to `ε_* M` for a module `M`
in the class `A`. -/
def imageOfLE : ObjectProperty (SheafOfModules.{m} (R.ofLE h)) :=
  fun N ↦ ∃ M : SheafOfModules.{m} R, A M ∧
    Nonempty ((SheafOfModules.ofLE.{u, v, r, m} h R).obj M ≅ N)

/-- The module `ε_* M` is in `ε_* A` if `M` is in `A`. -/
theorem imageOfLE_pushforward_obj {M : SheafOfModules.{m} R} (hM : A M) :
    imageOfLE.{u, v, r, m} h R A ((SheafOfModules.ofLE.{u, v, r, m} h R).obj M) :=
  ⟨M, hM, ⟨Iso.refl _⟩⟩

/-- The class `ε_* A` is closed under isomorphisms. -/
instance isClosedUnderIsomorphisms_imageOfLE :
    (imageOfLE.{u, v, r, m} h R A).IsClosedUnderIsomorphisms where
  of_iso e := fun ⟨M, hM, ⟨f⟩⟩ ↦ ⟨M, hM, ⟨f ≪≫ e⟩⟩

/-- The functor `ε_*` is an equivalence of `A` with `ε_* A`. -/
theorem isEquivalence_liftPushforward :
    ((imageOfLE.{u, v, r, m} h R A).lift (A.ι ⋙ SheafOfModules.ofLE.{u, v, r, m} h R)
      (fun M ↦ imageOfLE_pushforward_obj h R A M.property)).IsEquivalence where
  essSurj := ⟨fun ⟨_, M, hM, ⟨e⟩⟩ ↦ ⟨⟨M, hM⟩, ⟨ObjectProperty.isoMk _ e⟩⟩⟩

variable [J.WEqualsLocallyBijective AddCommGrpCat.{m}] [HasSheafify J AddCommGrpCat.{m}]

/-- If `N` is in `ε_* A`, then `ε^* N` is in `A`. -/
theorem prop_pullback_obj [A.IsClosedUnderIsomorphisms] {N : SheafOfModules.{m} (R.ofLE h)}
    (hN : imageOfLE.{u, v, r, m} h R A N) :
    A ((SheafOfModules.sheafifyOfLE.{u, v, r, m} h R).obj N) :=
  let ⟨M, hM, ⟨e⟩⟩ := hN
  A.prop_of_iso ((SheafOfModules.sheafifyOfLEObjOfLEIso.{u, v, r, m} h R M).symm ≪≫
    (SheafOfModules.sheafifyOfLE.{u, v, r, m} h R).mapIso e) hM

/-- If `N` is in `ε_* A`, then `N ⟶ ε_* ε^* N` is an isomorphism. -/
theorem isIso_unit_app_of_imageOfLE {N : SheafOfModules.{m} (R.ofLE h)}
    (hN : imageOfLE.{u, v, r, m} h R A N) :
    IsIso ((SheafOfModules.sheafifyOfLEAdjunction.{u, v, r, m} h R).unit.app N) :=
  let ⟨M, _, e⟩ := hN
  (Adjunction.isIso_unit_app_iff_mem_essImage _).2 ⟨M, e⟩

/-! ### The weak Serre subcategory -/

variable [HasSheafify J' AddCommGrpCat.{m}] [J'.WEqualsLocallyBijective AddCommGrpCat.{m}]
  [EnoughInjectives (SheafOfModules.{m} R)] [J'.HasSheafCompose (forget AddCommGrpCat.{m})]
  (B : Set C)
  (hB : ∀ U : C, ∃ 𝒰 : PreZeroHypercover.{max u v} U, 𝒰.sieve₀ ∈ J' U ∧ ∀ i, B (𝒰.X i))
  (hvan : ∀ U : C, B U → ∀ p : ℕ, 0 < p → ∀ F : SheafOfModules.{m} R, A F →
    IsZero (moduleCohomology R U p F))

section

attribute [local instance] HasDerivedCategory.standard

include hB hvan in
/-- The functor `ε_*` sends exact sequences `M₁ ⟶ M₂ ⟶ M₃` with `M₁` and `M₂` in `A` to exact
sequences. -/
theorem exact_map_pushforward_of_vanishing [A.IsWeakSerreClass]
    (T : ShortComplex (SheafOfModules.{m} R)) (hT : T.Exact) (h₁ : A T.X₁) (h₂ : A T.X₂) :
    (T.map (SheafOfModules.ofLE.{u, v, r, m} h R)).Exact := by
  have := HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
    ((SheafOfModules.ofLE.{u, v, r, m} h R).mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh)
  have hac (F : SheafOfModules.{m} R) (hF : A F) :
      (SheafOfModules.ofLE.{u, v, r, m} h R).rightAcyclic F :=
    (CategoryTheory.rightAcyclic_iff_isZero_rightDerived _ F).2 fun p hp ↦
      isZero_rightDerived_ofLE_obj_of_weakSerre.{u, v, r, m} h R A B hB hvan p hp F hF
  have w : kernel.ι T.f ≫ T.toCycles = 0 := by
    rw [← cancel_mono T.iCycles, Category.assoc, T.toCycles_i, zero_comp, kernel.condition]
  have := ((SheafOfModules.ofLE.{u, v, r, m} h R).rightAcyclic_cycles_and_preservesLeftHomologyOf T
    (kernel.ι T.f) w (isKernelOfComp T.iCycles T.f (kernelIsKernel T.f) w T.toCycles_i)
    (hac _ (A.prop_kernel T.f h₁ h₂)) (hac _ h₁)
    (hac _ (A.prop_of_isZero (T.exact_iff_isZero_homology.1 hT)))).2
  exact hT.map_of_preservesLeftHomologyOf _

end

/-- A functor that preserves the exactness of each three consecutive terms of an exact sequence
preserves the exactness of the sequence. -/
private lemma exact_comp {D E : Type*} [Category* D] [Abelian D] [Category* E] [Abelian E]
    (F : D ⥤ E) [F.Additive] {n : ℕ} {S : ComposableArrows D n} (hS : S.Exact)
    (hF : ∀ (i : ℕ) (hi : i + 2 ≤ n), ((S.sc hS.toIsComplex i hi).map F).Exact) :
    ComposableArrows.Exact (S ⋙ F) where
  zero i hi := (F.map_comp _ _).symm.trans
    ((congrArg F.map (hS.zero i hi)).trans (F.map_zero _ _))
  exact i hi := hF i hi

include hB hvan in
/-- **Tag 07A8, the weak Serre subcategory.** Let `J' ≤ J` be two topologies on `C`, `R` a sheaf of
rings for `J`, and `A` a weak Serre subcategory of the sheaves of `R`-modules for `J`. Suppose that
every object of `C` has a `J'`-covering by objects in `B`, and that `H^p(U, F) = 0` for `U` in `B`,
`F` in `A` and `p > 0`. Then `ε_* A` is a weak Serre subcategory of the sheaves of modules
for `J'`. -/
@[stacks 07A8 "the weak Serre subcategory"]
theorem isWeakSerreClass_imageOfLE [A.IsWeakSerreClass] :
    (imageOfLE.{u, v, r, m} h R A).IsWeakSerreClass := by
  obtain ⟨M, hM⟩ := A.exists_prop_of_isWeakSerreClass
  refine (ObjectProperty.isWeakSerreClass_iff_prop_obj₂_of_exact _).2
    ⟨⟨_, imageOfLE_pushforward_obj h R A hM⟩, fun S hS h₀ h₁ h₃ h₄ ↦ ?_⟩
  let adj := SheafOfModules.sheafifyOfLEAdjunction.{u, v, r, m} h R
  let S' : ComposableArrows (SheafOfModules.{m} R) 4 :=
    S ⋙ SheafOfModules.sheafifyOfLE.{u, v, r, m} h R
  have hS' : S'.Exact := exact_comp _ hS fun i hi ↦ (hS.exact i hi).map _
  have a₀ : A (S'.obj' 0) := prop_pullback_obj h R A h₀
  have a₁ : A (S'.obj' 1) := prop_pullback_obj h R A h₁
  have a₂ : A (S'.obj' 2) := A.prop_obj₂_of_exact S' hS' a₀ a₁ (prop_pullback_obj h R A h₃)
    (prop_pullback_obj h R A h₄)
  have a₃ : A (S'.obj' 3) := prop_pullback_obj h R A h₃
  have hS'' : ComposableArrows.Exact (S' ⋙ SheafOfModules.ofLE.{u, v, r, m} h R) :=
    exact_comp _ hS' fun i hi ↦ by
      refine exact_map_pushforward_of_vanishing h R A B hB hvan _ (hS'.exact i hi) ?_ ?_
      · obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by lia
        exacts [a₀, a₁, a₂]
      · obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by lia
        exacts [a₁, a₂, a₃]
  have i₀ := isIso_unit_app_of_imageOfLE h R A h₀
  have i₄ := isIso_unit_app_of_imageOfLE h R A h₄
  have : IsIso (adj.unit.app (S.obj' 2)) :=
    Abelian.isIso_of_epi_of_isIso_of_isIso_of_mono hS hS'' (Functor.whiskerLeft S adj.unit)
      (inferInstanceAs (Epi (adj.unit.app (S.obj' 0)))) (isIso_unit_app_of_imageOfLE h R A h₁)
      (isIso_unit_app_of_imageOfLE h R A h₃) (inferInstanceAs (Mono (adj.unit.app (S.obj' 4))))
  exact ⟨_, a₂, ⟨(@asIso _ _ _ _ _ this).symm⟩⟩

end DCAG.Cohomology.CompareTopologies

end
