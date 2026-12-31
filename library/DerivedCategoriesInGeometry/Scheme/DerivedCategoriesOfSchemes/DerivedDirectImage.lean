/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProperSupportCoherent/DerivedDirectImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; a hypothesis removed; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Basic
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedCohomologicalDimension
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Coherator.QuasiCoherentDerivedPushforward
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.UnboundedDerivedDirectImage.QuasiCoherence
public import Preliminaries.CohomologyOfSheaves.CechToCohomology.AcyclicCovering
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import Preliminaries.CohomologyOfSheaves.LeraySectionsCollapse.Basic
public import Preliminaries.CohomologyOfSheaves.ToRingedSite
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.DerivedCategories.ComponentIso
public import Preliminaries.DerivedCategories.DerivedCategory.AcyclicPreservesHomology
public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import Preliminaries.DerivedCategories.DerivedCategory.RightAcyclicComposition
public import Preliminaries.DerivedCategories.Duality.AffineVanishing.DerivedBounds
public import Preliminaries.DerivedCategories.RightDerivedCoEdge
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.ModulesOnSites.Sheaf.CoherentSite
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FinitePresentation
public import SchemeTheory.Schemes.DerivedQCoh.QuasiCoherentAbelian
import Preliminaries.Tags.StacksAttribute

/-!
# The derived direct image of a bounded coherent complex with proper support

Let `S` be a Noetherian scheme, `f : X ⟶ S` a morphism locally of finite type and `E` an object of
`D^b_Coh(𝒪_X)` such that the supports of its cohomology sheaves are proper over `S`.  Then `Rf_*E`
is an object of `D^b_Coh(𝒪_S)` ([Stacks, Tag 08E2]).

The higher direct images of each `H^q(E)` are coherent ([Stacks, Tag 08DS]) and vanish in large
degrees ([Stacks, Tag 01XJ]), and `E` is an iterated extension of the objects `H^q(E)[-q]`.

## Main definitions

All names are in the namespace `DCAG.AlgebraicGeometry.ProperSupportCoherent`.

* `HasCoherentBoundedDirectImages`: the higher direct images of a module are coherent and vanish in
  large degrees.

## Main results

* `isCoherent_isWeakSerre`: the coherent modules form a weak Serre subcategory.
* `derivedCategoryBBounded_derivedPushforward_of_bounded`: `Rf_*E` lies in `D^b_Coh(𝒪_S)` if `E` is
  bounded and the higher direct images of its cohomology sheaves are coherent and vanish in large
  degrees.
* `derivedCategoryBBounded_derivedPushforward_of_isProperOver_supp`: `Rf_*E` lies in `D^b_Coh(𝒪_S)`
  if the cohomology sheaves of `E` have proper support.

## References

* [Stacks Project, Tag 08E2](https://stacks.math.columbia.edu/tag/08E2)
* [Stacks Project, Tag 08DS](https://stacks.math.columbia.edu/tag/08DS)
* [Stacks Project, Tag 01XJ](https://stacks.math.columbia.edu/tag/01XJ)
* [Stacks Project, Tag 01BY](https://stacks.math.columbia.edu/tag/01BY)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open CategoryTheory.Pretriangulated

universe u

namespace DCAG.AlgebraicGeometry.ProperSupportCoherent

-- The priority exceeds that of the instances for modules on ringed spaces.
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

/-! ### Coherent modules as a weak Serre subcategory -/

/-- The coherent `𝒪_Y`-modules are a weak Serre class ([Stacks, Tag 01BY]). -/
local instance isWeakSerreClass_isCoherent (Y : Scheme.{u}) :
    ObjectProperty.IsWeakSerreClass (fun M : Y.Modules ↦ M.IsCoherent) :=
  @_root_.DCAG.SheafOfModules.coherentModules_isWeakSerreClass _ _ Y.ringCatSheaf

/-- **The coherent `𝒪_Y`-modules form a weak Serre subcategory**: in an exact sequence
`M₀ → M₁ → M₂ → M₃ → M₄` of `𝒪_Y`-modules with `M₀`, `M₁`, `M₃` and `M₄` coherent, `M₂` is
coherent.  See also [SGA 6, I 3.4]. -/
theorem isCoherent_isWeakSerre (Y : Scheme.{u}) :
    WeakSerre.IsWeakSerre (fun M : Y.Modules ↦ M.IsCoherent) := by
  refine ⟨inferInstance,
    ObjectProperty.exists_prop_of_isWeakSerreClass (fun M : Y.Modules ↦ M.IsCoherent),
    fun E h₀ h₁ h₃ h₄ ↦ ?_⟩
  exact prop_mid_of_exact₄
    (ObjectProperty.prop_obj₂_of_exact (P := fun M : Y.Modules ↦ M.IsCoherent))
    E.zero₀ E.zero₁ E.zero₂ E.exact₁ E.exact₂ E.exact₃ h₀ h₁ h₃ h₄

section DerivedPushforward

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-! ### Modules with coherent, eventually vanishing higher direct images -/

/-- The higher direct images `R^p f_* M` are coherent and vanish for large `p`. -/
def HasCoherentBoundedDirectImages (M : X.Modules) : Prop :=
  (∀ p : ℤ, (((Scheme.Modules.pushforward f).rightDerivedPlus p).obj M).IsCoherent) ∧
    ∃ N : ℤ, ∀ p : ℤ, N ≤ p →
      IsZero (((Scheme.Modules.pushforward f).rightDerivedPlus p).obj M)

/-- The property `HasCoherentBoundedDirectImages` is invariant under isomorphisms. -/
theorem HasCoherentBoundedDirectImages.of_iso {M M' : X.Modules} (e : M ≅ M')
    (h : HasCoherentBoundedDirectImages f M) : HasCoherentBoundedDirectImages f M' := by
  obtain ⟨hcoh, N, hN⟩ := h
  refine ⟨fun p ↦ ?_, N, fun p hp ↦ ?_⟩
  · have := hcoh p
    exact DCAG.AlgebraicGeometry.CoherentDevissage.isCoherent_of_iso (R := S.ringCatSheaf)
      (((Scheme.Modules.pushforward f).rightDerivedPlus p).mapIso e.symm)
  · exact IsZero.of_iso (hN p hp)
      (((Scheme.Modules.pushforward f).rightDerivedPlus p).mapIso e.symm)

/-! ### A module in a single degree -/

/-- The module `H^i(Rf_*(M[0]))` is isomorphic to `R^i f_* M`. -/
theorem nonempty_homology_derivedPushforward_single_zero (M : X.Modules) (i : ℤ) :
    Nonempty ((DerivedCategory.homologyFunctor S.Modules i).obj
        ((derivedPushforwardModules f).obj
          ((DerivedCategory.singleFunctor X.Modules 0).obj M)) ≅
      ((Scheme.Modules.pushforward f).rightDerivedPlus i).obj M) := by
  obtain ⟨e⟩ := CategoryTheory.Functor.nonempty_obj_iso_rightDerivedFunctorPlus
    (Scheme.Modules.pushforward f) (derivedPushforwardModules f)
    (derivedPushforwardModulesUnit f)
    (fun I hI ↦ RingedSpace.isIso_derivedPushforwardUnit_app_of_isKInjective _ I hI)
    ((DerivedCategory.Plus.singleFunctor X.Modules 0).obj M) 0 (by
      change ((DerivedCategory.singleFunctor X.Modules 0).obj M).IsGE 0
      infer_instance)
  exact ⟨(DerivedCategory.homologyFunctor S.Modules i).mapIso e⟩

/-- If the higher direct images of `M` are coherent and vanish in large degrees, then `Rf_*(M[0])`
lies in `D^b_Coh(𝒪_S)`. -/
theorem derivedCategoryBBounded_derivedPushforward_single_zero (M : X.Modules)
    (hM : HasCoherentBoundedDirectImages f M) :
    DerivedCategoryB.derivedCategoryBBounded (fun N : S.Modules ↦ N.IsCoherent)
      ((derivedPushforwardModules f).obj
        ((DerivedCategory.singleFunctor X.Modules 0).obj M)) := by
  obtain ⟨hcoh, N, hN⟩ := hM
  refine ⟨⟨⟨0, fun n hn ↦ ?_⟩, ⟨N, fun n hn ↦ ?_⟩⟩, fun n ↦ ?_⟩
  · exact IsZero.of_iso
      (DCAG.AlgebraicGeometry.HigherDirectImage.isZero_higherDirectImage_of_neg f M n hn)
      (nonempty_homology_derivedPushforward_single_zero f M n).some
  · exact IsZero.of_iso (hN n hn.le)
      (nonempty_homology_derivedPushforward_single_zero f M n).some
  · have := hcoh n
    exact DCAG.AlgebraicGeometry.CoherentDevissage.isCoherent_of_iso (R := S.ringCatSheaf)
      (nonempty_homology_derivedPushforward_single_zero f M n).some

/-- If the higher direct images of `M` are coherent and vanish in large degrees, then `Rf_*` of `M`
in degree `c` lies in `D^b_Coh(𝒪_S)`. -/
theorem derivedCategoryBBounded_derivedPushforward_singleFunctor (M : X.Modules)
    (hM : HasCoherentBoundedDirectImages f M) (c : ℤ) :
    DerivedCategoryB.derivedCategoryBBounded (fun N : S.Modules ↦ N.IsCoherent)
      ((derivedPushforwardModules f).obj
        ((DerivedCategory.singleFunctor X.Modules c).obj M)) := by
  have hzero := derivedCategoryBBounded_derivedPushforward_single_zero f M hM
  have hshift : DerivedCategoryB.derivedCategoryBBounded (fun N : S.Modules ↦ N.IsCoherent)
      ((shiftFunctor (DerivedCategory S.Modules) (-c)).obj
        ((derivedPushforwardModules f).obj
          ((DerivedCategory.singleFunctor X.Modules 0).obj M))) :=
    ⟨⟨DerivedCategoryB.isBoundedBelow_shift (-c) hzero.1.1,
      DerivedCategoryB.isBoundedAbove_shift (-c) hzero.1.2⟩,
      DerivedCategoryB.derivedCategoryB_shift_mem _ (isCoherent_isWeakSerre S) (-c) hzero.2⟩
  refine (DerivedCategoryB.derivedCategoryBBounded_isClosedUnderIsomorphisms
    (fun N : S.Modules ↦ N.IsCoherent) (isCoherent_isWeakSerre S)).of_iso ?_ hshift
  exact (((derivedPushforwardModules f).commShiftIso (-c)).app
      ((DerivedCategory.singleFunctor X.Modules 0).obj M)).symm ≪≫
    (derivedPushforwardModules f).mapIso
      (((DerivedCategory.singleFunctors X.Modules).shiftIso (-c) c 0 (by lia)).app M)

/-! ### An object concentrated in one degree -/

/-- If `E` is concentrated in degree `a` and the higher direct images of `H^a(E)` are coherent and
vanish in large degrees, then `Rf_*E` lies in `D^b_Coh(𝒪_S)`. -/
theorem derivedCategoryBBounded_derivedPushforward_of_pure (a : ℤ)
    (E : DerivedCategory X.Modules)
    (hE : HasCoherentBoundedDirectImages f
      ((DerivedCategory.homologyFunctor X.Modules a).obj E))
    (hGE : E.IsGE a) (hLE : E.IsLE a) :
    DerivedCategoryB.derivedCategoryBBounded (fun N : S.Modules ↦ N.IsCoherent)
      ((derivedPushforwardModules f).obj E) := by
  obtain ⟨M, ⟨e⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE E a
  have hM : HasCoherentBoundedDirectImages f M :=
    HasCoherentBoundedDirectImages.of_iso f
      ((DerivedCategory.homologyFunctor X.Modules a).mapIso e ≪≫
        (DerivedCategory.singleFunctorCompHomologyFunctorIso X.Modules a).app M) hE
  exact (DerivedCategoryB.derivedCategoryBBounded_isClosedUnderIsomorphisms
      (fun N : S.Modules ↦ N.IsCoherent) (isCoherent_isWeakSerre S)).of_iso
    ((derivedPushforwardModules f).mapIso e).symm
    (derivedCategoryBBounded_derivedPushforward_singleFunctor f M hM a)

/-! ### A bounded object -/

/-- If the higher direct images of `H^a(E)` are coherent and vanish in large degrees, then so do
those of `H^a(τ_{≤ a}E)`. -/
private theorem hasCoherentBoundedDirectImages_homology_truncLE_self (E : DerivedCategory X.Modules)
    (a : ℤ) (hE : HasCoherentBoundedDirectImages f
      ((DerivedCategory.homologyFunctor X.Modules a).obj E)) :
    HasCoherentBoundedDirectImages f ((DerivedCategory.homologyFunctor X.Modules a).obj
      ((DerivedCategory.TStructure.t.truncLE a).obj E)) := by
  have := DerivedCategory.isIso_homologyMap_truncLEι_app a a le_rfl E
  exact HasCoherentBoundedDirectImages.of_iso f
    (asIso ((DerivedCategory.homologyFunctor X.Modules a).map
      ((DerivedCategory.TStructure.t.truncLEι a).app E))).symm hE

/-- If `a ≤ j` and the higher direct images of `H^j(E)` are coherent and vanish in large degrees,
then so do those of `H^j(τ_{≥ a}E)`. -/
private theorem hasCoherentBoundedDirectImages_homology_truncGE (E : DerivedCategory X.Modules)
    (a j : ℤ) (hj : a ≤ j) (hE : HasCoherentBoundedDirectImages f
      ((DerivedCategory.homologyFunctor X.Modules j).obj E)) :
    HasCoherentBoundedDirectImages f ((DerivedCategory.homologyFunctor X.Modules j).obj
      ((DerivedCategory.TStructure.t.truncGE a).obj E)) := by
  have := DerivedCategory.isIso_homologyMap_truncGEπ_app a j hj E
  exact HasCoherentBoundedDirectImages.of_iso f
    (asIso ((DerivedCategory.homologyFunctor X.Modules j).map
      ((DerivedCategory.TStructure.t.truncGEπ a).app E))) hE

/-- **Let `E` be an object of `D(𝒪_X)` with cohomology in `[a, a + k]`.  If the higher direct images
of its cohomology sheaves are coherent and vanish in large degrees, then `Rf_*E` lies in
`D^b_Coh(𝒪_S)`.** -/
theorem derivedCategoryBBounded_derivedPushforward_of_bounded :
    ∀ (k : ℕ) (a : ℤ) (E : DerivedCategory X.Modules),
      (∀ j : ℤ, a ≤ j → HasCoherentBoundedDirectImages f
        ((DerivedCategory.homologyFunctor X.Modules j).obj E)) →
      E.IsGE a → E.IsLE (a + (k : ℤ)) →
      DerivedCategoryB.derivedCategoryBBounded (fun N : S.Modules ↦ N.IsCoherent)
        ((derivedPushforwardModules f).obj E) := by
  intro k
  induction k with
  | zero =>
    intro a E hE hGE hLE
    have hLE' : E.IsLE a :=
      DerivedCategory.TStructure.t.isLE_of_le E (a + ((0 : ℕ) : ℤ)) a (by lia)
    exact derivedCategoryBBounded_derivedPushforward_of_pure f a E (hE a le_rfl) hGE hLE'
  | succ k ih =>
    intro a E hE hGE hLE
    have hT : (DerivedCategory.TStructure.t.triangleLEGE a (a + 1) rfl).obj E ∈
        distTriang (DerivedCategory X.Modules) :=
      DerivedCategory.TStructure.t.triangleLEGE_distinguished a (a + 1) rfl E
    have h₁ : DerivedCategoryB.derivedCategoryBBounded (fun N : S.Modules ↦ N.IsCoherent)
        ((derivedPushforwardModules f).obj
          ((DerivedCategory.TStructure.t.truncLE a).obj E)) :=
      derivedCategoryBBounded_derivedPushforward_of_pure f a _
        (hasCoherentBoundedDirectImages_homology_truncLE_self f E a (hE a le_rfl))
        inferInstance inferInstance
    have h₃ : DerivedCategoryB.derivedCategoryBBounded (fun N : S.Modules ↦ N.IsCoherent)
        ((derivedPushforwardModules f).obj
          ((DerivedCategory.TStructure.t.truncGE (a + 1)).obj E)) := by
      have hb : ((DerivedCategory.TStructure.t.truncGE (a + 1)).obj E).IsLE (a + 1 + (k : ℤ)) :=
        DerivedCategory.TStructure.t.isLE_of_le _ (a + ((k + 1 : ℕ) : ℤ)) (a + 1 + (k : ℤ))
          (by push_cast; lia)
      exact ih (a + 1) _ (fun j hj ↦ hasCoherentBoundedDirectImages_homology_truncGE f E (a + 1) j
        hj (hE j (by lia))) inferInstance hb
    have hdist := (derivedPushforwardModules f).map_distinguished _ hT
    exact ⟨DerivedCategoryB.isBounded_mem_obj₂_of_distinguished _ hdist h₁.1 h₃.1,
      DerivedCategoryB.derivedCategoryB_mem_obj₂_of_distinguished _ (isCoherent_isWeakSerre S)
        _ hdist h₁.2 h₃.2⟩

/-! ### Coherent complexes with proper support -/

/-- The higher direct images of a coherent module with support proper over `S` vanish in large
degrees. -/
private theorem exists_isZero_rightDerivedPlus_of_isProperOver_supp [IsNoetherian S]
    [LocallyOfFiniteType f] (M : X.Modules) (hM : M.IsCoherent)
    (hsupp : IsProperOver f
      ⟨SheafOfModules.supp M, @SheafOfModules.isClosed_supp _ _ _ hM.isFiniteType⟩) :
    ∃ N : ℤ, ∀ p : ℤ, N ≤ p →
      IsZero (((Scheme.Modules.pushforward f).rightDerivedPlus p).obj M) := by
  have : M.IsFiniteType := hM.isFiniteType
  have : M.IsQuasicoherent := SheafOfModules.isQuasicoherent_of_isCoherent M
  obtain ⟨J, G, hG, hJ, he⟩ := exists_isProper_rightDerivedPlus_iso f M hsupp
  have : G.IsQuasicoherent := SheafOfModules.isQuasicoherent_of_isCoherent G
  obtain ⟨N, hN⟩ :=
    DCAG.AlgebraicGeometry.HigherDirectImageQcoh.exists_isZero_rightDerivedPlus_pushforward
      (J.subschemeι ≫ f)
  exact ⟨N, fun p hp ↦ IsZero.of_iso (hN p hp G inferInstance) (he p).some⟩

/-- The higher direct images of a coherent module with support proper over `S` are coherent and
vanish in large degrees. -/
theorem hasCoherentBoundedDirectImages_of_isProperOver_supp [IsNoetherian S]
    [LocallyOfFiniteType f] (M : X.Modules) (hM : M.IsCoherent)
    (hsupp : IsProperOver f
      ⟨SheafOfModules.supp M, @SheafOfModules.isClosed_supp _ _ _ hM.isFiniteType⟩) :
    HasCoherentBoundedDirectImages f M := by
  have : M.IsFiniteType := hM.isFiniteType
  have : M.IsQuasicoherent := SheafOfModules.isQuasicoherent_of_isCoherent M
  exact ⟨fun p ↦ isCoherent_rightDerivedPlus_of_isProperOver_supp f M hsupp p,
    exists_isZero_rightDerivedPlus_of_isProperOver_supp f M hM hsupp⟩

/-- Let `E` have cohomology in `[a, b]`.  If the higher direct images of its cohomology sheaves are
coherent and vanish in large degrees, then `Rf_*E` lies in `D^b_Coh(𝒪_S)`. -/
private theorem derivedCategoryBBounded_derivedPushforward_of_hasCoherentBoundedDirectImages
    (E : DerivedCategory X.Modules)
    (h : ∀ j : ℤ, HasCoherentBoundedDirectImages f
      ((DerivedCategory.homologyFunctor X.Modules j).obj E))
    (a b : ℤ) (hGE : E.IsGE a) (hLE : E.IsLE b) :
    DerivedCategoryB.derivedCategoryBBounded (fun N : S.Modules ↦ N.IsCoherent)
      ((derivedPushforwardModules f).obj E) :=
  derivedCategoryBBounded_derivedPushforward_of_bounded f (b - a).toNat a E
    (fun j _ ↦ h j) hGE
    (DerivedCategory.TStructure.t.isLE_of_le E b (a + (((b - a).toNat : ℕ) : ℤ)) (by lia))

/-- **[Stacks, Tag 08E2].**  Let `S` be a Noetherian scheme, `f : X ⟶ S` locally of finite type and
`E` a bounded object of `D(𝒪_X)` whose cohomology sheaves are coherent with support proper over
`S`.  Then `Rf_*E` lies in `D^b_Coh(𝒪_S)`. -/
theorem derivedCategoryBBounded_derivedPushforward_of_isProperOver_supp [IsNoetherian S]
    [LocallyOfFiniteType f] (E : DerivedCategory X.Modules)
    (hcoh : ∀ j : ℤ, ((DerivedCategory.homologyFunctor X.Modules j).obj E).IsCoherent)
    (hsupp : ∀ j : ℤ, IsProperOver f
      ⟨SheafOfModules.supp ((DerivedCategory.homologyFunctor X.Modules j).obj E),
        @SheafOfModules.isClosed_supp _ _ _ (hcoh j).isFiniteType⟩)
    (a b : ℤ) (hGE : E.IsGE a) (hLE : E.IsLE b) :
    DerivedCategoryB.derivedCategoryBBounded (fun N : S.Modules ↦ N.IsCoherent)
      ((derivedPushforwardModules f).obj E) :=
  derivedCategoryBBounded_derivedPushforward_of_hasCoherentBoundedDirectImages f E
    (fun j ↦ hasCoherentBoundedDirectImages_of_isProperOver_supp f _ (hcoh j) (hsupp j))
    a b hGE hLE

end DerivedPushforward

end DCAG.AlgebraicGeometry.ProperSupportCoherent

end
