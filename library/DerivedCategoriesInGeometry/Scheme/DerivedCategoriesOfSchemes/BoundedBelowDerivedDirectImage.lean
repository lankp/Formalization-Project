/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProperSupportCoherent/BoundedBelowDerivedDirectImage.lean
Changed: reduced to the declarations that this library needs, and revised to its conventions.
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedDirectImage
public import Preliminaries.CohomologyOfSheaves.Leray.ModuleSheafSpectralSequence
public import Preliminaries.DerivedCategories.DerivedFunctorOfAnAcyclicComplex
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MittagLeffler
public import SchemeTheory.CohomologyOfSchemes.InductionPrinciple.Basic

/-!
# The derived direct image of a bounded below coherent complex with proper support

Let `S` be a Noetherian scheme, `f : X ⟶ S` a morphism locally of finite type and `E` an object of
`D^+_Coh(𝒪_X)` such that the support of every `H^i(E)` is proper over `S`. Then `Rf_*E` is an
object of `D^+_Coh(𝒪_S)` ([Stacks, Tag 0D0B]).

## Main results

* `isGE_derivedPushforward`: `Rf_*` sends `D^{≥a}(𝒪_X)` into `D^{≥a}(𝒪_S)`.
* `derivedCategoryBPlus_derivedPushforward_of_isGE`: `Rf_*E` is in `D^+_Coh(𝒪_S)` for `E` in
  degrees `≥ b`.
* `derivedCategoryBPlus_derivedPushforward_of_isProperOver_supp`: `Rf_*E` is in `D^+_Coh(𝒪_S)` for
  `E` in `D^+_Coh(𝒪_X)` with cohomology of proper support.

## References

* [Stacks Project, Tag 05TC](https://stacks.math.columbia.edu/tag/05TC)
* [Stacks Project, Tag 08E2](https://stacks.math.columbia.edu/tag/08E2)
* [Stacks Project, Tag 0D0B](https://stacks.math.columbia.edu/tag/0D0B)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open CategoryTheory.Pretriangulated

universe u

namespace DCAG.AlgebraicGeometry.ProperSupportCoherent

attribute [local instance 2000] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

section DerivedPushforward

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-! ### Left `t`-exactness of the derived direct image -/

/-- If `E` lies in degrees `≥ a`, so does `Rf_*E`. For the derived direct image on `D^+(𝒪_X)` this
is [Stacks, Tag 05TC] (1). -/
theorem isGE_derivedPushforward (E : DerivedCategory X.Modules) (a : ℤ) (hE : E.IsGE a) :
    ((derivedPushforwardModules f).obj E).IsGE a := by
  let E' : DerivedCategory.Plus X.Modules := ⟨E, ⟨a, hE⟩⟩
  have hE' : E'.IsGE a := (DerivedCategory.Plus.isGE_ι_obj_iff E' a).mp hE
  obtain ⟨e⟩ := CategoryTheory.Functor.nonempty_obj_iso_rightDerivedFunctorPlus
    (Scheme.Modules.pushforward f) (derivedPushforwardModules f)
    (derivedPushforwardModulesUnit f)
    (fun I hI ↦ RingedSpace.isIso_derivedPushforwardUnit_app_of_isKInjective _ I hI) E' a hE
  have hRP : ((Scheme.Modules.pushforward f).rightDerivedFunctorPlus.obj E').IsGE a :=
    CategoryTheory.Functor.isGE_rightDerivedFunctorPlus_obj _ E' a
  have hR : DerivedCategory.TStructure.t.IsGE
      ((Scheme.Modules.pushforward f).rightDerivedFunctorPlus.obj E').obj a :=
    (DerivedCategory.Plus.isGE_ι_obj_iff _ a).mpr hRP
  exact DerivedCategory.TStructure.t.isGE_of_iso e.symm a

/-! ### The dévissage hypothesis after truncating from above -/

/-- The higher direct images of a zero module vanish. A zero module is injective, so its higher
direct images vanish outside degree zero, and in degree zero they are its direct image. -/
theorem isZero_rightDerivedPlus_of_isZero {M : X.Modules} (hM : IsZero M) (p : ℤ) :
    IsZero (((Scheme.Modules.pushforward f).rightDerivedPlus p).obj M) := by
  have : Injective M := Injective.of_iso hM.isoZero.symm (Injective.zero_injective (C := X.Modules))
  rcases eq_or_ne p 0 with rfl | hp
  · exact IsZero.of_iso ((Scheme.Modules.pushforward f).map_isZero hM)
      (DCAG.AlgebraicGeometry.HigherDirectImage.higherDirectImageZeroIso f M)
  · exact CategoryTheory.Functor.isZero_rightDerivedPlus_obj_injective
      (Scheme.Modules.pushforward f) p hp M

/-- The higher direct images of a zero module are coherent and vanish in large degrees. -/
theorem HasCoherentBoundedDirectImages.of_isZero {M : X.Modules} (hM : IsZero M) :
    HasCoherentBoundedDirectImages f M :=
  ⟨fun p ↦ DCAG.AlgebraicGeometry.CoherentDevissage.isCoherent_of_isZero
    (R := S.ringCatSheaf) (isZero_rightDerivedPlus_of_isZero f hM p), 0,
    fun p _ ↦ isZero_rightDerivedPlus_of_isZero f hM p⟩

/-- The cohomology sheaves of `τ_{≤n}E` have coherent and bounded direct images: they are those of
`E` in degrees `≤ n` and zero in degrees `> n`. -/
theorem hasCoherentBoundedDirectImages_homology_truncLE [IsNoetherian S] [LocallyOfFiniteType f]
    (E : DerivedCategory X.Modules)
    (hcoh : ∀ j : ℤ, ((DerivedCategory.homologyFunctor X.Modules j).obj E).IsCoherent)
    (hsupp : ∀ j : ℤ, IsProperOver f
      ⟨SheafOfModules.supp ((DerivedCategory.homologyFunctor X.Modules j).obj E),
        @SheafOfModules.isClosed_supp _ _ _ (hcoh j).isFiniteType⟩)
    (n j : ℤ) :
    HasCoherentBoundedDirectImages f ((DerivedCategory.homologyFunctor X.Modules j).obj
      ((DerivedCategory.TStructure.t.truncLE n).obj E)) := by
  by_cases hj : j ≤ n
  · have := DerivedCategory.isIso_homologyMap_truncLEι_app n j hj E
    exact HasCoherentBoundedDirectImages.of_iso f
      (asIso ((DerivedCategory.homologyFunctor X.Modules j).map
        ((DerivedCategory.TStructure.t.truncLEι n).app E))).symm
      (hasCoherentBoundedDirectImages_of_isProperOver_supp f _ (hcoh j) (hsupp j))
  · exact HasCoherentBoundedDirectImages.of_isZero f
      (DerivedCategory.isZero_of_isLE _ n j (by lia))

/-! ### Stacks 0D0B -/

/-- Let `S` be Noetherian, `f` locally of finite type and `E` an object of `D(𝒪_X)` in degrees `≥ b`
whose cohomology sheaves are coherent with support proper over `S`. Then `Rf_*E` is bounded
below with coherent cohomology sheaves. -/
theorem derivedCategoryBPlus_derivedPushforward_of_isGE [IsNoetherian S] [LocallyOfFiniteType f]
    (E : DerivedCategory X.Modules)
    (hcoh : ∀ j : ℤ, ((DerivedCategory.homologyFunctor X.Modules j).obj E).IsCoherent)
    (hsupp : ∀ j : ℤ, IsProperOver f
      ⟨SheafOfModules.supp ((DerivedCategory.homologyFunctor X.Modules j).obj E),
        @SheafOfModules.isClosed_supp _ _ _ (hcoh j).isFiniteType⟩)
    (b : ℤ) (hGE : E.IsGE b) :
    DerivedCategoryB.derivedCategoryBPlus (fun N : S.Modules ↦ N.IsCoherent)
      ((derivedPushforwardModules f).obj E) := by
  have hb := isGE_derivedPushforward f E b hGE
  refine ⟨⟨b, fun n hn ↦
    ((derivedPushforwardModules f).obj E).isZero_of_isGE b n hn⟩, fun n ↦ ?_⟩
  have hLE' : ((DerivedCategory.TStructure.t.truncLE n).obj E).IsLE
      (b + (((n - b).toNat : ℕ) : ℤ)) :=
    DerivedCategory.TStructure.t.isLE_of_le _ n (b + (((n - b).toNat : ℕ) : ℤ)) (by lia)
  have h₁ := derivedCategoryBBounded_derivedPushforward_of_bounded f (n - b).toNat b
    ((DerivedCategory.TStructure.t.truncLE n).obj E)
    (fun j _ ↦ hasCoherentBoundedDirectImages_homology_truncLE f E hcoh hsupp n j)
    inferInstance hLE'
  let T := (derivedPushforwardModules f).mapTriangle.obj
    ((DerivedCategory.TStructure.t.triangleLEGE n (n + 1) rfl).obj E)
  have hdist : T ∈ distTriang (DerivedCategory S.Modules) :=
    (derivedPushforwardModules f).map_distinguished _
      (DerivedCategory.TStructure.t.triangleLEGE_distinguished n (n + 1) rfl E)
  have h₃ : T.obj₃.IsGE (n + 1) := isGE_derivedPushforward f
    ((DerivedCategory.TStructure.t.truncGE (n + 1)).obj E) (n + 1) inferInstance
  have hz := T.obj₃.isZero_of_isGE (n + 1) n (by lia)
  have hz' := T.obj₃.isZero_of_isGE (n + 1) (n - 1) (by lia)
  have : Epi ((DerivedCategory.homologyFunctor S.Modules n).map T.mor₁) :=
    ((DerivedCategory.homologyFunctor S.Modules 0).homologySequence_epi_shift_map_mor₁_iff
      T hdist n).2 (hz.eq_of_tgt _ _)
  have : Mono ((DerivedCategory.homologyFunctor S.Modules n).map T.mor₁) :=
    ((DerivedCategory.homologyFunctor S.Modules 0).homologySequence_mono_shift_map_mor₁_iff
      T hdist (n - 1) n (by lia)).2 (hz'.eq_of_src _ _)
  have hiso : IsIso ((DerivedCategory.homologyFunctor S.Modules n).map T.mor₁) :=
    isIso_of_mono_of_epi _
  have hc : ((DerivedCategory.homologyFunctor S.Modules n).obj T.obj₁).IsCoherent := h₁.2 n
  exact DCAG.AlgebraicGeometry.CoherentDevissage.isCoherent_of_iso (R := S.ringCatSheaf)
    (@asIso _ _ _ _ _ hiso).symm

/-- Let `S` be a Noetherian scheme, `f : X ⟶ S` a morphism locally of finite type and `E` an object
of `D^+_Coh(𝒪_X)` such that the support of every `H^i(E)` is proper over `S`. Then `Rf_*E` is an
object of `D^+_Coh(𝒪_S)`. -/
theorem derivedCategoryBPlus_derivedPushforward_of_isProperOver_supp [IsNoetherian S]
    [LocallyOfFiniteType f] (E : DerivedCategory X.Modules)
    (hE : DerivedCategoryB.derivedCategoryBPlus (fun M : X.Modules ↦ M.IsCoherent) E)
    (hsupp : ∀ j : ℤ, IsProperOver f
      ⟨SheafOfModules.supp ((DerivedCategory.homologyFunctor X.Modules j).obj E),
        @SheafOfModules.isClosed_supp _ _ _ (hE.2 j).isFiniteType⟩) :
    DerivedCategoryB.derivedCategoryBPlus (fun N : S.Modules ↦ N.IsCoherent)
      ((derivedPushforwardModules f).obj E) := by
  obtain ⟨N, hN⟩ := hE.1
  obtain ⟨b, hb⟩ := (DerivedCategory.plus_iff E).2 ⟨N - 1, fun n hn ↦ hN n (by lia)⟩
  exact derivedCategoryBPlus_derivedPushforward_of_isGE f E (fun j ↦ hE.2 j) hsupp b hb

end DerivedPushforward

end DCAG.AlgebraicGeometry.ProperSupportCoherent
