/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProperSupportCoherent/PseudoCoherentPushforwardLocallySmall.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectDirectImage
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.QuasicoherentCohomology
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QcqsPushforwardQuasiCoherence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectProperPushforward
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.UniformBoundAnyModel
public import Preliminaries.CohomologyOfSheaves.DerivedPushforwardRelative
public import Preliminaries.CohomologyOfSheaves.InstanceIndependence
public import Preliminaries.DerivedCategories.Duality.DerivedAmplitude.UpperBounds
public import Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall
public import SchemeTheory.CohomologyOfSchemes.ProperCoherenceWitness.ChowStalk
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Derived direct image along a proper morphism preserves pseudo-coherence

Let `f : X ⟶ S` be a proper morphism of schemes with `S` Noetherian. Then `Rf_*` carries
pseudo-coherent objects of `D(𝒪_X)` to pseudo-coherent objects of `D(𝒪_S)`, where `Rf_*` is
`DCAG.Duality.derivedPushforward` and the derived categories are the locally small model
`AlgebraicGeometry.Scheme.Modules.hasDerivedCategory`.

## Main results

* `isPseudoCoherent_derivedPushforward_of_isProper`: `Rf_*` preserves pseudo-coherence, at the
  locally small model.

## References

* [Stacks Project, Tag 08E8](https://stacks.math.columbia.edu/tag/08E8)
* [Stacks Project, Tag 08E2](https://stacks.math.columbia.edu/tag/08E2)
* [Stacks Project, Tag 08D5](https://stacks.math.columbia.edu/tag/08D5)
* [Stacks Project, Tag 02O5](https://stacks.math.columbia.edu/tag/02O5)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(R)` for sheaves of modules on a small site.
-- `D(𝒪_X)` for a scheme.
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe u

namespace DCAG.AlgebraicGeometry.ProperSupportCoherent

/-! ### At the standard model -/

section Standard

attribute [local instance 2000] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- A proper morphism to a Noetherian scheme has Noetherian source. -/
private theorem isNoetherian_of_isProper_of_isNoetherian {X S : Scheme.{u}} (f : X ⟶ S)
    [IsNoetherian S] [IsProper f] : IsNoetherian X := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  exact ⟨⟩

/-- The cohomology sheaves of a truncation from below of an object with coherent cohomology
sheaves are coherent. -/
theorem isCoherent_homology_truncGE (E : DerivedCategory X.Modules)
    (hcoh : ∀ j : ℤ, ((DerivedCategory.homologyFunctor X.Modules j).obj E).IsCoherent)
    (m j : ℤ) :
    ((DerivedCategory.homologyFunctor X.Modules j).obj
      ((DerivedCategory.TStructure.t.truncGE m).obj E)).IsCoherent := by
  by_cases hj : m ≤ j
  · have := AlgebraicGeometry.isIso_homology_truncGE E m j hj
    have : ((DerivedCategory.homologyFunctor X.Modules j).obj
        ((𝟭 (DerivedCategory X.Modules)).obj E)).IsCoherent := hcoh j
    exact CoherentDevissage.isCoherent_of_iso (R := X.ringCatSheaf)
      (asIso ((DerivedCategory.homologyFunctor X.Modules j).map
        ((DerivedCategory.TStructure.t.truncGEπ m).app E))).symm
  · exact CoherentDevissage.isCoherent_of_isZero (R := X.ringCatSheaf)
      (DerivedCategory.isZero_of_isGE ((DerivedCategory.TStructure.t.truncGE m).obj E) m j
        (by omega))

/-- For `f` proper over a Noetherian base, `Rf_*` carries a pseudo-coherent object to a
pseudo-coherent object. -/
theorem isPseudoCoherent_derivedPushforwardModules_of_isProper [IsNoetherian S] [IsProper f]
    (E : DerivedCategory X.Modules)
    (hE : RingedSpace.IsPseudoCoherent (X := X.toRingedSpace) E) :
    RingedSpace.IsPseudoCoherent (X := S.toRingedSpace)
      ((derivedPushforwardModules f).obj E) := by
  have : IsNoetherian X := isNoetherian_of_isProper_of_isNoetherian f
  have hqcE : ∀ j : ℤ, ((DerivedCategory.homologyFunctor X.Modules j).obj E).IsQuasicoherent :=
    isQuasicoherentDerived_of_isPseudoCoherent X E hE
  obtain ⟨⟨b, hb⟩, hcoh⟩ :=
    (isPseudoCoherent_iff_boundedAbove_coherent_homology X ⟨E, hqcE⟩).1 hE
  have hLE : E.IsLE b := (DerivedCategory.isLE_iff E b).2 hb
  obtain ⟨N, hN⟩ := DCAG.Duality.exists_isLE_derivedPushforward_obj f
  have hqcR : ∀ i : ℤ, ((DerivedCategory.homologyFunctor S.Modules i).obj
      ((derivedPushforwardModules f).obj E)).IsQuasicoherent :=
    isQuasicoherent_homologyFunctor_derivedPushforward f E hqcE
  refine (isPseudoCoherent_iff_boundedAbove_coherent_homology S ⟨_, hqcR⟩).2
    ⟨⟨b + N, fun n hn => ?_⟩, fun n => ?_⟩
  · exact (DerivedCategory.isLE_iff _ _).1 (hN E hqcE b hLE) n hn
  · let T := (derivedPushforwardModules f).mapTriangle.obj
      ((DerivedCategory.TStructure.t.triangleLEGE (n - N - 1) (n - N) (by omega)).obj E)
    have hT : T ∈ distTriang (DerivedCategory S.Modules) :=
      (derivedPushforwardModules f).map_distinguished _
        (DerivedCategory.TStructure.t.triangleLEGE_distinguished _ _ (by omega) E)
    have h₁ : T.obj₁.IsLE (n - N - 1 + N) := hN _
      (AlgebraicGeometry.isQuasicoherent_homology_truncLE X E hqcE _) (n - N - 1) inferInstance
    have hz : IsZero ((DerivedCategory.homologyFunctor S.Modules n).obj T.obj₁) :=
      DerivedCategory.isZero_of_isLE _ (n - N - 1 + N) n (by omega)
    have hz' : IsZero ((DerivedCategory.homologyFunctor S.Modules (n + 1)).obj T.obj₁) :=
      DerivedCategory.isZero_of_isLE _ (n - N - 1 + N) (n + 1) (by omega)
    have : Mono ((DerivedCategory.homologyFunctor S.Modules n).map T.mor₂) :=
      ((DerivedCategory.homologyFunctor S.Modules 0).homologySequence_mono_shift_map_mor₂_iff
        T hT n).2 (hz.eq_of_src _ _)
    have : Epi ((DerivedCategory.homologyFunctor S.Modules n).map T.mor₂) :=
      ((DerivedCategory.homologyFunctor S.Modules 0).homologySequence_epi_shift_map_mor₂_iff
        T hT n (n + 1) rfl).2 (hz'.eq_of_tgt _ _)
    have hiso : IsIso ((DerivedCategory.homologyFunctor S.Modules n).map T.mor₂) :=
      isIso_of_mono_of_epi _
    have := hLE
    have hb₃ := derivedCategoryBBounded_derivedPushforward_of_isProperOver_supp f
      ((DerivedCategory.TStructure.t.truncGE (n - N)).obj E) (isCoherent_homology_truncGE E hcoh _)
      (fun _ => RelativelyPerfectProperPushforward.isProperOver_of_isProper f _)
      ProperCoherenceWitness.higherDirectImageIsCoherentOverAffineBase (n - N) b
      inferInstance inferInstance
    have : ((DerivedCategory.homologyFunctor S.Modules n).obj T.obj₃).IsCoherent := hb₃.2 n
    exact CoherentDevissage.isCoherent_of_iso (R := S.ringCatSheaf)
      (@asIso _ _ _ _ _ hiso)

end Standard

/-! ### At the locally small model -/

section LocallySmall

variable {Z : Scheme.{u}}

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- **Pseudo-coherence of `Rf_*E` transports from the standard model to the locally small one.**
If `E` is represented by the complex `K` and `Rf_*` of the object represented by `K` at the
standard model is pseudo-coherent, then `Rf_*E` is pseudo-coherent at the locally small model. -/
theorem isPseudoCoherent_derivedPushforward_of_standard (E : DerivedCategory X.Modules)
    (K : CochainComplex X.Modules ℤ) (eQ : DerivedCategory.Q.obj K ≅ E)
    (h : @RingedSpace.IsPseudoCoherent S.toRingedSpace (HasDerivedCategory.standard S.Modules)
      ((derivedPushforwardModules f).obj
        ((@DerivedCategory.Q X.Modules _ _ (HasDerivedCategory.standard X.Modules)).obj K))) :
    RingedSpace.IsPseudoCoherent (X := S.toRingedSpace)
      ((DCAG.Duality.derivedPushforward f).obj E) := by
  obtain ⟨I, s, hI, hs⟩ := AlgebraicGeometry.Scheme.Modules.exists_quasiIso_isKInjective X K
  let eStd := (derivedPushforwardModules f).mapIso
      ((@DerivedCategory.quotientCompQhIso X.Modules _ _
        (HasDerivedCategory.standard X.Modules)).app K).symm ≪≫
    @DCAG.Duality.derivedPushforwardObjIso X S f (HasDerivedCategory.standard X.Modules)
      (HasDerivedCategory.standard S.Modules) K I s hI hs
  let eLS := (DCAG.Duality.derivedPushforward f).mapIso
      (eQ.symm ≪≫ ((DerivedCategory.quotientCompQhIso X.Modules).app K).symm) ≪≫
    DCAG.Duality.derivedPushforwardObjIso f s hI hs
  exact @RingedSpace.IsPseudoCoherent.of_iso _ (Scheme.Modules.hasDerivedCategory S) _ _
    (RingedSpace.isPseudoCoherent_Q_transfer (HasDerivedCategory.standard S.Modules)
      (Scheme.Modules.hasDerivedCategory S) _
      (@RingedSpace.IsPseudoCoherent.of_iso _ (HasDerivedCategory.standard S.Modules) _ _ h eStd))
    eLS.symm

/-- **`Rf_*` preserves pseudo-coherence at the locally small model.** For `f : X ⟶ S` proper
with `S` Noetherian, `Rf_*` carries a pseudo-coherent object of the locally small `D(𝒪_X)` to a
pseudo-coherent object of `D(𝒪_S)`. -/
theorem isPseudoCoherent_derivedPushforward_of_isProper [IsNoetherian S] [IsProper f]
    (E : DerivedCategory X.Modules)
    (hE : RingedSpace.IsPseudoCoherent (X := X.toRingedSpace) E) :
    RingedSpace.IsPseudoCoherent (X := S.toRingedSpace)
      ((DCAG.Duality.derivedPushforward f).obj E) := by
  let K := DerivedCategory.Q.objPreimage E
  let eQ : DerivedCategory.Q.obj K ≅ E := DerivedCategory.Q.objObjPreimageIso E
  exact isPseudoCoherent_derivedPushforward_of_standard f E K eQ
    (isPseudoCoherent_derivedPushforwardModules_of_isProper f _
      (RingedSpace.isPseudoCoherent_Q_transfer _ _ K (hE.of_iso eQ.symm)))

end LocallySmall

end DCAG.AlgebraicGeometry.ProperSupportCoherent
