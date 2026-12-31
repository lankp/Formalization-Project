/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProperSupportCoherent/PseudoCoherentPushforwardLocallySmall.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectProperPushforward
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.UniformBoundAnyModel
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.InstanceIndependence
public import Preliminaries.CohomologyOfSheaves.PushforwardClosedImmersion
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedBelowNaturalTransformations

/-!
# Derived direct images of pseudo-coherent complexes along proper morphisms

Let `f : X ⟶ S` be a proper morphism to a Noetherian scheme.  Then `Rf_*` maps pseudo-coherent
complexes to pseudo-coherent complexes.

## Main results

* `DCAG.AlgebraicGeometry.ProperSupportCoherent.isPseudoCoherent_derivedPushforward_of_isProper`:
  this statement, at the locally small derived categories.
-/

-- The locally small derived categories, which are not global instances.
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe u

namespace DCAG.AlgebraicGeometry.ProperSupportCoherent

/-! ### The standard derived categories -/

section Standard

attribute [local instance 2000] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- The source of a proper morphism to a Noetherian scheme is Noetherian. -/
private theorem isNoetherian_of_isProper_of_isNoetherian {X S : Scheme.{u}} (f : X ⟶ S)
    [IsNoetherian S] [IsProper f] : IsNoetherian X := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  exact ⟨⟩

/-- If the cohomology sheaves of `E` are coherent, then so are those of `τ_{≥ m} E`. -/
theorem isCoherent_homology_truncGE (E : DerivedCategory X.Modules)
    (hcoh : ∀ j : ℤ, ((DerivedCategory.homologyFunctor X.Modules j).obj E).IsCoherent)
    (m j : ℤ) :
    ((DerivedCategory.homologyFunctor X.Modules j).obj
      ((DerivedCategory.TStructure.t.truncGE m).obj E)).IsCoherent := by
  by_cases hj : m ≤ j
  · have := DerivedCategory.isIso_homologyMap_truncGEπ_app m j hj E
    have : ((DerivedCategory.homologyFunctor X.Modules j).obj
        ((𝟭 (DerivedCategory X.Modules)).obj E)).IsCoherent := hcoh j
    exact CoherentDevissage.isCoherent_of_iso (R := X.ringCatSheaf)
      (asIso ((DerivedCategory.homologyFunctor X.Modules j).map
        ((DerivedCategory.TStructure.t.truncGEπ m).app E))).symm
  · exact CoherentDevissage.isCoherent_of_isZero (R := X.ringCatSheaf)
      (DerivedCategory.isZero_of_isGE ((DerivedCategory.TStructure.t.truncGE m).obj E) m j
        (by lia))

/-- Let `f : X ⟶ S` be proper with `S` Noetherian.  Then `Rf_*` maps pseudo-coherent complexes to
pseudo-coherent complexes, at the standard derived categories. -/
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
    ⟨⟨b + N, fun n hn ↦ ?_⟩, fun n ↦ ?_⟩
  · exact (DerivedCategory.isLE_iff _ _).1 (hN E hqcE b hLE) n hn
  · let T := (derivedPushforwardModules f).mapTriangle.obj
      ((DerivedCategory.TStructure.t.triangleLEGE (n - N - 1) (n - N) (by lia)).obj E)
    have hT : T ∈ distTriang (DerivedCategory S.Modules) :=
      (derivedPushforwardModules f).map_distinguished _
        (DerivedCategory.TStructure.t.triangleLEGE_distinguished _ _ (by lia) E)
    have h₁ : T.obj₁.IsLE (n - N - 1 + N) := hN _
      (AlgebraicGeometry.isQuasicoherent_homology_truncLE X E hqcE _) (n - N - 1) inferInstance
    have hiso := DerivedCategory.isIso_homologyMap_mor₂_of_isLE₁ T hT n _ h₁ (by lia)
    have := hLE
    have hb₃ := derivedCategoryBBounded_derivedPushforward_of_isProperOver_supp f
      ((DerivedCategory.TStructure.t.truncGE (n - N)).obj E) (isCoherent_homology_truncGE E hcoh _)
      (fun _ ↦ RelativelyPerfectProperPushforward.isProperOver_of_isProper f _)
      (n - N) b inferInstance inferInstance
    have : ((DerivedCategory.homologyFunctor S.Modules n).obj T.obj₃).IsCoherent := hb₃.2 n
    exact CoherentDevissage.isCoherent_of_iso (R := S.ringCatSheaf)
      (@asIso _ _ _ _ _ hiso)

end Standard

/-! ### The locally small derived categories -/

section LocallySmall

variable {Z : Scheme.{u}}

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- Let the complex `K` represent `E`.  If `Rf_* K` is pseudo-coherent at the standard derived
category, then `Rf_* E` is pseudo-coherent at the locally small one. -/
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
  obtain ⟨L, hL, ⟨e⟩⟩ :=
    @RingedSpace.IsPseudoCoherent.of_iso _ (HasDerivedCategory.standard S.Modules) _ _ h eStd
  let t := DerivedCategory.transferQObjIso (C := S.Modules) (HasDerivedCategory.standard S.Modules)
    (Scheme.Modules.hasDerivedCategory S) L _ e
  exact ⟨L, hL, ⟨(t ≪≫ eLS.symm :)⟩⟩

/-- Let `f : X ⟶ S` be proper with `S` Noetherian.  Then `Rf_*` maps pseudo-coherent complexes to
pseudo-coherent complexes, at the locally small derived categories. -/
theorem isPseudoCoherent_derivedPushforward_of_isProper [IsNoetherian S] [IsProper f]
    (E : DerivedCategory X.Modules)
    (hE : RingedSpace.IsPseudoCoherent (X := X.toRingedSpace) E) :
    RingedSpace.IsPseudoCoherent (X := S.toRingedSpace)
      ((DCAG.Duality.derivedPushforward f).obj E) := by
  let K := DerivedCategory.Q.objPreimage E
  let eQ : DerivedCategory.Q.obj K ≅ E := DerivedCategory.Q.objObjPreimageIso E
  obtain ⟨L, hL, ⟨e⟩⟩ := hE.of_iso eQ.symm
  exact isPseudoCoherent_derivedPushforward_of_standard f E K eQ
    (isPseudoCoherent_derivedPushforwardModules_of_isProper f _
      ⟨L, hL, ⟨DerivedCategory.transferQObjIso _ _ L K e⟩⟩)

end LocallySmall

end DCAG.AlgebraicGeometry.ProperSupportCoherent
