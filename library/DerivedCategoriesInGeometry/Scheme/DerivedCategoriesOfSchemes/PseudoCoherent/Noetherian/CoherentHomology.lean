/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/Noetherian/CoherentHomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.Noetherian.CoherentModule
public import Preliminaries.CohomologyOfSheaves.Noetherian.BoundedAbove
public import SchemeTheory.CohomologyOfSchemes.CoherentSubquotients.Basic
import Preliminaries.Tags.EgaSgaAttribute
import Preliminaries.Tags.StacksAttribute

/-!
# Pseudo-coherence on a Noetherian scheme

Let `X` be a Noetherian scheme. An object `E` of `D_QCoh(𝒪_X)` is `m`-pseudo-coherent if and only if
it is bounded above and `Hⁱ(E)` is coherent for `i ≥ m`. So the pseudo-coherent objects of
`D_QCoh(𝒪_X)` are those of `D⁻_Coh(𝒪_X)`.

## Main results

* `AlgebraicGeometry.isPseudoCoherentFrom_iff_coherent_homology`
* `AlgebraicGeometry.isPseudoCoherent_iff_boundedAbove_coherent_homology`

## References

* [Stacks Project, Tag 08E8](https://stacks.math.columbia.edu/tag/08E8)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits StrictlyPerfect TopologicalSpace

namespace AlgebraicGeometry

universe u

attribute [local instance] HasDerivedCategory.standard

/-- If a cohomology sheaf of a complex is quasi-coherent, then so is that of its restriction to an
open subset. -/
private theorem isQuasicoherent_homology_restrictComplex (X : Scheme.{u})
    (K : CochainComplex (OXMod.{u, u} X.toRingedSpace) ℤ) (i : ℤ)
    [SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) (K.homology i)]
    (U : Opens X.toRingedSpace.carrier) :
    SheafOfModules.IsQuasicoherent (R := (Scheme.Opens.toScheme (X := X) U).ringCatSheaf)
      ((RingedSpace.restrictComplex K U).homology i) := by
  have hlim : PreservesFiniteLimits (RingedSpace.restrictModules X.toRingedSpace U) :=
    RingedSpace.restrictModules_preservesFiniteLimits X.toRingedSpace U
  have hcolim : PreservesFiniteColimits (RingedSpace.restrictModules X.toRingedSpace U) :=
    RingedSpace.restrictModules_preservesFiniteColimits X.toRingedSpace U
  have e : (RingedSpace.restrictComplex K U).homology i ≅
      (RingedSpace.restrictModules X.toRingedSpace U).obj (K.homology i) :=
    (K.sc i).mapHomologyIso (RingedSpace.restrictModules X.toRingedSpace U)
  exact (SheafOfModules.isQuasicoherent
      (Scheme.Opens.toScheme (X := X) U).ringCatSheaf).prop_of_iso e.symm
    (((SheafOfModules.isQuasicoherent
      (Scheme.Opens.toScheme (X := X) U).ringCatSheaf).prop_of_iso
      ((AlgebraicGeometry.RingedSpace.restrictModulesIsoRestrictFunctor X U).app
        (K.homology i)).symm
      (Scheme.Modules.isQuasicoherent_restrictFunctor (Scheme.Opens.ι (X := X) U)
        (K.homology i))))

/-- Let `X` be locally Noetherian and `K` an `m`-pseudo-coherent complex. If `Hⁱ(K)` is
quasi-coherent and `i ≥ m`, then `Hⁱ(K)` is coherent near every point. -/
private theorem exists_isCoherent_restrictModules_homology (X : Scheme.{u})
    [IsLocallyNoetherian X] (K : CochainComplex (OXMod.{u, u} X.toRingedSpace) ℤ) (m : ℤ)
    (hK : RingedSpace.IsPseudoCoherentComplexFrom K m) (i : ℤ) (hi : m ≤ i)
    [SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) (K.homology i)]
    (y : X.toRingedSpace.carrier) : ∃ U : Opens X.toRingedSpace.carrier, y ∈ U ∧
      SheafOfModules.IsCoherent
        ((RingedSpace.restrictModules X.toRingedSpace U).obj (K.homology i)) := by
  obtain ⟨U, hyU, P, hP, α, hgt, hepi⟩ := hK y
  refine ⟨U, hyU, ?_⟩
  have hNU : IsLocallyNoetherian (Scheme.Opens.toScheme (X := X) U) :=
    isLocallyNoetherian_of_isOpenImmersion (Scheme.Opens.ι (X := X) U)
  have hlim : PreservesFiniteLimits (RingedSpace.restrictModules X.toRingedSpace U) :=
    RingedSpace.restrictModules_preservesFiniteLimits X.toRingedSpace U
  have hcolim : PreservesFiniteColimits (RingedSpace.restrictModules X.toRingedSpace U) :=
    RingedSpace.restrictModules_preservesFiniteColimits X.toRingedSpace U
  have e : (RingedSpace.restrictComplex K U).homology i ≅
      (RingedSpace.restrictModules X.toRingedSpace U).obj (K.homology i) :=
    (K.sc i).mapHomologyIso (RingedSpace.restrictModules X.toRingedSpace U)
  have hqcRC := isQuasicoherent_homology_restrictComplex X K i U
  have hPc : SheafOfModules.IsCoherent (P.homology i) :=
    DCAG.AlgebraicGeometry.PerfectCohomology.isCoherent_homology_of_isStrictlyPerfect
      (Scheme.Opens.toScheme (X := X) U) P hP i
  have hepi' : Epi (HomologicalComplex.homologyMap α i) := by
    rcases hi.eq_or_lt with rfl | hlt
    · exact hepi
    · have := hgt i hlt
      infer_instance
  have hGc := @DCAG.AlgebraicGeometry.CoherentSubquotients.isCoherent_of_epi
    (Scheme.Opens.toScheme (X := X) U) hNU (P.homology i)
    ((RingedSpace.restrictComplex K U).homology i) hPc hqcRC
    (HomologicalComplex.homologyMap α i) hepi'
  exact DCAG.AlgebraicGeometry.PerfectCohomology.isCoherentStacks_of_iso e
    hGc

/-- On a locally Noetherian scheme, let `E` be `m`-pseudo-coherent with quasi-coherent cohomology.
Then `Hⁱ(E)` is coherent for `i ≥ m`. -/
public theorem isCoherent_homology_of_isPseudoCoherentFrom (X : Scheme.{u})
    [IsLocallyNoetherian X] (E : DerivedCategory X.Modules) (m : ℤ)
    (hqc : ∀ j : ℤ, ((DerivedCategory.homologyFunctor X.Modules j).obj E).IsQuasicoherent)
    (hE : RingedSpace.IsPseudoCoherentFrom (X := X.toRingedSpace) E m)
    (i : ℤ) (hi : m ≤ i) :
    ((DerivedCategory.homologyFunctor X.Modules i).obj E).IsCoherent := by
  obtain ⟨K, hK, ⟨eK⟩⟩ := hE
  have eh : K.homology i ≅ (DerivedCategory.homologyFunctor X.Modules i).obj E :=
    ((DerivedCategory.homologyFunctorFactors (OXMod.{u, u} X.toRingedSpace) i).app K).symm ≪≫
      (DerivedCategory.homologyFunctor (OXMod.{u, u} X.toRingedSpace) i).mapIso eK
  have hqcK : SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) (K.homology i) :=
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso eh.symm (hqc i)
  choose U hyU hcU using exists_isCoherent_restrictModules_homology X K m hK i hi
  have hKc : (K.homology i).IsCoherent := by
    refine Modules.isCoherent_of_restrict (K.homology i) U ?_ fun y ↦ ?_
    · refine eq_top_iff.mpr fun y _ ↦ ?_
      exact Opens.mem_iSup.mpr ⟨y, hyU y⟩
    · exact (DCAG.AlgebraicGeometry.PerfectCohomology.isCoherentStacks_of_iso
        ((AlgebraicGeometry.RingedSpace.restrictModulesIsoRestrictFunctor X
          (U y)).app (K.homology i)) (hcU y))
  exact (DCAG.AlgebraicGeometry.PerfectCohomology.isCoherentStacks_of_iso eh
    hKc)

/-- On a Noetherian scheme, an object `E` of `D_QCoh(𝒪_X)` is `m`-pseudo-coherent if and only if it
is bounded above and `Hⁱ(E)` is coherent for `i ≥ m`. -/
@[stacks 08E8 "equivalence in degree m", sga "6 I 3.5" "b), Noetherian scheme"]
public theorem isPseudoCoherentFrom_iff_coherent_homology (X : Scheme.{u}) [IsNoetherian X]
    (E : (DerivedCategoryB.derivedCategoryB
      (SheafOfModules.isQuasicoherent X.ringCatSheaf)).FullSubcategory)
    (m : ℤ) :
    RingedSpace.IsPseudoCoherentFrom (X := X.toRingedSpace) E.1 m ↔
      ((∀ i : ℤ, m ≤ i →
          ((DerivedCategory.homologyFunctor X.Modules i).obj E.1).IsCoherent) ∧
        DerivedCategoryB.IsBoundedAbove E.1) := by
  refine ⟨fun hE ↦ ⟨fun i hi ↦
    isCoherent_homology_of_isPseudoCoherentFrom X E.1 m E.property hE i hi,
      isBoundedAbove_of_isPseudoCoherentFrom X E.1 m hE⟩, ?_⟩
  rintro ⟨hcoh, b, hb⟩
  exact RingedSpace.isPseudoCoherentFrom_of_isLE_homology (X := X.toRingedSpace) E.1 m b
    ((DerivedCategory.isLE_iff E.1 b).mpr fun j hj ↦ hb j hj) fun i hi ↦
      isPseudoCoherentFrom_singleFunctor_zero_of_isCoherent X _
        (hcoh i hi) (m - i)

/-- On a Noetherian scheme, an object of `D_QCoh(𝒪_X)` is pseudo-coherent if and only if it is in
`D⁻_Coh(𝒪_X)`. -/
@[stacks 08E8 "identification with D⁻_Coh", sga "6 I 3.5" "b) last claim, Noeth X"]
public theorem isPseudoCoherent_iff_boundedAbove_coherent_homology (X : Scheme.{u})
    [IsNoetherian X]
    (E : (DerivedCategoryB.derivedCategoryB
      (SheafOfModules.isQuasicoherent X.ringCatSheaf)).FullSubcategory) :
    RingedSpace.IsPseudoCoherent (X := X.toRingedSpace) E.1 ↔
      (DerivedCategoryB.IsBoundedAbove E.1 ∧
        ∀ i : ℤ,
          ((DerivedCategory.homologyFunctor X.Modules i).obj E.1).IsCoherent) := by
  refine ⟨fun h ↦ ⟨((isPseudoCoherentFrom_iff_coherent_homology X E 0).1
    (h.isPseudoCoherentFrom 0)).2, fun i ↦ ((isPseudoCoherentFrom_iff_coherent_homology X E i).1
      (h.isPseudoCoherentFrom i)).1 i le_rfl⟩, ?_⟩
  rintro ⟨hb, hcoh⟩
  obtain ⟨K, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage
    (F := DerivedCategory.Q (C := OXMod.{u, u} X.toRingedSpace)) E.1
  exact ⟨K, fun m ↦ RingedSpace.isPseudoCoherentComplexFrom_of_iso E.1 m
    ((isPseudoCoherentFrom_iff_coherent_homology X E m).2 ⟨fun i _ ↦ hcoh i, hb⟩) K e, ⟨e⟩⟩

end AlgebraicGeometry

end
