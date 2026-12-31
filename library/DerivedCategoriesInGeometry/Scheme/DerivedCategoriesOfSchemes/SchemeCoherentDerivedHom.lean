/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/DerivedTilde/SchemeCoherentDerivedHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineCoherentDerivedHom
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedEquivalenceBoundedBelow
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.OpenImmersion.SheafHomSchemeIsoModel
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointLemmas.ExactSupportQuasicoherent
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomAnyModel
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.LocalApproximation
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology
public import Preliminaries.ModulesOnSites.Presheaf.WellPowered
public import Preliminaries.MoreOnAlgebra.Dualizing.CoextendRestrictComparison.BoundedBelowCoherent
public import Preliminaries.MoreOnAlgebra.Dualizing.CoextendRestrictComparison.HomologyExt
public import Preliminaries.MoreOnAlgebra.Dualizing.DerivedHomFinite
public import Preliminaries.MoreOnAlgebra.PseudoCoherentRelative.TildeOpenImmersion
public import SchemeTheory.CohomologyOfSchemes.IdealFiltration.NoetherianInduction
public import SchemeTheory.CohomologyOfSchemes.IdealPowerSmul.Splitting
public import SchemeTheory.CohomologyOfSchemes.IrreducibleDevissage.IntegralSupport

/-!
# Coherence of the derived internal Hom on a locally Noetherian scheme

Let `X` be a locally Noetherian scheme, `K` an object of `D⁻_Coh(𝒪_X)` and `L` an object of
`D⁺_Coh(𝒪_X)`. Then `R𝓗om_{𝒪_X}(K, L)` lies in `D⁺_Coh(𝒪_X)` ([Stacks, Tag 0D0C]).

## Main results

* `AlgebraicGeometry.exists_derivedCategoryBMinus_finite_iso_tilde` and
  `AlgebraicGeometry.exists_derivedCategoryBPlus_finite_iso_tilde` — an object of
  `D⁻_Coh(𝒪_{Spec R})` resp. `D⁺_Coh(𝒪_{Spec R})` is the derived sheafification of an object of
  `D⁻_Coh(R)` resp. `D⁺_Coh(R)`.
* `AlgebraicGeometry.isCoherent_restrict_of_isOpenImmersion`,
  `AlgebraicGeometry.derivedCategoryBMinus_isCoherent_restrictFunctor_mapDerivedCategory` and
  `AlgebraicGeometry.derivedCategoryBPlus_isCoherent_restrictFunctor_mapDerivedCategory` —
  coherence, `D⁻_Coh` and `D⁺_Coh` pass to the restriction along an open immersion.
* `AlgebraicGeometry.isCoherent_homology_derivedSheafHom_of_isAffine` and
  `AlgebraicGeometry.isCoherent_homology_derivedSheafHom` — the cohomology sheaves of `R𝓗om(K, L)`
  are coherent, on an affine scheme and on an arbitrary locally Noetherian scheme.
* `AlgebraicGeometry.derivedCategoryBPlus_isCoherent_derivedSheafHom` — `R𝓗om(K, L)` lies in
  `D⁺_Coh(𝒪_X)`.

## References

* [Stacks, Tag 0D0C](https://stacks.math.columbia.edu/tag/0D0C)
* [Stacks, Tag 08DL](https://stacks.math.columbia.edu/tag/08DL)
* [Stacks, Tag 06Z0](https://stacks.math.columbia.edu/tag/06Z0)
* [Stacks, Tag 01XZ](https://stacks.math.columbia.edu/tag/01XZ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

attribute [local instance 10000] HasDerivedCategory.standard

universe u

namespace AlgebraicGeometry

variable (R : CommRingCat.{u})

/-- Derived sheafification preserves and reflects cohomological boundedness above. -/
theorem isBoundedAbove_tilde_mapDerivedCategory_obj_iff (M : DerivedCategory (ModuleCat.{u} R)) :
    DerivedCategoryB.IsBoundedAbove ((tilde.functor R).mapDerivedCategory.obj M) ↔
      DerivedCategoryB.IsBoundedAbove M :=
  ⟨fun ⟨n, hn⟩ ↦ ⟨n, fun i hi ↦
      (StandardModel.isZero_homology_mapDerivedCategory_obj_iff R M i).1 (hn i hi)⟩,
    fun ⟨n, hn⟩ ↦ ⟨n, fun i hi ↦
      (StandardModel.isZero_homology_mapDerivedCategory_obj_iff R M i).2 (hn i hi)⟩⟩

/-- A cohomology module of `M` is finite as soon as the corresponding cohomology sheaf of `M̃` is
coherent. -/
theorem finite_homology_of_isCoherent_homology_tilde (M : DerivedCategory (ModuleCat.{u} R))
    (n : ℤ)
    (h : ((DerivedCategory.homologyFunctor (Spec R).Modules n).obj
        ((tilde.functor R).mapDerivedCategory.obj M)).IsCoherent) :
    Module.Finite R ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).obj M) := by
  have hft : ((DerivedCategory.homologyFunctor (Spec R).Modules n).obj
      ((tilde.functor R).mapDerivedCategory.obj M)).IsFiniteType :=
    (DCAG.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent _).2
  have hsrc : (((tilde.functor R).mapDerivedCategory ⋙
      DerivedCategory.homologyFunctor (Spec R).Modules n).obj M).IsFiniteType := hft
  have hft' : ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) n ⋙
      tilde.functor R).obj M).IsFiniteType :=
    DCAG.SheafOfModules.isFiniteType_of_iso.{u}
      (((tilde.functor R).mapDerivedCategoryHomologyIso n).app M)
  exact (tilde_isFiniteType_iff _).mp hft'

/-- Coherence is invariant under isomorphism. -/
theorem isCoherent_of_modulesIso {X : Scheme.{u}} {F G : X.Modules} (e : F ≅ G)
    (h : F.IsCoherent) : G.IsCoherent :=
  (DCAG.SheafOfModules.coherentModules X.ringCatSheaf).prop_of_iso e h

/-- The cohomology sheaves of a complex with coherent cohomology sheaves are quasi-coherent. -/
private theorem isQuasicoherent_homology_of_isCoherent {X : Scheme.{u}}
    (E : DerivedCategory X.Modules)
    (hE : ∀ n, ((DerivedCategory.homologyFunctor X.Modules n).obj E).IsCoherent) (n : ℤ) :
    ((DerivedCategory.homologyFunctor X.Modules n).obj E).IsQuasicoherent :=
  have := hE n
  (DCAG.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent _).1

/-- A complex of `R`-modules whose derived sheafification is isomorphic to a coherent complex
has finite cohomology modules. -/
private theorem finite_homology_of_iso_tilde (M : DerivedCategory (ModuleCat.{u} R))
    (E : DerivedCategory (Spec R).Modules) (e : (tilde.functor R).mapDerivedCategory.obj M ≅ E)
    (hE : ∀ n, ((DerivedCategory.homologyFunctor (Spec R).Modules n).obj E).IsCoherent) (n : ℤ) :
    Module.Finite R ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).obj M) :=
  finite_homology_of_isCoherent_homology_tilde R M n
    (isCoherent_of_modulesIso ((DerivedCategory.homologyFunctor (Spec R).Modules n).mapIso e).symm
      (hE n))

/-- An object of `D⁻_Coh(𝒪_{Spec R})` is the derived sheafification of an object of `D⁻_Coh(R)`. -/
theorem exists_derivedCategoryBMinus_finite_iso_tilde (E : DerivedCategory (Spec R).Modules)
    (hE : DerivedCategoryB.derivedCategoryBMinus
      (fun M : (Spec R).Modules ↦ M.IsCoherent) E) :
    ∃ M : DerivedCategory (ModuleCat.{u} R),
      DerivedCategoryB.derivedCategoryBMinus (fun N : ModuleCat.{u} R ↦ Module.Finite R N) M ∧
        Nonempty ((tilde.functor R).mapDerivedCategory.obj M ≅ E) := by
  obtain ⟨M, ⟨e⟩⟩ := exists_iso_tilde_mapDerivedCategory R E
    (isQuasicoherent_homology_of_isCoherent E hE.2)
  exact ⟨M, ⟨(isBoundedAbove_tilde_mapDerivedCategory_obj_iff R M).1
    (DerivedCategoryB.isBoundedAbove_of_iso e.symm hE.1),
      finite_homology_of_iso_tilde R M E e hE.2⟩, ⟨e⟩⟩

/-- An object of `D⁺_Coh(𝒪_{Spec R})` is the derived sheafification of an object of `D⁺_Coh(R)`. -/
theorem exists_derivedCategoryBPlus_finite_iso_tilde (E : DerivedCategory (Spec R).Modules)
    (hE : DerivedCategoryB.derivedCategoryBPlus
      (fun M : (Spec R).Modules ↦ M.IsCoherent) E) :
    ∃ M : DerivedCategory (ModuleCat.{u} R),
      DerivedCategoryB.derivedCategoryBPlus (fun N : ModuleCat.{u} R ↦ Module.Finite R N) M ∧
        Nonempty ((tilde.functor R).mapDerivedCategory.obj M ≅ E) := by
  obtain ⟨M, hM, ⟨e⟩⟩ := StandardModel.exists_isBoundedBelow_iso_mapDerivedCategory R E
    ⟨hE.1, isQuasicoherent_homology_of_isCoherent E hE.2⟩
  exact ⟨M, ⟨hM, finite_homology_of_iso_tilde R M E e hE.2⟩, ⟨e⟩⟩

/-! ### Restriction along an open immersion -/

/-- Coherence passes to the restriction along an open immersion. A coherent module is
quasi-coherent of finite type, both of which restrict, and on the locally Noetherian source the
two give coherence back ([Stacks, Tag 01XZ]). -/
theorem isCoherent_restrict_of_isOpenImmersion {X Y : Scheme.{u}} (g : X ⟶ Y)
    [IsOpenImmersion g] [IsLocallyNoetherian X] (F : Y.Modules) (hF : F.IsCoherent) :
    ((Scheme.Modules.restrictFunctor g).obj F).IsCoherent := by
  have hqf := DCAG.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent F
  have := hqf.1
  have := hqf.2
  have h2 : ((Scheme.Modules.restrictFunctor g).obj F).IsFiniteType :=
    DCAG.AlgebraicGeometry.CoherentTFAE.isFiniteType_restrict g F
  exact DCAG.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isQuasicoherent_of_isFiniteType _

/-- Restriction along an open immersion preserves the vanishing of a cohomology sheaf. -/
private theorem isZero_homology_restrictFunctor_mapDerivedCategory {X Y : Scheme.{u}}
    (g : X ⟶ Y) [IsOpenImmersion g] (K : DerivedCategory Y.Modules) (m : ℤ)
    (h : IsZero ((DerivedCategory.homologyFunctor Y.Modules m).obj K)) :
    IsZero ((DerivedCategory.homologyFunctor X.Modules m).obj
      ((Scheme.Modules.restrictFunctor g).mapDerivedCategory.obj K)) :=
  ((Scheme.Modules.restrictFunctor g).map_isZero h).of_iso
    ((CategoryTheory.Functor.mapDerivedCategoryHomologyIso (Scheme.Modules.restrictFunctor g) m).app
      K)

/-- Restriction along an open immersion preserves coherence of a cohomology sheaf. -/
theorem isCoherent_homology_restrictFunctor_mapDerivedCategory {X Y : Scheme.{u}}
    (g : X ⟶ Y) [IsOpenImmersion g] [IsLocallyNoetherian X] (K : DerivedCategory Y.Modules)
    (n : ℤ) (h : ((DerivedCategory.homologyFunctor Y.Modules n).obj K).IsCoherent) :
    ((DerivedCategory.homologyFunctor X.Modules n).obj
      ((Scheme.Modules.restrictFunctor g).mapDerivedCategory.obj K)).IsCoherent :=
  isCoherent_of_modulesIso ((CategoryTheory.Functor.mapDerivedCategoryHomologyIso
    (Scheme.Modules.restrictFunctor g) n).app K).symm
    (isCoherent_restrict_of_isOpenImmersion g _ h)

/-- Restriction along an open immersion with locally Noetherian source carries `D⁻_Coh` into
`D⁻_Coh`. -/
theorem derivedCategoryBMinus_isCoherent_restrictFunctor_mapDerivedCategory
    {X Y : Scheme.{u}} (g : X ⟶ Y) [IsOpenImmersion g] [IsLocallyNoetherian X]
    (K : DerivedCategory Y.Modules)
    (hK : DerivedCategoryB.derivedCategoryBMinus
      (fun M : Y.Modules ↦ M.IsCoherent) K) :
    DerivedCategoryB.derivedCategoryBMinus
      (fun M : X.Modules ↦ M.IsCoherent)
      ((Scheme.Modules.restrictFunctor g).mapDerivedCategory.obj K) := by
  obtain ⟨n₀, hn₀⟩ := hK.1
  exact ⟨⟨n₀, fun m hm ↦ isZero_homology_restrictFunctor_mapDerivedCategory g K m (hn₀ m hm)⟩,
    fun n ↦ isCoherent_homology_restrictFunctor_mapDerivedCategory g K n (hK.2 n)⟩

/-- Restriction along an open immersion with locally Noetherian source carries `D⁺_Coh` into
`D⁺_Coh`. -/
theorem derivedCategoryBPlus_isCoherent_restrictFunctor_mapDerivedCategory
    {X Y : Scheme.{u}} (g : X ⟶ Y) [IsOpenImmersion g] [IsLocallyNoetherian X]
    (K : DerivedCategory Y.Modules)
    (hK : DerivedCategoryB.derivedCategoryBPlus
      (fun M : Y.Modules ↦ M.IsCoherent) K) :
    DerivedCategoryB.derivedCategoryBPlus
      (fun M : X.Modules ↦ M.IsCoherent)
      ((Scheme.Modules.restrictFunctor g).mapDerivedCategory.obj K) := by
  obtain ⟨n₀, hn₀⟩ := hK.1
  exact ⟨⟨n₀, fun m hm ↦ isZero_homology_restrictFunctor_mapDerivedCategory g K m (hn₀ m hm)⟩,
    fun n ↦ isCoherent_homology_restrictFunctor_mapDerivedCategory g K n (hK.2 n)⟩

/-- Restriction along an isomorphism of schemes reflects coherence. -/
theorem isCoherent_of_restrict_iso {Y A : Scheme.{u}} [IsLocallyNoetherian Y] (e : A ≅ Y)
    (G : Y.Modules) (h : (G.restrict e.hom).IsCoherent) : G.IsCoherent :=
  have hqf := DCAG.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent
    (G.restrict e.hom)
  have := isQuasicoherent_of_restrict_iso e G hqf.1
  have := isFiniteType_of_restrict_iso e G hqf.2
  DCAG.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isQuasicoherent_of_isFiniteType G

/-! ### Coherence of the cohomology of `R𝓗om` on an affine scheme -/

/-- Let `W` be an affine Noetherian scheme, `E` in `D⁻_Coh(𝒪_W)` and `F` in `D⁺_Coh(𝒪_W)`. The
cohomology sheaves of `R𝓗om(E, F)` are coherent. -/
theorem isCoherent_homology_derivedSheafHom_of_isAffine (W : Scheme.{u}) [IsAffine W]
    [IsLocallyNoetherian W] (E F : DerivedCategory W.Modules)
    (hE : DerivedCategoryB.derivedCategoryBMinus (fun M : W.Modules ↦ M.IsCoherent) E)
    (hF : DerivedCategoryB.derivedCategoryBPlus (fun M : W.Modules ↦ M.IsCoherent) F)
    (n : ℤ) :
    ((DerivedCategory.homologyFunctor W.Modules n).obj
      (((DCAG.SheafOfModules.derivedSheafHom W.sheaf).obj (op E)).obj F)).IsCoherent := by
  have hR : IsNoetherianRing Γ(W, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top W⟩
  have : IsLocallyNoetherian (Spec Γ(W, ⊤)) := isLocallyNoetherian_Spec.mpr hR
  have hE' := derivedCategoryBMinus_isCoherent_restrictFunctor_mapDerivedCategory
    W.isoSpec.inv E hE
  have hF' := derivedCategoryBPlus_isCoherent_restrictFunctor_mapDerivedCategory
    W.isoSpec.inv F hF
  obtain ⟨K, hK, ⟨eK⟩⟩ := exists_derivedCategoryBMinus_finite_iso_tilde Γ(W, ⊤) _ hE'
  obtain ⟨L, hL, ⟨eL⟩⟩ := exists_derivedCategoryBPlus_finite_iso_tilde Γ(W, ⊤) _ hF'
  have h := derivedCategoryBPlus_isCoherent_affineDerivedSheafHom Γ(W, ⊤) K L hK hL
  have e2 := ((DCAG.SheafOfModules.derivedSheafHom (Spec Γ(W, ⊤)).sheaf).mapIso
      (Iso.op eK.symm)).app ((tilde.functor Γ(W, ⊤)).mapDerivedCategory.obj L) ≪≫
    ((DCAG.SheafOfModules.derivedSheafHom (Spec Γ(W, ⊤)).sheaf).obj
      (op ((Scheme.Modules.restrictFunctor W.isoSpec.inv).mapDerivedCategory.obj E))).mapIso eL
  refine isCoherent_of_restrict_iso W.isoSpec.symm _ ?_
  refine isCoherent_of_modulesIso
    ((CategoryTheory.Functor.mapDerivedCategoryHomologyIso
      (Scheme.Modules.restrictFunctor W.isoSpec.inv) n).app _) ?_
  refine isCoherent_of_modulesIso
    ((DerivedCategory.homologyFunctor (Spec Γ(W, ⊤)).Modules n).mapIso
      (DCAG.SheafOfModules.derivedSheafHomSchemeIsoIso W.isoSpec.inv E F)).symm ?_
  exact isCoherent_of_modulesIso
    ((DerivedCategory.homologyFunctor (Spec Γ(W, ⊤)).Modules n).mapIso e2) (h.2 n)

/-! ### Coherence of the cohomology of `R𝓗om` on a locally Noetherian scheme -/

/-- Let `Y` be a locally Noetherian scheme, `E` in `D⁻_Coh(𝒪_Y)` and `F` in `D⁺_Coh(𝒪_Y)`. The
cohomology sheaves of `R𝓗om(E, F)` are coherent. -/
theorem isCoherent_homology_derivedSheafHom (Y : Scheme.{u}) [IsLocallyNoetherian Y]
    (E F : DerivedCategory Y.Modules)
    (hE : DerivedCategoryB.derivedCategoryBMinus (fun M : Y.Modules ↦ M.IsCoherent) E)
    (hF : DerivedCategoryB.derivedCategoryBPlus (fun M : Y.Modules ↦ M.IsCoherent) F)
    (n : ℤ) :
    ((DerivedCategory.homologyFunctor Y.Modules n).obj
      (((DCAG.SheafOfModules.derivedSheafHom Y.sheaf).obj (op E)).obj F)).IsCoherent := by
  refine AlgebraicGeometry.Modules.isCoherent_of_restrict _
    (fun U : Y.affineOpens ↦ (U : Y.Opens)) (iSup_affineOpens_eq_top Y) fun U ↦ ?_
  let _ := DCAG.SheafOfModules.LocalCokernel.overFunctor_preservesFiniteLimits
    (R := Y.ringCatSheaf) (U : Y.Opens)
  let _ := DCAG.SheafOfModules.LocalCokernel.overFunctor_preservesFiniteColimits
    (R := Y.ringCatSheaf) (U : Y.Opens)
  have : IsAffine (U : Y.Opens).toScheme := U.2
  have hres := isCoherent_homology_derivedSheafHom_of_isAffine (U : Y.Opens).toScheme
    ((Scheme.Modules.restrictFunctor (U : Y.Opens).ι).mapDerivedCategory.obj E)
    ((Scheme.Modules.restrictFunctor (U : Y.Opens).ι).mapDerivedCategory.obj F)
    (derivedCategoryBMinus_isCoherent_restrictFunctor_mapDerivedCategory (U : Y.Opens).ι E hE)
    (derivedCategoryBPlus_isCoherent_restrictFunctor_mapDerivedCategory (U : Y.Opens).ι F hF) n
  refine isCoherent_of_modulesIso
    ((CategoryTheory.Functor.mapDerivedCategoryHomologyIso
      (Scheme.Modules.restrictFunctor (U : Y.Opens).ι) n).app _) ?_
  exact isCoherent_of_modulesIso
    ((DerivedCategory.homologyFunctor (U : Y.Opens).toScheme.Modules n).mapIso
      (DCAG.SheafOfModules.derivedSheafHomSchemeRestrictionIso (U : Y.Opens) E F)).symm hres

/-- [Stacks, Tag 0D0C]. Let `Y` be a locally Noetherian scheme, `E` an object of `D⁻_Coh(𝒪_Y)` and
`F` an object of `D⁺_Coh(𝒪_Y)`. Then `R𝓗om_{𝒪_Y}(E, F)` lies in `D⁺_Coh(𝒪_Y)`. -/
@[stacks 0D0C]
theorem derivedCategoryBPlus_isCoherent_derivedSheafHom (Y : Scheme.{u})
    [IsLocallyNoetherian Y] (E F : DerivedCategory Y.Modules)
    (hE : DerivedCategoryB.derivedCategoryBMinus
      (DCAG.SheafOfModules.coherentModules Y.ringCatSheaf) E)
    (hF : DerivedCategoryB.derivedCategoryBPlus
      (DCAG.SheafOfModules.coherentModules Y.ringCatSheaf) F) :
    DerivedCategoryB.derivedCategoryBPlus
      (DCAG.SheafOfModules.coherentModules Y.ringCatSheaf)
      (((DCAG.SheafOfModules.derivedSheafHom Y.sheaf).obj (op E)).obj F) :=
  ⟨DCAG.SheafOfModules.isBoundedBelow_derivedSheafHom Y.sheaf E F hE.1 hF.1, fun n ↦
    isCoherent_homology_derivedSheafHom Y E F ⟨hE.1, hE.2⟩ ⟨hF.1, hF.2⟩ n⟩

end AlgebraicGeometry
