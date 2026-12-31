/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeTorAmplitudeAffine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; corrected; reduced to the
declarations that this library needs; names, docstrings, proofs. It was changed by Pat Lank in 2026.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherentFrom.Affine
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.RestrictionToAnOpen
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOfSheaves.KFlat.TildeStalkKFlat
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.PullbackOfApproximations
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.PullbackOfQuasiIsomorphisms
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.CanonicalTruncation
public import Preliminaries.CohomologyOfSheaves.PushforwardOXMod
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.PullbackOnRingedSpaces
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.InverseImageStalks
public import Preliminaries.CohomologyOfSheaves.ToRingedSite
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatRepresentative
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.Restriction
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.Triangles
public import Preliminaries.CohomologyOfSheaves.TorAmplitudeStalkwise
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.CohomologyOnSites.TorAmplitude.Stalks
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.AcyclicResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.TriangleApproximation
public import Preliminaries.DerivedCategories.StrictlyPerfectApproximation
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.ModulesOnSites.RingedSpace.RestrictTransitive
public import Preliminaries.ModulesOnSites.Sheaf.FlatCriterion
public import Preliminaries.ModulesOnSites.Sheaf.FlatOpenRestriction
public import Preliminaries.MoreOnAlgebra.HomotopyCategoryFiveLemma
public import Preliminaries.MoreOnAlgebra.Perfect.BaseChangeTorAmplitude
public import Preliminaries.MoreOnAlgebra.ProjResComplexFlat
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Module
public import Preliminaries.MoreOnAlgebra.Tor.IndependenceBaseChange
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ProjResKFlat
public import Preliminaries.SheavesOfModules.ExtensionByZero.Flat
public import Preliminaries.SheavesOfModules.StalkRestrictScalars
public import Preliminaries.SitesAndSheaves.Point.OpensConservativeFamily
public import Preliminaries.SitesAndSheaves.Point.OpensPointModuleFiberStalk
public import SchemeTheory.MoreOnMorphisms.Perfect.TorIndependence
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.PseudoCoherentTfae
public import SchemeTheory.MorphismsOfSchemes.PseudoCoherentFrom
public import SchemeTheory.MorphismsOfSchemes.Support.FiniteType
public import SchemeTheory.Schemes.Perfect.BaseChangeStalk

/-!
# Relative Tor amplitude on affine schemes

Let `f : Spec A ⟶ Spec R` be the morphism of affine schemes of a ring map `R → A`, let `M^•` be a
complex of `A`-modules and `E` the associated complex of sheaves on `Spec A`, as a complex of
`f^{-1}𝒪_{Spec R}`-modules.  Then `E` has Tor amplitude in `[a, b]` over `f^{-1}𝒪_{Spec R}` if and
only if `M^•` has Tor amplitude in `[a, b]` over `R`, and `E` locally has finite Tor dimension if
and only if `M^•` has finite Tor dimension over `R` ([Stacks, Tag 0DHY]).

At a prime `q` of `A` the stalk of `f^{-1}𝒪_{Spec R}` is `R_{q ∩ R}` and that of `E` is
`A_q ⊗_A M^•`, so both sides are conditions on the localisations of `M^•` at the primes of `A`.

## Main definitions

All names are in the namespace `AlgebraicGeometry.AffineRelativeTorAmplitude`.

* `relativeRingedSpace`: the ringed space `(Spec A, f^{-1}𝒪_{Spec R})`.
* `relativeStructureMap`: the homomorphism `f^{-1}𝒪_{Spec R} ⟶ 𝒪_{Spec A}`.
* `relativeComplex`: the complex of `f^{-1}𝒪_{Spec R}`-modules of a complex of `A`-modules.
* `relativeStalkIso`: the stalk of `f^{-1}𝒪_{Spec R}` at `q` is `R_{q ∩ R}`.
* `relativeFiberDerivedIso`: the derived fibre of `relativeComplex` at `q` is `A_q ⊗_A M^•`.

## Main results

* `hasTorAmplitude_relativeComplex_iff`: the statement on Tor amplitude.
* `locallyHasFiniteTorDimension_relativeComplex_iff`: the statement on finite Tor dimension.
* `hasTorAmplitudeCanonical_derivedModuleFiber_iff`: Tor amplitude of the sheaf and of the module
  agree at a prime of `A`.
* `hasTorAmplitude_iff_forall_pointFiber`: Tor amplitude on a ringed space is a condition on the
  derived fibres at its points.
* `locallyHasFiniteTorDimension_iff_hasFiniteTorDimension`: on a quasi-compact ringed space an
  object that locally has finite Tor dimension has finite Tor dimension.

## Implementation notes

The fibre at `q` is taken at the point of the site of opens attached to `q`; it is isomorphic to the
stalk.  Stalks of sheaves of modules are modules over `RingCat`-valued stalks, whence the two forms
of the stalk of `𝒪_{Spec A}`.

## References

* [Stacks Project, Tag 0DHY](https://stacks.math.columbia.edu/tag/0DHY)
* [Stacks Project, Tag 09U9](https://stacks.math.columbia.edu/tag/09U9)
* [Stacks Project, Tag 0DJJ](https://stacks.math.columbia.edu/tag/0DJJ)
* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
* [Stacks Project, Tag 0B67](https://stacks.math.columbia.edu/tag/0B67)
* [Stacks Project, Tag 0652](https://stacks.math.columbia.edu/tag/0652)
* [Stacks Project, Tag 0DJF](https://stacks.math.columbia.edu/tag/0DJF)
* [Stacks Project, Tag 01HV](https://stacks.math.columbia.edu/tag/01HV)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open RingedSpaceModuleAdjunction StrictlyPerfect

universe u

namespace AlgebraicGeometry.AffineRelativeTorAmplitude

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]

/-- The morphism of affine schemes `Spec A ⟶ Spec R` of an `R`-algebra `A`.  See also [EGA, IV
1.9.2]. -/
abbrev specMap : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R A))

/-- **The relative ringed space of `R → A`**: the space `Spec A` with the inverse image
`f^{-1}𝒪_{Spec R}` of the structure sheaf along `f : Spec A ⟶ Spec R`. -/
def relativeRingedSpace : RingedSpace.{u, u} :=
  RingedSpace.inverseImage (Spec (CommRingCat.of R)).toRingedSpace (specMap R A).base

/-- **The canonical homomorphism `f^{-1}𝒪_{Spec R} ⟶ 𝒪_{Spec A}`**, adjoint to the homomorphism
`𝒪_{Spec R} ⟶ f_*𝒪_{Spec A}` of the morphism `f`. -/
def relativeStructureMap :
    (relativeRingedSpace R A).sheaf ⟶ (Spec (CommRingCat.of A)).sheaf :=
  ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u}
    (specMap R A).base).homEquiv
      (Spec (CommRingCat.of R)).sheaf (Spec (CommRingCat.of A)).sheaf).symm
    ⟨(specMap R A).toLRSHom.toShHom.hom.c⟩

/-- **The complex of `f^{-1}𝒪_{Spec R}`-modules of a complex `M^•` of `A`-modules**: the sheaves
`(M^n)^~` on `Spec A`, with scalars restricted along `f^{-1}𝒪_{Spec R} ⟶ 𝒪_{Spec A}`. -/
def relativeComplex (M : CochainComplex (ModuleCat.{u} A) ℤ) :
    CochainComplex (OXMod.{u} (relativeRingedSpace R A)) ℤ :=
  ((SheafOfModules.restrictScalars
      ((sheafCompose (Opens.grothendieckTopology (Spec (CommRingCat.of A)).carrier)
        (forget₂ CommRingCat.{u} RingCat.{u})).map
          (relativeStructureMap R A))).mapHomologicalComplex (ComplexShape.up ℤ)).obj
    (((tilde.functor (CommRingCat.of A)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj M)

section ModuleSide

open DCAG.TorAmplitude CochainComplex.DerivedTensor CategoryTheory.MonoidalCategory

attribute [local instance] HasDerivedCategory.standard

variable {S : Type u} [CommRing S]

/-- The augmentation `P_• ⟶ N[0]` of a projective resolution of `N` is a quasi-isomorphism. -/
private lemma quasiIso_projResComplex_π (N : ModuleCat.{u} S) :
    QuasiIso ((ProjectiveResolution.of N).π' :
      FaithfullyFlat.projResComplex N ⟶
        (CochainComplex.singleFunctor (ModuleCat.{u} S) 0).obj N) := by
  change QuasiIso (HomologicalComplex.extendMap (ProjectiveResolution.of N).π
    ComplexShape.embeddingDownNat ≫ _)
  have hπ : QuasiIso (ProjectiveResolution.of N).π := ProjectiveResolution.quasiIso _
  have hπ' : QuasiIso (HomologicalComplex.extendMap (ProjectiveResolution.of N).π
      ComplexShape.embeddingDownNat) :=
    (HomologicalComplex.quasiIso_extendMap_iff _ _).2 hπ
  infer_instance

/-- For a K-flat complex `P` the cohomology of `P ⊗ᴸ_S N[0]` is that of the tensor product of `P`
with a projective resolution of `N`. -/
private def canonicalHomologyIsoOfKFlat
    (P : CochainComplex (ModuleCat.{u} S) ℤ) (hP : P.KFlat) (N : ModuleCat.{u} S) (i : ℤ) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u} S) i).obj
        (((canonicalDerivedTensorProduct S).tensor.obj (DerivedCategory.Q.obj P)).obj
          ((DerivedCategory.singleFunctor (ModuleCat.{u} S) 0).obj N)) ≅
      FaithfullyFlat.derivedTensorHomology P N i :=
  have hL := FaithfullyFlat.projResComplex_kFlat N
  have hπ := quasiIso_projResComplex_π N
  have _hiso : IsIso (DerivedCategory.Q.map (ProjectiveResolution.of N).π') :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso (ModuleCat.{u} S) _).2 hπ
  (DerivedCategory.homologyFunctor (ModuleCat.{u} S) i).mapIso
      (((canonicalDerivedTensorProduct S).tensor.obj (DerivedCategory.Q.obj P)).mapIso
        ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} S) 0).app N ≪≫
          (asIso (DerivedCategory.Q.map (ProjectiveResolution.of N).π')).symm) ≪≫
        (canonicalDerivedTensorProduct S).comparison P (FaithfullyFlat.projResComplex N)
          hP hL) ≪≫
    (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} S) i).app _

/-- Tor amplitude for the canonical derived tensor product is Tor amplitude for the derived tensor
product given as an argument, at the canonical one. -/
private theorem hasTorAmplitudeCanonical_iff_hasTorAmplitude_canonicalDerivedTensorProduct
    (E : DerivedCategory (ModuleCat.{u} S)) (a b : ℤ) :
    HasTorAmplitudeCanonical S E a b ↔
      HasTorAmplitude (canonicalDerivedTensorProduct S).tensor (canonicalTensorComparison S)
        (canonicalTensorIsLeftDerived S) E a b :=
  (hasTorAmplitudeCanonical_iff_hasFlatRepresentative S E a b).trans
    (hasTorAmplitude_iff_hasFlatRepresentative (canonicalTensorComparison S)
      (canonicalTensorIsLeftDerived S) E a b).symm

/-- For a K-flat complex Tor amplitude defined by the canonical derived tensor product is that
defined by projective resolutions. -/
private theorem hasTorAmplitudeCanonical_Q_obj_iff_of_kFlat
    (P : CochainComplex (ModuleCat.{u} S) ℤ) (hP : P.KFlat) (a b : ℤ) :
    HasTorAmplitudeCanonical S (DerivedCategory.Q.obj P) a b ↔
      FaithfullyFlat.HasTorAmplitude P a b := by
  rw [hasTorAmplitudeCanonical_iff_hasTorAmplitude_canonicalDerivedTensorProduct]
  refine forall_congr' fun N ↦ forall_congr' fun i ↦ ?_
  rw [Set.mem_Icc, not_and_or, not_le, not_le]
  exact imp_congr_right fun _ ↦ (canonicalHomologyIsoOfKFlat P hP N i).isZero_iff

/-- Tor amplitude defined by projective resolutions (`FaithfullyFlat.HasTorAmplitude`) is invariant
under quasi-isomorphisms. -/
private theorem faithfullyFlat_hasTorAmplitude_iff_of_quasiIso
    {K L : CochainComplex (ModuleCat.{u} S) ℤ} (f : K ⟶ L) (hf : QuasiIso f) (a b : ℤ) :
    FaithfullyFlat.HasTorAmplitude K a b ↔ FaithfullyFlat.HasTorAmplitude L a b := by
  have key : ∀ (N : ModuleCat.{u} S) (i : ℤ),
      FaithfullyFlat.derivedTensorHomology K N i ≅
        FaithfullyFlat.derivedTensorHomology L N i := fun N i ↦
    have := quasiIso_tensorRight_map (FaithfullyFlat.projResComplex_kFlat N) f
    isoOfQuasiIsoAt ((tensorRight (FaithfullyFlat.projResComplex N)).map f) i
  exact ⟨fun h N i hi ↦ (key N i).isZero_iff.mp (h N i hi),
    fun h N i hi ↦ (key N i).isZero_iff.mpr (h N i hi)⟩

/-- Isomorphic objects of `D(S)` have the same Tor amplitude. -/
private theorem hasTorAmplitudeCanonical_iff_of_iso
    {K L : DerivedCategory (ModuleCat.{u} S)} (e : K ≅ L) (a b : ℤ) :
    HasTorAmplitudeCanonical S K a b ↔ HasTorAmplitudeCanonical S L a b :=
  ⟨BaseChangeTorAmplitude.hasTorAmplitudeCanonical_of_iso e a b,
    BaseChangeTorAmplitude.hasTorAmplitudeCanonical_of_iso e.symm a b⟩

/-- For a complex of modules over a commutative ring, Tor amplitude defined by the canonical derived
tensor product ([Stacks, Tag 0652]) is that defined by projective resolutions ([Stacks, Tag 0DJF]).
-/
theorem hasTorAmplitudeCanonical_Q_obj_iff
    (K : CochainComplex (ModuleCat.{u} S) ℤ) (a b : ℤ) :
    HasTorAmplitudeCanonical S (DerivedCategory.Q.obj K) a b ↔
      FaithfullyFlat.HasTorAmplitude K a b := by
  obtain ⟨P, f, hP, -, hf, -⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{u, u} K
  have hiso : IsIso (DerivedCategory.Q.map f) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso (ModuleCat.{u} S) f).2 hf
  rw [← faithfullyFlat_hasTorAmplitude_iff_of_quasiIso f hf a b,
    ← hasTorAmplitudeCanonical_Q_obj_iff_of_kFlat P hP a b]
  exact (hasTorAmplitudeCanonical_iff_of_iso (asIso (DerivedCategory.Q.map f)) a b).symm

end ModuleSide

section AtPrimes

open DCAG.TorAmplitude

attribute [local instance] HasDerivedCategory.standard

/-- A complex `M^•` of `A`-modules has Tor amplitude in `[a, b]` over `R` if and only if, for every
prime `q` of `A`, its localisation at `q` has Tor amplitude in `[a, b]` over `R_{q ∩ R}` ([Stacks,
Tag 0B67]). -/
theorem hasTorAmplitudeCanonical_restrictScalars_iff_forall_isPrime
    (M : CochainComplex (ModuleCat.{u} A) ℤ) (a b : ℤ) :
    HasTorAmplitudeCanonical R (DerivedCategory.Q.obj
        (((ModuleCat.restrictScalars (algebraMap R A)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj M)) a b ↔
      ∀ (q : Ideal A) [q.IsPrime], HasTorAmplitudeAt R M q a b :=
  (hasTorAmplitudeCanonical_Q_obj_iff _ a b).trans
    (hasTorAmplitude_iff_localized_at_primes_iff_maximals R A M a b).1

end AtPrimes

section Compact

open DCAG.Cohomology.TorAmplitude
open AlgebraicGeometry.RingedSpace

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] AlgebraicGeometry.RingedSpace.restrictModules_preservesFiniteLimits
  AlgebraicGeometry.RingedSpace.restrictModules_preservesFiniteColimits

variable {X : RingedSpace.{u, u}}

/-- **On a quasi-compact ringed space an object of `D(𝒪_X)` locally has finite Tor dimension if and
only if it has finite Tor dimension.** -/
theorem locallyHasFiniteTorDimension_iff_hasFiniteTorDimension [CompactSpace X.carrier]
    (E : DerivedCategory (OXMod.{u} X)) :
    LocallyHasFiniteTorDimension X E ↔ HasFiniteTorDimension X E := by
  classical
  constructor
  · rintro ⟨I, U, hsup, hfin⟩
    choose a b hab using hfin
    have hc : (Set.univ : Set X.carrier) ⊆ ⋃ i, (U i : Set X.carrier) := fun x _ ↦
      Set.mem_iUnion.mpr (Opens.mem_iSup.mp (show x ∈ iSup U by rw [hsup]; trivial))
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
      (fun i ↦ (U i : Set X.carrier)) (fun i ↦ (U i).isOpen) hc
    obtain ⟨a₀, ha₀⟩ := (t.finite_toSet.image a).bddBelow
    obtain ⟨b₀, hb₀⟩ := (t.finite_toSet.image b).bddAbove
    refine ⟨a₀, b₀, hasTorAmplitude_of_iSup_eq_top E a₀ b₀
      (fun i : (t : Set I) ↦ U i.val) ?_ fun i ↦ ?_⟩
    · refine le_antisymm le_top fun x _ ↦ ?_
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (ht (Set.mem_univ x))
      obtain ⟨hit, hxi⟩ := Set.mem_iUnion.mp hi
      exact Opens.mem_iSup.mpr ⟨⟨i, hit⟩, hxi⟩
    · have hlow : a₀ ≤ a i.val := ha₀ ⟨i.val, i.property, rfl⟩
      have hhigh : b i.val ≤ b₀ := hb₀ ⟨i.val, i.property, rfl⟩
      exact fun F j hj ↦ hab i.val F j fun hmem ↦
        hj ⟨hlow.trans hmem.1, hmem.2.trans hhigh⟩
  · intro h
    exact ⟨PUnit, fun _ ↦ ⊤, by simp, fun _ ↦ hasFiniteTorDimension_restrictModules ⊤ E h⟩

end Compact

section DerivedTensorBridge

universe d

variable (X : RingedSpace.{u, u}) [HasDerivedCategory.{d} (OXMod.{u} X)]

-- The type of modules of a ringed space unfolds to `OXMod X` only at default transparency.
attribute [local instance] _root_.DCAG.Cohomology.TorAmplitude.hasDerivedCategoryModules

/-- The model of `D(𝒪_X)` for the modules on the ringed site of opens of `X`. -/
local instance hasDerivedCategorySiteModules :
    HasDerivedCategory.{d} (AlgebraicGeometry.RingedSite.Modules.{u, u, u} X.toRingedSite) :=
  inferInstanceAs (HasDerivedCategory.{d} (OXMod.{u} X))

/-- **The derived tensor product of a ringed space on its site of opens**, with the bifunctor `⊗ᴸ`
of `D(𝒪_X)` ([Stacks, Tag 06YU]). -/
def derTensorSite :
    DCAG.SheafOfModules.DerivedTensorProduct.{u, u, u, d} X.toRingedSite where
  tensor := (DCAG.Cohomology.TorAmplitude.derTensor X).tensor
  comparison K L hK hL := (DCAG.Cohomology.TorAmplitude.derTensor X).comparison K L hK hL
  comparison_naturality f g hK hK' hL hL' :=
    (DCAG.Cohomology.TorAmplitude.derTensor X).comparison_naturality f g hK hK' hL hL'
  comparisonRight K L hL := (DCAG.Cohomology.TorAmplitude.derTensor X).comparisonRight K L hL
  comparisonRight_naturality f g hL hL' :=
    (DCAG.Cohomology.TorAmplitude.derTensor X).comparisonRight_naturality f g hL hL'
  comparisonRight_eq_comparison K L hK hL :=
    (DCAG.Cohomology.TorAmplitude.derTensor X).comparisonRight_eq_comparison K L hK hL
  comparisonLeft K L hK := (DCAG.Cohomology.TorAmplitude.derTensor X).comparisonLeft K L hK
  comparisonLeft_naturality f g hK hK' :=
    (DCAG.Cohomology.TorAmplitude.derTensor X).comparisonLeft_naturality f g hK hK'
  comparisonLeft_eq_comparison K L hK hL :=
    (DCAG.Cohomology.TorAmplitude.derTensor X).comparisonLeft_eq_comparison K L hK hL
  toTensor K L := (DCAG.Cohomology.TorAmplitude.derTensor X).toTensor K L
  toTensor_naturality f g := (DCAG.Cohomology.TorAmplitude.derTensor X).toTensor_naturality f g
  toTensor_eq_comparisonRight K L hL :=
    (DCAG.Cohomology.TorAmplitude.derTensor X).toTensor_eq_comparisonRight K L hL
  toTensor_eq_comparisonLeft K L hK :=
    (DCAG.Cohomology.TorAmplitude.derTensor X).toTensor_eq_comparisonLeft K L hK
  commShift₂ := (DCAG.Cohomology.TorAmplitude.derTensor X).commShift₂
  exact_left L := (DCAG.Cohomology.TorAmplitude.derTensor X).exact_left L
  exact_right K := (DCAG.Cohomology.TorAmplitude.derTensor X).exact_right K
  toTensor_commShift₂ := (DCAG.Cohomology.TorAmplitude.derTensor X).toTensor_commShift₂

end DerivedTensorBridge

section StalkwiseCriterion

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] DCAG.hasSheafCompose_forget₂_commRingCat

variable (X : RingedSpace.{u, u})

/-- **An object `E` of `D(𝒪_X)` has Tor amplitude in `[a, b]` if and only if, for every point `Φ` of
the site of opens of `X`, its derived fibre at `Φ` has Tor amplitude in `[a, b]` over the fibre of
`𝒪_X`** ([Stacks, Tag 0DJJ]). -/
theorem hasTorAmplitude_iff_forall_derivedModuleFiber (E : DerivedCategory (OXMod.{u} X))
    (a b : ℤ) :
    DCAG.Cohomology.TorAmplitude.HasTorAmplitude X E a b ↔
      ∀ Φ : (Opens.grothendieckTopology X.carrier).Point.{u},
        DCAG.TorAmplitude.HasTorAmplitudeCanonical
          ((Φ.presheafFiber (A := CommRingCat.{u})).obj X.sheaf.obj)
          ((DCAG.derivedModuleFiber Φ X.sheaf).obj E) a b :=
  ⟨fun h Φ ↦
      DCAG.SheafOfModules.DerivedTensorProduct.hasTorAmplitudeCanonical_derivedModuleFiber
        (derTensorSite X) E a b h Φ,
    fun h ↦
      DCAG.SheafOfModules.DerivedTensorProduct.hasTorAmplitude_of_forall_derivedModuleFiber
        (derTensorSite X) E a b
        (Opens.hasConservativeFamily_grothendieckTopology X.carrier) h⟩

open DCAG.SheafOfModules.DerivedTensorProduct
  (hasTorAmplitude_of_forall_derivedModuleFiber_family) in
/-- **An object `E` of `D(𝒪_X)` has Tor amplitude in `[a, b]` if and only if, for every point `x` of
`X`, its derived fibre at `x` has Tor amplitude in `[a, b]` over the fibre of `𝒪_X`** ([Stacks, Tag
0DJJ]). -/
theorem hasTorAmplitude_iff_forall_pointFiber (E : DerivedCategory (OXMod.{u} X)) (a b : ℤ) :
    DCAG.Cohomology.TorAmplitude.HasTorAmplitude X E a b ↔
      ∀ x : X.carrier, DCAG.TorAmplitude.HasTorAmplitudeCanonical
        (((Opens.pointGrothendieckTopology x).presheafFiber (A := CommRingCat.{u})).obj
          X.sheaf.obj)
        ((DCAG.derivedModuleFiber (Opens.pointGrothendieckTopology x) X.sheaf).obj E) a b :=
  ⟨fun h x ↦ (hasTorAmplitude_iff_forall_derivedModuleFiber X E a b).1 h
      (Opens.pointGrothendieckTopology x),
    fun h ↦ hasTorAmplitude_of_forall_derivedModuleFiber_family (derTensorSite X) E a b
      (fun x : X.carrier ↦ Opens.pointGrothendieckTopology x)
      (Opens.isConservativeFamilyOfPoints_pointsGrothendieckTopology X.carrier) h⟩

end StalkwiseCriterion

section Stalk

/-- **The stalk of `f^{-1}𝒪_{Spec R}` at a prime `q` of `A` is the localisation `R_{q ∩ R}`.** -/
def relativeStalkIso (q : PrimeSpectrum A) :
    TopCat.Presheaf.stalk (relativeRingedSpace R A).presheaf q ≅
      CommRingCat.of (Localization.AtPrime (Ideal.under R q.asIdeal)) :=
  AlgebraicGeometry.RingedSpace.inverseImageStalkIso
      (Spec (CommRingCat.of R)).toRingedSpace (specMap R A).base q ≪≫
    Spec.stalkIso (CommRingCat.of R) ((specMap R A).base q)

/-- **The fibre of `f^{-1}𝒪_{Spec R}` at the point of the site of opens attached to a prime `q` of
`A` is the localisation `R_{q ∩ R}`.** -/
def relativePointFiberIso (q : PrimeSpectrum A) :
    ((Opens.pointGrothendieckTopology q).presheafFiber (A := CommRingCat.{u})).obj
        (relativeRingedSpace R A).sheaf.obj ≅
      CommRingCat.of (Localization.AtPrime (Ideal.under R q.asIdeal)) :=
  Opens.pointFiberStalkIso q (relativeRingedSpace R A).presheaf ≪≫ relativeStalkIso R A q

/-- The homomorphism `f^{-1}𝒪_{Spec R} ⟶ 𝒪_{Spec A}` of the underlying sheaves of not necessarily
commutative rings. -/
abbrev relativeRingStructureMap :
    (sheafCompose (Opens.grothendieckTopology (Spec (CommRingCat.of A)).carrier)
          (forget₂ CommRingCat.{u} RingCat.{u})).obj (relativeRingedSpace R A).sheaf ⟶
      (sheafCompose (Opens.grothendieckTopology (Spec (CommRingCat.of A)).carrier)
        (forget₂ CommRingCat.{u} RingCat.{u})).obj (Spec (CommRingCat.of A)).sheaf :=
  (sheafCompose (Opens.grothendieckTopology (Spec (CommRingCat.of A)).carrier)
    (forget₂ CommRingCat.{u} RingCat.{u})).map (relativeStructureMap R A)

/-- The map of stalks at a prime `q` of `A` induced by `f^{-1}𝒪_{Spec R} ⟶ 𝒪_{Spec A}`. -/
abbrev relativeStalkStructureMap (q : PrimeSpectrum A) :
    TopCat.Presheaf.stalk (relativeRingedSpace R A).presheaf q ⟶
      TopCat.Presheaf.stalk (Spec (CommRingCat.of A)).presheaf q :=
  (TopCat.Presheaf.stalkFunctor CommRingCat.{u}
    (X := (Spec (CommRingCat.of A)).carrier) q).map (relativeStructureMap R A).hom

/-- On sections over an open `U` of `Spec R`, the unit `𝒪_{Spec R} ⟶ f_*f^{-1}𝒪_{Spec R}` followed
by `f_*` of `f^{-1}𝒪_{Spec R} ⟶ 𝒪_{Spec A}` is the homomorphism `𝒪_{Spec R} ⟶ f_*𝒪_{Spec A}`. -/
private theorem relativeStructureMap_app_inverseImageProjection
    (U : Opens (Spec (CommRingCat.of R)).carrier) :
    (AlgebraicGeometry.RingedSpace.inverseImageProjection
        (Spec (CommRingCat.of R)).toRingedSpace (specMap R A).base).hom.c.app (Opposite.op U) ≫
      (relativeStructureMap R A).hom.app (Opposite.op ((Opens.map (specMap R A).base).obj U)) =
      (specMap R A).toLRSHom.toShHom.hom.c.app (Opposite.op U) :=
  congrArg (fun t ↦ CategoryTheory.NatTrans.app (InducedCategory.Hom.hom t) (Opposite.op U))
    ((Adjunction.homEquiv_unit (adj := TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u}
        (specMap R A).base) (f := relativeStructureMap R A)).symm.trans
      (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u}
        (specMap R A).base).homEquiv _ _).apply_symm_apply _))

/-- The stalk map of `f : Spec A ⟶ Spec R` at a prime `q` of `A` is the composite
`𝒪_{Spec R, f(q)} ≅ (f^{-1}𝒪_{Spec R})_q ⟶ 𝒪_{Spec A, q}`. -/
theorem inverseImageStalkIso_inv_comp_eq_stalkMap (q : PrimeSpectrum A) :
    (AlgebraicGeometry.RingedSpace.inverseImageStalkIso
          (Spec (CommRingCat.of R)).toRingedSpace (specMap R A).base q).inv ≫
        relativeStalkStructureMap R A q =
      (specMap R A).stalkMap q := by
  refine TopCat.Presheaf.stalk_hom_ext _ fun U hU ↦ ?_
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun t ↦ ((Spec (CommRingCat.of R)).presheaf.germ U ((specMap R A).base q) hU ≫ t) ≫
          relativeStalkStructureMap R A q)
        (AlgebraicGeometry.RingedSpace.inverseImageStalkIso_inv
          (Spec (CommRingCat.of R)).toRingedSpace (specMap R A).base q)).trans
      ((congrArg (fun t ↦ t ≫ relativeStalkStructureMap R A q)
          (AlgebraicGeometry.PresheafedSpace.stalkMap_germ
            (AlgebraicGeometry.RingedSpace.inverseImageProjection
              (Spec (CommRingCat.of R)).toRingedSpace (specMap R A).base).hom U q hU)).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (fun t ↦ (AlgebraicGeometry.RingedSpace.inverseImageProjection
                (Spec (CommRingCat.of R)).toRingedSpace
                  (specMap R A).base).hom.c.app (Opposite.op U) ≫ t)
              (TopCat.Presheaf.stalkFunctor_map_germ
                ((Opens.map (specMap R A).base).obj U) q hU
                (relativeStructureMap R A).hom)).trans
            ((Category.assoc _ _ _).symm.trans
              ((congrArg (fun t ↦ t ≫ (Spec (CommRingCat.of A)).presheaf.germ
                    ((Opens.map (specMap R A).base).obj U) q hU)
                  (relativeStructureMap_app_inverseImageProjection R A U)).trans
                (AlgebraicGeometry.PresheafedSpace.stalkMap_germ
                  (specMap R A).toLRSHom.toShHom.hom U q hU).symm))))))

/-- **The stalk map `(f^{-1}𝒪_{Spec R})_q ⟶ 𝒪_{Spec A, q}` is the localisation map
`R_{q ∩ R} ⟶ A_q`.** -/
theorem relativeStalkIso_inv_comp (q : PrimeSpectrum A) :
    (relativeStalkIso R A q).inv ≫
        relativeStalkStructureMap R A q ≫ (Spec.stalkIso (CommRingCat.of A) q).hom =
      CommRingCat.ofHom (Localization.localRingHom (Ideal.under R q.asIdeal) q.asIdeal
        (algebraMap R A) rfl) := by
  have hfinal : (Spec.stalkIso (CommRingCat.of R) ((specMap R A).base q)).inv ≫
      ((specMap R A).stalkMap q ≫ (Spec.stalkIso (CommRingCat.of A) q).hom) =
      CommRingCat.ofHom (Localization.localRingHom (Ideal.under R q.asIdeal) q.asIdeal
        (algebraMap R A) rfl) := by
    change (Spec.stalkIso (CommRingCat.of R) (PrimeSpectrum.comap (algebraMap R A) q)).inv ≫
        ((specMap R A).stalkMap q ≫ (Spec.stalkIso (CommRingCat.of A) q).hom) =
        CommRingCat.ofHom (Localization.localRingHom
          (PrimeSpectrum.comap (algebraMap R A) q).asIdeal q.asIdeal (algebraMap R A) rfl)
    rw [← Scheme.localRingHom_comp_stalkIso]
    simp only [CommRingCat.hom_ofHom, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
      Category.comp_id]
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun t ↦ (Spec.stalkIso (CommRingCat.of R) ((specMap R A).base q)).inv ≫ t)
        ((Category.assoc _ _ _).symm.trans
          (congrArg (fun t ↦ t ≫ (Spec.stalkIso (CommRingCat.of A) q).hom)
            (inverseImageStalkIso_inv_comp_eq_stalkMap R A q)))).trans hfinal)

/-- The composite `(f^{-1}𝒪_{Spec R})_q ⟶ 𝒪_{Spec A, q}` of the comparison of the fibre with the
stalk and the stalk map is the localisation map `R_{q ∩ R} ⟶ A_q`. -/
theorem pointFiberStalkHom_comp_relativeStalkStructureMap (q : PrimeSpectrum A) :
    Opens.pointFiberStalkHom q (relativeRingedSpace R A).presheaf ≫
        relativeStalkStructureMap R A q ≫ (Spec.stalkIso (CommRingCat.of A) q).hom =
      (relativePointFiberIso R A q).hom ≫
        CommRingCat.ofHom (Localization.localRingHom (Ideal.under R q.asIdeal) q.asIdeal
          (algebraMap R A) rfl) :=
  ((relativePointFiberIso R A q).inv_comp_eq).mp
    (calc (relativePointFiberIso R A q).inv ≫
          Opens.pointFiberStalkHom q (relativeRingedSpace R A).presheaf ≫
            relativeStalkStructureMap R A q ≫ (Spec.stalkIso (CommRingCat.of A) q).hom
        = (relativeStalkIso R A q).inv ≫
            (Opens.pointFiberStalkInv q (relativeRingedSpace R A).presheaf ≫
              (Opens.pointFiberStalkHom q (relativeRingedSpace R A).presheaf ≫
                relativeStalkStructureMap R A q ≫
                  (Spec.stalkIso (CommRingCat.of A) q).hom)) := Category.assoc _ _ _
      _ = (relativeStalkIso R A q).inv ≫
            ((Opens.pointFiberStalkInv q (relativeRingedSpace R A).presheaf ≫
                Opens.pointFiberStalkHom q (relativeRingedSpace R A).presheaf) ≫
              (relativeStalkStructureMap R A q ≫
                (Spec.stalkIso (CommRingCat.of A) q).hom)) :=
          congrArg _ (Category.assoc _ _ _).symm
      _ = (relativeStalkIso R A q).inv ≫
            (𝟙 _ ≫ (relativeStalkStructureMap R A q ≫
              (Spec.stalkIso (CommRingCat.of A) q).hom)) :=
          congrArg _ (congrArg
            (fun t ↦ t ≫ (relativeStalkStructureMap R A q ≫
              (Spec.stalkIso (CommRingCat.of A) q).hom))
            (Opens.pointFiberStalkIso q (relativeRingedSpace R A).presheaf).inv_hom_id)
      _ = (relativeStalkIso R A q).inv ≫
            (relativeStalkStructureMap R A q ≫ (Spec.stalkIso (CommRingCat.of A) q).hom) :=
          congrArg _ (Category.id_comp _)
      _ = _ := relativeStalkIso_inv_comp R A q)

/-- **The `RingCat`-valued stalk of `𝒪_{Spec A}` at a prime `q` is the localisation `A_q`.** -/
def specStalkRingIso (q : PrimeSpectrum A) :
    TopCat.Presheaf.stalk (C := RingCat.{u})
        ((Spec (CommRingCat.of A)).presheaf ⋙ forget₂ CommRingCat.{u} RingCat.{u}) q ≅
      (forget₂ CommRingCat.{u} RingCat.{u}).obj
        (CommRingCat.of (Localization.AtPrime q.asIdeal)) :=
  SemilinearStalk.commStalkIso (Spec (CommRingCat.of A)).presheaf q ≪≫
    (forget₂ CommRingCat.{u} RingCat.{u}).mapIso (Spec.stalkIso (CommRingCat.of A) q)

/-- The germ map `Γ(Spec A, ⊤) ⟶ 𝒪_{Spec A, q}` is the localisation map `A ⟶ A_q`. -/
theorem germ_comp_specStalkRingIso (q : PrimeSpectrum A) :
    TopCat.Presheaf.germ (C := RingCat.{u})
          ((Spec (CommRingCat.of A)).presheaf ⋙ forget₂ CommRingCat.{u} RingCat.{u})
          ⊤ q trivial ≫
        (specStalkRingIso A q).hom =
      (forget₂ CommRingCat.{u} RingCat.{u}).map
        ((Scheme.ΓSpecIso (CommRingCat.of A)).hom ≫
          CommRingCat.ofHom (algebraMap A (Localization.AtPrime q.asIdeal))) :=
  (Category.assoc _ _ _).symm.trans
    ((eq_whisker (Opens.germ_commStalkIso_hom (X := (Spec (CommRingCat.of A)).carrier) q
        (Spec (CommRingCat.of A)).presheaf ⊤ trivial) _).trans
      (((forget₂ CommRingCat.{u} RingCat.{u}).map_comp _ _).symm.trans
        (congrArg (forget₂ CommRingCat.{u} RingCat.{u}).map
          (Spec.germ_stalkMapIso_hom (R := CommRingCat.of A) q))))

/-- The ring homomorphism `A ⟶ 𝒪_{Spec A, q}`, followed by the isomorphism `𝒪_{Spec A, q} ≅ A_q`, is
the localisation map. -/
theorem specStalkRingIso_comp_germ_eq_algebraMap (q : PrimeSpectrum A) :
    (specStalkRingIso A q).hom.hom.comp
        ((TopCat.Presheaf.germ (C := RingCat.{u})
            ((Spec (CommRingCat.of A)).presheaf ⋙ forget₂ CommRingCat.{u} RingCat.{u})
            ⊤ q trivial).hom.comp
          (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom) =
      algebraMap A (Localization.AtPrime q.asIdeal) :=
  congrArg RingCat.Hom.hom
    ((whisker_eq _ (germ_comp_specStalkRingIso A q)).trans
      (((forget₂ CommRingCat.{u} RingCat.{u}).map_comp _ _).symm.trans
        (congrArg (forget₂ CommRingCat.{u} RingCat.{u}).map
          ((Scheme.ΓSpecIso (CommRingCat.of A)).inv_hom_id_assoc _))))

/-- For `RingCat`-valued stalks, the composite `(f^{-1}𝒪_{Spec R})_q ⟶ 𝒪_{Spec A, q}` of the
comparison of the fibre with the stalk and the stalk map is the localisation map
`R_{q ∩ R} ⟶ A_q`. -/
theorem commRingFiberStalkHom_comp_specStalkRingIso (q : PrimeSpectrum A) :
    Opens.commRingFiberStalkHom q (relativeRingedSpace R A).sheaf ≫
        SemilinearStalk.ringStalkMap (relativeRingStructureMap R A).hom q ≫
          (specStalkRingIso A q).hom =
      (forget₂ CommRingCat.{u} RingCat.{u}).map
        ((relativePointFiberIso R A q).hom ≫ CommRingCat.ofHom
          (Localization.localRingHom (Ideal.under R q.asIdeal) q.asIdeal
            (algebraMap R A) rfl)) := by
  have h1 : SemilinearStalk.ringStalkMap (relativeRingStructureMap R A).hom q ≫
        (SemilinearStalk.commStalkIso (Spec (CommRingCat.of A)).presheaf q).hom =
      (SemilinearStalk.commStalkIso (relativeRingedSpace R A).presheaf q).hom ≫
        (forget₂ CommRingCat.{u} RingCat.{u}).map (relativeStalkStructureMap R A q) :=
    Opens.ringStalkMap_comp_commStalkIso (X := (Spec (CommRingCat.of A)).carrier) q
      (relativeStructureMap R A).hom
  have h2 : Opens.commRingFiberStalkHom q (relativeRingedSpace R A).sheaf ≫
        (SemilinearStalk.commStalkIso (relativeRingedSpace R A).presheaf q).hom =
      (forget₂ CommRingCat.{u} RingCat.{u}).map
        (Opens.pointFiberStalkHom q (relativeRingedSpace R A).presheaf) :=
    Opens.commRingFiberStalkHom_comp_commStalkIso (X := (Spec (CommRingCat.of A)).carrier) q
      (relativeRingedSpace R A).sheaf
  refine (whisker_eq _ (Category.assoc _ _ _).symm).trans ?_
  refine (whisker_eq _ (eq_whisker h1 _)).trans ?_
  refine (whisker_eq _ (Category.assoc _ _ _)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (eq_whisker h2 _).trans ?_
  refine (whisker_eq _ ((forget₂ CommRingCat.{u} RingCat.{u}).map_comp _ _).symm).trans ?_
  refine ((forget₂ CommRingCat.{u} RingCat.{u}).map_comp _ _).symm.trans ?_
  exact congrArg (forget₂ CommRingCat.{u} RingCat.{u}).map
    (pointFiberStalkHom_comp_relativeStalkStructureMap R A q)

/-- For a ring map `ρ : B → S` and a ring isomorphism `ε : S ≃ S'`, the functor `S ⊗_B -` is
`S' ⊗_B -` followed by restriction of scalars along `ε`. -/
def extendScalarsCompRestrictScalarsIso {B S S' : Type u} [CommRing B] [CommRing S]
    [CommRing S'] (ρ : B →+* S) (ε : S ≃+* S') :
    ModuleCat.extendScalars.{u, u, u} ρ ≅
      ModuleCat.extendScalars.{u, u, u} (ε.toRingHom.comp ρ) ⋙
        ModuleCat.restrictScalars.{u} ε.toRingHom :=
  (ModuleCat.extendRestrictScalarsAdj.{u, u, u} ρ).leftAdjointUniq
    (((ModuleCat.extendRestrictScalarsAdj.{u, u, u} (ε.toRingHom.comp ρ)).comp
        (ModuleCat.restrictScalarsEquivalenceOfRingEquiv ε).toAdjunction).ofNatIsoRight
      (ModuleCat.restrictScalarsComp'.{u} (ε.toRingHom.comp ρ) ε.symm.toRingHom ρ (by
        ext a
        exact (ε.symm_apply_apply (ρ a)).symm)).symm)

/-- The ring homomorphism `(f^{-1}𝒪_{Spec R})_q ⟶ 𝒪_{Spec A, q}` is the structure map of the
`R_{q ∩ R}`-algebra `A_q`. -/
theorem specStalkRingIso_comp_commRingFiberStalkHom_eq_algebraMap (q : PrimeSpectrum A) :
    letI : Algebra (Localization.AtPrime (Ideal.under R q.asIdeal))
        (Localization.AtPrime q.asIdeal) :=
      Localization.AtPrime.algebraOfLiesOver (Ideal.under R q.asIdeal) q.asIdeal
    (specStalkRingIso A q).hom.hom.comp
        ((SemilinearStalk.ringStalkMap (relativeRingStructureMap R A).hom q).hom.comp
          (Opens.commRingFiberStalkHom q (relativeRingedSpace R A).sheaf).hom) =
      (algebraMap (Localization.AtPrime (Ideal.under R q.asIdeal))
          (Localization.AtPrime q.asIdeal)).comp
        (relativePointFiberIso R A q).hom.hom :=
  congrArg RingCat.Hom.hom (commRingFiberStalkHom_comp_specStalkRingIso R A q)

end Stalk

section Fibre

open DCAG.TorAmplitude

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] DCAG.hasSheafCompose_forget₂_commRingCat

/-- For a ring isomorphism `ε : 𝒪_{Spec B, x} ≃ S` and the composite `g : B ⟶ 𝒪_{Spec B, x} ≃ S`,
the stalk at `x` of the sheaf associated to a `B`-module `N` is `S ⊗_B N`, with scalars restricted
along `ε` ([Stacks, Tag 01HV]). -/
def tildeStalkRestrictScalarsIso (B : CommRingCat.{u}) (x : (Spec B).carrier)
    {S : Type u} [CommRing S]
    (ε : ToType (TopCat.Presheaf.stalk (C := RingCat.{u})
        (structureSheafRing (Spec B).toRingedSpace).obj x) ≃+* S)
    (g : B →+* S) (hg : ε.toRingHom.comp (DCAG.TildeStalk.specStalkRingHom B x) = g) :
    tilde.functor B ⋙ DCAG.TildeStalk.specStalkFunctor B x ≅
      ModuleCat.extendScalars.{u, u, u} g ⋙ ModuleCat.restrictScalars.{u} ε.toRingHom := by
  subst hg
  letI := DCAG.RingedSpace.structureStalkCommRing (Spec B).toRingedSpace x
  exact DCAG.TildeStalk.tildeStalkFunctorIso B x ≪≫
    extendScalarsCompRestrictScalarsIso (DCAG.TildeStalk.specStalkRingHom B x) ε

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]

/-- The ring isomorphism `𝒪_{Spec A, q} ≃+* A_q`. -/
def specStalkRingEquiv (q : PrimeSpectrum A) :
    ToType (TopCat.Presheaf.stalk (C := RingCat.{u})
        (structureSheafRing (Spec (CommRingCat.of A)).toRingedSpace).obj q) ≃+*
      Localization.AtPrime q.asIdeal :=
  (specStalkRingIso A q).ringCatIsoToRingEquiv

/-- The ring homomorphism `(f^{-1}𝒪_{Spec R})_q ⟶ 𝒪_{Spec A, q}`: the comparison of the fibre with
the stalk followed by the stalk map. -/
abbrev fiberToStalkRingHom (q : PrimeSpectrum A) :
    ToType ((forget₂ CommRingCat.{u} RingCat.{u}).obj
        (((Opens.pointGrothendieckTopology q).presheafFiber (A := CommRingCat.{u})).obj
          (relativeRingedSpace R A).sheaf.obj)) →+*
      ToType (TopCat.Presheaf.stalk (C := RingCat.{u})
        (structureSheafRing (Spec (CommRingCat.of A)).toRingedSpace).obj q) :=
  (SemilinearStalk.ringStalkMap (X := (Spec (CommRingCat.of A)).carrier)
      (relativeRingStructureMap R A).hom q).hom.comp
    (Opens.commRingFiberStalkHom (X := (Spec (CommRingCat.of A)).carrier) q
      (relativeRingedSpace R A).sheaf).hom

/-- The fibre at a prime `q` of `A` of an `𝒪_{Spec A}`-module over `f^{-1}𝒪_{Spec R}` is its stalk
at `q`, with scalars restricted along `(f^{-1}𝒪_{Spec R})_q ⟶ 𝒪_{Spec A, q}`, naturally in the
module. -/
def relativeFiberRestrictScalarsIso (q : PrimeSpectrum A) :
    SheafOfModules.restrictScalars (relativeRingStructureMap R A) ⋙
        DCAG.sheafModuleFiberOfCommRing (Opens.pointGrothendieckTopology q)
          (relativeRingedSpace R A).sheaf ≅
      DCAG.TildeStalk.specStalkFunctor (CommRingCat.of A) q ⋙
        ModuleCat.restrictScalars.{u} (fiberToStalkRingHom R A q) :=
  Functor.isoWhiskerLeft (SheafOfModules.restrictScalars (relativeRingStructureMap R A))
      (Opens.moduleFiberStalkFunctorIsoOfCommRing (X := (Spec (CommRingCat.of A)).carrier) q
        (relativeRingedSpace R A).sheaf) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (AlgebraicGeometry.SheafOfModules.stalkFunctorRestrictScalarsFunctorIso
        (relativeRingStructureMap R A) q)
      (ModuleCat.restrictScalars.{u}
        (Opens.commRingFiberStalkHom (X := (Spec (CommRingCat.of A)).carrier) q
          (relativeRingedSpace R A).sheaf).hom) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (DCAG.TildeStalk.specStalkFunctor (CommRingCat.of A) q)
      (ModuleCat.restrictScalarsComp'.{u}
        (Opens.commRingFiberStalkHom (X := (Spec (CommRingCat.of A)).carrier) q
          (relativeRingedSpace R A).sheaf).hom
        (SemilinearStalk.ringStalkMap (X := (Spec (CommRingCat.of A)).carrier)
          (relativeRingStructureMap R A).hom q).hom
        (fiberToStalkRingHom R A q) rfl).symm

/-- The fibre at a prime `q` of `A`, over `f^{-1}𝒪_{Spec R}`, of the sheaf associated to an
`A`-module `N` is the `R_{q ∩ R}`-module `A_q ⊗_A N`, naturally in `N`. -/
def relativeFiberFunctorIso (q : PrimeSpectrum A) :
    letI : Algebra (Localization.AtPrime (Ideal.under R q.asIdeal))
        (Localization.AtPrime q.asIdeal) :=
      Localization.AtPrime.algebraOfLiesOver (Ideal.under R q.asIdeal) q.asIdeal
    tilde.functor (CommRingCat.of A) ⋙
        (SheafOfModules.restrictScalars (relativeRingStructureMap R A) ⋙
          DCAG.sheafModuleFiberOfCommRing (Opens.pointGrothendieckTopology q)
            (relativeRingedSpace R A).sheaf) ≅
      ModuleCat.extendScalars.{u, u, u} (algebraMap A (Localization.AtPrime q.asIdeal)) ⋙
        (ModuleCat.restrictScalars.{u}
            (algebraMap (Localization.AtPrime (Ideal.under R q.asIdeal))
              (Localization.AtPrime q.asIdeal)) ⋙
          ModuleCat.restrictScalars.{u} (relativePointFiberIso R A q).hom.hom) :=
  letI : Algebra (Localization.AtPrime (Ideal.under R q.asIdeal))
      (Localization.AtPrime q.asIdeal) :=
    Localization.AtPrime.algebraOfLiesOver (Ideal.under R q.asIdeal) q.asIdeal
  Functor.isoWhiskerLeft (tilde.functor (CommRingCat.of A))
      (relativeFiberRestrictScalarsIso R A q) ≪≫
    (Functor.associator (tilde.functor (CommRingCat.of A))
      (DCAG.TildeStalk.specStalkFunctor (CommRingCat.of A) q)
      (ModuleCat.restrictScalars.{u} (fiberToStalkRingHom R A q))).symm ≪≫
    Functor.isoWhiskerRight
      (tildeStalkRestrictScalarsIso (CommRingCat.of A) q (specStalkRingEquiv A q)
        (algebraMap A (Localization.AtPrime q.asIdeal))
        (specStalkRingIso_comp_germ_eq_algebraMap A q))
      (ModuleCat.restrictScalars.{u} (fiberToStalkRingHom R A q)) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft
      (ModuleCat.extendScalars.{u, u, u} (algebraMap A (Localization.AtPrime q.asIdeal)))
      ((ModuleCat.restrictScalarsComp'.{u} (fiberToStalkRingHom R A q)
            (specStalkRingEquiv A q).toRingHom
            ((specStalkRingEquiv A q).toRingHom.comp (fiberToStalkRingHom R A q)) rfl).symm ≪≫
        ModuleCat.restrictScalarsCongr
          (specStalkRingIso_comp_commRingFiberStalkHom_eq_algebraMap R A q) ≪≫
        ModuleCat.restrictScalarsComp'.{u} (relativePointFiberIso R A q).hom.hom
          (algebraMap (Localization.AtPrime (Ideal.under R q.asIdeal))
            (Localization.AtPrime q.asIdeal))
          ((algebraMap (Localization.AtPrime (Ideal.under R q.asIdeal))
            (Localization.AtPrime q.asIdeal)).comp
              (relativePointFiberIso R A q).hom.hom) rfl)

/-- The fibre functor at a prime `q` of `A` on `f^{-1}𝒪_{Spec R}`-modules is additive. -/
theorem additive_relativeFiber (q : PrimeSpectrum A) :
    (DCAG.sheafModuleFiberOfCommRing (Opens.pointGrothendieckTopology q)
      (relativeRingedSpace R A).sheaf).Additive :=
  DCAG.instAdditiveSheafModuleFiberOfCommRing
    (J := Opens.grothendieckTopology (relativeRingedSpace R A).carrier)
    (Opens.pointGrothendieckTopology q) (relativeRingedSpace R A).sheaf

/-- The fibre functor at a prime `q` of `A` on `f^{-1}𝒪_{Spec R}`-modules is left exact. -/
theorem preservesFiniteLimits_relativeFiber (q : PrimeSpectrum A) :
    PreservesFiniteLimits
      (DCAG.sheafModuleFiberOfCommRing (Opens.pointGrothendieckTopology q)
        (relativeRingedSpace R A).sheaf) :=
  DCAG.preservesFiniteLimits_sheafModuleFiberOfCommRing
    (J := Opens.grothendieckTopology (relativeRingedSpace R A).carrier)
    (Opens.pointGrothendieckTopology q) (relativeRingedSpace R A).sheaf

/-- The fibre functor at a prime `q` of `A` on `f^{-1}𝒪_{Spec R}`-modules is right exact. -/
theorem preservesFiniteColimits_relativeFiber (q : PrimeSpectrum A) :
    PreservesFiniteColimits
      (DCAG.sheafModuleFiberOfCommRing (Opens.pointGrothendieckTopology q)
        (relativeRingedSpace R A).sheaf) :=
  DCAG.instPreservesFiniteColimitsSheafModuleFiberOfCommRing
    (J := Opens.grothendieckTopology (relativeRingedSpace R A).carrier)
    (Opens.pointGrothendieckTopology q) (relativeRingedSpace R A).sheaf

/-- The fibre functor at a prime `q` of `A` on `𝒪_{Spec A}`-modules, over `f^{-1}𝒪_{Spec R}`,
preserves zero morphisms. -/
theorem preservesZeroMorphisms_restrictScalars_comp_relativeFiber (q : PrimeSpectrum A) :
    (SheafOfModules.restrictScalars (relativeRingStructureMap R A) ⋙
      DCAG.sheafModuleFiberOfCommRing (Opens.pointGrothendieckTopology q)
        (relativeRingedSpace R A).sheaf).PreservesZeroMorphisms :=
  let := additive_relativeFiber R A q
  ⟨fun X Y ↦ ((congrArg (fun φ ↦ (DCAG.sheafModuleFiberOfCommRing
          (Opens.pointGrothendieckTopology q) (relativeRingedSpace R A).sheaf).map φ)
        ((SheafOfModules.restrictScalars (relativeRingStructureMap R A)).map_zero X Y)).trans
      ((DCAG.sheafModuleFiberOfCommRing (Opens.pointGrothendieckTopology q)
        (relativeRingedSpace R A).sheaf).map_zero _ _))⟩

/-- The functor of `relativeFiberFunctorIso` preserves zero morphisms. -/
theorem preservesZeroMorphisms_tilde_comp_relativeFiber (q : PrimeSpectrum A) :
    (tilde.functor (CommRingCat.of A) ⋙
      (SheafOfModules.restrictScalars (relativeRingStructureMap R A) ⋙
        DCAG.sheafModuleFiberOfCommRing (Opens.pointGrothendieckTopology q)
          (relativeRingedSpace R A).sheaf)).PreservesZeroMorphisms :=
  let := additive_relativeFiber R A q
  let := preservesZeroMorphisms_restrictScalars_comp_relativeFiber R A q
  ⟨fun X Y ↦ ((congrArg (fun φ ↦ (SheafOfModules.restrictScalars
          (relativeRingStructureMap R A) ⋙
        DCAG.sheafModuleFiberOfCommRing (Opens.pointGrothendieckTopology q)
          (relativeRingedSpace R A).sheaf).map φ)
        ((tilde.functor (CommRingCat.of A)).map_zero X Y)).trans
      ((SheafOfModules.restrictScalars (relativeRingStructureMap R A) ⋙
        DCAG.sheafModuleFiberOfCommRing (Opens.pointGrothendieckTopology q)
          (relativeRingedSpace R A).sheaf).map_zero _ _))⟩

/-- **The derived fibre of the complex of `f^{-1}𝒪_{Spec R}`-modules of `M^•` at a prime `q` of
`A`** is the complex of `R_{q ∩ R}`-modules `A_q ⊗_A M^•`. -/
def relativeFiberDerivedIso (q : PrimeSpectrum A)
    (M : CochainComplex (ModuleCat.{u} A) ℤ) :
    letI : Algebra (Localization.AtPrime (Ideal.under R q.asIdeal))
        (Localization.AtPrime q.asIdeal) :=
      Localization.AtPrime.algebraOfLiesOver (Ideal.under R q.asIdeal) q.asIdeal
    (DCAG.derivedModuleFiber (Opens.pointGrothendieckTopology q)
        (relativeRingedSpace R A).sheaf).obj (DerivedCategory.Q.obj (relativeComplex R A M)) ≅
      DerivedCategory.Q.obj
        ((CochainComplex.restrictScalars (relativePointFiberIso R A q).hom.hom).obj
          ((CochainComplex.restrictScalars
              (algebraMap (Localization.AtPrime (Ideal.under R q.asIdeal))
                (Localization.AtPrime q.asIdeal))).obj
            ((CochainComplex.extendScalars
              (algebraMap A (Localization.AtPrime q.asIdeal))).obj M))) :=
  letI : Algebra (Localization.AtPrime (Ideal.under R q.asIdeal))
      (Localization.AtPrime q.asIdeal) :=
    Localization.AtPrime.algebraOfLiesOver (Ideal.under R q.asIdeal) q.asIdeal
  letI := additive_relativeFiber R A q
  letI := preservesFiniteLimits_relativeFiber R A q
  letI := preservesFiniteColimits_relativeFiber R A q
  letI := preservesZeroMorphisms_restrictScalars_comp_relativeFiber R A q
  letI := preservesZeroMorphisms_tilde_comp_relativeFiber R A q
  (DCAG.sheafModuleFiberOfCommRing (Opens.pointGrothendieckTopology q)
      (relativeRingedSpace R A).sheaf).mapDerivedCategoryFactors.app (relativeComplex R A M) ≪≫
    DerivedCategory.Q.mapIso
      ((NatIso.mapHomologicalComplex (relativeFiberFunctorIso R A q) (ComplexShape.up ℤ)).app M)

/-- Restriction of scalars along a ring isomorphism does not change the Tor amplitude. -/
theorem hasTorAmplitudeCanonical_restrictScalars_ringEquiv_iff
    {S T : Type u} [CommRing S] [CommRing T] (e : S ≃+* T)
    (K : CochainComplex (ModuleCat.{u} T) ℤ) (a b : ℤ) :
    HasTorAmplitudeCanonical S (DerivedCategory.Q.obj
        (((ModuleCat.restrictScalars e.toRingHom).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K)) a b ↔
      HasTorAmplitudeCanonical T (DerivedCategory.Q.obj K) a b := by
  have hid : RingHom.id T = e.toRingHom.comp e.symm.toRingHom :=
    RingHom.ext fun t ↦ (e.apply_symm_apply t).symm
  have ecx : ((ModuleCat.restrictScalars.{u} e.symm.toRingHom).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj
      (((ModuleCat.restrictScalars.{u} e.toRingHom).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K) ≅ K :=
    (NatIso.mapHomologicalComplex
      ((ModuleCat.restrictScalarsComp'.{u} e.symm.toRingHom e.toRingHom
          (RingHom.id T) hid).symm ≪≫
        ModuleCat.restrictScalarsId.{u} T) (ComplexShape.up ℤ)).app K ≪≫
      (Functor.mapHomologicalComplexIdIso (ModuleCat.{u} T) (ComplexShape.up ℤ)).app K
  exact ⟨fun h ↦ BaseChangeTorAmplitude.hasTorAmplitudeCanonical_of_iso
      ((ModuleCat.restrictScalars.{u} e.symm.toRingHom).mapDerivedCategoryFactors.app _ ≪≫
        DerivedCategory.Q.mapIso ecx) a b
      (BaseChangeTorAmplitude.hasTorAmplitudeCanonical_restrictScalars_ringEquiv e.symm _ a b h),
    fun h ↦ BaseChangeTorAmplitude.hasTorAmplitudeCanonical_of_iso
      ((ModuleCat.restrictScalars.{u} e.toRingHom).mapDerivedCategoryFactors.app K) a b
      (BaseChangeTorAmplitude.hasTorAmplitudeCanonical_restrictScalars_ringEquiv e _ a b h)⟩

/-- **Tor amplitude of the sheaf and of the module agree at a prime `q` of `A`** ([Stacks, Tag
0DHY]): the derived fibre at `q` of the complex of `f^{-1}𝒪_{Spec R}`-modules of `M^•` has Tor
amplitude in `[a, b]` if and only if the localisation of `M^•` at `q` has Tor amplitude in `[a, b]`
over `R_{q ∩ R}`. -/
theorem hasTorAmplitudeCanonical_derivedModuleFiber_iff (q : PrimeSpectrum A)
    (M : CochainComplex (ModuleCat.{u} A) ℤ) (a b : ℤ) :
    HasTorAmplitudeCanonical
        (((Opens.pointGrothendieckTopology q).presheafFiber (A := CommRingCat.{u})).obj
          (relativeRingedSpace R A).sheaf.obj)
        ((DCAG.derivedModuleFiber (Opens.pointGrothendieckTopology q)
            (relativeRingedSpace R A).sheaf).obj
          (DerivedCategory.Q.obj (relativeComplex R A M))) a b ↔
      HasTorAmplitudeAt R M q.asIdeal a b := by
  let : Algebra (Localization.AtPrime (Ideal.under R q.asIdeal))
      (Localization.AtPrime q.asIdeal) :=
    Localization.AtPrime.algebraOfLiesOver (Ideal.under R q.asIdeal) q.asIdeal
  refine Iff.trans
    (hasTorAmplitudeCanonical_iff_of_iso (relativeFiberDerivedIso R A q M) a b) ?_
  refine Iff.trans (hasTorAmplitudeCanonical_restrictScalars_ringEquiv_iff
    (relativePointFiberIso R A q).commRingCatIsoToRingEquiv _ a b) ?_
  exact hasTorAmplitudeCanonical_Q_obj_iff _ a b

end Fibre

section MainStatements

open DCAG.TorAmplitude (HasTorAmplitudeCanonical HasFiniteTorDimensionCanonical)
open DCAG.Cohomology.TorAmplitude (LocallyHasFiniteTorDimension)

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] DCAG.hasSheafCompose_forget₂_commRingCat
attribute [local instance] AlgebraicGeometry.RingedSpace.restrictModules_preservesFiniteLimits
  AlgebraicGeometry.RingedSpace.restrictModules_preservesFiniteColimits

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]

/-- **[Stacks, Tag 0DHY], part (1).**  Let `f : Spec A ⟶ Spec R` be the morphism of a ring map
`R → A`, `M^•` a complex of `A`-modules and `E` its complex of `f^{-1}𝒪_{Spec R}`-modules.  Then `E`
has Tor amplitude in `[a, b]` if and only if `M^•` has Tor amplitude in `[a, b]` over `R`. -/
@[stacks 0DHY "part (1)"]
theorem hasTorAmplitude_relativeComplex_iff (M : CochainComplex (ModuleCat.{u} A) ℤ) (a b : ℤ) :
    DCAG.Cohomology.TorAmplitude.HasTorAmplitude (relativeRingedSpace R A)
        (DerivedCategory.Q.obj (relativeComplex R A M)) a b ↔
      HasTorAmplitudeCanonical R (DerivedCategory.Q.obj
        (((ModuleCat.restrictScalars (algebraMap R A)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj M)) a b := by
  refine (hasTorAmplitude_iff_forall_pointFiber (relativeRingedSpace R A)
      (DerivedCategory.Q.obj (relativeComplex R A M)) a b).trans
    (Iff.trans ?_ (hasTorAmplitudeCanonical_restrictScalars_iff_forall_isPrime R A M a b).symm)
  exact ⟨fun h p hp ↦ (hasTorAmplitudeCanonical_derivedModuleFiber_iff R A ⟨p, hp⟩ M a b).1
      (h ⟨p, hp⟩),
    fun h x ↦ (hasTorAmplitudeCanonical_derivedModuleFiber_iff R A x M a b).2
      (@h (x : PrimeSpectrum A).asIdeal (x : PrimeSpectrum A).isPrime)⟩

/-- **[Stacks, Tag 0DHY], part (2).**  In the situation of part (1), `E` locally has finite Tor
dimension if and only if `M^•` has finite Tor dimension over `R`. -/
@[stacks 0DHY "part (2)"]
theorem locallyHasFiniteTorDimension_relativeComplex_iff
    (M : CochainComplex (ModuleCat.{u} A) ℤ) :
    LocallyHasFiniteTorDimension (relativeRingedSpace R A)
        (DerivedCategory.Q.obj (relativeComplex R A M)) ↔
      HasFiniteTorDimensionCanonical R (DerivedCategory.Q.obj
        (((ModuleCat.restrictScalars (algebraMap R A)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj M)) := by
  have : CompactSpace (relativeRingedSpace R A).carrier :=
    inferInstanceAs (CompactSpace (PrimeSpectrum A))
  exact (locallyHasFiniteTorDimension_iff_hasFiniteTorDimension
      (DerivedCategory.Q.obj (relativeComplex R A M))).trans
    ((exists_congr fun a ↦ exists_congr fun b ↦
        hasTorAmplitude_relativeComplex_iff R A M a b).trans
      (DCAG.TorAmplitude.hasFiniteTorDimensionCanonical_iff_exists_hasTorAmplitudeCanonical
        R (DerivedCategory.Q.obj
        (((ModuleCat.restrictScalars (algebraMap R A)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj M))).symm)

end MainStatements

end AlgebraicGeometry.AffineRelativeTorAmplitude

end
