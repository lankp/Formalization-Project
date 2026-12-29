/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/ConstructibleComplexes/StalkwiseFiniteTor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.SitePointStalkAdditive
public import Preliminaries.ModulesOnSites.Sheaf.StalkSemilinearComparison
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.HasSheafComposeForget
public import Preliminaries.ModulesOnSites.RingedSite
public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
public import Mathlib.CategoryTheory.Sites.DenseSubsite.OneHypercoverDense
public import Preliminaries.ModulesOnSites.Sheaf.ULiftFiniteColimits
public import SchemeTheory.EtaleCohomology.ConstantCoefficients
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.AlgebraicGeometry.Sites.MorphismProperty
public import Mathlib.AlgebraicGeometry.Cover.MorphismProperty
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.RingTheory.TotallySplit
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.SetTheory.FiniteType
public import SchemeTheory.TopologiesOnSchemes.Etale.Precoverage
public import Preliminaries.SitesAndSheaves.Density
public import Preliminaries.SetTheory.OpenCover
public import Mathlib.Algebra.MvPolynomial.Cardinal
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Preliminaries.SetTheory.EssentiallySmall
public import Preliminaries.CohomologyOnSites.DerivedTensor.Interface
public import Preliminaries.CohomologyOnSites.TorAmplitude.LocallyFiniteTorDimension
public import Preliminaries.SitesAndSheaves.Localization.RingedSiteLocalization
public import Mathlib.CategoryTheory.Limits.Connected
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Sites.Point.Basic
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper
public import Mathlib.CategoryTheory.Sites.PreservesSheafification
public import Preliminaries.SitesAndSheaves.Point.LocalizedPoint
public import Preliminaries.SitesAndSheaves.Point.UniverseChange
public import Preliminaries.ModulesOnSites.Sheaf.StalkTensorComparison
public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Preliminaries.HomologicalAlgebra.Abelian.SerreClass.Weak
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.Topology.Constructible
public import SchemeTheory.TopologiesOnSchemes.Etale.SmallEtaleBaseChange
public import SchemeTheory.EtaleCohomology.EnoughGeometricPoints
public import Preliminaries.SitesAndSheaves.SheafSectionEssentiallySmall
public import Mathlib.CategoryTheory.Sites.Point.Comap
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import Mathlib.CategoryTheory.Action.Continuous
public import SchemeTheory.EtaleCohomology.GeometricPointFiber
public import SchemeTheory.TopologiesOnSchemes.Etale.Sites
public import Mathlib.CategoryTheory.Action.Concrete
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.Galois.Profinite
public import SchemeTheory.EtaleCohomology.Morphisms.Etale.OverField
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import SchemeTheory.TopologiesOnSchemes.Etale.Limits
public import SchemeTheory.EtaleCohomology.PullbackStalk.SitePoint
public import Mathlib.CategoryTheory.Adjunction.CompositionIso
public import Mathlib.CategoryTheory.Functor.Flat
public import SchemeTheory.TopologiesOnSchemes.BigSites.LeftKanExtensionExactness
public import SchemeTheory.TopologiesOnSchemes.Etale.SmallToBigTopos
public import Preliminaries.SitesAndSheaves.Continuous
public import Preliminaries.SitesAndSheaves.MorphismOfSites.MorphismDefs
public import Preliminaries.SitesAndSheaves.MorphismOfSitesLimits
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.CategoryTheory.Sites.Pullback
public import Preliminaries.CohomologyOnSites.TorAmplitude.Stalks
public import Preliminaries.SitesAndSheaves.LocallyBijectiveUniverse
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsRingIso
public import Mathlib.CategoryTheory.Sites.Point.Over
public import Mathlib.RingTheory.RingHom.Flat
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Locally finite Tor dimension read at the stalks

A complex `E` of modules on a ringed site locally has finite Tor dimension, in the sense of
[Stacks, Tag 08FZ] (3), as soon as every object of the site carries a covering on each member
`V` of which one interval bounds the Tor amplitudes of the derived stalks of `E|_V` at the
points of a conservative family of the slice over `V`. This file proves that, and supplies such
conservative families on the slices of a small étale site, relative to universes above that of
the scheme.

## Main results

* `DCAG.TorAmplitude.hasTorAmplitudeCanonical_of_restrictScalars_iso`: two objects over
  two rings each identified with `Λ` have the same Tor amplitude as soon as they become
  isomorphic in `D(Λ)`.

## References

* [Stacks Project, Tag 08FZ](https://stacks.math.columbia.edu/tag/08FZ)
* [Stacks Project, Tag 0DJJ](https://stacks.math.columbia.edu/tag/0DJJ)
* [Stacks Project, Tag 06VX](https://stacks.math.columbia.edu/tag/06VX)
* [Stacks Project, Tag 04H2](https://stacks.math.columbia.edu/tag/04H2)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v w r d z tt rr ww uC vC zq wq

/-! ### Tor amplitude across an isomorphism of the coefficient ring -/

namespace DCAG.TorAmplitude

attribute [local instance] HasDerivedCategory.standard

/-- Flatness is preserved by restriction of scalars along a ring isomorphism. -/
public lemma flat_restrictScalars_of_ringEquiv {R : Type u} {S : Type v} [CommRing R]
    [CommRing S] (e : R ≃+* S) (M : ModuleCat.{max u v w} S) [Module.Flat S M] :
    Module.Flat R ((ModuleCat.restrictScalars e.toRingHom).obj M) := by
  let := e.toRingHom.toAlgebra
  let : Module.Flat R S := RingHom.Flat.of_bijective e.bijective
  let : Module R M := Module.compHom M e.toRingHom
  let : IsScalarTower R S M := IsScalarTower.restrictScalars R S M
  exact Module.Flat.trans R S M

/-- Restriction of scalars along a ring isomorphism sends a complex of flat modules concentrated
in `[a, b]` to one, which then represents its class in the derived category. -/
private lemma hasFlatRepresentative_restrictScalars_complex {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] (e : R ≃+* S) (E : CochainComplex (ModuleCat.{max u v w} S) ℤ)
    {a b : ℤ} (hflat : ∀ n, Module.Flat S (E.X n)) [E.IsStrictlyGE a] [E.IsStrictlyLE b] :
    HasFlatRepresentative.{u, max v w} (DerivedCategory.Q.obj
      (((ModuleCat.restrictScalars.{max u v w} e.toRingHom).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj E)) a b := by
  set G := ModuleCat.restrictScalars.{max u v w} e.toRingHom with hG
  refine ⟨_, fun n => ?_, ?_, ?_, ⟨Iso.refl _⟩⟩
  · let := hflat n
    exact flat_restrictScalars_of_ringEquiv.{u, v, w} e (E.X n)
  · rw [CochainComplex.isStrictlyGE_iff]
    exact fun n hn => G.map_isZero (E.isZero_of_isStrictlyGE a n hn)
  · rw [CochainComplex.isStrictlyLE_iff]
    exact fun n hn => G.map_isZero (E.isZero_of_isStrictlyLE b n hn)

/-- Restriction of scalars along a ring isomorphism preserves the existence of a flat
representative concentrated in `[a, b]`. -/
public lemma hasFlatRepresentative_restrictScalars_of_ringEquiv {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] (e : R ≃+* S)
    (K : DerivedCategory (ModuleCat.{max u v w} S)) (a b : ℤ)
    (h : HasFlatRepresentative.{v, max u w} K a b) :
    HasFlatRepresentative.{u, max v w}
      ((ModuleCat.restrictScalars.{max u v w} e.toRingHom).mapDerivedCategory.obj K) a b := by
  obtain ⟨E, hflat, hGE, hLE, ⟨i⟩⟩ := h
  set G := ModuleCat.restrictScalars.{max u v w} e.toRingHom with hG
  exact hasFlatRepresentative_of_iso
    (G.mapDerivedCategory.mapIso i ≪≫ G.mapDerivedCategoryFactors.app E).symm
    (hasFlatRepresentative_restrictScalars_complex.{u, v, w} e E hflat)

/-- Let `R` and `S` be two rings each identified with `Λ`, let `A` be an object of `D(R)` and
`A'` one of `D(S)`, and suppose the two become isomorphic in `D(Λ)` after restriction of scalars
along the two identifications. If `A'` has Tor amplitude in `[a, b]` over `S`, then `A` has Tor
amplitude in `[a, b]` over `R`. -/
public theorem hasTorAmplitudeCanonical_of_restrictScalars_iso {Λ : Type rr} [CommRing Λ]
    {R S : Type ww} [CommRing R] [CommRing S] (eR : Λ ≃+* R) (eS : Λ ≃+* S)
    {A : DerivedCategory (ModuleCat.{ww} R)} {A' : DerivedCategory (ModuleCat.{ww} S)}
    (iso : (ModuleCat.restrictScalars.{ww} eR.toRingHom).mapDerivedCategory.obj A ≅
      (ModuleCat.restrictScalars.{ww} eS.toRingHom).mapDerivedCategory.obj A')
    (a b : ℤ) (h : HasTorAmplitudeCanonical S A' a b) :
    HasTorAmplitudeCanonical R A a b := by
  set g : R ≃+* S := eR.symm.trans eS with hg
  have hgcomp : eS.toRingHom = g.toRingHom.comp eR.toRingHom := by
    ext x
    simp [hg]
  set FR := ModuleCat.restrictScalars.{ww} eR.toRingHom with hFR
  set Fg := ModuleCat.restrictScalars.{ww} g.toRingHom with hFg
  have e₁ : ModuleCat.restrictScalars.{ww} eS.toRingHom ≅ Fg ⋙ FR :=
    ModuleCat.restrictScalarsComp'.{ww} eR.toRingHom g.toRingHom eS.toRingHom hgcomp
  have iso₂ : FR.mapDerivedCategory.obj A ≅
      FR.mapDerivedCategory.obj (Fg.mapDerivedCategory.obj A') :=
    iso ≪≫ (DCAG.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso _ _ e₁).app A' ≪≫
      (DCAG.DerivedCategoryComparisons.mapDerivedCategoryCompIso Fg FR).app A'
  let : FR.mapDerivedCategory.IsEquivalence :=
    DCAG.DerivedRingIso.isEquivalence_mapDerivedCategory
      (ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{rr, ww, ww} eR).functor
      (ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{rr, ww, ww} eR).inverse
      (ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{rr, ww, ww} eR).unitIso
      (ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{rr, ww, ww} eR).counitIso
  refine (hasTorAmplitudeCanonical_iff_hasFlatRepresentative R A a b).2
    (hasFlatRepresentative_of_iso (FR.mapDerivedCategory.preimageIso iso₂).symm ?_)
  exact hasFlatRepresentative_restrictScalars_of_ringEquiv.{ww, ww, ww} g A' a b
    ((hasTorAmplitudeCanonical_iff_hasFlatRepresentative S A' a b).1 h)

end DCAG.TorAmplitude

/-! ### Locally finite Tor dimension and the stalks on the slices -/

namespace DCAG.SheafOfModules.DerivedTensorProduct

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] DCAG.hasSheafCompose_forget₂_commRingCat

variable {Z : RingedSite.{u, v, w}} [LocallySmall.{w} Z.C]
  [HasSheafify Z.J AddCommGrpCat.{w}]
  [Z.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [∀ U : Z.C, HasSheafify (Z.J.over U) AddCommGrpCat.{w}]
  [∀ U : Z.C, (Z.J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]

attribute [local instance] RingedSite.sliceHasSheafify RingedSite.sliceWEqualsLocallyBijective
  RingedSite.sliceRestrictionPreservesFiniteLimits
  RingedSite.sliceRestrictionPreservesFiniteColimits

/-- A slice of a locally small site is locally small. -/
local instance sliceLocallySmall (U : Z.C) : LocallySmall.{w} (Z.over U).C :=
  ⟨fun X Y => small_of_injective (f := fun g : X ⟶ Y => g.left)
    fun _ _ h => Over.OverMorphism.ext h⟩

end DCAG.SheafOfModules.DerivedTensorProduct

end
