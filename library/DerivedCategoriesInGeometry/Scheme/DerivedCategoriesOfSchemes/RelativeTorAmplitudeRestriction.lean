/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/RelativeTorAmplitudeRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalk.StalkwiseIsomorphism
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalkComposition
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeTorAmplitudeBaseChange
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Tor.IndependenceFlatModule
public import Preliminaries.Categories.Functor.NatIsoMonoEpi
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.DerivedPullbackOfKFlat
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Locality
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Triangle
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLifting
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLiftingOverASlice
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalNullHomotopy
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalRepresentation
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.Truncation
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.CorrespondingOpens
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.RestrictPushforward
public import Preliminaries.DerivedCategories.StrictlyPerfectApproximation
public import Preliminaries.ModulesOnSites.OverFunctorFree
public import Preliminaries.ModulesOnSites.RingedSpace.RestrictTransitive
public import Preliminaries.ModulesOnSites.Sheaf.PullbackStalkMateComp
public import Preliminaries.MoreOnAlgebra.ExtendScalars.Composition
public import Preliminaries.MoreOnAlgebra.Homology.PseudoCoherent
public import Preliminaries.MoreOnAlgebra.HomotopyCategoryFiveLemma
public import Preliminaries.MoreOnAlgebra.KFlat.BaseChange
public import Preliminaries.SheavesOfModules.ClosedImmersion.DerivedPushforwardComparison
public import Preliminaries.SheavesOfModules.RingedSpace.Flat
public import SchemeTheory.MorphismsOfSchemes.Pullback.StalkCartesian
public import SchemeTheory.MorphismsOfSchemes.Support.FiniteType
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Restriction to an open and shift of relatively perfect objects

Tor amplitude relative to a base passes to open subschemes, because the stalk maps of an open
immersion are isomorphisms. Pseudo-coherence passes to open subspaces and to shifts.

## Main definitions

* `ModuleCat.extendRestrictScalarsSelfIso`
* `ModuleCat.extendRestrictScalarsCompIso`

## Main results

* `AlgebraicGeometry.hasTorAmplitudeOver_derivedPullback_of_isOpenImmersion`
* `AlgebraicGeometry.RingedSpace.isPseudoCoherent_derivedRestrictModules`
* `AlgebraicGeometry.RingedSpace.IsPseudoCoherent.shift`

## References

* [Stacks Project, Tag 0DHX](https://stacks.math.columbia.edu/tag/0DHX)
* [Stacks Project, Tag 0DI7](https://stacks.math.columbia.edu/tag/0DI7)
* [Stacks Project, Tag 0098](https://stacks.math.columbia.edu/tag/0098)
* [Stacks Project, Tag 08CB](https://stacks.math.columbia.edu/tag/08CB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open RingedSpaceModuleAdjunction
open DCAG.TorAmplitude
open AlgebraicGeometry.BaseChangeTorAmplitude

universe d d' v u

/-! ### Extension and restriction of scalars along a ring isomorphism -/

namespace ModuleCat

variable {R S : Type u} [CommRing R] [CommRing S]

/-- Extension and then restriction of scalars along a ring isomorphism is the identity. -/
public def extendRestrictScalarsSelfIso (e : R ≃+* S) :
    extendScalars.{u, u, u} e.toRingHom ⋙ restrictScalars.{u} e.toRingHom ≅
      𝟭 (ModuleCat.{u} R) :=
  Functor.isoWhiskerRight (extendScalarsIsoRestrictScalarsSymm e)
      (restrictScalars.{u} e.toRingHom) ≪≫
    (restrictScalarsComp'.{u} e.toRingHom e.symm.toRingHom
      (e.symm.toRingHom.comp e.toRingHom) rfl).symm ≪≫
    restrictScalarsId'.{u} _ (by ext x; simp)

/-- Let `τ = e ∘ σ` with `e` an isomorphism. Extension of scalars along `e` and then restriction
along `τ` is restriction along `σ`. -/
public def extendRestrictScalarsCompIso {A B : Type u} [CommRing A] [CommRing B]
    (σ : R →+* A) (τ : R →+* B) (e : A ≃+* B) (hτ : τ = e.toRingHom.comp σ) :
    extendScalars.{u, u, u} e.toRingHom ⋙ restrictScalars.{u} τ ≅ restrictScalars.{u} σ :=
  Functor.isoWhiskerLeft (extendScalars.{u, u, u} e.toRingHom)
      (restrictScalarsComp'.{u} σ e.toRingHom τ hτ) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (extendRestrictScalarsSelfIso e) (restrictScalars.{u} σ) ≪≫
    Functor.leftUnitor _

end ModuleCat

/-- If `K` represents `E`, then `K⟦n⟧` represents `E⟦n⟧`. -/
private def shiftQIso {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]
    {K : CochainComplex C ℤ} {E : DerivedCategory C} (e : DerivedCategory.Q.obj K ≅ E) (n : ℤ) :
    DerivedCategory.Q.obj (K⟦n⟧) ≅ E⟦n⟧ :=
  (DerivedCategory.Q.commShiftIso n).app K ≪≫ (shiftFunctor (DerivedCategory C) n).mapIso e

section Standard

attribute [local instance] HasDerivedCategory.standard

/-! ### Tor amplitude of a single complex of modules -/

namespace DCAG.TorAmplitude

/-- Tor amplitude is invariant under isomorphism. -/
public theorem hasTorAmplitudeCanonicalLift_of_iso {R : Type u} [CommRing R]
    {K L : DerivedCategory (ModuleCat.{u} R)} (e : K ≅ L) (a b : ℤ)
    (hK : HasTorAmplitudeCanonicalLift.{u, u, u} K a b) :
    HasTorAmplitudeCanonicalLift.{u, u, u} L a b :=
  hasTorAmplitudeCanonical_of_iso ((moduleLift.{u, u, u} R).mapDerivedCategory.mapIso e) a b hK

/-- Let `τ = ρ ∘ σ` with `ρ` an isomorphism. If the restriction of a complex along `σ` has Tor
amplitude in `[a, b]`, then so has its extension along `ρ`, restricted along `τ`. -/
public theorem hasTorAmplitudeCanonicalLift_restrictScalars_extendScalars
    {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    (σ : R →+* A) (ρ : A →+* B) (τ : R →+* B) (e : A ≃+* B)
    (he : e.toRingHom = ρ) (hτ : τ = ρ.comp σ)
    (Z : CochainComplex (ModuleCat.{u} A) ℤ) (a b : ℤ)
    (hZ : HasTorAmplitudeCanonicalLift.{u, u, u} (DerivedCategory.Q.obj
      (((ModuleCat.restrictScalars σ).mapHomologicalComplex (ComplexShape.up ℤ)).obj Z)) a b) :
    HasTorAmplitudeCanonicalLift.{u, u, u} (DerivedCategory.Q.obj
      (((ModuleCat.restrictScalars τ).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((ModuleCat.extendScalars ρ).mapHomologicalComplex (ComplexShape.up ℤ)).obj Z))) a b := by
  subst he
  exact hasTorAmplitudeCanonicalLift_of_iso (DerivedCategory.Q.mapIso
    ((Functor.mapHomologicalComplexCompIso (ModuleCat.extendRestrictScalarsCompIso σ τ e hτ)
      (ComplexShape.up ℤ)).app Z).symm) a b hZ

end DCAG.TorAmplitude

/-! ### Restriction of Tor amplitude over the base along an open immersion -/

namespace AlgebraicGeometry

variable {X S V : Scheme.{u}} (f : X ⟶ S) (j : V ⟶ X)

variable [IsOpenImmersion j]

/-- The stalk map of an open immersion, as an isomorphism of rings. -/
public def stalkRingEquivOfIsOpenImmersion (y : V) :
    X.presheaf.stalk (j.base y) ≃+* V.presheaf.stalk y :=
  (asIso (j.stalkMap y)).commRingCatIsoToRingEquiv

/-- Let `j : V ⟶ X` be an open immersion. If the relative stalk complex of `K` at `j(y)` has Tor
amplitude in `[a, b]`, then so has that of `j^*K` at `y`. -/
public theorem relativeStalkAmplitude_pullback_of_isOpenImmersion
    (K : CochainComplex X.Modules ℤ) (a b : ℤ) (y : V)
    (hamp : HasTorAmplitudeCanonicalLift.{u, u, u}
      (DerivedCategory.Q.obj (relativeStalkComplex f K (j.base y))) a b) :
    HasTorAmplitudeCanonicalLift.{u, u, u}
      (DerivedCategory.Q.obj (relativeStalkComplex (j ≫ f)
        (((Scheme.Modules.pullback j).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) y))
      a b := by
  have hring := hasTorAmplitudeCanonicalLift_restrictScalars_extendScalars
    (f.stalkMap (j.base y)).hom (j.stalkMap y).hom ((j ≫ f).stalkMap y).hom
    (stalkRingEquivOfIsOpenImmersion j y) rfl (DCAG.ModuleSkyscraper.stalkMap_hom_comp j f y)
    (((DCAG.ModuleSkyscraper.modulesStalkFunctor X (j.base y)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj K) a b hamp
  exact hasTorAmplitudeCanonicalLift_of_iso (DerivedCategory.Q.mapIso
    (((ModuleCat.restrictScalars ((j ≫ f).stalkMap y).hom).mapHomologicalComplex
      (ComplexShape.up ℤ)).mapIso (pullbackRelativeStalkObjIso j y K).symm)) a b hring

/-- Let `j : V ⟶ X` be an open immersion. If `E` has Tor amplitude in `[a, b]` relative to
`f : X ⟶ S`, then `Lj^*E` has relative to `j ≫ f`. -/
public theorem hasTorAmplitudeOver_derivedPullback_of_isOpenImmersion
    (E : DerivedCategory X.Modules) (a b : ℤ) (hE : HasTorAmplitudeOver f E a b) :
    HasTorAmplitudeOver (j ≫ f)
      ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
        j.toLRSHom.toShHom).obj E) a b := by
  obtain ⟨K₀, ⟨e₀⟩, hK₀⟩ := hE
  obtain ⟨K, q, hK, -, hq, -⟩ :=
    DCAG.Cohomology.KFlatDerivedPullback.exists_kFlatResolution X.toSheafedSpace K₀
  have : IsIso (DerivedCategory.Q.map q) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hq
  let eK : DerivedCategory.Q.obj K ≅ E := asIso (DerivedCategory.Q.map q) ≪≫ e₀
  refine ⟨((Scheme.Modules.pullback j).mapHomologicalComplex (ComplexShape.up ℤ)).obj K,
    ⟨(DCAG.Cohomology.derivedPullbackIsoPullbackOfKFlat j.toLRSHom.toShHom K hK).symm ≪≫
      (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
        j.toLRSHom.toShHom).mapIso eK⟩, fun y ↦ ?_⟩
  exact relativeStalkAmplitude_pullback_of_isOpenImmersion f j K a b y
    (relativeStalkAmplitude_of_derivedIso f a b (e₀ ≪≫ eK.symm) hK₀ (j.base y))

end AlgebraicGeometry

end Standard

/-! ### Pseudo-coherence on a ringed space, unbounded -/

namespace AlgebraicGeometry.RingedSpace

open StrictlyPerfect

variable {X : RingedSpace.{u, u}}

/-- The restriction of a pseudo-coherent complex to an open subspace is pseudo-coherent. -/
public theorem isPseudoCoherentComplex_restrictComplex
    (K : CochainComplex (OXMod.{u, u} X) ℤ) (hK : IsPseudoCoherentComplex K)
    (W : Opens X.carrier) : IsPseudoCoherentComplex (restrictComplex K W) :=
  fun m ↦ isPseudoCoherentComplexFrom_restrictComplex K m (hK m) W

/-- A shift of a pseudo-coherent complex is pseudo-coherent. -/
@[sga "6 I 2.5" "a), special case"]
public theorem IsPseudoCoherentComplex.shift {K : CochainComplex (OXMod.{u, u} X) ℤ}
    (hK : IsPseudoCoherentComplex K) (n : ℤ) : IsPseudoCoherentComplex (K⟦n⟧) :=
  fun m ↦ by simpa using (hK (m + n)).shift n

variable [HasDerivedCategory.{d} (OXMod.{u, u} X)]

/-- The restriction of a pseudo-coherent object to an open subspace is pseudo-coherent. -/
public theorem isPseudoCoherent_derivedRestrictModules
    [∀ V : Opens X.carrier,
      HasDerivedCategory.{d'} (OXMod.{u, u} (X.restrict V.isOpenEmbedding))]
    (E : DerivedCategory (OXMod.{u, u} X)) (hE : IsPseudoCoherent E) (W : Opens X.carrier) :
    IsPseudoCoherent ((derivedRestrictModules X W).obj E) := by
  obtain ⟨K, hK, ⟨e⟩⟩ := hE
  exact ⟨restrictComplex K W, isPseudoCoherentComplex_restrictComplex K hK W,
    ⟨(derivedRestrictModulesObjQIso X W K).symm ≪≫ (derivedRestrictModules X W).mapIso e⟩⟩

/-- A shift of a pseudo-coherent object is pseudo-coherent. -/
public theorem IsPseudoCoherent.shift {E : DerivedCategory (OXMod.{u, u} X)}
    (hE : IsPseudoCoherent E) (n : ℤ) : IsPseudoCoherent (E⟦n⟧) := by
  obtain ⟨K, hK, ⟨e⟩⟩ := hE
  exact ⟨K⟦n⟧, hK.shift n, ⟨shiftQIso e n⟩⟩

end AlgebraicGeometry.RingedSpace

end
