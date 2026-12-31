/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/RelativeTorAmplitudeBridge.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AlgebraicGeometry.RelativeTorAmplitudeAffine
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalk.StalkwiseIsomorphism
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeTorAmplitudeBaseChange
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Tor.IndependenceFlatModule
public import Preliminaries.Categories.Functor.NatIsoMonoEpi
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.RestrictionToAnOpen
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.DerivedPullbackOfKFlat
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.PullbackOfApproximations
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.PullbackOfQuasiIsomorphisms
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.CanonicalTruncation
public import Preliminaries.CohomologyOfSheaves.PushforwardOXMod
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.PullbackOnRingedSpaces
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.Triangles
public import Preliminaries.CohomologyOnSites.KFlat.ResolutionsOnARingedSite
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.AcyclicResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.TriangleApproximation
public import Preliminaries.DerivedCategories.StrictlyPerfectApproximation
public import Preliminaries.ModulesOnSites.RingedSpace.RestrictTransitive
public import Preliminaries.ModulesOnSites.Sheaf.FlatOpenRestriction
public import Preliminaries.MoreOnAlgebra.HomotopyCategoryFiveLemma
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Module
public import Preliminaries.MoreOnAlgebra.PseudoCoherentRelative.TildePseudoCoherent
public import Preliminaries.SheavesOfModules.ExtensionByZero.Flat
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModuleFunctors
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.PseudoCoherentTfae
public import SchemeTheory.MorphismsOfSchemes.PseudoCoherentFrom
public import SchemeTheory.MorphismsOfSchemes.Pullback.StalkCartesian
public import SchemeTheory.MorphismsOfSchemes.Support.FiniteType

/-!
# Tor amplitude over the base on an affine scheme

Let `R → A` be a ring map and `M` a complex of `A`-modules. The associated complex on `Spec A` has
Tor amplitude in `[a, b]` relative to `Spec R` if and only if `M` has Tor amplitude in `[a, b]` as a
complex of `R`-modules. Both are conditions on the localizations of `M` at the primes of `A`.

## Main definitions

* `AlgebraicGeometry.AffineRelativeTorAmplitude.relativeStalkTildeFunctorIso`
* `AlgebraicGeometry.AffineRelativeTorAmplitude.relativeStalkComplexTildeIso`

## Main results

* `AlgebraicGeometry.AffineRelativeTorAmplitude.hasTorAmplitudeOver_tildeComplex_iff_forall_isPrime`
* `AlgebraicGeometry.AffineRelativeTorAmplitude.hasTorAmplitudeOver_tildeComplex_iff`
*
  `AffineRelativeTorAmplitude.hasFiniteTorDimension_iff_hasFiniteTorDimensionCanonical`

## References

* [Stacks Project, Tag 0DHY](https://stacks.math.columbia.edu/tag/0DHY)
* [Stacks Project, Tag 0DHX](https://stacks.math.columbia.edu/tag/0DHX)
* [Stacks Project, Tag 01HV](https://stacks.math.columbia.edu/tag/01HV)
* [Stacks Project, Tag 0652](https://stacks.math.columbia.edu/tag/0652)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction
open DCAG.TorAmplitude
open AlgebraicGeometry.BaseChangeTorAmplitude

universe u

namespace AlgebraicGeometry.AffineRelativeTorAmplitude

attribute [local instance] HasDerivedCategory.standard

/-! ### The stalk of a sheaf of modules -/

/-- The stalk of a module over the stalk of the sheaf of commutative rings is its stalk over the
stalk of the sheaf of rings, with restricted scalars. -/
def modulesStalkRestrictScalarsFunctorIso (X : Scheme.{u}) (x : X) :
    AlgebraicGeometry.SheafOfModules.stalkFunctor X.ringCatSheaf x ⋙
        ModuleCat.restrictScalars (AlgebraicGeometry.ringCatStalkRingEquiv x).symm.toRingHom ≅
      DCAG.ModuleSkyscraper.modulesStalkFunctor X x :=
  NatIso.ofComponents (fun M ↦ AlgebraicGeometry.restrictScalarsStalkObjIso x M) (fun _ ↦ rfl)

/-! ### The coefficient ring of a relative stalk on an affine scheme -/

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]

/-- The two identifications of the stalk of `𝒪_{Spec A}` at `q` with `A_q` agree. -/
theorem specStalkRingEquiv_comp_ringCatStalkRingEquiv_symm (q : PrimeSpectrum A) :
    (specStalkRingEquiv A q).toRingHom.comp
        (AlgebraicGeometry.ringCatStalkRingEquiv
          (X := Spec (CommRingCat.of A)) q).symm.toRingHom
      = (Spec.stalkIso (CommRingCat.of A) q).hom.hom :=
  congrArg RingCat.Hom.hom
    ((SemilinearStalk.commStalkIso (Spec (CommRingCat.of A)).presheaf q).inv_hom_id_assoc
      ((forget₂ CommRingCat.{u} RingCat.{u}).map (Spec.stalkIso (CommRingCat.of A) q).hom))

/-- The stalk of `𝒪_{Spec R}` at the image of a prime `q` of `A` is `R_{q ∩ R}`. -/
def baseStalkRingEquiv (q : PrimeSpectrum A) :
    ToType ((Spec (CommRingCat.of R)).presheaf.stalk ((specMap R A).base q)) ≃+*
      Localization.AtPrime (Ideal.under R q.asIdeal) :=
  (Spec.stalkIso (CommRingCat.of R) ((specMap R A).base q)).commRingCatIsoToRingEquiv

/-- The stalk map of `Spec A ⟶ Spec R` at `q` is the localization `R_{q ∩ R} → A_q`. -/
theorem stalkMap_comp_specStalkIso (q : PrimeSpectrum A) :
    (specMap R A).stalkMap q ≫ (Spec.stalkIso (CommRingCat.of A) q).hom
      = (Spec.stalkIso (CommRingCat.of R) ((specMap R A).base q)).hom ≫
        CommRingCat.ofHom (Localization.localRingHom (Ideal.under R q.asIdeal) q.asIdeal
          (algebraMap R A) rfl) :=
  (Iso.eq_comp_inv (Spec.stalkIso (CommRingCat.of A) q)).mp
    ((Category.assoc _ _ _).trans
      (Scheme.localRingHom_comp_stalkIso (CommRingCat.ofHom (algebraMap R A)) q)).symm

/-- The stalk map of `Spec A ⟶ Spec R` at `q`, followed by the identification of the stalk of
`𝒪_{Spec A}` with `A_q`, is the map `R_{q ∩ R} → A_q` after the identification of the stalk of
`𝒪_{Spec R}` with `R_{q ∩ R}`. -/
theorem relativeStalkRingHom_eq_algebraMap (q : PrimeSpectrum A) :
    letI : Algebra (Localization.AtPrime (Ideal.under R q.asIdeal))
        (Localization.AtPrime q.asIdeal) :=
      Localization.AtPrime.algebraOfLiesOver (Ideal.under R q.asIdeal) q.asIdeal
    (specStalkRingEquiv A q).toRingHom.comp
        ((AlgebraicGeometry.ringCatStalkRingEquiv
            (X := Spec (CommRingCat.of A)) q).symm.toRingHom.comp
          ((specMap R A).stalkMap q).hom)
      = (algebraMap (Localization.AtPrime (Ideal.under R q.asIdeal))
          (Localization.AtPrime q.asIdeal)).comp (baseStalkRingEquiv R A q).toRingHom :=
  (RingHom.comp_assoc _ _ _).symm.trans
    ((congrArg (fun t ↦ RingHom.comp t ((specMap R A).stalkMap q).hom)
        (specStalkRingEquiv_comp_ringCatStalkRingEquiv_symm A q)).trans
      (congrArg CommRingCat.Hom.hom (stalkMap_comp_specStalkIso R A q)))

/-! ### The relative stalk of an associated sheaf -/

/-- The stalk at `q` of the module associated with `M`, over the local ring of `Spec R`, is
`A_q ⊗_A M` over `R_{q ∩ R}`, naturally in `M`. -/
def relativeStalkTildeFunctorIso (q : PrimeSpectrum A) :
    letI : Algebra (Localization.AtPrime (Ideal.under R q.asIdeal))
        (Localization.AtPrime q.asIdeal) :=
      Localization.AtPrime.algebraOfLiesOver (Ideal.under R q.asIdeal) q.asIdeal
    tilde.functor (CommRingCat.of A) ⋙
        (DCAG.ModuleSkyscraper.modulesStalkFunctor (Spec (CommRingCat.of A)) q ⋙
          ModuleCat.restrictScalars ((specMap R A).stalkMap q).hom) ≅
      ModuleCat.extendScalars.{u, u, u} (algebraMap A (Localization.AtPrime q.asIdeal)) ⋙
        (ModuleCat.restrictScalars.{u}
            (algebraMap (Localization.AtPrime (Ideal.under R q.asIdeal))
              (Localization.AtPrime q.asIdeal)) ⋙
          ModuleCat.restrictScalars.{u} (baseStalkRingEquiv R A q).toRingHom) := by
  letI : Algebra (Localization.AtPrime (Ideal.under R q.asIdeal))
      (Localization.AtPrime q.asIdeal) :=
    Localization.AtPrime.algebraOfLiesOver (Ideal.under R q.asIdeal) q.asIdeal
  refine Functor.isoWhiskerLeft (tilde.functor (CommRingCat.of A))
      (Functor.isoWhiskerRight
        (modulesStalkRestrictScalarsFunctorIso (Spec (CommRingCat.of A)) q).symm
        (ModuleCat.restrictScalars ((specMap R A).stalkMap q).hom)) ≪≫ ?_
  refine Functor.isoWhiskerLeft (tilde.functor (CommRingCat.of A))
      (Functor.associator _ _ _) ≪≫ ?_
  refine (Functor.associator (tilde.functor (CommRingCat.of A)) _ _).symm ≪≫ ?_
  refine Functor.isoWhiskerRight
      (tildeStalkRestrictScalarsIso (CommRingCat.of A) q (specStalkRingEquiv A q)
        (algebraMap A (Localization.AtPrime q.asIdeal))
        (specStalkRingIso_comp_germ_eq_algebraMap A q)) _ ≪≫ ?_
  refine Functor.associator _ _ _ ≪≫ ?_
  refine Functor.isoWhiskerLeft
      (ModuleCat.extendScalars.{u, u, u} (algebraMap A (Localization.AtPrime q.asIdeal))) ?_
  refine Functor.isoWhiskerLeft _
      (ModuleCat.restrictScalarsComp'.{u} ((specMap R A).stalkMap q).hom
        (AlgebraicGeometry.ringCatStalkRingEquiv
          (X := Spec (CommRingCat.of A)) q).symm.toRingHom _ rfl).symm ≪≫ ?_
  exact (ModuleCat.restrictScalarsComp'.{u} _ (specStalkRingEquiv A q).toRingHom _
      (relativeStalkRingHom_eq_algebraMap R A q).symm).symm ≪≫
    ModuleCat.restrictScalarsComp'.{u} (baseStalkRingEquiv R A q).toRingHom
      (algebraMap (Localization.AtPrime (Ideal.under R q.asIdeal))
        (Localization.AtPrime q.asIdeal)) _ rfl

/-- The relative stalk complex at `q` of the complex associated with `M` is `A_q ⊗_A M` over
`R_{q ∩ R}`. -/
def relativeStalkComplexTildeIso (q : PrimeSpectrum A)
    (M : CochainComplex (ModuleCat.{u} A) ℤ) :
    letI : Algebra (Localization.AtPrime (Ideal.under R q.asIdeal))
        (Localization.AtPrime q.asIdeal) :=
      Localization.AtPrime.algebraOfLiesOver (Ideal.under R q.asIdeal) q.asIdeal
    relativeStalkComplex (specMap R A) (DCAG.AffineTilde.tildeComplex M) q ≅
      (CochainComplex.restrictScalars (baseStalkRingEquiv R A q).toRingHom).obj
        ((CochainComplex.restrictScalars
            (algebraMap (Localization.AtPrime (Ideal.under R q.asIdeal))
              (Localization.AtPrime q.asIdeal))).obj
          ((CochainComplex.extendScalars
            (algebraMap A (Localization.AtPrime q.asIdeal))).obj M)) :=
  letI : Algebra (Localization.AtPrime (Ideal.under R q.asIdeal))
      (Localization.AtPrime q.asIdeal) :=
    Localization.AtPrime.algebraOfLiesOver (Ideal.under R q.asIdeal) q.asIdeal
  letI : (DCAG.ModuleSkyscraper.modulesStalkFunctor (Spec (CommRingCat.of A)) q).Additive :=
    AlgebraicGeometry.modulesStalkFunctor_additive (X := Spec (CommRingCat.of A)) q
  (NatIso.mapHomologicalComplex (relativeStalkTildeFunctorIso R A q)
    (ComplexShape.up ℤ)).app M

/-! ### Tor amplitude over the base of an associated sheaf -/

/-- The relative stalk complex at `q` of the complex associated with `M` has Tor amplitude in
`[a, b]` if and only if `M_q` has over `R_{q ∩ R}`. -/
theorem hasTorAmplitudeCanonicalLift_relativeStalkComplex_tilde_iff (q : PrimeSpectrum A)
    (M : CochainComplex (ModuleCat.{u} A) ℤ) (a b : ℤ) :
    HasTorAmplitudeCanonicalLift.{u, u, u}
        (DerivedCategory.Q.obj
          (relativeStalkComplex (specMap R A) (DCAG.AffineTilde.tildeComplex M) q)) a b ↔
      HasTorAmplitudeAt R M q.asIdeal a b := by
  let : Algebra (Localization.AtPrime (Ideal.under R q.asIdeal))
      (Localization.AtPrime q.asIdeal) :=
    Localization.AtPrime.algebraOfLiesOver (Ideal.under R q.asIdeal) q.asIdeal
  refine Iff.trans ⟨hasTorAmplitudeCanonical_of_moduleLift _ a b,
    hasTorAmplitudeCanonical_moduleLift _ a b⟩ ?_
  refine Iff.trans ⟨hasTorAmplitudeCanonical_of_iso
      (DerivedCategory.Q.mapIso (relativeStalkComplexTildeIso R A q M)) a b,
    hasTorAmplitudeCanonical_of_iso
      (DerivedCategory.Q.mapIso (relativeStalkComplexTildeIso R A q M).symm) a b⟩ ?_
  exact (hasTorAmplitudeCanonical_restrictScalars_ringEquiv_iff
    (baseStalkRingEquiv R A q) _ a b).trans (hasTorAmplitudeCanonical_Q_obj_iff _ a b)

/-- The complex associated with `M` has Tor amplitude in `[a, b]` relative to `Spec R` if and only
if `M_q` has over `R_{q ∩ R}`, for every prime `q` of `A`. -/
theorem hasTorAmplitudeOver_tildeComplex_iff_forall_isPrime
    (M : CochainComplex (ModuleCat.{u} A) ℤ) (a b : ℤ) :
    HasTorAmplitudeOver (specMap R A)
        (DerivedCategory.Q.obj (DCAG.AffineTilde.tildeComplex M)) a b ↔
      ∀ (q : Ideal A) [q.IsPrime], HasTorAmplitudeAt R M q a b := by
  constructor
  · intro ⟨K, ⟨eK⟩, hK⟩ q hq
    exact (hasTorAmplitudeCanonicalLift_relativeStalkComplex_tilde_iff R A ⟨q, hq⟩ M a b).1
      (relativeStalkAmplitude_of_derivedIso (specMap R A) a b eK hK ⟨q, hq⟩)
  · exact fun h ↦ ⟨DCAG.AffineTilde.tildeComplex M, ⟨Iso.refl _⟩, fun x ↦
      (hasTorAmplitudeCanonicalLift_relativeStalkComplex_tilde_iff R A x M a b).2
        (@h (x : PrimeSpectrum A).asIdeal (x : PrimeSpectrum A).isPrime)⟩

/-- The complex associated with `M` has Tor amplitude in `[a, b]` relative to `Spec R` if and only
if `M` has as a complex of `R`-modules. -/
theorem hasTorAmplitudeOver_tildeComplex_iff (M : CochainComplex (ModuleCat.{u} A) ℤ) (a b : ℤ) :
    HasTorAmplitudeOver (specMap R A)
        (DerivedCategory.Q.obj (DCAG.AffineTilde.tildeComplex M)) a b ↔
      HasTorAmplitudeCanonical R (DerivedCategory.Q.obj
        (((ModuleCat.restrictScalars (algebraMap R A)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj M)) a b :=
  (hasTorAmplitudeOver_tildeComplex_iff_forall_isPrime R A M a b).trans
    (hasTorAmplitudeCanonical_restrictScalars_iff_forall_isPrime R A M a b).symm

/-! ### Finite Tor dimension -/

/-- Finite Tor dimension does not depend on the derived tensor product by which it is defined. -/
theorem hasFiniteTorDimension_iff_hasFiniteTorDimensionCanonical {S : Type u} [CommRing S]
    {derivedTensor : DerivedCategory (ModuleCat.{u} S) ⥤
      DerivedCategory (ModuleCat.{u} S) ⥤ DerivedCategory (ModuleCat.{u} S)}
    (comparison : ∀ N : ModuleCat.{u} S,
      DerivedCategory.Q ⋙ derivedTensor.flip.obj
          ((DerivedCategory.singleFunctor (ModuleCat.{u} S) 0).obj N) ⟶
        (tensorModuleRight N).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    (isLeftDerived : ∀ N : ModuleCat.{u} S,
      (derivedTensor.flip.obj
        ((DerivedCategory.singleFunctor (ModuleCat.{u} S) 0).obj N)).IsLeftDerivedFunctor
          (comparison N)
          (HomologicalComplex.quasiIso (ModuleCat.{u} S) (ComplexShape.up ℤ)))
    (K : DerivedCategory (ModuleCat.{u} S)) :
    HasFiniteTorDimension derivedTensor comparison isLeftDerived K ↔
      HasFiniteTorDimensionCanonical S K :=
  (exists_congr fun a ↦ exists_congr fun b ↦
      (hasTorAmplitude_iff_hasFlatRepresentative comparison isLeftDerived K a b).trans
        (hasTorAmplitudeCanonical_iff_hasFlatRepresentative S K a b).symm).trans
    (hasFiniteTorDimensionCanonical_iff_exists_hasTorAmplitudeCanonical S K).symm

end AlgebraicGeometry.AffineRelativeTorAmplitude

end
