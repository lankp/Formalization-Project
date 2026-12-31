/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/CohenMacaulayLocus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.AtPrime
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.BaseChange
public import Preliminaries.CohomologyOfSheaves.BaseChange.TorIndependence.DerivedStalk
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.CoherentCohomology
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingComplexScheme
public import SchemeTheory.CohomologyOfSchemes.FiniteDirectImageCoherent.Basic
public import SchemeTheory.Schemes.Points.ModuleStalkSpecialization
public import SchemeTheory.MoreOnMorphisms.LocalRing
public import SchemeTheory.PropertiesOfSchemes.CohenMacaulayCharacterization
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.CohenMacaulayRings
import Preliminaries.CohomologyOfSheaves.TorAmplitudeStalkwise
import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.NormalizedShift
import all DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocallyShiftedSingle

/-!
# Cohen–Macaulay schemes with a dualizing complex

Let `X` be a locally Noetherian scheme carrying a dualizing complex `ω_X^•`
(`DCAG.Duality.IsDualizingComplex`, [Stacks, Tag 0A87]). This file proves [Stacks, Tag 0AWT]:
the local ring at `x` is Cohen–Macaulay exactly when the derived stalk `ω_{X,x}^•` has a single
nonzero cohomology module; `X` is Cohen–Macaulay exactly when `ω_X^•` locally has a single
nonzero cohomology sheaf; the Cohen–Macaulay locus is open and is a Cohen–Macaulay scheme; and
on a connected Cohen–Macaulay `X` the complex is a single coherent module in a single degree,
`ω_X^• = ω_X[-n]`.

## Main results

* `DCAG.Duality.isCohenMacaulayLocalRing_iff_concentrated` — the ring-level engine:
  [Stacks, Tag 0AWS] with the normalization hypothesis removed. A Noetherian local ring with a
  dualizing complex is Cohen–Macaulay exactly when that complex is concentrated in one degree.
* `DCAG.Duality.isCohenMacaulayLocalRing_localization_iff` — the same at a localization of a
  Noetherian ring with a dualizing complex, phrased on the localizations of the cohomology
  modules.
* `DCAG.Duality.isCohenMacaulayLocalRing_stalk_iff_stalkwise` and
  `DCAG.Duality.isCohenMacaulayLocalRing_stalk_iff_concentrated` — **[Stacks, Tag 0AWT],
  clause (2)**, on the stalks of the cohomology sheaves and on the derived stalk respectively.

## Implementation notes

*Clause (2) and the derived stalk.* The stalk functor on `D(𝒪_X)` is
`AlgebraicGeometry.derivedStalkFunctor`, the stalk functor
`DCAG.ModuleSkyscraper.modulesStalkFunctor` read on derived categories; it was already
available, with free model binders for both derived categories. Vanishing of the degree `i`
cohomology of the derived stalk is vanishing of the stalk of the degree `i` cohomology sheaf, by
`Dualizing.mapDerivedCategoryHomologyIso`, so clause (2) is proved in the latter form and
restated in the former. The affine translation table
`DCAG.Duality.exists_model_stalk_translation` is the proof of
`DCAG.Duality.isFiniteTildeOn_homology_of_hasDualizingModelOn` with the dualizing model kept
fixed across all degrees — necessary, because that lemma's existential loses the identity of the
model, while the criterion needs one model serving every degree. From there the stalk of the
cohomology sheaf is the localization of its sections
(`DCAG.ModuleStalkSpecialization.isLocalizedModule_germₗ` through
`DCAG.AlgebraicGeometry.FiniteDirectImageCoherent.specModuleIsoSections`), and
`Dualizing.localizedHomologyAtPrimeIsoGeneric` identifies that with the cohomology of the derived
localization of the model, which is a dualizing complex by [Stacks, Tag 0A7G].

*What the final assertion does not include.* The source also asserts that `ω_X = H^n(ω_X^•)` is a
Cohen–Macaulay module in the sense of [Stacks, Tag 0343], i.e. that `ω_{X,x}` is a Cohen–Macaulay
`𝒪_{X,x}`-module for every `x`. That clause is **absent** from
`DCAG.Duality.exists_coherent_iso_single_of_connected`, whose conclusion is coherence of `ω_X`
and the isomorphism `ω_X^• ≅ ω_X[-n]`. It is **no longer missing from the development**: it is
`DCAG.Duality.sheafIsCohenMacaulay_homology_of_concentrated` of
`StacksFrontier/AlgebraicGeometry/Duality/CohenMacaulayDualizingModule.lean`, and the final
assertion with that clause included is
`DCAG.Duality.exists_coherent_cohenMacaulay_iso_single_of_connected` there. The note below
describing the identification it needs as the real content of the clause and as not done is
corrected at its last bullet.

*The predicate the clause needs does exist.* It is
`AlgebraicGeometry.SheafIsCohenMacaulay` in
`library/SchemeTheory/CohomologyOfSchemes/Coherent/Depth.lean`, which carries the attribute
`@[stacks 0343]`: a sheaf of modules is Cohen–Macaulay when it satisfies Serre's condition
`(S_k)` of [Stacks, Tag 0341] for every `k`, read stalkwise as
`min k (dim Supp(ℱ_x)) ≤ depth_{𝒪_{X,x}}(ℱ_x)` at every `x`. It is stated for a
`SheafOfModules (structureSheafRing X.toRingedSpace)`,
which is `X.Modules` by `rfl`, so it applies to `H^n(ω_X^•)` with no retyping. An earlier
revision of this note said the development had no such predicate; that was wrong.

*What is actually missing is the transport.* `Dualizing.dualizingModule_isMaximalCohenMacaulay`
(the corresponding clause of [Stacks, Tag 0AWS]) concludes
`Module.IsMaximalCohenMacaulay A (dualizingModule K)` over a *local ring* `A` carrying a
*normalized* dualizing complex, and it has to be read at `𝒪_{X,x}` and `ω_{X,x}`. Two steps
separate those:

* **The semilinear transport, which is now done.** `𝒪_{X,x}` is only isomorphic to
  `Γ(X, U)_𝔭` (`AlgebraicGeometry.IsAffineOpen.isLocalization_stalk`), and `ω_{X,x}` is only
  semilinearly isomorphic to `Γ(U, ω_X)_𝔭`
  (`DCAG.ModuleStalkSpecialization.isLocalizedModule_germₗ`, with the scalar tower
  `DCAG.ModuleStalkSpecialization.isScalarTower_sectionsStalk`). The transport of maximal
  Cohen–Macaulayness across exactly that data is
  `Module.isMaximalCohenMacaulay_of_semilinearEquiv` in
  `library/Preliminaries/CommutativeAlgebra/Depth/SemilinearEquivCohenMacaulay.lean`, and
  `Module.min_supportDim_le_depth_of_isMaximalCohenMacaulay` there turns its conclusion into the
  `(S_k)` inequality `AlgebraicGeometry.SheafHasPropertySk` asks for, for every `k`, so no
  transport of `Module.supportDim` is needed. The two isomorphisms that those
  `IsLocalization`/`IsLocalizedModule` facts determine, and the semilinearity relating them, are
  now written down in
  `StacksFrontier/AlgebraicGeometry/Scheme/Points/StalkSemilinearLocalization.lean`:
  `DCAG.ModuleStalkSpecialization.stalkRingEquiv`,
  `DCAG.ModuleStalkSpecialization.stalkLinearEquiv` and
  `DCAG.ModuleStalkSpecialization.stalkLinearEquiv_smul` — the last for the action of the whole
  local ring, which is what the transport consumes and which `Γ(X, U)`-linearity does not give.
  `DCAG.ModuleStalkSpecialization.isMaximalCohenMacaulay_stalk` and
  `DCAG.ModuleStalkSpecialization.min_supportDim_le_depth_stalk` are the two transports
  themselves, the second stated exactly in the shape `AlgebraicGeometry.SheafHasPropertySk` asks
  for at a point. So this half of the clause is no longer owed: what is owed is the *hypothesis*
  of those two, namely maximal Cohen–Macaulayness over `Γ(X, U)_𝔭` of the localized sections of
  `ω_X`, which is the next item.
* **The identification of `ω_{X,x}` with a dualizing module, which is now done.**
  `Dualizing.dualizingModule K` is `H^{-dim A}(K)` for a *normalized* `K`, while the degree `n`
  here comes from `DCAG.Duality.exists_coherent_iso_single_of_connected` and is the same at
  every point of a connected `X`. It is
  `Dualizing.isMaximalCohenMacaulay_homology_of_concentrated` of
  `library/DerivedCategoriesInGeometry/Scheme/DualizingComplexes/ConcentratedDualizingModule.lean`,
  which states the final
  clause of [Stacks, Tag 0AWS] for a dualizing complex concentrated in an *arbitrary* degree: the
  normalizing shift of
  `library/DerivedCategoriesInGeometry/Scheme/DualizingComplexes/NormalizedShift.lean` moves the
  single
  nonvanishing degree without creating a second one, and a dualizing complex over a Noetherian
  local ring is nonzero, so the shift between `n` and `-dim A` is determined rather than assumed.
  Read at the derived localization of the affine model
  (`DCAG.Duality.exists_specModule_homology_iso`,
  `Dualizing.localizedHomologyAtPrimeIsoGeneric`) it supplies exactly the hypothesis the previous
  bullet is waiting for; the two are joined in
  `StacksFrontier/AlgebraicGeometry/Duality/CohenMacaulayDualizingModule.lean`.

*Clause (1) is read stalkwise.* "`ω_X^•` locally has a unique nonzero cohomology sheaf" is
rendered as: every point has an open neighbourhood on which all cohomology sheaves but one have
vanishing stalks. That is equivalent to the vanishing of the restricted sheaves by
[Stacks, Tag 01AG]
(`AlgebraicGeometry.SheafOfModules.isZero_iff_forall_isZero_stalkFunctor_obj`), which is what the
proof of the final assertion uses to pass from vanishing stalks everywhere to a vanishing
cohomology sheaf; the stalk of a *restriction* to an open subscheme is not identified with the
stalk of the sheaf anywhere in this development, which is why the neighbourhood form is stated
stalkwise rather than as `IsZero ((H^i K).restrict V.ι)`.

The source deduces openness from clause (2), the stalkwise criterion, by shrinking an affine
neighbourhood until a single cohomology sheaf survives. The route taken here is shorter and
needs none of clause (2): a dualizing complex on `X` restricts, at every affine open `U`, to the
associated sheaf of a dualizing complex over `Γ(X, U)` — that is the *definition* of
`DCAG.Duality.IsDualizingComplex` — so `Γ(X, U)` is a Noetherian ring *admitting* a dualizing
complex, which is all the hypothesis of [Stacks, Tag 0EHS] asks for. Only the existence of the
model is used; the isomorphism it comes with is discarded. Openness is therefore a purely
ring-theoretic fact transported along the homeomorphism `U ≅ Spec Γ(X, U)`, and the identification
of the stalk at a point of `U` with the localization at the corresponding prime is
`AlgebraicGeometry.IsAffineOpen.isLocalization_stalk`. Since
`AlgebraicGeometry.IsAffineOpen.primeIdealOf` is by definition the value of
`AlgebraicGeometry.IsAffineOpen.isoSpec` at the point, the comparison map whose continuity is
used is the one the prime is produced by.

[Stacks, Tag 0EHS] states openness *inside the support* of the module, on the subtype of primes
in the support. For the module `A` the support is all of `Spec A`, hence open, so the image of
that relatively open set under `Subtype.val` is open in `Spec A`; this is the only reason the
support appears below. The locus of [Stacks, Tag 0EHS] is phrased with
`Module.IsCohenMacaulayAtMaximalIdeal (A_p) (LocalizedModule.AtPrime p A)`, which is compared with
`IsCohenMacaulayLocalRing (A_p)` by the `A_p`-linear equivalence
`LocalizedModule.AtPrime p A ≃ₗ A_p` — localizing a ring as a module over itself gives the
localized ring.

One helper below is a duplicate of a declaration that is `private` in the module that proves
it, reproduced here because a `private` declaration cannot be used from another module:

* `DCAG.Duality.support_self_eq_univ` is the `show` step inside the private lemma
  `moduleSupportDim_self_eq_ringKrullDim` of `library/Preliminaries/MoreOnAlgebra/Reflexive.lean`.

The equivalence `localizedRingEquiv` is public, in
`StacksFrontier/Algebra/Module/LocalizedRingEquiv.lean`, and is used from there.

Nothing in those modules is edited.

The derived category of `X.Modules` is an instance *argument*, matching
`DCAG.Duality.IsDualizingComplex`, so the results read at whatever model the caller works in.
The two derived categories that `DCAG.Duality.HasDualizingModelOn` chooses internally at
`HasDerivedCategory.standard` must be reintroduced by any proof that destructs it, which is what
the two instance-introducing `let`s in `exists_isDualizingComplex_sections` do.

## References

* [Stacks Project, Tag 01AG](https://stacks.math.columbia.edu/tag/01AG)
* [Stacks Project, Tag 0343](https://stacks.math.columbia.edu/tag/0343)
* [Stacks Project, Tag 0A7G](https://stacks.math.columbia.edu/tag/0A7G)
* [Stacks Project, Tag 0A87](https://stacks.math.columbia.edu/tag/0A87)
* [Stacks Project, Tag 0AWR](https://stacks.math.columbia.edu/tag/0AWR)
* [Stacks Project, Tag 0AWS](https://stacks.math.columbia.edu/tag/0AWS)
* [Stacks Project, Tag 0AWT](https://stacks.math.columbia.edu/tag/0AWT)
* [Stacks Project, Tag 0EHS](https://stacks.math.columbia.edu/tag/0EHS)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u w

namespace DCAG.Duality

section RingLevel

attribute [local instance] HasDerivedCategory.standard

/-- Shifting a complex shifts its cohomology: `H^i(K⟦m⟧) = H^{m+i}(K)`. This is the shift
sequence of `DerivedCategory.homologyFunctor`, whose degree-`i` member is the `i`-th shift of
the degree-zero one by `DerivedCategory.homologyFunctor_shift`. -/
private def homologyShiftObjIso {A : Type u} [CommRing A]
    (K : DerivedCategory (ModuleCat.{u} A)) (m i j : ℤ) (h : m + i = j) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj (K⟦m⟧) ≅
      (DerivedCategory.homologyFunctor (ModuleCat.{u} A) j).obj K :=
  ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).shiftIso m i j h).app K

/-- Being concentrated in one cohomological degree is invariant under shifting. -/
private lemma concentrated_shift_iff {A : Type u} [CommRing A]
    (K : DerivedCategory (ModuleCat.{u} A)) (m : ℤ) :
    Dualizing.IsCohomologicallyConcentratedInOneDegree (K⟦m⟧) ↔
      Dualizing.IsCohomologicallyConcentratedInOneDegree K := by
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨m + n, fun i hi =>
      (hn (i - m) (by omega)).of_iso (homologyShiftObjIso K m (i - m) i (by omega)).symm⟩
  · rintro ⟨n, hn⟩
    exact ⟨n - m, fun i hi =>
      (hn (m + i) (by omega)).of_iso (homologyShiftObjIso K m i (m + i) rfl)⟩

/-- **A Noetherian local ring with a dualizing complex is Cohen–Macaulay exactly when the
complex is concentrated in one cohomological degree.** This is [Stacks, Tag 0AWS] with the
normalization hypothesis removed: some shift of `K` is normalized
(`Dualizing.exists_isNormalizedDualizingComplex_shift`) and concentration in one degree is
shift-invariant. -/
public theorem isCohenMacaulayLocalRing_iff_concentrated {A : Type u} [CommRing A]
    [IsNoetherianRing A] [IsLocalRing A] (K : DerivedCategory (ModuleCat.{u} A))
    (hK : Dualizing.IsDualizingComplex K) :
    IsCohenMacaulayLocalRing A ↔ Dualizing.IsCohomologicallyConcentratedInOneDegree K := by
  obtain ⟨m, hm⟩ := Dualizing.exists_isNormalizedDualizingComplex_shift.{u, 0} K hK
  exact ((Dualizing.isCohenMacaulay_tfae_dualizingComplex (K⟦-m⟧) hm).out 1 2).trans
    (concentrated_shift_iff K (-m))

/-- Restriction of scalars does not change the carrier, so it does not change vanishing. -/
private lemma isZero_restrictScalars_iff {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (M : ModuleCat.{u} S) :
    Limits.IsZero ((ModuleCat.restrictScalars f).obj M) ↔ Limits.IsZero M := by
  simp only [ModuleCat.isZero_iff_subsingleton]
  exact Iff.rfl

/-- The cohomology of the derived localization at `p` vanishes exactly when the localization at
`p` of the cohomology does. This is `Dualizing.localizedHomologyAtPrimeIsoGeneric`, read through
`ModuleCat.isZero_iff_subsingleton`. -/
private lemma isZero_localizedHomology_iff {A : Type u} [CommRing A]
    (p : Ideal A) [p.IsPrime] (K : DerivedCategory (ModuleCat.{u} A)) (i : ℤ) :
    Limits.IsZero
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} (Localization.AtPrime p)) i).obj
          ((DCAG.PseudoCoherence.derivedExtensionScalars
            (algebraMap A (Localization.AtPrime p))).obj K)) ↔
      Subsingleton (LocalizedModule p.primeCompl
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj K)) := by
  rw [← isZero_restrictScalars_iff (algebraMap A (Localization.AtPrime p)),
    ← (Dualizing.localizedHomologyAtPrimeIsoGeneric p K i).isZero_iff,
    ModuleCat.isZero_iff_subsingleton]

/-- **A localization of a Noetherian ring with a dualizing complex is Cohen–Macaulay exactly when
the cohomology of the complex localizes to zero in all but one degree.** This is
`DCAG.Duality.isCohenMacaulayLocalRing_iff_concentrated` applied to the derived localization of
the complex, which is dualizing by [Stacks, Tag 0A7G]. -/
public theorem isCohenMacaulayLocalRing_localization_iff {A : Type u} [CommRing A]
    [IsNoetherianRing A] (ω : DerivedCategory (ModuleCat.{u} A))
    (hω : Dualizing.IsDualizingComplex ω) (p : Ideal A) [p.IsPrime] :
    IsCohenMacaulayLocalRing (Localization.AtPrime p) ↔
      ∃ n : ℤ, ∀ i : ℤ, i ≠ n → Subsingleton (LocalizedModule p.primeCompl
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj ω)) := by
  let : IsNoetherianRing (Localization.AtPrime p) :=
    IsLocalization.isNoetherianRing p.primeCompl _ inferInstance
  have hL : Dualizing.IsDualizingComplex
      ((DCAG.PseudoCoherence.derivedExtensionScalars
        (algebraMap A (Localization.AtPrime p))).obj ω) :=
    Dualizing.isDualizingComplex_localization p.primeCompl ω hω
  rw [isCohenMacaulayLocalRing_iff_concentrated _ hL]
  exact exists_congr fun n => forall_congr' fun i => imp_congr_right fun _ =>
    isZero_localizedHomology_iff p ω i

end RingLevel

/-- Cohen–Macaulayness of the stalk at a point of an affine open is Cohen–Macaulayness of the
localization at the prime the point defines. -/
private lemma isCohenMacaulayLocalRing_stalk_iff_localization {X : Scheme.{u}}
    [IsLocallyNoetherian X] {U : X.Opens} (hU : IsAffineOpen U) {x : X} (hx : x ∈ U) :
    letI : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
    IsCohenMacaulayLocalRing (X.presheaf.stalk x) ↔
      IsCohenMacaulayLocalRing (Localization.AtPrime (hU.primeIdealOf ⟨x, hx⟩).asIdeal) := by
  let : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  let : Algebra Γ(X, U) (X.presheaf.stalk x) := X.presheaf.algebra_section_stalk ⟨x, hx⟩
  let : (hU.primeIdealOf ⟨x, hx⟩).asIdeal.IsPrime := (hU.primeIdealOf ⟨x, hx⟩).isPrime
  let : IsLocalization.AtPrime (X.presheaf.stalk x) (hU.primeIdealOf ⟨x, hx⟩).asIdeal :=
    hU.isLocalization_stalk ⟨x, hx⟩
  exact _root_.isCohenMacaulayLocalRing_iff_of_ringEquiv
    (IsLocalization.algEquiv (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
      (X.presheaf.stalk x)
      (Localization.AtPrime (hU.primeIdealOf ⟨x, hx⟩).asIdeal)).toRingEquiv

section StalkwiseCriterion

open DCAG.AlgebraicGeometry.CoherentTFAE DCAG.AlgebraicGeometry.FiniteDirectImageCoherent

/-- From an identification of `F|_U` with the pullback of `N^~` along `U ≅ Spec Γ(X, U)`, the
module `DCAG.AlgebraicGeometry.CoherentTFAE.specModule` of sections of `F` over the affine
open `U` is `N`. -/
private noncomputable def specModuleIsoOfTildeIso {X : Scheme.{u}} (F : X.Modules)
    {U : X.Opens} (hU : IsAffineOpen U) (N : ModuleCat.{u} Γ(X, U))
    (e : F.restrict U.ι ≅ (Scheme.Modules.pullback hU.isoSpec.hom).obj (tilde N)) :
    specModule F hU ≅ N :=
  (Scheme.Modules.restrictFunctor hU.isoSpec.inv ⋙ moduleSpecΓFunctor).mapIso e ≪≫
    moduleSpecΓFunctor.mapIso
      ((Scheme.Modules.restrictFunctor hU.isoSpec.inv).mapIso
        ((Scheme.Modules.restrictFunctorIsoPullback hU.isoSpec.hom).app (tilde N)).symm) ≪≫
    moduleSpecΓFunctor.mapIso (restrictIsoSelf hU.isoSpec.symm (tilde N)) ≪≫
    (tilde.toTildeΓNatIso.app N).symm

/-- **A dualizing model at an affine open computes the sections of every cohomology sheaf.**
This is the proof of `DCAG.Duality.isFiniteTildeOn_homology_of_hasDualizingModelOn` with the
model `ω` kept fixed across all degrees, which is what the stalkwise criterion needs. -/
private lemma exists_specModule_homology_iso {X : Scheme.{u}} [IsLocallyNoetherian X]
    [HasDerivedCategory.{w} X.Modules] {K : DerivedCategory X.Modules}
    {U : X.Opens} (hU : IsAffineOpen U) (h : HasDualizingModelOn K U hU) :
    letI : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
    letI := HasDerivedCategory.standard (ModuleCat.{u} Γ(X, U))
    ∃ ω : DerivedCategory (ModuleCat.{u} Γ(X, U)), Dualizing.IsDualizingComplex ω ∧
      ∀ i : ℤ, Nonempty (specModule ((DerivedCategory.homologyFunctor X.Modules i).obj K) hU ≅
        (DerivedCategory.homologyFunctor (ModuleCat.{u} Γ(X, U)) i).obj ω) := by
  let : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  let := HasDerivedCategory.standard U.toScheme.Modules
  let := HasDerivedCategory.standard (ModuleCat.{u} Γ(X, U))
  obtain ⟨ω, hω, ⟨e⟩⟩ := h
  refine ⟨ω, hω, fun i => ⟨specModuleIsoOfTildeIso _ hU _ ?_⟩⟩
  exact ((Dualizing.mapDerivedCategoryHomologyIso
      (Scheme.Modules.restrictFunctor U.ι) i).app K).symm ≪≫
    (DerivedCategory.homologyFunctor _ i).mapIso e ≪≫
    (Dualizing.mapDerivedCategoryHomologyIso
      (tilde.functor Γ(X, U) ⋙ Scheme.Modules.restrictFunctor hU.isoSpec.hom) i).app ω ≪≫
    (Scheme.Modules.restrictFunctorIsoPullback hU.isoSpec.hom).app _

/-- Localization at a submonoid turns a linear equivalence into an equivalence, so it does not
change subsingleton-ness. -/
private lemma subsingleton_localizedModule_congr {R : Type*} [CommRing R] (S : Submonoid R)
    {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) :
    Subsingleton (LocalizedModule S M) ↔ Subsingleton (LocalizedModule S N) :=
  Equiv.subsingleton_congr (IsLocalizedModule.iso S
    ((LocalizedModule.mkLinearMap S N).comp (e : M →ₗ[R] N))).toEquiv

/-- **The stalk of a quasi-coherent module at a point of an affine open is the localization of
its module of sections.** This is `DCAG.ModuleStalkSpecialization.isLocalizedModule_germₗ`
transported along `DCAG.AlgebraicGeometry.FiniteDirectImageCoherent.specModuleIsoSections`,
read only through subsingleton-ness. -/
private lemma subsingleton_stalk_iff_subsingleton_localizedSpecModule {X : Scheme.{u}}
    (F : X.Modules) [F.IsQuasicoherent] {U : X.Opens} (hU : IsAffineOpen U) {x : X}
    (hx : x ∈ U) :
    Subsingleton (F.presheaf.stalk x) ↔
      Subsingleton (LocalizedModule (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
        (specModule F hU)) := by
  let := DCAG.ModuleStalkSpecialization.sectionsStalkModule F hx
  have : IsLocalizedModule (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
      (DCAG.ModuleStalkSpecialization.germₗ F hx) :=
    DCAG.ModuleStalkSpecialization.isLocalizedModule_germₗ F hU hx
  exact (Equiv.subsingleton_congr (IsLocalizedModule.iso
    (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
    ((DCAG.ModuleStalkSpecialization.germₗ F hx).comp
      (specModuleIsoSections F ⟨U, hU⟩).toLinearEquiv.toLinearMap)).toEquiv).symm

/-- **The affine translation table.** At an affine open `U` of a locally Noetherian scheme
carrying a dualizing complex there is a dualizing complex `ω` over `Γ(X, U)` such that, at every
point `y` of `U` and in every degree `i`, the stalk at `y` of the `i`-th cohomology sheaf of `K`
vanishes exactly when `H^i(ω)` localizes to zero at the prime of `y`. -/
private lemma exists_model_stalk_translation {X : Scheme.{u}} [IsLocallyNoetherian X]
    [HasDerivedCategory.{w} X.Modules] {K : DerivedCategory X.Modules}
    (hK : IsDualizingComplex K) {U : X.Opens} (hU : IsAffineOpen U) :
    letI : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
    letI := HasDerivedCategory.standard (ModuleCat.{u} Γ(X, U))
    ∃ ω : DerivedCategory (ModuleCat.{u} Γ(X, U)), Dualizing.IsDualizingComplex ω ∧
      ∀ (i : ℤ) (y : X) (hy : y ∈ U),
        (Subsingleton (((DerivedCategory.homologyFunctor X.Modules i).obj K).presheaf.stalk y) ↔
          Subsingleton (LocalizedModule (hU.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl
            ((DerivedCategory.homologyFunctor (ModuleCat.{u} Γ(X, U)) i).obj ω))) := by
  let : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  let := HasDerivedCategory.standard (ModuleCat.{u} Γ(X, U))
  obtain ⟨ω, hω, hiso⟩ := exists_specModule_homology_iso hU (hK U hU)
  refine ⟨ω, hω, fun i y hy => ?_⟩
  have : _root_.SheafOfModules.IsCoherent ((DerivedCategory.homologyFunctor X.Modules i).obj K) :=
    isCoherent_homology_of_isDualizingComplex hK i
  have : ((DerivedCategory.homologyFunctor X.Modules i).obj K).IsQuasicoherent :=
    (isQuasicoherent_isFiniteType_of_isCoherent _).1
  exact (subsingleton_stalk_iff_subsingleton_localizedSpecModule _ hU hy).trans
    (subsingleton_localizedModule_congr _ (hiso i).some.toLinearEquiv)

/-- **Stacks Project, Tag 0AWT, clause (2), on the cohomology sheaves.** The local ring at `x` is
Cohen–Macaulay exactly when all but one of the cohomology sheaves of `K` have vanishing stalk at
`x`. -/
public theorem isCohenMacaulayLocalRing_stalk_iff_stalkwise {X : Scheme.{u}}
    [IsLocallyNoetherian X] [HasDerivedCategory.{w} X.Modules]
    (K : DerivedCategory X.Modules) (hK : IsDualizingComplex K) (x : X) :
    IsCohenMacaulayLocalRing (X.presheaf.stalk x) ↔
      ∃ n : ℤ, ∀ i : ℤ, i ≠ n →
        Subsingleton (((DerivedCategory.homologyFunctor X.Modules i).obj K).presheaf.stalk x) := by
  obtain ⟨-, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  let := HasDerivedCategory.standard (ModuleCat.{u} Γ(X, U))
  obtain ⟨ω, hω, htr⟩ := exists_model_stalk_translation hK hU
  let : (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.IsPrime := (hU.primeIdealOf ⟨x, hxU⟩).isPrime
  rw [isCohenMacaulayLocalRing_stalk_iff_localization hU hxU,
    isCohenMacaulayLocalRing_localization_iff ω hω (hU.primeIdealOf ⟨x, hxU⟩).asIdeal]
  exact exists_congr fun n => forall_congr' fun i => imp_congr_right fun _ =>
    (htr i x hxU).symm

end StalkwiseCriterion

end DCAG.Duality

end
