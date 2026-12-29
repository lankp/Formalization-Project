/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/RightAdjointLemmas/ExactSupportQuasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Bridge.SchemeBridge
public import SchemeTheory.MorphismsOfSchemes.ClosedPushforward.Quasicoherent
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedEquivalenceStandard
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineSheafPseudoCoherentHomQuasicoherent
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.SchemeSheafPseudoCoherentHomQuasicoherent
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointLemmas.ExactSupportDerivedInternalHomBifunctor
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.MoreMorphisms.PseudoCoherentMorphism.FiniteMorphism
public import SchemeTheory.MoreOnMorphisms.PseudoCoherentMorphism.Noetherian
public import Preliminaries.CohomologyOfSheaves.DerivedPushforwardRelative
public import Preliminaries.CohomologyOfSheaves.PushforwardClosedImmersion
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Schemes.Modules.TildeExactness
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Coherator.AffineDerivedPushforwardAcyclic
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.CohomologyOfSheaves.Perfect.SupportClosedSubset.AugmentationInvertedByDerivedFunctor
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.AcyclicResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.DeltaFunctor
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Preliminaries.DerivedCategories.DefinedAt
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Exactness
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Leray
public import Preliminaries.DerivedCategories.Localization.DerivingAdjoints
public import Preliminaries.Injectives.KInjective.FunctorialResolution
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerived.DirectSums
public import SchemeTheory.Schemes.QuasiCoherent.AffineTilde
public import SchemeTheory.Schemes.PseudoCoherentRelative.TildeExact
public import Preliminaries.MoreOnAlgebra.Dualizing.TrivialDuality
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import Preliminaries.CohomologyOnSites.UnboundedDerivedFunctor.LeftTExactness
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Locality

/-!
# Derived sheaf Hom with exact support on quasi-coherent complexes

Let `i : Z ⟶ X` be a pseudo-coherent closed immersion of schemes. This file proves the two
parts of [Stacks, Tag 0A78]:

1. the right derived functor `R ℰom(𝒪_Z, -) : D(𝒪_X) ⥤ D(𝒪_Z)` of sheaf Hom with exact
   support carries `D⁺_QCoh(𝒪_X)` into `D⁺_QCoh(𝒪_Z)`;
2. for `X = Spec A` and `Z = Spec B` the square

   `D⁺(A) ⥤ D⁺_QCoh(𝒪_X)`,  `D⁺(B) ⥤ D⁺_QCoh(𝒪_Z)`

   whose horizontal arrows are derived sheafification, whose left vertical arrow is
   `R Hom_A(B, -)` and whose right vertical arrow is `R ℰom(𝒪_Z, -)`, commutes.

By [Stacks, Tag 0684] every closed immersion into a locally Noetherian scheme is pseudo-coherent,
which is the parenthetical assertion of the tag; each part therefore comes with a locally
Noetherian variant.

## Part (1)

*Boundedness below* is left t-exactness of an unbounded right derived functor: a bounded-below
object has a bounded-below injective resolution, which is K-injective and therefore computes the
derived functor degreewise, and an additive functor sends zero objects to zero objects. No
hypothesis on `i` enters.

*Quasi-coherence* is checked after `i_*`, which is exact and whose essential image consists of
the modules annihilated by the kernel ideal of `i^♯` ([Stacks, Tag 08KS]); on quasi-coherent
modules that essential image is described by [Stacks, Tag 01QY], and together these say that an
`𝒪_Z`-module is quasi-coherent as soon as its pushforward is. After `i_*` the derived sheaf Hom
with exact support becomes the derived internal Hom out of `Ri_* 𝒪_Z` by [Stacks, Tag 0A77], and
`Ri_* 𝒪_Z` is a pseudo-coherent object of `D(𝒪_X)` precisely because `i` is pseudo-coherent
([Stacks, Tag 0AVX]). Part (1) of [Stacks, Tag 0A6H] then gives the quasi-coherence of the
cohomology sheaves of that derived internal Hom.

## Part (2)

The commutativity is realized by a comparison map, natural in the object of `D(A)`: the map

`(R Hom_A(B, L))^~ ⟶ R ℰom(𝒪_Z, L^~)`

adjoint under [Stacks, Tag 0A76] to the sheafified counit of [Stacks, Tag 0A70] read through
[Stacks, Tag 01I9] on derived categories. It is invertible at every bounded-below `L`. Both of
its sides then have quasi-coherent cohomology sheaves — the target by part (1) — so both are
derived sheafifications and the comparison is the sheafification of a map of `D(B)`; that map
induces, on morphisms out of any object, the composite of the adjunction bijection of
[Stacks, Tag 0A70], full faithfulness of derived sheafification, composition with an isomorphism
and the adjunction bijection of [Stacks, Tag 0A76], so it is an isomorphism by Yoneda.

## Main definitions

* `AlgebraicGeometry.Scheme.pushforwardDerivedStructureSheafIso` identifies `Ri_* 𝒪_Z` with the
  degree-zero complex on `i_* 𝒪_Z`.

## Main results

* `AlgebraicGeometry.Scheme.isQuasicoherent_of_pushforward`: an `𝒪_Z`-module whose pushforward
  along a closed immersion is quasi-coherent is quasi-coherent.
* `AlgebraicGeometry.Scheme.isPseudoCoherent_pushforward_derivedStructureSheaf`: for a
  pseudo-coherent closed immersion, `Ri_* 𝒪_Z` is pseudo-coherent.
* `isBoundedBelow_derivedSheafHomExactSupport_obj`, in the namespace
  `RingedSpaceModuleAdjunction.ClosedQuotientMorphismOfRingedSpaces`: derived sheaf Hom with
  exact support preserves cohomological boundedness below.
* `AlgebraicGeometry.Scheme.derivedSheafHomExactSupport_mem_derivedCategoryBPlus` is part (1) of
  [Stacks, Tag 0A78] and
  `AlgebraicGeometry.Scheme.derivedSheafHomExactSupport_mem_derivedCategoryBPlus_of_noetherian`
  its locally Noetherian case.

## Implementation notes

**Where part (1) of [Stacks, Tag 0A6H] comes from.** That the derived internal Hom out of a
pseudo-coherent object into an object of `D⁺_QCoh` has quasi-coherent cohomology is
`AlgebraicGeometry.derivedCategoryB_derivedSheafHom_of_isPseudoCoherent`, proved for an
arbitrary scheme. The affine statements below do not go through it: on `Spec R` the tag is
available for a sheafified second argument, as
`AlgebraicGeometry.derivedCategoryBPlus_affineDerivedSheafHom_of_isPseudoCoherent`.

**Where [Stacks, Tag 06Z0] comes from.** That derived sheafification is an equivalence
onto `D_QCoh` on an affine scheme is used at the standard model of the derived category, which is
the model this file selects, through
`AlgebraicGeometry.StandardModel.mapDerivedCategoryFullyFaithful` and
`AlgebraicGeometry.StandardModel.exists_iso_mapDerivedCategory` of
`Scheme/DerivedCategoriesOfSchemes/AffineDerivedEquivalenceStandard.lean`. Importing that
file brings `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall` into the closure, whose
`HasDerivedCategory` instances are *global*; the priority `10000` on the local attribute below is
what keeps them from being selected, so every statement in this file still reads at the standard
model and none of their types moved when the import was added.

**Membership in `D⁺_QCoh`** is `DerivedCategoryB.derivedCategoryBPlus` applied to the object
property `SheafOfModules.isQuasicoherent`: cohomological boundedness below together with
quasi-coherence of every cohomology sheaf. So "maps `D⁺_QCoh(𝒪_X)` into `D⁺_QCoh(𝒪_Z)`" is
expressed as a property of the object `R ℰom(𝒪_Z, K)` for `K` in `D⁺_QCoh(𝒪_X)`, not as a
lifted functor; and the commuting square of part (2) is expressed by a natural transformation
defined on all of `D(A)` together with its invertibility on the bounded-below objects, rather
than by a natural isomorphism of functors restricted to a subcategory.

**The adjunction of [Stacks, Tag 0A70] is chosen, not assumed.** The library proves it as
`Dualizing.restrictScalarsDerived_adj_derivedHom`, a `Nonempty`; the comparison map is built from
`Classical.choice` of it. Part (2) holds for whichever adjunction is chosen — the Yoneda argument
uses only that it is one — so nothing about the choice enters the statement.

**Three spellings of `𝒪_X`-modules** meet here: sheaf Hom with exact support is stated over
`structureSheafRing`, pseudo-coherence over
`DCAG.StrictlyPerfect.OXMod`, and sheafification and quasi-coherence over
`AlgebraicGeometry.Scheme.Modules`. They unfold to the same category, but their instances are
found by different paths, so a goal that mixes two of them is not type-correct at the
transparency at which `rewrite` builds its motive. Hence
`AlgebraicGeometry.RingedSpace.IsPseudoCoherent.of_iso` is applied with its source object given
explicitly; `affineDerivedPushforwardTildeIso` passes through the ascription `e` to move between
`AlgebraicGeometry.Scheme.Modules.pushforward`, in which [Stacks, Tag 01I9] is stated, and
`RingedSpaceModuleAdjunction.modulePushforward`, in which the exact-support adjunction is; and
the proofs about the comparison map are written as composites of `congrArg` rather than as
rewrites.

## References

* [Stacks Project, Tag 0A78](https://stacks.math.columbia.edu/tag/0A78)
* [Stacks Project, Tag 0A77](https://stacks.math.columbia.edu/tag/0A77)
* [Stacks Project, Tag 0A76](https://stacks.math.columbia.edu/tag/0A76)
* [Stacks Project, Tag 0A70](https://stacks.math.columbia.edu/tag/0A70)
* [Stacks Project, Tag 0A6H](https://stacks.math.columbia.edu/tag/0A6H)
* [Stacks Project, Tag 0AVX](https://stacks.math.columbia.edu/tag/0AVX)
* [Stacks Project, Tag 06Z0](https://stacks.math.columbia.edu/tag/06Z0)
* [Stacks Project, Tag 01I9](https://stacks.math.columbia.edu/tag/01I9)
* [Stacks Project, Tag 01QY](https://stacks.math.columbia.edu/tag/01QY)
* [Stacks Project, Tag 08KS](https://stacks.math.columbia.edu/tag/08KS)
* [Stacks Project, Tag 0684](https://stacks.math.columbia.edu/tag/0684)
-/
@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open RingedSpaceModuleAdjunction

attribute [local instance 10000] HasDerivedCategory.standard

universe u

namespace RingedSpaceModuleAdjunction.ClosedQuotientMorphismOfRingedSpaces

/-- **Boundedness below is preserved by `R ℰom(𝒪_Z, -)`.** For a closed quotient morphism of
ringed spaces, the right derived functor of sheaf Hom with exact support is left t-exact: it
carries an object with no cohomology below degree `n` to an object with no cohomology below
degree `n`, because a bounded-below injective resolution is K-injective and therefore computes
the derived functor degreewise, and an additive functor preserves zero objects. -/
theorem isBoundedBelow_derivedSheafHomExactSupport_obj
    (S : ClosedQuotientMorphismOfRingedSpaces.{u})
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing S.X)))
    (hK : DerivedCategoryB.IsBoundedBelow K) :
    DerivedCategoryB.IsBoundedBelow (S.derivedSheafHomExactSupport.obj K) := by
  obtain ⟨n, hn⟩ := hK
  have hGE : K.IsGE n := (DerivedCategory.isGE_iff K n).2 hn
  have h := DCAG.DerivedFunctor.isGE_totalRightDerived_obj S.sheafHomExactSupport K n
  exact ⟨n, (DerivedCategory.isGE_iff _ n).1 h⟩

end RingedSpaceModuleAdjunction.ClosedQuotientMorphismOfRingedSpaces

namespace AlgebraicGeometry

namespace Scheme

variable {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]

/-- **[Stacks, Tag 01QY] in the form a descent argument consumes.** An `𝒪_Z`-module whose
pushforward along a closed immersion `i : Z ⟶ X` is quasi-coherent is itself quasi-coherent.

Pushforward along a closed immersion is fully faithful, and by [Stacks, Tag 08KS] its essential
image consists of the `𝒪_X`-modules annihilated by the kernel ideal of `i^♯`. By
[Stacks, Tag 01QY] the pushforward of quasi-coherent modules has the same essential image inside
the quasi-coherent modules, so a quasi-coherent `i_* M` is the pushforward of a quasi-coherent
module, which full faithfulness identifies with `M`. -/
theorem isQuasicoherent_of_pushforward (M : Z.Modules)
    (hM : ((modulePushforward
      (DCAG.ClosedImmersion.closedQuotientOfClosedImmersion i).i).obj M).IsQuasicoherent) :
    M.IsQuasicoherent := by
  set S := DCAG.ClosedImmersion.closedQuotientOfClosedImmersion i with hS
  set F := modulePushforward S.i with hF
  have hAnn := (DCAG.ClosedImmersionPushforward.ClosedQuotient.modulePushforward_essImage_iff S
    (F.obj M)).1 ⟨M, ⟨Iso.refl _⟩⟩
  have hG : (DCAG.Modules.pushforwardQcoh i).essImage ⟨F.obj M, hM⟩ :=
    (DCAG.ClosedImmersion.pushforwardQcoh_essImage_iff i (F.obj M) hM).2 hAnn
  obtain ⟨N, ⟨e⟩⟩ := hG
  have e' : F.obj N.obj ≅ F.obj M :=
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι.mapIso e
  exact (SheafOfModules.isQuasicoherent Z.ringCatSheaf).prop_of_iso
    (F.preimageIso e') N.property

/-- Quasi-coherence of the cohomology sheaves of `R ℰom(𝒪_Z, K)` follows from that of an object
identified with `Ri_* R ℰom(𝒪_Z, K)`, since `i_*` is exact and `isQuasicoherent_of_pushforward`. -/
private theorem derivedCategoryBPlus_derivedSheafHomExactSupport_of_pushforward
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)))
    (hK : DerivedCategoryB.IsBoundedBelow K) {Y : DerivedCategory X.Modules}
    (e : (modulePushforward
        (DCAG.ClosedImmersion.closedQuotientOfClosedImmersion i).i).mapDerivedCategory.obj
        ((DCAG.ClosedImmersion.closedQuotientOfClosedImmersion i).derivedSheafHomExactSupport.obj
          K) ≅ Y)
    (hY : DerivedCategoryB.derivedCategoryB (SheafOfModules.isQuasicoherent X.ringCatSheaf) Y) :
    DerivedCategoryB.derivedCategoryBPlus
      (SheafOfModules.isQuasicoherent Z.ringCatSheaf)
      ((DCAG.ClosedImmersion.closedQuotientOfClosedImmersion
        i).derivedSheafHomExactSupport.obj K) := by
  set S := DCAG.ClosedImmersion.closedQuotientOfClosedImmersion i with hS
  refine ⟨S.isBoundedBelow_derivedSheafHomExactSupport_obj K hK, fun n => ?_⟩
  refine isQuasicoherent_of_pushforward i _ ?_
  exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    (((DerivedCategory.homologyFunctor _ n).mapIso e).symm ≪≫
      (DCAG.PseudoCoherence.mapDerivedCategoryCompHomologyFunctorIso
        (modulePushforward S.i) n).app (S.derivedSheafHomExactSupport.obj K)) (hY n)

/-- Derived pushforward of the structure sheaf of a closed subscheme is the degree-zero complex
on `i_* 𝒪_Z`: pushforward along a closed immersion is exact, so it commutes with the degree-zero
single-object functor. -/
def pushforwardDerivedStructureSheafIso :
    (DerivedCategory.singleFunctor X.Modules 0).obj
        ((Scheme.Modules.pushforward i).obj (SheafOfModules.unit Z.ringCatSheaf)) ≅
      (modulePushforward
        (DCAG.ClosedImmersion.closedQuotientOfClosedImmersion i).i).mapDerivedCategory.obj
          (RingedSite.derivedStructureSheaf (DCAG.SheafOfModules.ringedSite Z.sheaf)) :=
  (((modulePushforward
        (DCAG.ClosedImmersion.closedQuotientOfClosedImmersion
          i).i).mapDerivedCategorySingleFunctor 0).app
      (SheafOfModules.unit Z.ringCatSheaf)).symm ≪≫
    (modulePushforward
      (DCAG.ClosedImmersion.closedQuotientOfClosedImmersion i).i).mapDerivedCategory.mapIso
        (eqToIso (RingedSite.derivedStructureSheaf_eq_singleFunctor_obj
          (DCAG.SheafOfModules.ringedSite Z.sheaf)).symm)

/-- **[Stacks, Tag 0AVX] for a closed immersion.** If a closed immersion `i : Z ⟶ X` is
pseudo-coherent then `Ri_* 𝒪_Z` is a pseudo-coherent object of `D(𝒪_X)`.

A closed immersion is finite, so [Stacks, Tag 0AVX] applies and makes the pseudo-coherence of `i`
equivalent to that of the `𝒪_X`-module `i_* 𝒪_Z` in degree zero; that degree-zero complex is
`Ri_* 𝒪_Z` by `pushforwardDerivedStructureSheafIso`. -/
theorem isPseudoCoherent_pushforward_derivedStructureSheaf (hi : PseudoCoherent i) :
    RingedSpace.IsPseudoCoherent (X := X.toRingedSpace)
      ((modulePushforward
        (DCAG.ClosedImmersion.closedQuotientOfClosedImmersion i).i).mapDerivedCategory.obj
          (RingedSite.derivedStructureSheaf (DCAG.SheafOfModules.ringedSite Z.sheaf))) :=
  RingedSpace.IsPseudoCoherent.of_iso
    (X := X.toRingedSpace)
    (E := (DerivedCategory.singleFunctor X.Modules 0).obj
      ((Scheme.Modules.pushforward i).obj (SheafOfModules.unit Z.ringCatSheaf)))
    ((pseudoCoherent_iff_isPseudoCoherent_pushforward_unit i).1 hi)
    (pushforwardDerivedStructureSheafIso i)

/-- **Stacks Project, Tag 0A78, part (1).** Let `i : Z ⟶ X` be a pseudo-coherent closed
immersion of schemes. Then `R ℰom(𝒪_Z, -)` maps `D⁺_QCoh(𝒪_X)` into `D⁺_QCoh(𝒪_Z)`.

Boundedness below is `isBoundedBelow_derivedSheafHomExactSupport_obj`. For quasi-coherence, the
pushforward `Ri_* R ℰom(𝒪_Z, K)` is the derived internal Hom `R ℰom_{𝒪_X}(Ri_* 𝒪_Z, K)` by
[Stacks, Tag 0A77], and `Ri_* 𝒪_Z` is pseudo-coherent by [Stacks, Tag 0AVX]; part (1) of
[Stacks, Tag 0A6H] makes the cohomology sheaves of that
derived internal Hom quasi-coherent. Since `i_*` is exact it commutes with taking cohomology, so
each cohomology sheaf of `R ℰom(𝒪_Z, K)` has quasi-coherent pushforward, and
`isQuasicoherent_of_pushforward` descends quasi-coherence to `Z`. -/
@[stacks 0A78 "part (1)"]
theorem derivedSheafHomExactSupport_mem_derivedCategoryBPlus (hi : PseudoCoherent i)
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)))
    (hK : DerivedCategoryB.derivedCategoryBPlus
      (SheafOfModules.isQuasicoherent X.ringCatSheaf) K) :
    DerivedCategoryB.derivedCategoryBPlus
      (SheafOfModules.isQuasicoherent Z.ringCatSheaf)
      ((DCAG.ClosedImmersion.closedQuotientOfClosedImmersion
        i).derivedSheafHomExactSupport.obj K) :=
  derivedCategoryBPlus_derivedSheafHomExactSupport_of_pushforward i K hK.1
    ((DCAG.ClosedImmersion.closedQuotientOfClosedImmersion
      i).derivedSheafHomExactSupportPushforwardNatIso.app K)
    (derivedCategoryB_derivedSheafHom_of_isPseudoCoherent X _ K
      (isPseudoCoherent_pushforward_derivedStructureSheaf i hi) hK)

end Scheme

end AlgebraicGeometry

end
