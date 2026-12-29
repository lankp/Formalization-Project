/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/TorAmplitude/DerivedTensorStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Preliminaries.ModulesOnSites.Sheaf.Monoidal
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Preliminaries.CohomologyOfSheaves.Perfect.TorDimension
public import Preliminaries.CohomologyOfSheaves.TorAmplitudeStalkwise
public import Preliminaries.CohomologyOnSites.DerivedTensor.ExistenceOnARingedSite
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensor
public import Preliminaries.CohomologyOfSheaves.KFlat.StalkCriterion
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.CanonicalSheafCertificate
public import Preliminaries.SheavesOfModules.StalkExactness
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The derived tensor product and stalks

Taking stalks carries the derived tensor product of Stacks 06YU on a ringed space to the
canonical derived tensor product of Stacks 0BYI over the stalk ring:
`(E ⊗^{L}_{𝒪_X} ℱ)_x ≅ E_x ⊗^{L}_{𝒪_{X,x}} ℱ_x`. This is the derived form of Stacks 01CB, and
it is the one hypothesis that `AlgebraicGeometry.SheafOfModules.hasTorAmplitudeIn_iff_forall_stalk`
— Stacks 09U9 — carries undischarged. Discharging it turns Stacks 09U9 into an unconditional
statement about the canonical derived tensor products on both sides.

## Main definitions

* `DCAG.SheafOfModules.DerivedTensorStalk.stalkDerivedTensor`: the canonical derived tensor
  product of Stacks 0BYI over the stalk ring at a point.
* `DCAG.SheafOfModules.DerivedTensorStalk.derivedTensorStalkIso`: **the derived form of
  Stacks 01CB**, which is the hypothesis `hstalk` of Stacks 09U9.

## Main results

* `DCAG.SheafOfModules.DerivedTensorStalk.hasTorAmplitudeIn_canonical_iff_forall_stalk`: the
  same equivalence in the ringed-site vocabulary, which is where it is proved.

## Implementation notes

The proof is the one the source gives. Both arguments are replaced by K-flat complexes
(Stacks 06YS), on which both derived tensor products are total tensor complexes; the stalk of a
K-flat complex is K-flat (Stacks 06YB,
`DCAG.SheafOfModules.KFlatStalkCriterion.kFlat_iff_stalkwise`), so the comparison of the
stalk-level derived tensor product applies; and the stalk of a total tensor complex is the
total tensor complex of the stalks
(`DCAG.SheafOfModules.KFlatStalkCriterion.stalkTensorComplexIso`, which is the underived
Stacks 01CB `DCAG.SheafOfModules.KFlatStalkCriterion.stalkTensorIso` fed through
`AlgebraicGeometry.SheafOfModules.stalkTotalComplexIso`). The stalk functor is exact, so it
descends to the derived categories compatibly with the localization, which is
`CategoryTheory.Functor.mapDerivedCategoryFactors`.

`hstalk` asks only for an isomorphism for each point, object and module, with no naturality or
coherence; so the chosen K-flat representatives may be picked with `Exists.choose` and the two
sides transported along them. No descent of a natural transformation off the K-flat
representatives is needed, and none is proved here.

Everything is stated over a sheaf of commutative rings on `Opens X` — the ringed-site form —
and not over an `AlgebraicGeometry.RingedSpace`, because that is the only spelling in which the
`CommRing` instance on the stalk ring is found by synthesis; the reason is recorded in the
implementation notes of `Preliminaries.SheavesOfModules.StalkTensor`. The ringed-space
consumers at the end apply the site results at `X.sheaf`.

The stalk-level derived category is `CategoryTheory.HasDerivedCategory.standard`, because
`CochainComplex.DerivedTensor.canonicalDerivedTensorProduct` bakes that model in; the model on
`X` stays a binder.

**Why the exactness of the stalk functor is seated by hand here.** Nothing about the stalk
functor is reproved in this file; every `letI` below names the instance that already exists —
`AlgebraicGeometry.SheafOfModules.stalkFunctor_additive` (in
`Preliminaries.SheavesOfModules.StalkAcyclic`),
`AlgebraicGeometry.SheafOfModules.stalkFunctor_preservesFiniteLimits` (in
`Preliminaries.ModulesOnSites.Sheaf.StalkwiseExactness`) and
`AlgebraicGeometry.SheafOfModules.stalkFunctor_preservesColimits`, Stacks 01AH (in
`Preliminaries.SheavesOfModules.Colimits`) — and hands it to the elaborator as a term.
Each of those is stated for an opaque sheaf of rings `𝒪`, so its discrimination-tree key
carries `𝒪.obj`; but `DCAG.SheafOfModules.Tensor.ringSheaf` is an `abbrev` whose body is a
`Sheaf` literal, so in `(DCAG.SheafOfModules.Tensor.ringSheaf R).obj` the projection
iota-reduces to `R.obj ⋙ forget₂ CommRingCat RingCat` while the key is being computed. The two
keys therefore disagree and instance *lookup* never offers the instance, even though applying
it succeeds — the categories `Mod(𝒪)` and `Mod(𝒪)_x` are implicit *type* arguments of
`CategoryTheory.Functor.Additive` and of `PreservesFiniteLimits`, hence part of the key.
The same statements over a ringed space go through untouched, which is why the two consumers
at the end of the file need none of this: `AlgebraicGeometry.structureSheafOfRings` is a `def`,
so there the key stays `𝒪.obj`.

The `CategoryTheory.GrothendieckTopology.WEqualsLocallyBijective` seatings are a different
matter and are not a spelling problem: that instance is found in about 1500 heartbeats, but
`DCAG.SheafOfModules.KFlat` asks for
`∀ M, ((DCAG.SheafOfModules.Tensor.sheafTensor R).obj M).Additive` and for the family of
`HomologicalComplex.HasMapBifunctor`s, and each of those is a *single* synthesis goal inside
whose binder the same search is repeated for every candidate tried; the 20000-heartbeat budget
is spent before any of them is settled. Naming the instance once in the local context, where
synthesis finds it without search, is what keeps the goal inside the budget — the limit itself
is untouched.

## References

* [Stacks Project, Lemma 20.48.8 (Tag 09U9)](https://stacks.math.columbia.edu/tag/09U9)
* [Stacks Project, Lemma 17.16.1 (Tag 01CB)](https://stacks.math.columbia.edu/tag/01CB)
* [Stacks Project, Tag 06YB](https://stacks.math.columbia.edu/tag/06YB)
* [Stacks Project, Tag 06YS](https://stacks.math.columbia.edu/tag/06YS)
* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
* [Stacks Project, Tag 0BYI](https://stacks.math.columbia.edu/tag/0BYI)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u d

attribute [local instance] HasDerivedCategory.standard

namespace DCAG.SheafOfModules.DerivedTensorStalk

variable {X : TopCat.{u}}
  (R : CategoryTheory.Sheaf.{u, u, u, u + 1} (Opens.grothendieckTopology X) CommRingCat.{u})
  (x : X)

/-- The canonical derived tensor product of Stacks 0BYI over the stalk ring at `x`. -/
def stalkDerivedTensor :
    DerivedCategory (ModuleCat.{u} (TopCat.Presheaf.stalk (C := RingCat.{u})
        (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R).obj x)) ⥤
      DerivedCategory (ModuleCat.{u} (TopCat.Presheaf.stalk (C := RingCat.{u})
        (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R).obj x)) ⥤
        DerivedCategory (ModuleCat.{u} (TopCat.Presheaf.stalk (C := RingCat.{u})
          (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R).obj x)) :=
  (CochainComplex.DerivedTensor.canonicalDerivedTensorProduct
    (TopCat.Presheaf.stalk (C := RingCat.{u})
      (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R).obj x)).tensor

/-- The stalk at `x` of a module placed in degree zero is its stalk, placed in degree zero. -/
def stalkSingleIso (F : DCAG.DerivedTensor.RingedSite.Modules R) :
    AlgebraicGeometry.SheafOfModules.stalkComplex R x
        ((CochainComplex.singleFunctor
          (DCAG.DerivedTensor.RingedSite.Modules R) 0).obj F) ≅
      (CochainComplex.singleFunctor (ModuleCat.{u} (TopCat.Presheaf.stalk (C := RingCat.{u})
          (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R).obj x)) 0).obj
        ((AlgebraicGeometry.SheafOfModules.stalkFunctor
          (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x).obj F) :=
  let := AlgebraicGeometry.SheafOfModules.stalkFunctor_additive
    (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x
  (HomologicalComplex.singleMapHomologicalComplex
    (AlgebraicGeometry.SheafOfModules.stalkFunctor
      (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x) (ComplexShape.up ℤ) 0).app F

section Statement

variable [HasDerivedCategory.{d} (DCAG.DerivedTensor.RingedSite.Modules R)]

/-- The derived stalk functor computes the stalk complex: the stalk functor is exact, so its
derived functor is the degreewise stalk read through the localization. -/
def derivedStalkQIso
    (K : CochainComplex (DCAG.DerivedTensor.RingedSite.Modules R) ℤ) :
    letI := AlgebraicGeometry.SheafOfModules.stalkFunctor_additive
      (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x
    letI := AlgebraicGeometry.SheafOfModules.stalkFunctor_preservesFiniteLimits
      (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x
    letI := AlgebraicGeometry.SheafOfModules.stalkFunctor_preservesColimits
      (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x
    (AlgebraicGeometry.SheafOfModules.stalkFunctor
          (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x).mapDerivedCategory.obj
        (DerivedCategory.Q.obj K) ≅
      DerivedCategory.Q.obj (AlgebraicGeometry.SheafOfModules.stalkComplex R x K) :=
  let := AlgebraicGeometry.SheafOfModules.stalkFunctor_additive
    (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x
  let := AlgebraicGeometry.SheafOfModules.stalkFunctor_preservesFiniteLimits
    (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x
  let := AlgebraicGeometry.SheafOfModules.stalkFunctor_preservesColimits
    (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x
  (AlgebraicGeometry.SheafOfModules.stalkFunctor
    (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x).mapDerivedCategoryFactors.app K

/-- Every object of `D(R)` is represented by a K-flat complex: Stacks 06YS. -/
theorem exists_kFlat_representative (E : DerivedCategory
    (DCAG.DerivedTensor.RingedSite.Modules R)) :
    letI : (Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u} :=
      inferInstance
    ∃ K : CochainComplex (DCAG.DerivedTensor.RingedSite.Modules R) ℤ,
      DCAG.SheafOfModules.KFlat R K ∧
        Nonempty (DerivedCategory.Q.obj K ≅ E) := by
  let : (Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u} :=
    inferInstance
  have hes := Localization.essSurj (DerivedCategory.Q
    (C := DCAG.DerivedTensor.RingedSite.Modules R))
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
  obtain ⟨K, q, hK, -, hq, -⟩ := DCAG.SheafOfModules.KFlatResolution.exists_kFlatResolution R
    (DerivedCategory.Q.objPreimage E)
  have : IsIso (DerivedCategory.Q.map q) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 hq
  exact ⟨K, hK, ⟨asIso (DerivedCategory.Q.map q) ≪≫ DerivedCategory.Q.objObjPreimageIso E⟩⟩

/-- A chosen K-flat complex representing an object of `D(R)`. -/
def kFlatModel (E : DerivedCategory (DCAG.DerivedTensor.RingedSite.Modules R)) :
    CochainComplex (DCAG.DerivedTensor.RingedSite.Modules R) ℤ :=
  (exists_kFlat_representative R E).choose

/-- The chosen representative is K-flat. -/
theorem kFlat_kFlatModel (E : DerivedCategory (DCAG.DerivedTensor.RingedSite.Modules R)) :
    letI : (Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u} :=
      inferInstance
    DCAG.SheafOfModules.KFlat R (kFlatModel R E) :=
  (exists_kFlat_representative R E).choose_spec.1

/-- The chosen K-flat complex does represent the object. -/
def kFlatModelIso (E : DerivedCategory (DCAG.DerivedTensor.RingedSite.Modules R)) :
    DerivedCategory.Q.obj (kFlatModel R E) ≅ E :=
  (exists_kFlat_representative R E).choose_spec.2.some

/-- **The derived form of Stacks 01CB, at K-flat representatives.** For K-flat complexes `K`
and `P`, the stalk of the derived tensor product of Stacks 06YU is the derived tensor product
of the stalks over the stalk ring. -/
def derivedTensorStalkIsoOfKFlat
    (K P : CochainComplex (DCAG.DerivedTensor.RingedSite.Modules R) ℤ) :
    letI : (Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u} :=
      inferInstance
    letI := AlgebraicGeometry.SheafOfModules.stalkFunctor_additive
      (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x
    letI := AlgebraicGeometry.SheafOfModules.stalkFunctor_preservesFiniteLimits
      (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x
    letI := AlgebraicGeometry.SheafOfModules.stalkFunctor_preservesColimits
      (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x
    ∀ (_hK : DCAG.SheafOfModules.KFlat R K)
      (_hP : DCAG.SheafOfModules.KFlat R P),
    ((stalkDerivedTensor R x).obj
          ((AlgebraicGeometry.SheafOfModules.stalkFunctor
            (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x).mapDerivedCategory.obj
              (DerivedCategory.Q.obj K))).obj
        ((AlgebraicGeometry.SheafOfModules.stalkFunctor
          (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x).mapDerivedCategory.obj
            (DerivedCategory.Q.obj P)) ≅
      (AlgebraicGeometry.SheafOfModules.stalkFunctor
          (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x).mapDerivedCategory.obj
        (((DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct R).tensor.obj
          (DerivedCategory.Q.obj K)).obj (DerivedCategory.Q.obj P)) :=
  let : (Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u} :=
    inferInstance
  let := AlgebraicGeometry.SheafOfModules.stalkFunctor_additive
    (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x
  let := AlgebraicGeometry.SheafOfModules.stalkFunctor_preservesFiniteLimits
    (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x
  let := AlgebraicGeometry.SheafOfModules.stalkFunctor_preservesColimits
    (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x
  fun hK hP =>
  ((stalkDerivedTensor R x).mapIso (derivedStalkQIso R x K)).app _ ≪≫
    ((stalkDerivedTensor R x).obj _).mapIso (derivedStalkQIso R x P) ≪≫
    (CochainComplex.DerivedTensor.canonicalDerivedTensorProduct _).comparison
      (AlgebraicGeometry.SheafOfModules.stalkComplex R x K)
      (AlgebraicGeometry.SheafOfModules.stalkComplex R x P)
      ((DCAG.SheafOfModules.KFlatStalkCriterion.kFlat_iff_stalkwise R K).1 hK x)
      ((DCAG.SheafOfModules.KFlatStalkCriterion.kFlat_iff_stalkwise R P).1 hP x) ≪≫
    (DerivedCategory.Q.mapIso
      (DCAG.SheafOfModules.KFlatStalkCriterion.stalkTensorComplexIso R x K P)).symm ≪≫
    (derivedStalkQIso R x
      (((DCAG.SheafOfModules.Tensor.tensorComplex R).obj K).obj P)).symm ≪≫
    (AlgebraicGeometry.SheafOfModules.stalkFunctor
        (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x).mapDerivedCategory.mapIso
      ((DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct R).comparison
        K P hK hP).symm

/-- The stalk at `x` of a module, placed in degree zero, is the derived stalk of the module
placed in degree zero. -/
def derivedStalkSingleIso (F : DCAG.DerivedTensor.RingedSite.Modules R) :
    letI := AlgebraicGeometry.SheafOfModules.stalkFunctor_additive
      (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x
    letI := AlgebraicGeometry.SheafOfModules.stalkFunctor_preservesFiniteLimits
      (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x
    letI := AlgebraicGeometry.SheafOfModules.stalkFunctor_preservesColimits
      (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x
    (DerivedCategory.singleFunctor (ModuleCat.{u} (TopCat.Presheaf.stalk (C := RingCat.{u})
          (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R).obj x)) 0).obj
        ((AlgebraicGeometry.SheafOfModules.stalkFunctor
          (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x).obj F) ≅
      (AlgebraicGeometry.SheafOfModules.stalkFunctor
          (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x).mapDerivedCategory.obj
        ((DerivedCategory.singleFunctor (DCAG.DerivedTensor.RingedSite.Modules R) 0).obj F) :=
  let := AlgebraicGeometry.SheafOfModules.stalkFunctor_additive
    (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x
  let := AlgebraicGeometry.SheafOfModules.stalkFunctor_preservesFiniteLimits
    (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x
  let := AlgebraicGeometry.SheafOfModules.stalkFunctor_preservesColimits
    (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x
  (DerivedCategory.Q.mapIso (stalkSingleIso R x F)).symm ≪≫
    (derivedStalkQIso R x
      ((CochainComplex.singleFunctor (DCAG.DerivedTensor.RingedSite.Modules R) 0).obj F)).symm

/-- **The derived form of Stacks 01CB.** Taking stalks carries the derived tensor product of
Stacks 06YU to the canonical derived tensor product of Stacks 0BYI over the stalk ring.

This is the hypothesis `hstalk` of Stacks 09U9, discharged for the canonical derived tensor
products on both sides: resolve both arguments by K-flat complexes (Stacks 06YS), on which both
derived tensor products are total tensor complexes, and use that the stalk of a K-flat complex
is K-flat (Stacks 06YB) and that the stalk of a total tensor complex is the total tensor complex
of the stalks. -/
def derivedTensorStalkIso
    (E : DerivedCategory (DCAG.DerivedTensor.RingedSite.Modules R))
    (F : DCAG.DerivedTensor.RingedSite.Modules R) :
    letI : (Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u} :=
      inferInstance
    letI := AlgebraicGeometry.SheafOfModules.stalkFunctor_additive
      (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x
    letI := AlgebraicGeometry.SheafOfModules.stalkFunctor_preservesFiniteLimits
      (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x
    letI := AlgebraicGeometry.SheafOfModules.stalkFunctor_preservesColimits
      (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x
    ((stalkDerivedTensor R x).obj
          ((AlgebraicGeometry.SheafOfModules.stalkFunctor
            (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x).mapDerivedCategory.obj E)).obj
        ((DerivedCategory.singleFunctor _ 0).obj
          ((AlgebraicGeometry.SheafOfModules.stalkFunctor
            (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x).obj F)) ≅
      (AlgebraicGeometry.SheafOfModules.stalkFunctor
          (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x).mapDerivedCategory.obj
        (((DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct R).tensor.obj E).obj
          ((DerivedCategory.singleFunctor _ 0).obj F)) :=
  let : (Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u} :=
    inferInstance
  let := AlgebraicGeometry.SheafOfModules.stalkFunctor_additive
    (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x
  let := AlgebraicGeometry.SheafOfModules.stalkFunctor_preservesFiniteLimits
    (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x
  let := AlgebraicGeometry.SheafOfModules.stalkFunctor_preservesColimits
    (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x
  ((stalkDerivedTensor R x).mapIso
        ((AlgebraicGeometry.SheafOfModules.stalkFunctor
          (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x).mapDerivedCategory.mapIso
            (kFlatModelIso R E).symm)).app _ ≪≫
    ((stalkDerivedTensor R x).obj _).mapIso (derivedStalkSingleIso R x F ≪≫
      (AlgebraicGeometry.SheafOfModules.stalkFunctor
        (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x).mapDerivedCategory.mapIso
          (kFlatModelIso R
            ((DerivedCategory.singleFunctor
              (DCAG.DerivedTensor.RingedSite.Modules R) 0).obj F)).symm) ≪≫
    derivedTensorStalkIsoOfKFlat R x (kFlatModel R E)
      (kFlatModel R ((DerivedCategory.singleFunctor
        (DCAG.DerivedTensor.RingedSite.Modules R) 0).obj F))
      (kFlat_kFlatModel R E)
      (kFlat_kFlatModel R ((DerivedCategory.singleFunctor
        (DCAG.DerivedTensor.RingedSite.Modules R) 0).obj F)) ≪≫
    (AlgebraicGeometry.SheafOfModules.stalkFunctor
        (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x).mapDerivedCategory.mapIso
      (((DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct R).tensor.mapIso
          (kFlatModelIso R E)).app _ ≪≫
        ((DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct R).tensor.obj E).mapIso
          (kFlatModelIso R ((DerivedCategory.singleFunctor
            (DCAG.DerivedTensor.RingedSite.Modules R) 0).obj F)))

/-- **Stacks 09U9, with no hypothesis left.** An object of `D(R)` has Tor amplitude in `[a, b]`
exactly when each of its stalks does, the derived tensor products being the canonical one of
Stacks 06YU on `X` and the canonical one of Stacks 0BYI over each stalk ring.

This is `AlgebraicGeometry.SheafOfModules.hasTorAmplitudeIn_iff_forall_stalk` with its
hypothesis `hstalk` supplied by `derivedTensorStalkIso`. -/
theorem hasTorAmplitudeIn_canonical_iff_forall_stalk
    (E : DerivedCategory (DCAG.DerivedTensor.RingedSite.Modules R)) (a b : ℤ) :
    letI : (Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u} :=
      inferInstance
    letI := fun (y : X) => AlgebraicGeometry.SheafOfModules.stalkFunctor_additive
      (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) y
    letI := fun (y : X) => AlgebraicGeometry.SheafOfModules.stalkFunctor_preservesFiniteLimits
      (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) y
    letI := fun (y : X) => AlgebraicGeometry.SheafOfModules.stalkFunctor_preservesColimits
      (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) y
    CategoryTheory.DerivedCategory.HasTorAmplitudeIn
        (DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct R).tensor E a b ↔
      ∀ y : X, CategoryTheory.DerivedCategory.HasTorAmplitudeIn (stalkDerivedTensor R y)
        ((AlgebraicGeometry.SheafOfModules.stalkFunctor
          (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) y).mapDerivedCategory.obj E)
        a b :=
  let : (Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u} :=
    inferInstance
  let := fun (y : X) => AlgebraicGeometry.SheafOfModules.stalkFunctor_additive
    (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) y
  let := fun (y : X) => AlgebraicGeometry.SheafOfModules.stalkFunctor_preservesFiniteLimits
    (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) y
  let := fun (y : X) => AlgebraicGeometry.SheafOfModules.stalkFunctor_preservesColimits
    (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) y
  AlgebraicGeometry.SheafOfModules.hasTorAmplitudeIn_iff_forall_stalk
    (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R)
    (DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct R).tensor
    (stalkDerivedTensor R) (fun y E' F => derivedTensorStalkIso R y E' F) E a b

end Statement

end DCAG.SheafOfModules.DerivedTensorStalk

end
