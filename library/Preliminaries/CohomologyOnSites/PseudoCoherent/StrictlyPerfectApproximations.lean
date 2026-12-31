/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/PseudoCoherent/LocalNature.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/PseudoCoherent/
PseudoCoherenceAlongAnExactFunctor.lean,
StacksFrontier/AlgebraicGeometry/PseudoCoherentSites/RestrictionGeneral.lean,
StacksFrontier/AlgebraicGeometry/PseudoCoherentSites/SliceApproximationBridge.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; the statements on approximations
over an object of four files; one lemma on exact functors instead of several; docstrings.
-/
module

public import Mathlib.CategoryTheory.Sites.EpiMono
public import Preliminaries.CohomologyOnSites.PseudoCoherent.PseudoCoherentObjects
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.Functoriality
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.StrictlyPerfectComplexes
public import Preliminaries.DerivedCategories.DerivedCategory.Approximation
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Sheaf.CokernelFinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.IteratedSliceRestriction
public import Preliminaries.ModulesOnSites.Sheaf.OverFiniteFree
public import Preliminaries.ModulesOnSites.Sheaf.Relocalization
public import Preliminaries.ModulesOnSites.Sheaf.SliceRestrictionColimits
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.SitesAndSheaves.Localization.RingedSiteLocalization
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoi

/-!
# Strictly perfect approximations over the objects of a ringed site

Let `(C, O)` be a ringed site, `K` a complex of `O`-modules and `m` an integer. The objects `V` of
`C` for which `K|_V` has an approximation in the degrees `≥ m` by a strictly perfect complex form a
sieve over each object, and `K` is `m`-pseudo-coherent if and only if all these sieves are
coverings. So `K|_V` is `m`-pseudo-coherent on the ringed site `C/V` if and only if the sieve over
`V` is a covering.

## Main definitions

* `SheafOfModules.HasStrictlyPerfectApproximation`: a complex has an approximation in the
  degrees `≥ m` by a strictly perfect complex.
* `AlgebraicGeometry.RingedSite.HasStrictlyPerfectApproximation`: the condition for `K|_V`.
* `AlgebraicGeometry.RingedSite.approximationSieve`: the sieve.

## Main results

* `SheafOfModules.HasStrictlyPerfectApproximation.map`: the image under an exact functor.
* `AlgebraicGeometry.RingedSite.isPseudoCoherentComplexFrom_iff_approximationSieve_mem`,
  `AlgebraicGeometry.RingedSite.isPseudoCoherentComplexFrom_over_iff`: the two criteria.

## References

* [Stacks Project, Tag 08FT](https://stacks.math.columbia.edu/tag/08FT)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.SheafOfModules (sliceBackward sliceEquiv sliceEquivUnitIso)
open DCAG.SheafOfModules.LocalCokernel
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe w v u v₁ u₁ v₂ u₂

/-! ### Approximations of a complex -/

namespace SheafOfModules

section

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} (R : Sheaf J RingCat.{w})
  [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The complex `L` has an approximation in the degrees `≥ m` by a strictly perfect complex. -/
def HasStrictlyPerfectApproximation (L : CochainComplex (SheafOfModules.{w} R) ℤ) (m : ℤ) : Prop :=
  ∃ P : CochainComplex (SheafOfModules.{w} R) ℤ, IsStrictlyPerfect R P ∧
    ∃ α : P ⟶ L, CochainComplex.IsApproximation α m

end

/-- An exact functor that sends the unit to the unit preserves the existence of a strictly perfect
approximation. -/
theorem HasStrictlyPerfectApproximation.map {C : Type u₁} [Category.{v₁} C]
    {J : GrothendieckTopology C} {D : Type u₂} [Category.{v₂} D] {K : GrothendieckTopology D}
    [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J RingCat.{w}} {S : Sheaf K RingCat.{w}}
      {L : CochainComplex (SheafOfModules.{w} R) ℤ}
    {m : ℤ} (h : HasStrictlyPerfectApproximation R L m)
    (F : SheafOfModules.{w} R ⥤ SheafOfModules.{w} S) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (e : F.obj (unit R) ≅ unit S)
    {L' : CochainComplex (SheafOfModules.{w} S) ℤ}
    (e' : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj L ≅ L') :
    HasStrictlyPerfectApproximation S L' m :=
  let ⟨_, hP, _, hα⟩ := h
  ⟨_, isStrictlyPerfect_map F e hP, _, (hα.map F).comp_quasiIso e'.hom⟩

/-- The restriction along a morphism `V ⟶ U` preserves strictly perfect complexes. -/
theorem isStrictlyPerfect_overMap {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
    (R : Sheaf J RingCat.{w}) {U V : C} (g : V ⟶ U)
    [HasSheafify (J.over U) AddCommGrpCat.{w}]
      [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasSheafify (J.over V) AddCommGrpCat.{w}]
      [(J.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
    {P : CochainComplex (SheafOfModules.{w} (R.over U)) ℤ} (hP : IsStrictlyPerfect (R.over U) P) :
    IsStrictlyPerfect (R.over V)
      (((overMap.{w} R g).mapHomologicalComplex (ComplexShape.up ℤ)).obj P) :=
  have := overMap_preservesFiniteColimits (R := R) g
  isStrictlyPerfect_map (overMap.{w} R g) (overMapUnitIso g) hP

end SheafOfModules

/-! ### Transport from an iterated slice -/

namespace DCAG.SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}
  {U V : C} (f : V ⟶ U)

/-- The functor from the modules on `(C/U)/V` to those on `C/V` preserves finite limits. -/
theorem sliceBackward_preservesFiniteLimits : PreservesFiniteLimits (sliceBackward.{w} R f) := by
  refine ⟨fun K _ _ ↦ ⟨fun {F} ↦ ⟨fun {c} hc ↦
    ⟨isLimitOfReflects (SheafOfModules.forget (R.over V)) ?_⟩⟩⟩⟩
  exact PresheafOfModules.evaluationJointlyReflectsLimits _ _ fun W ↦ isLimitOfPreserves
    (SheafOfModules.evaluation ((R.over U).over (Over.mk f))
      (Opposite.op ((Over.mk f).iteratedSliceBackward.obj W.unop))) hc

/-- The functor from the modules on `(C/U)/V` to those on `C/V` preserves epimorphisms. -/
theorem sliceBackward_preservesEpimorphisms
    [((J.over U).over (Over.mk f)).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasSheafify ((J.over U).over (Over.mk f)) AddCommGrpCat.{w}] :
    (sliceBackward.{w} R f).PreservesEpimorphisms := by
  refine ⟨fun {A B} g _ ↦ ?_⟩
  have : Presheaf.IsLocallySurjective ((J.over U).over (Over.mk f))
      ((SheafOfModules.toSheaf ((R.over U).over (Over.mk f))).map g).hom :=
    EpiMono.isLocallySurjective_of_epi g
  have h : Presheaf.IsLocallySurjective (J.over V)
      ((SheafOfModules.toSheaf (R.over V)).map ((sliceBackward.{w} R f).map g)).hom :=
    Presheaf.isLocallySurjective_whisker (J.over (Over.mk f).left)
      ((J.over U).over (Over.mk f)) (Over.mk f).iteratedSliceBackward
      ((SheafOfModules.toSheaf ((R.over U).over (Over.mk f))).map g).hom
  have : Sheaf.IsLocallySurjective
      ((SheafOfModules.toSheaf (R.over V)).map ((sliceBackward.{w} R f).map g)) :=
    (Sheaf.isLocallySurjective_sheafToPresheaf_map_iff _).2 h
  have : Epi ((SheafOfModules.toSheaf (R.over V)).map ((sliceBackward.{w} R f).map g)) :=
    Sheaf.epi_of_isLocallySurjective _
  exact (SheafOfModules.toSheaf (R.over V)).epi_of_epi_map this

/-- The functor from the modules on `(C/U)/V` to those on `C/V` preserves finite colimits. -/
theorem sliceBackward_preservesFiniteColimits
    [((J.over U).over (Over.mk f)).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasSheafify ((J.over U).over (Over.mk f)) AddCommGrpCat.{w}]
    [(J.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasSheafify (J.over V) AddCommGrpCat.{w}] :
    PreservesFiniteColimits (sliceBackward.{w} R f) := by
  have := sliceBackward_preservesFiniteLimits (R := R) f
  have := sliceBackward_preservesEpimorphisms (R := R) f
  exact finiteColimits_of_finiteLimits_epi _

/-- The functor from the modules on `(C/U)/V` to those on `C/V` sends the unit to the unit. -/
noncomputable def sliceBackwardUnitIso :
    SheafOfModules.unit (R.over V) ≅
      (sliceBackward.{w} R f).obj (SheafOfModules.unit ((R.over U).over (Over.mk f))) :=
  Iso.refl _

/-- The restriction to a slice sends the unit to the unit. -/
noncomputable def overFunctorUnitIso (R : Sheaf J RingCat.{w}) (U : C) :
    SheafOfModules.unit (R.over U) ≅
      (SheafOfModules.overFunctor.{w} R U).obj (SheafOfModules.unit R) :=
  Iso.refl _

end DCAG.SheafOfModules

namespace AlgebraicGeometry.RingedSite

variable (X : RingedSite.{u, v, w})

/-! ### Exactness of the restrictions -/

section Instances

/-- The restriction to a slice preserves finite limits. -/
local instance ovFunctorLimits (R : Sheaf X.J RingCat.{w}) (U : X.C) :
    PreservesFiniteLimits (SheafOfModules.overFunctor.{w} R U) :=
  overFunctor_preservesFiniteLimits U

/-- The restriction along a morphism preserves finite limits. -/
local instance overMapLimits {U V : X.C} (g : V ⟶ U) :
    PreservesFiniteLimits (SheafOfModules.overMap.{w} (ringSheaf X.O) g) :=
  overMap_preservesFiniteLimits g

variable [∀ U : X.C, HasSheafify (X.J.over U) AddCommGrpCat.{w}]
  [∀ U : X.C, (X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The restriction to a slice preserves finite colimits. -/
local instance ovFunctorColimits [HasSheafify X.J AddCommGrpCat.{w}]
    [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}] (U : X.C) :
    PreservesFiniteColimits (SheafOfModules.overFunctor.{w} (ringSheaf X.O) U) :=
  overFunctor_preservesFiniteColimits U

/-- The restriction along a morphism preserves finite colimits. -/
local instance overMapColimits {U V : X.C} (g : V ⟶ U) :
    PreservesFiniteColimits (SheafOfModules.overMap.{w} (ringSheaf X.O) g) :=
  overMap_preservesFiniteColimits g

/-- Abelian presheaves on an iterated slice have a sheafification. -/
local instance iterHasSheafify (U : X.C) (W : Over U) :
    HasSheafify ((X.J.over U).over W) AddCommGrpCat.{w} :=
  DCAG.SheafOfModules.iteratedSliceHasSheafify _ W

/-- On an iterated slice the morphisms of abelian presheaves that the sheafification inverts are the
locally bijective ones. -/
local instance iterWEq (U : X.C) (W : Over U) :
    ((X.J.over U).over W).WEqualsLocallyBijective AddCommGrpCat.{w} :=
  DCAG.SheafOfModules.iteratedSliceWEqualsLocallyBijective _ W

/-- Abelian presheaves on the slices of the ringed site `X.over U` have a sheafification. -/
local instance iterHasSheafifyAll (U : X.C) :
    ∀ W : (X.over U).C, HasSheafify ((X.over U).J.over W) AddCommGrpCat.{w} :=
  fun W ↦ iterHasSheafify X U W

/-- On the slices of the ringed site `X.over U` the morphisms of abelian presheaves that the
sheafification inverts are the locally bijective ones. -/
local instance iterWEqAll (U : X.C) :
    ∀ W : (X.over U).C, ((X.over U).J.over W).WEqualsLocallyBijective AddCommGrpCat.{w} :=
  fun W ↦ iterWEq X U W

end Instances

attribute [local instance] overMapLimits overMapColimits iterHasSheafify iterWEq iterHasSheafifyAll
  iterWEqAll

/-! ### The sieve of approximations -/

variable [∀ U : X.C, HasSheafify (X.J.over U) AddCommGrpCat.{w}]
  [∀ U : X.C, (X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
  (K : CochainComplex (SheafOfModules.{w} (ringSheaf X.O)) ℤ) (m : ℤ)

/-- The complex `K|_V` has an approximation in the degrees `≥ m` by a strictly perfect complex. -/
def HasStrictlyPerfectApproximation (V : X.C) : Prop :=
  SheafOfModules.HasStrictlyPerfectApproximation ((ringSheaf X.O).over V) (X.restrictComplex K V) m

/-- A complex is `m`-pseudo-coherent if and only if every object has a covering by objects over
which it has a strictly perfect approximation. -/
theorem isPseudoCoherentComplexFrom_iff :
    X.IsPseudoCoherentComplexFrom K m ↔
      ∀ U : X.C, ∃ S : Presieve U, Sieve.generate S ∈ X.J U ∧
        ∀ ⦃V : X.C⦄ (g : V ⟶ U), S g → X.HasStrictlyPerfectApproximation K m V :=
  Iff.rfl

variable {K m} in
/-- A strictly perfect approximation over `U` gives one over `V` for every `V ⟶ U`. -/
theorem HasStrictlyPerfectApproximation.of_hom {U V : X.C}
    (h : X.HasStrictlyPerfectApproximation K m U) (g : V ⟶ U) :
    X.HasStrictlyPerfectApproximation K m V :=
  h.map (SheafOfModules.overMap.{w} (ringSheaf X.O) g) (SheafOfModules.overMapUnitIso g)
    ((DCAG.SheafOfModules.overFunctorMapComplexIso (ringSheaf X.O) g).app K)

variable {K m} in
/-- A strictly perfect approximation of `(K|_U)|_V` gives one of `K|_V`. -/
theorem hasStrictlyPerfectApproximation_of_overMap {U V : X.C} (g : V ⟶ U)
    {P : CochainComplex (SheafOfModules.{w} ((ringSheaf X.O).over V)) ℤ}
    (hP : IsStrictlyPerfect ((ringSheaf X.O).over V) P)
    (α : P ⟶ ((SheafOfModules.overMap.{w} (ringSheaf X.O) g).mapHomologicalComplex _).obj
      (X.restrictComplex K U)) (hα : CochainComplex.IsApproximation α m) :
    X.HasStrictlyPerfectApproximation K m V :=
  ⟨P, hP, _, hα.comp_iso
    ((DCAG.SheafOfModules.overFunctorMapComplexIso.{w} (ringSheaf X.O) g).app K)⟩

/-- The sieve of the morphisms `V ⟶ U` such that `K|_V` has a strictly perfect approximation in the
degrees `≥ m`. -/
def approximationSieve (U : X.C) : Sieve U where
  arrows V _ := X.HasStrictlyPerfectApproximation K m V
  downward_closed h g := h.of_hom X g

/-- An approximation in the degrees `≥ m` is one in the degrees `≥ n` for `n ≥ m`. -/
theorem approximationSieve_mono {m n : ℤ} (h : m ≤ n) (U : X.C) :
    X.approximationSieve K m U ≤ X.approximationSieve K n U := fun V _ hg ↦
  let ⟨P, hP, α, hα⟩ := (show X.HasStrictlyPerfectApproximation K m V from hg)
  show X.HasStrictlyPerfectApproximation K n V from ⟨P, hP, α, hα.mono h⟩

/-- The pullback of the sieve of approximations along `V ⟶ U` is the one of `V`. -/
theorem pullback_approximationSieve {U V : X.C} (g : V ⟶ U) :
    (X.approximationSieve K m U).pullback g = X.approximationSieve K m V :=
  rfl

/-- If the objects over which the sieve of approximations is a covering cover `U`, then it is a
covering over `U`. -/
theorem approximationSieve_mem_of_locally {U : X.C} (S : Sieve U) (hS : S ∈ X.J U)
    (h : ∀ ⦃V : X.C⦄ (g : V ⟶ U), S g → X.approximationSieve K m V ∈ X.J V) :
    X.approximationSieve K m U ∈ X.J U :=
  X.J.transitive hS _ fun _ g hg ↦ h g hg

/-- A complex is `m`-pseudo-coherent if and only if its sieves of approximations are coverings. -/
theorem isPseudoCoherentComplexFrom_iff_approximationSieve_mem :
    X.IsPseudoCoherentComplexFrom K m ↔ ∀ U : X.C, X.approximationSieve K m U ∈ X.J U :=
  ⟨fun h U ↦
    let ⟨_, hS, h⟩ := h U
    X.J.superset_covering ((Sieve.generate_le_iff _ _).2 fun _ _ hf ↦ h _ hf) hS,
  fun h U ↦ ⟨(X.approximationSieve K m U).arrows, by simpa using h U, fun _ _ hg ↦ hg⟩⟩

/-- Let the objects `Y i` cover the final object. If the sieves of approximations of `K` over all
`Y i` are coverings, then `K` is `m`-pseudo-coherent. -/
theorem isPseudoCoherentComplexFrom_of_coversTop {ι : Type*} {Y : ι → X.C} (hY : X.J.CoversTop Y)
    (h : ∀ i, X.approximationSieve K m (Y i) ∈ X.J (Y i)) : X.IsPseudoCoherentComplexFrom K m :=
  (X.isPseudoCoherentComplexFrom_iff_approximationSieve_mem K m).2 fun U ↦
    X.approximationSieve_mem_of_locally K m _ (hY U) fun _ _ ⟨i, ⟨b⟩⟩ ↦
      X.pullback_approximationSieve K m b ▸ X.J.pullback_stable b (h i)

/-! ### Pseudo-coherence on a slice -/

/-- The complex `K|_V` has a strictly perfect approximation over the object `Z` of `C/V` if and only
if `K` has one over the source of `Z`. -/
theorem hasStrictlyPerfectApproximation_over_iff {V : X.C} (Z : Over V) :
    (X.over V).HasStrictlyPerfectApproximation (X.restrictComplex K V) m Z ↔
      X.HasStrictlyPerfectApproximation K m Z.left := by
  obtain ⟨W, g, rfl⟩ := Z.mk_surjective
  have := DCAG.SheafOfModules.sliceBackward_preservesFiniteLimits (R := ringSheaf X.O) g
  have := DCAG.SheafOfModules.sliceBackward_preservesFiniteColimits (R := ringSheaf X.O) g
  have : (sliceEquiv (ringSheaf X.O) V (Over.mk g)).functor.Additive :=
    Functor.additive_of_preserves_binary_products _
  constructor <;> intro h
  · exact h.map (R := ((ringSheaf X.O).over V).over (Over.mk g)) (S := (ringSheaf X.O).over W)
      (sliceBackward.{w} (ringSheaf X.O) g) (DCAG.SheafOfModules.sliceBackwardUnitIso g).symm
      ((DCAG.SheafOfModules.sliceBackwardComplexIso.{w} (ringSheaf X.O) g).app _ ≪≫
        (DCAG.SheafOfModules.overFunctorMapComplexIso.{w} (ringSheaf X.O) g).app K)
  · exact h.map (sliceEquiv (ringSheaf X.O) V (Over.mk g)).functor
      (sliceEquivUnitIso (ringSheaf X.O) V (Over.mk g))
      (((sliceEquiv (ringSheaf X.O) V (Over.mk g)).functor.mapHomologicalComplex _).mapIso
          ((DCAG.SheafOfModules.overFunctorMapComplexIso.{w} (ringSheaf X.O) g).app K).symm ≪≫
        (Functor.mapHomologicalComplexCompIso
          (DCAG.SheafOfModules.sliceEquivOverMapFunctorIso (ringSheaf X.O) V (Over.mk g))
          (ComplexShape.up ℤ)).app (X.restrictComplex K V))

/-- The complex `K|_V` is `m`-pseudo-coherent on the ringed site `C/V` if and only if the sieve of
approximations of `K` is a covering over `V`. -/
theorem isPseudoCoherentComplexFrom_over_iff (V : X.C) :
    (X.over V).IsPseudoCoherentComplexFrom (X.restrictComplex K V) m ↔
      X.approximationSieve K m V ∈ X.J V := by
  have key (Z : Over V) :
      (X.over V).approximationSieve (X.restrictComplex K V) m Z ∈ (X.over V).J Z ↔
        X.approximationSieve K m Z.left ∈ X.J Z.left := by
    refine (X.J.mem_over_iff _).trans
        (iff_of_eq (congrArg (· ∈ X.J Z.left) (Sieve.ext fun W g ↦ ?_)))
    exact (Sieve.overEquiv_iff _ _).trans (X.hasStrictlyPerfectApproximation_over_iff K m _)
  exact ((X.over V).isPseudoCoherentComplexFrom_iff_approximationSieve_mem _ m).trans
    ⟨fun h ↦ (key (Over.mk (𝟙 V))).1 (h _), fun h Z ↦ (key Z).2 (X.J.pullback_stable Z.hom h)⟩

/-- If `K` is `m`-pseudo-coherent, then so is `K|_V` on the ringed site `C/V`. -/
theorem isPseudoCoherentComplexFrom_restrictComplex (hK : X.IsPseudoCoherentComplexFrom K m)
    (V : X.C) : (X.over V).IsPseudoCoherentComplexFrom (X.restrictComplex K V) m :=
  (X.isPseudoCoherentComplexFrom_over_iff K m V).2
    ((X.isPseudoCoherentComplexFrom_iff_approximationSieve_mem K m).1 hK V)

/-- An `n`-pseudo-coherent complex is `i`-pseudo-coherent for `i ≥ n`. -/
theorem isPseudoCoherentComplexFrom_mono {n i : ℤ} (hK : X.IsPseudoCoherentComplexFrom K n)
    (hni : n ≤ i) : X.IsPseudoCoherentComplexFrom K i := fun U ↦
  let ⟨S, hS, h⟩ := hK U
  ⟨S, hS, fun _ f hf ↦
    let ⟨P, hP, α, hα⟩ := h f hf
    ⟨P, hP, α, CochainComplex.IsApproximation.mono hα hni⟩⟩

end AlgebraicGeometry.RingedSite

end
