/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/Leray/GrothendieckSequenceAbuts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.HomologicalAlgebra.AbutsToTransport
public import Preliminaries.HomologicalAlgebra.SpectralObjectConvergence
public import Preliminaries.HomologicalAlgebra.SpectralObjectFunctor
public import Preliminaries.HomologicalAlgebra.AbutsTo
public import Preliminaries.CohomologyOfSheaves.Leray.FunctorialSpectralObject
public import Preliminaries.CohomologyOfSheaves.Leray.ModuleSheafSpectralSequence
public import Preliminaries.DerivedCategories.CartanEilenbergResolutions.Basic
public import Mathlib.CategoryTheory.Abelian.Exact
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.AcyclicResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.DeltaFunctor
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Preliminaries.DerivedCategories.DefinedAt
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Exactness
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Leray
public import Preliminaries.DerivedCategories.HomotopyCategory.DegreewiseSplit
public import Preliminaries.DerivedCategories.MapTotalComplex
public import Preliminaries.HomologicalAlgebra.Homology.TotalComplexQuasiIso
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Filtration
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Convergence
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import Preliminaries.DerivedCategories.DerivedCategory.CompositionOfRightDerivedFunctors
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The Grothendieck spectral sequence abuts to the cohomology of the composite

[Stacks, Tag 015N] produces, for additive functors `F : 𝒜 ⥤ ℬ` and `G : ℬ ⥤ 𝒞` with `F(I)` right
acyclic for `G` at every injective `I`, and for every `X` in `D⁺(𝒜)`, a filtered complex `K` of
`𝒞` with `H^n(K) ≅ H^n(R(G ∘ F)(X))` and a spectral sequence `E` with
`E_2^{p,q} ≅ R^pG(H^q(RF(X)))`.  Its convergence conclusions are the raw equalities (012S) and
(012T) of [Stacks, Tag 012W] together with finiteness of the filtration induced on cohomology.

This file converts those into the single clause a consumer of a spectral sequence usually wants:
that `E` **abuts** to `H^*(K)` in the sense of
`CategoryTheory.SpectralSequence.AbutsTo` -- there is a finite decreasing filtration of each
`H^n(K)` whose graded pieces are the terms `E_∞^{p,n-p}` of the infinity page.  This is the
convergence clause of [Stacks, Tag 01F2] for the spectral sequence of [Stacks, Tag 015N].

The conversion is `CochainComplex.Filtered.abutsTo_of_isDegreewiseFinite`, whose only hypothesis
beyond the `(Fil, Z, D, E, hE)` presentation is that the filtration of `K` be finite in each
degree.  [Stacks, Tag 015N] records exactly that as a conclusion, its `K` being the second
total filtration of `G(I)` for a Cartan-Eilenberg resolution `I`, which is degreewise finite by
`HomologicalComplex₂.isDegreewiseFinite_totalFiltration₂`.  So no hypothesis is added here: the
abutment clause is available on the same hypotheses as [Stacks, Tag 015N] itself.

## Main results

* `CategoryTheory.Abelian.SpectralObject.abutsTo_spectralSequence'` and
  `CategoryTheory.Abelian.SpectralObject.abutsTo_spectralSequenceFunctor_obj`: the convergence
  theorem of `Preliminaries.HomologicalAlgebra.SpectralObjectConvergence` packaged
  as `CategoryTheory.SpectralSequence.AbutsTo`, for the value of the spectral sequence functor.
* `DCAG.Cohomology.LerayTruncation.abutsTo_spectralSequence_cohomologySpectralObjectFunctor_obj`:
  **the spectral sequence of the truncation tower of `RG` abuts to `H^*(RG(K))`**, for a *named*
  spectral sequence rather than an existentially quantified one.
* `DCAG.Cohomology.LerayModules.abutsTo_lerayCohomologySpectralObject`: the same for the Leray
  spectral object of a morphism of ringed spaces.

## Implementation notes

* Two forms of the abutment are given.  The first is stated for `fun n => K.X.homology n`, the
  cohomology of the filtered complex itself, with the identification of that with
  `H^n(R(G ∘ F)(X))` carried alongside, exactly as in [Stacks, Tag 015N].  The second transports
  it onto `fun n => H^n(R(G ∘ F)(X))` along those identifications, by
  `CategoryTheory.SpectralSequence.AbutsTo.of_nonempty_iso`: moving the witnessing filtration
  across an isomorphism of its ambient object needs `Subobject.mapIsoToOrderIso` together with
  compatibility of `Subobject.ofLE` and `Subobject.map`, which is
  `CategoryTheory.Subobject.ofLE_map_comp_mapObjIso_hom`.
* That transport is abstract in the spectral sequence, so it applies verbatim to a sequence
  produced by a functor `D⁺(𝒜) ⥤ E₂CohomologicalSpectralSequence 𝒞` -- the shape in which
  [Stacks, Tag 01F2] states its convergence clause -- and not only to the `E` obtained here.
* The presentation data `Fil`, `Z` and `D` are universally quantified, as in
  [Stacks, Tag 015N], so a consumer which has already fixed a presentation can use it; the
  fourth datum `FH` of [Stacks, Tag 015N], the filtration induced on cohomology, is not
  quantified because abutment does not refer to it -- the filtration witnessing abutment is
  `CochainComplex.Filtered.inducedFiltrationStep`, chosen inside the proof.
* Two routes to convergence appear here.  The first, in
  `CategoryTheory.Functor.exists_abutsTo_spectralSequence_rightDerivedFunctorPlus_comp`, goes
  through the filtered complex of [Stacks, Tag 015N] and so can only produce an *existentially
  quantified* spectral sequence.  The second, from
  `Preliminaries.HomologicalAlgebra.SpectralObjectConvergence`, proves convergence
  directly for the spectral sequence of a bounded spectral object, which names the spectral
  sequence: it is the value of a functor.  The two spectral sequences are not identified here --
  that would be a comparison theorem -- and neither is needed for the other.
* The spectral sequence is a `CohomologicalSpectralSequence 𝒞 0`.  A consumer whose spectral
  sequence starts at the second page, as [Stacks, Tag 01F2] does, transports the conclusion
  along `CategoryTheory.SpectralSequence.AbutsTo.shiftStart`.

## References

* [Stacks Project, Tag 01F2](https://stacks.math.columbia.edu/tag/01F2)
* [Stacks Project, Tag 015N](https://stacks.math.columbia.edu/tag/015N)
* [Stacks Project, Tag 012W](https://stacks.math.columbia.edu/tag/012W)
-/

@[expose] public section

universe w w' w'' v v' v'' u u' u''

open CategoryTheory CategoryTheory.Limits Opposite

namespace CategoryTheory.Abelian.SpectralObject

variable {D : Type u} [Category.{v} D] [Abelian D]

/-- **The abutment clause for the spectral sequence functor.**  The spectral sequence of a
bounded spectral object `X` abuts to `n ↦ H^n(⊥ ≤ ⊤)` when it is read as the value at `X` of
`spectralSequenceFunctor coreE₂Cohomological`, the form in which the convergence of a
functorially produced spectral sequence is stated. -/
theorem abutsTo_spectralSequenceFunctor_obj (X : SpectralObject D EInt) [X.IsBounded] :
    SpectralSequence.AbutsTo
      ((E₂SpectralSequenceFunctor D).obj X) X.abutment :=
  X.abutsTo_spectralSequence

end CategoryTheory.Abelian.SpectralObject

namespace DCAG.Cohomology.LerayTruncation

attribute [local instance] HasDerivedCategory.standard

attribute [local instance] commShiftRightDerivedFunctorPlus isTriangulatedRightDerivedFunctorPlus

section Generic

variable {B : Type u} {C : Type u'} [Category.{v} B] [Category.{v'} C] [Abelian B] [Abelian C]
  [HasDerivedCategory.{w} B] [HasDerivedCategory.{w'} C]

/-- **The cohomology spectral object of a left `t`-exact triangulated functor is bounded.**  For
`Φ : D⁺(ℬ) ⥤ D⁺(𝒞)` which moves cohomology to the right -- `Y` concentrated in degrees `≥ m`
implies `Φ(Y)` concentrated in degrees `≥ m` -- and `K` in `D⁺(ℬ)`, the spectral object
`cohomologySpectralObjectFunctor Φ` at `K` is bounded in the sense of
`CategoryTheory.Abelian.SpectralObject.IsBounded`.

The two bounds come from the two sides of `K`'s truncation tower.  Below: `K` lies in degrees
`≥ m` for some `m` because it is an object of `D⁺(ℬ)`, so `τ^{<j} K` is zero for `j ≤ m`
(`isZero_eTruncLT_obj_obj`) and `H^n(Φ(τ^{≥i} τ^{<j} K))` vanishes for every `i`.  Above:
`τ^{≥i} Z` lies in degrees `≥ n + 1` whenever `n + 1 ≤ i` (`isGE_eTruncGE_obj_obj`), hence so
does its image under `Φ`, and `H^n` of an object in degrees `≥ n + 1` vanishes. -/
lemma isBounded_cohomologySpectralObjectFunctor_obj
    (Φ : DerivedCategory.Plus B ⥤ DerivedCategory.Plus C) [Φ.CommShift ℤ] [Φ.IsTriangulated]
    (hΦ : ∀ (Y : DerivedCategory.Plus B) (m : ℤ), DerivedCategory.Plus.IsGE Y m →
      DerivedCategory.Plus.IsGE (Φ.obj Y) m)
    (K : DerivedCategory.Plus B) :
    ((cohomologySpectralObjectFunctor Φ).obj K).IsBounded where
  exists_isZero_of_le n := by
    obtain ⟨m, hm⟩ : ∃ m : ℤ, DerivedCategory.Plus.IsGE K m :=
      ⟨K.2.choose, (DerivedCategory.Plus.isGE_ι_obj_iff _ _).1 K.2.choose_spec⟩
    refine ⟨m, fun i j hij hj ↦ ?_⟩
    change IsZero ((DerivedCategory.Plus.homologyFunctor C n).obj
      (Φ.obj ((DerivedCategory.Plus.TStructure.t.eTruncGE.obj i).obj
        ((DerivedCategory.Plus.TStructure.t.eTruncLT.obj j).obj K))))
    exact Functor.map_isZero _ (Functor.map_isZero _ (Functor.map_isZero _
      (DerivedCategory.Plus.TStructure.t.isZero_eTruncLT_obj_obj K m j hj)))
  exists_isZero_of_ge n := by
    refine ⟨n + 1, fun i j hij hi ↦ ?_⟩
    change IsZero ((DerivedCategory.Plus.homologyFunctor C n).obj
      (Φ.obj ((DerivedCategory.Plus.TStructure.t.eTruncGE.obj i).obj
        ((DerivedCategory.Plus.TStructure.t.eTruncLT.obj j).obj K))))
    have h₁ : DerivedCategory.Plus.IsGE
        ((DerivedCategory.Plus.TStructure.t.eTruncGE.obj i).obj
          ((DerivedCategory.Plus.TStructure.t.eTruncLT.obj j).obj K)) (n + 1) :=
      DerivedCategory.Plus.TStructure.t.isGE_eTruncGE_obj_obj (n + 1) i hi _
    have := hΦ _ _ h₁
    exact DerivedCategory.Plus.isZero_homology_of_isGE _ (n + 1) n (by lia)

/-- **The cohomology spectral object of a right derived functor is bounded.**  A right derived
functor is left `t`-exact -- `CategoryTheory.Functor.isGE_rightDerivedFunctorPlus_obj`, which is
[Stacks, Tag 05TC](1) -- so no hypothesis beyond additivity of `G` and enough injectives in its
source is needed. -/
lemma isBounded_cohomologySpectralObjectFunctor_rightDerivedFunctorPlus_obj
    (G : B ⥤ C) [G.Additive] [EnoughInjectives B] (K : DerivedCategory.Plus B) :
    ((cohomologySpectralObjectFunctor G.rightDerivedFunctorPlus).obj K).IsBounded :=
  isBounded_cohomologySpectralObjectFunctor_obj _
    (fun Y m hm ↦ have := hm; Functor.isGE_rightDerivedFunctorPlus_obj G Y m) K

/-- **The spectral sequence of the truncation tower of `RG` abuts to `H^*(RG(K))`.**  For `G`
additive with enough injectives in its source and `K` in `D⁺(ℬ)`, the `E₂`-cohomological
spectral sequence attached to the spectral object `cohomologySpectralObjectFunctor
G.rightDerivedFunctorPlus` at `K` abuts to `n ↦ H^n(RG(K))`.

This is the convergence clause for the **chosen** spectral sequence -- the value at that
spectral object of the functor
`CategoryTheory.Abelian.SpectralObject.E₂SpectralSequenceFunctor` -- and not for an
existentially quantified one, which is what distinguishes it from
`DCAG.Cohomology.LerayModules.exists_abutsTo_leray`.  Its abutment family is the one asked
for on the nose: `cohomologySpectralObjectFunctor`'s `H^n(⊥ ≤ ⊤)` **is**
`H^n(RG(K))`, because `τ^{<⊤}` and `τ^{≥⊥}` are the identity. -/
theorem abutsTo_spectralSequence_cohomologySpectralObjectFunctor_obj
    (G : B ⥤ C) [G.Additive] [EnoughInjectives B] (K : DerivedCategory.Plus B) :
    SpectralSequence.AbutsTo
      ((Abelian.SpectralObject.E₂SpectralSequenceFunctor C).obj
        ((cohomologySpectralObjectFunctor G.rightDerivedFunctorPlus).obj K))
      (fun n : ℤ ↦ (DerivedCategory.Plus.homologyFunctor C n).obj
        (G.rightDerivedFunctorPlus.obj K)) :=
  have := isBounded_cohomologySpectralObjectFunctor_rightDerivedFunctorPlus_obj G K
  Abelian.SpectralObject.abutsTo_spectralSequenceFunctor_obj _

end Generic

end DCAG.Cohomology.LerayTruncation

namespace DCAG.Cohomology.LerayModules

open AlgebraicGeometry TopologicalSpace RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedPushforwardSections

attribute [local instance] HasDerivedCategory.standard

-- The cheap instance deriving pointwise right derivability from `EnoughInjectives` is given
-- precedence over the one that would set about proving termwise injectivity of an unknown complex.
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

-- Abelianness of sheaves of modules and additivity of sections and of the direct image are not
-- instances in scope here; these lines enable them rather than restate them.
attribute [local instance] DCAG.Cohomology.PushforwardAcyclic.sheafOfModules_abelian
  evaluationAdditive DCAG.Cohomology.DerivedPushforwardSections.modulePushforward_additive

/-- **The Leray spectral sequence of the truncation tower abuts to the hypercohomology of the
source.**  For a morphism of ringed spaces `f : X ⟶ Y` and `K` in `D⁺(Mod(𝒪_X))`, the
`E₂`-cohomological spectral sequence attached to
`DCAG.Cohomology.LerayTruncation.lerayCohomologySpectralObject f` at `K` -- whose second page
is `H^{p+q}(RΓ(Y, τ^{≥q} τ^{<q+1} Rf_* K))` by
`DCAG.Cohomology.LerayTruncation.lerayPageTwoXIso` -- abuts to `n ↦ H^n(RΓ(Y, Rf_* K))`.

Unlike `exists_abutsTo_leray`, the spectral sequence here is **not** existentially quantified:
it is the value at `(lerayCohomologySpectralObject f).obj K` of the functor
`CategoryTheory.Abelian.SpectralObject.E₂SpectralSequenceFunctor`, which is the chosen functor
of the convergence clause of [Stacks, Tag 01F2].  This is
`DCAG.Cohomology.LerayTruncation.abutsTo_spectralSequence_cohomologySpectralObjectFunctor_obj`
for `G = Γ(Y, -)` at the object `Rf_* K`, the spectral object being that composite by
definition. -/
theorem abutsTo_lerayCohomologySpectralObject {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
    (K : DerivedCategory.Plus (SheafOfModules.{u} (structureSheafRing X))) :
    SpectralSequence.AbutsTo
      ((Abelian.SpectralObject.E₂SpectralSequenceFunctor
          (ModuleCat.{u} ((structureSheafRing Y).obj.obj (op (⊤ : Opens Y.carrier))))).obj
        ((DCAG.Cohomology.LerayTruncation.lerayCohomologySpectralObject f).obj K))
      (fun n : ℤ ↦ (DerivedCategory.Plus.homologyFunctor _ n).obj
        ((SheafOfModules.evaluation (structureSheafRing Y)
            (op (⊤ : Opens Y.carrier))).rightDerivedFunctorPlus.obj
          ((modulePushforward f).rightDerivedFunctorPlus.obj K))) :=
  DCAG.Cohomology.LerayTruncation.abutsTo_spectralSequence_cohomologySpectralObjectFunctor_obj
    _ _

end DCAG.Cohomology.LerayModules

end
