/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/PseudoCoherent/LocalNature.lean,
StacksFrontier/AlgebraicGeometry/PseudoCoherentSites/RestrictionGeneral.lean,
StacksFrontier/AlgebraicGeometry/PseudoCoherentSites/SliceApproximationBridge.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; proofs through the sieve of
approximations; the statements on objects of the derived category of three files; docstrings.
-/
module

public import Preliminaries.CohomologyOnSites.Slice.Sheafification
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Preliminaries.CohomologyOnSites.PseudoCoherent.Representatives
public import Preliminaries.CohomologyOnSites.TorAmplitude.LocallyFiniteTorDimension

/-!
# Pseudo-coherence is local

Let `(C, O)` be a ringed site and `E` an object of `D(O)`. If `E` is `m`-pseudo-coherent, then so is
`E|_V` on the ringed site `C/V` for every `V`. Conversely `E` is `m`-pseudo-coherent if every object
has a covering by objects `V` such that `E|_V` is (Tag 08FU, part (3)).

## Main results

* `AlgebraicGeometry.RingedSite.isPseudoCoherentFrom_over_iff`: the condition on `E|_V` through the
  sieve of approximations.
* `AlgebraicGeometry.RingedSite.isPseudoCoherentFrom_derivedRestriction`,
  `AlgebraicGeometry.RingedSite.isPseudoCoherentFrom_of_locally`: the two directions.

## References

* [Stacks Project, Tag 08FU](https://stacks.math.columbia.edu/tag/08FU)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe w v u d d'

namespace AlgebraicGeometry.RingedSite

variable (X : RingedSite.{u, v, w})
  [∀ U : X.C, HasSheafify (X.J.over U) AddCommGrpCat.{w}]
  [∀ U : X.C, (X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]

attribute [local instance] iterHasSheafify iterWEq
  iterHasSheafifyAll iterWEqAll ovFunctorLimits ovFunctorColimits

section Instances

variable [hDer : ∀ U : X.C, HasDerivedCategory.{d'} (SheafOfModules.{w} ((ringSheaf X.O).over U))]

/-- A derived category of the modules over the restriction of `O` to `U`. -/
local instance locallyOverRingSheafHasDerivedCategory (U : X.C) :
    HasDerivedCategory.{d'} (SheafOfModules.{w} ((ringSheaf X.O).over U)) :=
  hDer U

/-- A derived category of the modules on the ringed site `C/U`. -/
local instance ovHasDerived (U : X.C) :
    HasDerivedCategory.{d'} (SheafOfModules.{w} (ringSheaf (X.over U).O)) :=
  hDer U

end Instances

attribute [local instance] locallyOverRingSheafHasDerivedCategory ovHasDerived

variable [hDer : ∀ U : X.C, HasDerivedCategory.{d'} (SheafOfModules.{w} ((ringSheaf X.O).over U))]
  {K : CochainComplex (SheafOfModules.{w} (ringSheaf X.O)) ℤ}

/-- Let `F` be an object of the derived category on `C/V` that the complex `K|_V` represents.  It is
`m`-pseudo-coherent if and only if the sieve of approximations of `K` is a covering over `V`. -/
theorem isPseudoCoherentFrom_over_iff (m : ℤ) (V : X.C)
    {F : DerivedCategory (SheafOfModules.{w} ((ringSheaf X.O).over V))}
    (e : DerivedCategory.Q.obj (X.restrictComplex K V) ≅ F) :
    (X.over V).IsPseudoCoherentFrom F m ↔ X.approximationSieve K m V ∈ X.J V :=
  ((X.over V).isPseudoCoherentFrom_iff_isPseudoCoherentComplexFrom m e).trans
    (X.isPseudoCoherentComplexFrom_over_iff K m V)

/-- Let `T` be a covering sieve of `V`. If `K|_W` is `m`-pseudo-coherent for all `W ⟶ V` in `T`,
then so is `K|_V`. -/
theorem isPseudoCoherentFrom_over_restrictComplex_of_locally
    (K : CochainComplex (SheafOfModules.{w} (ringSheaf X.O)) ℤ) (m : ℤ) (V : X.C) (T : Sieve V)
    (hT : T ∈ X.J V) (h : ∀ ⦃W : X.C⦄ (g : W ⟶ V), T g →
      (X.over W).IsPseudoCoherentFrom (DerivedCategory.Q.obj (X.restrictComplex K W)) m) :
    (X.over V).IsPseudoCoherentFrom (DerivedCategory.Q.obj (X.restrictComplex K V)) m :=
  (X.isPseudoCoherentFrom_over_iff m V (Iso.refl _)).2 <| X.approximationSieve_mem_of_locally K m T
    hT
    fun W g hg ↦ (X.isPseudoCoherentFrom_over_iff m W (Iso.refl _)).1 (h g hg)

omit hDer in
/-- For `g : W ⟶ V` the restriction of `K|_V` along `g` is `K|_W` in the derived category. -/
noncomputable def restrictComplexOverMapIso (K : CochainComplex (SheafOfModules.{w} (ringSheaf X.O))
    ℤ)
    {V W : X.C} (g : W ⟶ V) [HasDerivedCategory.{d} (SheafOfModules.{w} ((ringSheaf X.O).over V))]
    [HasDerivedCategory.{d} (SheafOfModules.{w} ((ringSheaf X.O).over W))]
    [(SheafOfModules.overMap.{w} (ringSheaf X.O) g).Additive]
    [PreservesFiniteLimits (SheafOfModules.overMap.{w} (ringSheaf X.O) g)]
    [PreservesFiniteColimits (SheafOfModules.overMap.{w} (ringSheaf X.O) g)] :
    (SheafOfModules.overMap.{w} (ringSheaf X.O) g).mapDerivedCategory.obj
        (DerivedCategory.Q.obj (X.restrictComplex K V)) ≅
      DerivedCategory.Q.obj (X.restrictComplex K W) :=
  (SheafOfModules.overMap.{w} (ringSheaf X.O) g).mapDerivedCategoryFactors.app
    (X.restrictComplex K V) ≪≫
    DerivedCategory.Q.mapIso ((DCAG.SheafOfModules.overFunctorMapComplexIso (ringSheaf X.O) g).app
        K)

variable [HasSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasDerivedCategory.{d} (SheafOfModules.{w} (ringSheaf X.O))]

/-- If the complex `K` represents `E`, then `K|_V` represents `E|_V`. -/
noncomputable def restrictComplexQIso (V : X.C)
    {E : DerivedCategory (SheafOfModules.{w} (ringSheaf X.O))} (e : DerivedCategory.Q.obj K ≅ E) :
    DerivedCategory.Q.obj (X.restrictComplex K V) ≅
      (SheafOfModules.overFunctor.{w} (ringSheaf X.O) V).mapDerivedCategory.obj E :=
  ((SheafOfModules.overFunctor.{w} (ringSheaf X.O) V).mapDerivedCategoryFactors.app K).symm ≪≫
    (SheafOfModules.overFunctor.{w} (ringSheaf X.O) V).mapDerivedCategory.mapIso e

variable (E : DerivedCategory (SheafOfModules.{w} (ringSheaf X.O)))

/-- If `E` is `m`-pseudo-coherent, then so is its restriction to the ringed site `C/V`. -/
theorem isPseudoCoherentFrom_derivedRestriction (m : ℤ) (hE : X.IsPseudoCoherentFrom E m)
    (V : X.C) :
    (X.over V).IsPseudoCoherentFrom
      ((SheafOfModules.overFunctor.{w} (ringSheaf X.O) V).mapDerivedCategory.obj E) m :=
  let ⟨K, hK, ⟨e⟩⟩ := hE
  ⟨_, X.isPseudoCoherentComplexFrom_restrictComplex K m hK V, ⟨X.restrictComplexQIso V e⟩⟩

/-- **Tag 08FU, part (3).**  If every object `U` has a covering by objects `V` such that `E|_V` is
`m`-pseudo-coherent on `C/V`, then `E` is `m`-pseudo-coherent. -/
@[stacks 08FU "part (3)"]
theorem isPseudoCoherentFrom_of_locally (m : ℤ)
    (h : ∀ U : X.C, ∃ S : Presieve U, Sieve.generate S ∈ X.J U ∧ ∀ ⦃V : X.C⦄ (f : V ⟶ U), S f →
      (X.over V).IsPseudoCoherentFrom
        ((SheafOfModules.overFunctor.{w} (ringSheaf X.O) V).mapDerivedCategory.obj E) m) :
    X.IsPseudoCoherentFrom E m := by
  let e := DerivedCategory.Q.objObjPreimageIso E
  refine ⟨_, (X.isPseudoCoherentComplexFrom_iff_approximationSieve_mem _ m).2 fun U ↦ ?_, ⟨e⟩⟩
  obtain ⟨S, hS, h⟩ := h U
  refine X.approximationSieve_mem_of_locally _ m _ hS fun V g ⟨W, a, b, hb, _⟩ ↦ ?_
  exact X.pullback_approximationSieve _ m a ▸ X.J.pullback_stable a
    ((X.isPseudoCoherentFrom_over_iff m W (X.restrictComplexQIso W e)).1 (h b hb))

/-- Suppose that every object `U` has a covering by objects `V` with a morphism in the derived
category from a strictly perfect complex to `E|_V` that is an isomorphism on cohomology in the
degrees `> m` and an epimorphism in the degree `m`. Then `E` is `m`-pseudo-coherent. -/
theorem isPseudoCoherentFrom_of_locally_isApproximation (m : ℤ)
    (h : ∀ U : X.C, ∃ S : Presieve U, Sieve.generate S ∈ X.J U ∧ ∀ ⦃V : X.C⦄ (f : V ⟶ U), S f →
      ∃ P : CochainComplex (SheafOfModules.{w} ((ringSheaf X.O).over V)) ℤ,
        IsStrictlyPerfect ((ringSheaf X.O).over V) P ∧ ∃ β : DerivedCategory.Q.obj P ⟶
            (SheafOfModules.overFunctor.{w} (ringSheaf X.O) V).mapDerivedCategory.obj E,
          (∀ j, m < j → IsIso ((DerivedCategory.homologyFunctor _ j).map β)) ∧
            Epi ((DerivedCategory.homologyFunctor _ m).map β)) :
    X.IsPseudoCoherentFrom E m :=
  X.isPseudoCoherentFrom_of_locally E m fun U ↦
    let ⟨S, hS, h⟩ := h U
    ⟨S, hS, fun V f hf ↦ let ⟨P, hP, β, hβ⟩ := h f hf
      (X.over V).isPseudoCoherentFrom_of_isApproximation
        ((X.over V).isPseudoCoherentFrom_Q_of_isStrictlyPerfect P hP m) β hβ.1 hβ.2⟩

/-- Let the objects `Y i` cover the final object. If all `E|_{Y i}` are `m`-pseudo-coherent, then so
is `E`. -/
theorem isPseudoCoherentFrom_of_coversTop (m : ℤ) {ι : Type*} {Y : ι → X.C} (hY : X.J.CoversTop Y)
    (h : ∀ i, (X.over (Y i)).IsPseudoCoherentFrom
      ((SheafOfModules.overFunctor.{w} (ringSheaf X.O) (Y i)).mapDerivedCategory.obj E) m) :
    X.IsPseudoCoherentFrom E m :=
  let e := DerivedCategory.Q.objObjPreimageIso E
  ⟨_, X.isPseudoCoherentComplexFrom_of_coversTop _ m hY fun i ↦
    (X.isPseudoCoherentFrom_over_iff m _ (X.restrictComplexQIso _ e)).1 (h i), ⟨e⟩⟩

end AlgebraicGeometry.RingedSite

end
