/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/EffectiveCartierIdealDualTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import Preliminaries.CohomologyOnSites.StrictlyPerfect.Truncations
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.EffectiveCartierDerivedSheafHomIso
public import Preliminaries.CohomologyOnSites.InternalHom.StrictlyPerfectInduction
public import Preliminaries.CohomologyOnSites.Perfect.DualTensorSheafHom
public import Preliminaries.CohomologyOnSites.Perfect.DualityPairing
public import Preliminaries.CohomologyOnSites.Perfect.InvertibleObjects
public import Preliminaries.DerivedCategories.HomotopyColimitCoprojections

/-!
# The structure sheaf of an effective Cartier divisor is perfect

On a ringed site, a module that is the cokernel of an injective map of invertible modules is a
perfect object of the derived category.  So `i_* 𝒪_D` is perfect for an effective Cartier divisor
`i : D ⟶ X`, and `R𝓗om(i_* 𝒪_D, K) ≅ K ⊗^L (i_* 𝒩)[-1]` for the normal sheaf `𝒩`.

## Main definitions

* `AlgebraicGeometry.RingedSite.summandSieve`: the arrows over whose source a module is a direct
  summand of a finite free one.
* `DCAG.Divisors.divisorQuotientDualTensorIso`: the isomorphism `R𝓗om(i_* 𝒪_D, K) ≅ K ⊗^L (i_*
  𝒩)[-1]`.

## Main results

* `AlgebraicGeometry.RingedSite.isPerfect_singleFunctor_of_shortExact_isInvertible`: the cokernel
  of an injective map of invertible modules is perfect.
* `DCAG.Divisors.isPerfect_singleFunctor_idealShortComplex_X₃`: `i_* 𝒪_D` is perfect.

## References

* [Stacks Project, Tag 08DQ](https://stacks.math.columbia.edu/tag/08DQ)
* [Stacks Project, Tag 08FM](https://stacks.math.columbia.edu/tag/08FM)
* [Stacks Project, Tag 0AA4](https://stacks.math.columbia.edu/tag/0AA4)
* [Stacks Project, Tag 0B8N](https://stacks.math.columbia.edu/tag/0B8N)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Opposite RingedSpaceModuleAdjunction

attribute [local instance 10000] HasDerivedCategory.standard

universe u d

namespace AlgebraicGeometry.RingedSite

section Single

variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C} (R : Sheaf J RingCat.{u})
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- A direct summand of a finite free module, placed in one degree, is a strictly perfect complex.
-/
theorem isStrictlyPerfect_single (k : ℤ) {M : SheafOfModules.{u} R}
    (hM : IsDirectSummandOfFiniteFree R M) :
    IsStrictlyPerfect R ((HomologicalComplex.single (SheafOfModules.{u} R)
      (ComplexShape.up ℤ) k).obj M) where
  bounded := (Set.finite_singleton k).subset (fun i hi ↦ by
    by_contra hik
    exact hi (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) k M i hik))
  termDirectSummand i := by
    by_cases hik : i = k
    · subst hik
      exact IsDirectSummandOfFiniteFree.of_iso R
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) i M) hM
    · exact .of_isZero (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) k M i hik)

end Single

section Perfect

variable (X : RingedSite.{u, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ V : X.C, HasSheafify (X.J.over V) AddCommGrpCat.{u}]
  [∀ V : X.C, (X.J.over V).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The sieve of the arrows over whose source `M` restricts to a direct summand of a finite free
module. -/
def summandSieve (M : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
    (U : X.C) : Sieve U where
  arrows W _ := IsDirectSummandOfFiniteFree ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over W)
    (M.over W)
  downward_closed hf g := InvertibleDerived.isDirectSummandOfFiniteFree_over g hf

/-- An invertible module is locally a direct summand of a finite free module ([Stacks, Tag 0B8N]).
-/
theorem summandSieve_mem_of_isInvertible
    (M : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
    [DCAG.SheafOfModules.IsInvertible X.O.obj
      (DCAG.SheafOfModules.Tensor.ringSheaf X.O).property M] (U : X.C) :
    summandSieve X M U ∈ X.J U := by
  refine X.J.superset_covering ?_
    (DCAG.SheafOfModules.coversTop_invertibleSummandObj X.O.obj
      (DCAG.SheafOfModules.Tensor.ringSheaf X.O).property M U)
  rintro W f ⟨j, ⟨g⟩⟩
  exact InvertibleDerived.isDirectSummandOfFiniteFree_over g
    (.of_retract (DCAG.SheafOfModules.invertibleSummandRetract j) (.free _))

/-- Sheaves of modules have binary biproducts. -/
local instance hasBinaryBiproducts_sheafOfModules
    {C' : Type u} [Category.{u} C'] {J' : GrothendieckTopology C'} (R : Sheaf J' RingCat.{u}) :
    HasBinaryBiproducts (SheafOfModules.{u} R) :=
  ⟨fun P Q ↦ HasBinaryBiproduct.of_hasBinaryProduct P Q⟩

omit [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- The cone of a map of two modules that are locally direct summands of finite free modules is a
perfect complex ([Stacks, Tag 08FM]). -/
theorem isPerfectComplex_mappingCone_single (k : ℤ)
    {A B : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)} (f : A ⟶ B)
    (hA : ∀ U : X.C, summandSieve X A U ∈ X.J U)
    (hB : ∀ U : X.C, summandSieve X B U ∈ X.J U) :
    X.IsPerfectComplex (CochainComplex.mappingCone
      ((HomologicalComplex.single (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
        (ComplexShape.up ℤ) k).map f)) := by
  refine InvertibleDerived.isPerfectComplex_of_strictlyPerfectSieve _ fun U ↦ ?_
  refine X.J.superset_covering ?_ (X.J.intersection_covering (hA U) (hB U))
  intro W g hg
  have hA' : IsStrictlyPerfect ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over W)
      (X.restrictComplex ((HomologicalComplex.single (SheafOfModules.{u}
        (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
        (ComplexShape.up ℤ) k).obj A) W) :=
    InvertibleDerived.isStrictlyPerfect_of_iso _ (restrictSingleIso X A W k).symm
      (isStrictlyPerfect_single _ k hg.1)
  have hB' : IsStrictlyPerfect ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over W)
      (X.restrictComplex ((HomologicalComplex.single (SheafOfModules.{u}
        (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
        (ComplexShape.up ℤ) k).obj B) W) :=
    InvertibleDerived.isStrictlyPerfect_of_iso _ (restrictSingleIso X B W k).symm
      (isStrictlyPerfect_single _ k hg.2)
  exact InvertibleDerived.isStrictlyPerfect_of_iso _
    (HomologicalComplex.homotopyCofiber.mapHomologicalComplexObjIso _
      (SheafOfModules.overFunctor.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) W)).symm
    (mappingCone_isStrictlyPerfect ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over W) _ hA' hB')

variable [HasDerivedCategory.{d} (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))]

/-- The third term of a short exact sequence of modules whose first two terms are invertible is a
perfect object of the derived category. -/
theorem isPerfect_singleFunctor_of_shortExact_isInvertible
    (S : ShortComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)))
    (hS : S.ShortExact)
    [DCAG.SheafOfModules.IsInvertible X.O.obj
      (DCAG.SheafOfModules.Tensor.ringSheaf X.O).property S.X₁]
    [DCAG.SheafOfModules.IsInvertible X.O.obj
      (DCAG.SheafOfModules.Tensor.ringSheaf X.O).property S.X₂] :
    X.IsPerfect
      ((DerivedCategory.singleFunctor (SheafOfModules.{u}
        (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) 0).obj S.X₃) := by
  have hS' := hS.map_of_exact (HomologicalComplex.single (SheafOfModules.{u}
    (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
    (ComplexShape.up ℤ) 0)
  have := CochainComplex.mappingCone.quasiIso_descShortComplex (S := _) hS'
  let g := DerivedCategory.Q.map (CochainComplex.mappingCone.descShortComplex
    (S.map (HomologicalComplex.single (SheafOfModules.{u}
      (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) (ComplexShape.up ℤ) 0)))
  have : IsIso g := by
    rw [DerivedCategory.isIso_Q_map_iff_quasiIso]
    infer_instance
  let e := asIso g
  exact ⟨_, isPerfectComplex_mappingCone_single X 0 S.f
    (summandSieve_mem_of_isInvertible X S.X₁) (summandSieve_mem_of_isInvertible X S.X₂), ⟨e⟩⟩

end Perfect

end AlgebraicGeometry.RingedSite

namespace DCAG.Divisors

variable {X : Scheme.{u}} (D : X.IdealSheafData) [IsEffectiveCartierDivisor D]

/-- The ideal sheaf of an effective Cartier divisor is invertible. -/
local instance isInvertible_idealShortComplex_X₁ :
    DCAG.SheafOfModules.IsInvertible (DCAG.SheafOfModules.ringedSite X.sheaf).O.obj
      (DCAG.SheafOfModules.Tensor.ringSheaf (DCAG.SheafOfModules.ringedSite X.sheaf).O).property
      (idealShortComplex D).X₁ :=
  isTensorInvertible_negativeTwist D

/-- The structure sheaf, the second term of the ideal sequence, is invertible. -/
local instance isInvertible_idealShortComplex_X₂ :
    DCAG.SheafOfModules.IsInvertible (DCAG.SheafOfModules.ringedSite X.sheaf).O.obj
      (DCAG.SheafOfModules.Tensor.ringSheaf (DCAG.SheafOfModules.ringedSite X.sheaf).O).property
      (idealShortComplex D).X₂ :=
  DCAG.SheafOfModules.isInvertible_unit _ _

/-- For an effective Cartier divisor `i : D ⟶ X`, the module `i_* 𝒪_D` is a perfect object of
`D(𝒪_X)`. -/
theorem isPerfect_singleFunctor_idealShortComplex_X₃ :
    (DCAG.SheafOfModules.ringedSite X.sheaf).IsPerfect
      ((DerivedCategory.singleFunctor X.Modules 0).obj (idealShortComplex D).X₃) :=
  AlgebraicGeometry.RingedSite.isPerfect_singleFunctor_of_shortExact_isInvertible
    (DCAG.SheafOfModules.ringedSite X.sheaf) (idealShortComplex D)
    (idealShortComplex_shortExact D)

/-- `R𝓗om(i_* 𝒪_D, K) ≅ K ⊗^L (i_* 𝒩)[-1]` for all `K` in `D(𝒪_X)`, where `𝒩` is the normal sheaf
of the effective Cartier divisor `D`.  See [Stacks, Tags 0AA4, 08DQ]. -/
def divisorQuotientDualTensorIso (K : DerivedCategory X.Modules) :
    ((AlgebraicGeometry.RingedSite.derivedSheafHomBifunctor
          (DCAG.SheafOfModules.ringedSite X.sheaf)).obj
        (op ((DerivedCategory.singleFunctor X.Modules 0).obj (idealShortComplex D).X₃))).obj K ≅
      ((DCAG.SheafOfModules.derivedTensorProductFunctor
          (DCAG.SheafOfModules.ringedSite X.sheaf)).obj K).obj
        ((DerivedCategory.singleFunctor X.Modules 1).obj (normalShortComplex D).X₃) := by
  let G : DerivedCategory X.Modules ⥤ DerivedCategory X.Modules :=
    (DCAG.SheafOfModules.derivedTensorProductFunctor
      (DCAG.SheafOfModules.ringedSite X.sheaf)).obj K
  exact (AlgebraicGeometry.RingedSite.derivedDualTensorSheafHomIso
      (DCAG.SheafOfModules.ringedSite X.sheaf)
      ((DerivedCategory.singleFunctor X.Modules 0).obj (idealShortComplex D).X₃) K
      (isPerfect_singleFunctor_idealShortComplex_X₃ D)).symm ≪≫
    G.mapIso (idealDerivedSheafHomIso D)

end DCAG.Divisors
