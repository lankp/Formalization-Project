/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.AffineDerivedPushforwardPullbackTensor
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedSheafHom
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomCoproducts
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedSheafHomShiftedUnit

/-!
# The derived internal Hom of an algebraic space out of a sum of shifts of the structure sheaf

For an algebraic space `X` and `G ∈ D(𝒪_X)`, the functor `R𝓗om(-, G)` turns countably infinite
direct sums into products, and `R𝓗om(𝒪_X[-n], G) ≅ G[n]`.  Both statements are AxiomMath's on the
ringed site that models `X`, read through the derived equivalence with the model.

## Main definitions

* `AlgebraicGeometry.Space.sheafHomSingleUnitIso X n G`: `R𝓗om(𝒪_X[-n], G) ≅ G[n]`.

## Main results

* `AlgebraicGeometry.Space.preservesLimitsOfShape_smallEtaleDerivedSheafHom_flip`: the functor
  `R𝓗om(-, G) : D(𝒪_X)ᵒᵖ ⥤ D(𝒪_X)` preserves countably infinite products.

## References

* [Stacks Project, Tag 0A0A](https://stacks.math.columbia.edu/tag/0A0A)
* [Stacks Project, Tag 08DH](https://stacks.math.columbia.edu/tag/08DH)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry

attribute [local instance 10000] HasDerivedCategory.standard

/-- **`R𝓗om(-, E)` turns countably infinite direct sums into products** on a ringed site:
AxiomMath's `RingedSite.preservesLimit_derivedSheafHom_flip`, for families indexed by any
denumerable type. -/
theorem RingedSite.preservesLimitsOfShape_derivedSheafHom_flip (X : RingedSite.{u, u, u})
    (J : Type) [Denumerable J]
    (E : DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))) :
    PreservesLimitsOfShape (Discrete J) ((derivedSheafHomBifunctor X).flip.obj E) := by
  have : PreservesLimitsOfShape (Discrete ℕ) ((derivedSheafHomBifunctor X).flip.obj E) := by
    refine ⟨fun {K} ↦ ?_⟩
    have := preservesLimit_derivedSheafHom_flip X (fun n ↦ (K.obj ⟨n⟩).unop) E
    exact preservesLimit_of_iso_diagram _ (K₁ := Discrete.functor fun n ↦ op (K.obj ⟨n⟩).unop)
      (Discrete.natIso fun _ ↦ Iso.refl _)
  exact preservesLimitsOfShape_of_equiv (Discrete.equivalence (Denumerable.eqv J)).symm _

namespace Space

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} (X : AlgebraicSpaces B S hS)

/-- **`R𝓗om(-, G)` turns countably infinite direct sums into products** on an algebraic space. -/
theorem preservesLimitsOfShape_smallEtaleDerivedSheafHom_flip (J : Type) [Denumerable J]
    (G : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))) :
    PreservesLimitsOfShape (Discrete J) ((smallEtaleDerivedSheafHom B S hS X).flip.obj G) := by
  have := RingedSite.preservesLimitsOfShape_derivedSheafHom_flip
    (smallEtaleModelRingedSite B S hS X.1 X.2) J
    ((smallEtaleModelDerivedEquivalence B S hS X).functor.obj G)
  exact inferInstanceAs (PreservesLimitsOfShape (Discrete J)
    ((smallEtaleModelDerivedEquivalence B S hS X).functor.op ⋙
      (RingedSite.derivedSheafHomBifunctor (smallEtaleModelRingedSite B S hS X.1 X.2)).flip.obj
        ((smallEtaleModelDerivedEquivalence B S hS X).functor.obj G) ⋙
          (smallEtaleModelDerivedEquivalence B S hS X).inverse))

/-- The functor `R𝓗om(-, G)` is additive. -/
theorem additive_smallEtaleDerivedSheafHom_flip
    (G : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))) :
    ((smallEtaleDerivedSheafHom B S hS X).flip.obj G).Additive :=
  have : (smallEtaleModelDerivedEquivalence B S hS X).functor.Additive :=
    inferInstanceAs (smallEtaleModelModulesEquivalence B S hS X).functor.mapDerivedCategory.Additive
  inferInstanceAs ((smallEtaleModelDerivedEquivalence B S hS X).functor.op ⋙
    (RingedSite.derivedSheafHomBifunctor (smallEtaleModelRingedSite B S hS X.1 X.2)).flip.obj
      ((smallEtaleModelDerivedEquivalence B S hS X).functor.obj G) ⋙
        (smallEtaleModelDerivedEquivalence B S hS X).inverse).Additive

/-- **`R𝓗om(𝒪_X[-n], G) ≅ G[n]`**, where `𝒪_X[-n]` is the structure sheaf placed in degree `n`
(Stacks 08DH and the commutation of `R𝓗om` with the shifts). -/
def sheafHomSingleUnitIso (n : ℤ)
    (G : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))) :
    ((smallEtaleDerivedSheafHom B S hS X).obj (op ((DerivedCategory.singleFunctor _ n).obj
      (SheafOfModules.unit (ringedToposStructureRingSheaf B S hS X))))).obj G ≅ G⟦n⟧ :=
  let F := (smallEtaleModelModulesEquivalence B S hS X).functor.mapDerivedCategory
  let O := SheafOfModules.unit (ringedToposStructureRingSheaf B S hS X)
  let u : F.obj ((DerivedCategory.singleFunctor _ n).obj O) ≅
      (RingedSite.derivedStructureSheaf (smallEtaleModelRingedSite B S hS X.1 X.2))⟦-n⟧ :=
    ((smallEtaleModelModulesEquivalence B S hS X).functor.mapDerivedCategorySingleFunctor n).app
      O ≪≫ (DerivedCategory.singleFunctor _ n).mapIso (smallEtaleModelModulesUnitIso B S hS X) ≪≫
        ((DerivedCategory.singleFunctors _).shiftIso (-n) n 0 (by simp)).symm.app _
  (smallEtaleModelDerivedEquivalence B S hS X).inverse.mapIso
      (((RingedSite.derivedSheafHomBifunctor _).mapIso u.symm.op).app (F.obj G) ≪≫
        (RingedSite.derivedSheafHomShiftedUnitIso _ (-n)).app (F.obj G) ≪≫
          (eqToIso (congrArg (shiftFunctor _) (neg_neg n))).app _ ≪≫
            (F.commShiftIso n).symm.app G) ≪≫
    (smallEtaleModelDerivedEquivalence B S hS X).unitIso.symm.app _

end Space

end AlgebraicGeometry
