/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/PerfectComplexes/
ComponentwiseInvertibilityOnStrictlyPerfect.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Basic.Finite.Sum
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.FiniteFreeSummands
public import Preliminaries.DerivedCategories.ComponentwiseInvertibility
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedComplexInduction
public import Preliminaries.SheavesOnSpaces.RingedSpace.SheafifyOpens

/-!
# Natural transformations on strictly perfect complexes

## Main results

* `DCAG.Cohomology.StrictlyPerfectInvertibility.isIso_app_of_isStrictlyPerfect`: a natural
  transformation of exact functors out of `D(𝒪_X)` that is an isomorphism at the shifts of `𝒪_X` in
  every degree is an isomorphism at the strictly perfect complexes.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open StrictlyPerfect
open DCAG.CategoryTheory.ComponentwiseInvertibility
open DCAG.DerivedCategory.BoundedInduction

universe u

namespace DCAG.Cohomology.StrictlyPerfectInvertibility

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] DCAG.Topology.RingedSpaceSheafifyOpens.opensHasSheafifyAddCommGrpCat
  DCAG.Topology.RingedSpaceSheafifyOpens.opensWEqualsLocallyBijectiveAddCommGrpCat

/-- Let `α : F ⟶ G` be a natural transformation of exact functors out of `D(𝒪_X)` that is an
isomorphism at every shift of `𝒪_X` in every degree. Then it is an isomorphism at every shift of
every strictly perfect complex. -/
theorem isIso_app_of_isStrictlyPerfect {X : RingedSpace.{u, u}} {D : Type*} [Category* D]
    [HasShift D ℤ] [Preadditive D] [HasZeroObject D] [HasFiniteBiproducts D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    (F G : DerivedCategory (OXMod.{u, u} X) ⥤ D)
    (hFs : F.CommShift ℤ) (hGs : G.CommShift ℤ)
    (hFt : letI := hFs; F.IsTriangulated) (hGt : letI := hGs; G.IsTriangulated) (α : F ⟶ G)
    (hunit : ∀ i n : ℤ, IsIso (α.app
      (((DerivedCategory.singleFunctor (OXMod.{u, u} X) i).obj (structureModule X))⟦n⟧)))
    (K : CochainComplex (OXMod.{u, u} X) ℤ) (hK : IsStrictlyPerfect K) :
    ∀ n : ℤ, IsIso (α.app ((DerivedCategory.Q.obj K)⟦n⟧)) := by
  let := hFs
  let := hGs
  have := hFt
  have := hGt
  apply property_of_bounded_complex (fun A ↦ ∀ n : ℤ, IsIso (α.app (A⟦n⟧)))
  · intro A B e h n
    exact (α.isIso_app_iff_of_iso ((shiftFunctor _ n).mapIso e)).mp (h n)
  · intro A hA n
    exact IsZero.isIso (F.map_isZero ((shiftFunctor _ n).map_isZero hA))
      (G.map_isZero ((shiftFunctor _ n).map_isZero hA)) _
  · intro S hS h₁ h₃
    exact isIso_app_middle_of_all_shifts F G α (DerivedCategory.triangleOfSES hS)
      (DerivedCategory.triangleOfSES_distinguished hS) h₁ h₃
  · exact hK.bounded
  · intro i n
    let H := DerivedCategory.singleFunctor (OXMod.{u, u} X) i ⋙ shiftFunctor _ n
    let β := Functor.whiskerLeft H α
    obtain ⟨m, ⟨r⟩⟩ := (isDirectSummandOfFiniteFree_iff_retract (K.X i)).mp (hK.directSummand i)
    have hfree : IsIso (β.app (finiteFree X m)) :=
      isIso_app_of_biproduct (H ⋙ F) (H ⋙ G) (fun _ : Fin m ↦ structureModule X) β
        (fun _ ↦ hunit i n)
    exact isIso_app_of_splitRetract (H ⋙ F) (H ⋙ G) β r.i r.r r.retract hfree

end DCAG.Cohomology.StrictlyPerfectInvertibility

end
