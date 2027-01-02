/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Modules.DerivedFunctors.Defs
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorComparisonCommShift
public import Preliminaries.CohomologyOnSites.Monoidal.CanonicalDerivedTensorCommShiftTwo

/-!
# The derived pullback of a derived tensor product

For a morphism $f : X \to Y$ of schemes the isomorphism
$\mathbf Lf^*(K \otimes^{\mathbf L} L) \cong \mathbf Lf^*K \otimes^{\mathbf L} \mathbf Lf^*L$,
natural in both variables and compatible with the shifts.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.derivedPullbackTensorIso`: the isomorphism, for a fixed $L$.

## Main results

* `AlgebraicGeometry.Scheme.Modules.derivedPullbackTensorIso_naturality`: it is natural in $L$.

## References

* [Stacks Project, Tag 079U](https://stacks.math.columbia.edu/tag/079U)
-/

@[expose] public noncomputable section

open CategoryTheory

open scoped Prod

universe u

namespace AlgebraicGeometry.Scheme.Modules

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

variable {X Y : Scheme.{u}}

/-- The isomorphism $\mathbf Lf^*(K \otimes^{\mathbf L} L) \cong \mathbf Lf^*K \otimes^{\mathbf L}
\mathbf Lf^*L$, natural in `K` (AxiomMath, Stacks 079U). -/
def derivedPullbackTensorIso (f : X ⟶ Y) (L : DerivedCategory Y.Modules) :
    (derivedTensor Y).flip.obj L ⋙ derivedPullback f ≅
      derivedPullback f ⋙ (derivedTensor X).flip.obj ((derivedPullback f).obj L) :=
  NatIso.ofComponents (fun K ↦ (DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackTensorIso
      f.toLRSHom.toShHom).app (K, L))
    fun u ↦ (Functor.bifunctorComparisonFlip
      (DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackTensorIso
        f.toLRSHom.toShHom).hom L).naturality u

open DCAG.Cohomology.DerivedPullbackTensor in
/-- The compatibility of `derivedPullbackTensorIso` with the shifts, for shift structures on the
tensor products that are equal to `canonicalTensorCommShift₂Int`. -/
private lemma commShift_derivedPullbackTensorIso_hom (f : X ⟶ Y) (L : DerivedCategory Y.Modules)
    (dY : (derivedTensor Y).CommShift₂Int) (dX : (derivedTensor X).CommShift₂Int)
    (hY : dY = DCAG.SheafOfModules.DerivedMonoidal.canonicalTensorCommShift₂Int
      Y.toRingedSpace.sheaf)
    (hX : dX = DCAG.SheafOfModules.DerivedMonoidal.canonicalTensorCommShift₂Int
      X.toRingedSpace.sheaf) :
    letI := dY.commShiftFlipObj L
    letI := dX.commShiftFlipObj ((derivedPullback f).obj L)
    NatTrans.CommShift (derivedPullbackTensorIso f L).hom ℤ := by
  subst hY hX
  exact derivedPullbackTensorIso_bifunctorComparisonFlip_commShift f.toLRSHom.toShHom L

instance instCommShiftDerivedPullbackTensorIsoHom (f : X ⟶ Y)
    (L : DerivedCategory Y.Modules) :
    NatTrans.CommShift (derivedPullbackTensorIso f L).hom ℤ :=
  commShift_derivedPullbackTensorIso_hom f L _ _
    (DCAG.SheafOfModules.DerivedMonoidal.canonicalDerivedTensorProduct_commShift₂_eq
      Y.toRingedSpace.sheaf)
    (DCAG.SheafOfModules.DerivedMonoidal.canonicalDerivedTensorProduct_commShift₂_eq
      X.toRingedSpace.sheaf)

/-- A comparison of bifunctors is natural in the second variable. -/
private lemma naturality_right_of_uncurry {C D : Type*} [Category* C] [Category* D]
    {T : C ⥤ C ⥤ C} {T' : D ⥤ D ⥤ D} {F : C ⥤ D}
    (δ : Functor.uncurry.obj T ⋙ F ⟶ F.prod F ⋙ Functor.uncurry.obj T') (K : C) {L L' : C}
    (v : L ⟶ L') :
    F.map ((T.obj K).map v) ≫ δ.app (K, L') = δ.app (K, L) ≫ (T'.obj (F.obj K)).map (F.map v) := by
  simpa using δ.naturality (𝟙 K ×ₘ v)

/-- The isomorphism `derivedPullbackTensorIso` is natural in the second factor. -/
lemma derivedPullbackTensorIso_naturality (f : X ⟶ Y) {L L' : DerivedCategory Y.Modules}
    (v : L ⟶ L') (K : DerivedCategory Y.Modules) :
    (derivedPullback f).map (((derivedTensor Y).obj K).map v) ≫
        (derivedPullbackTensorIso f L').hom.app K =
      (derivedPullbackTensorIso f L).hom.app K ≫
        ((derivedTensor X).obj ((derivedPullback f).obj K)).map ((derivedPullback f).map v) :=
  naturality_right_of_uncurry (DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackTensorIso
    f.toLRSHom.toShHom).hom K v

end AlgebraicGeometry.Scheme.Modules
