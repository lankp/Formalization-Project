/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RelativeProjPoint/PullRestrictionTranspose.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RelativeProjPoint.EtaleCoherence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePushforwardCoherence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePushforwardCompTransport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackSpellingBridge
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.TransitionTransport
public import Preliminaries.Categories.Adjunction.TransportEquivalence

/-!
# The transposed restriction map of a pulled-back graded algebra is the comparison of Stacks 03LU

For morphisms `φ : P' ⟶ P` and `f : P ⟶ X` of algebraic spaces and `f' = φ ≫ f`, the restriction
map `f^*𝒜 ⟶ φ_*(f'^*𝒜)` of pulled-back graded algebras
(`AlgebraicGeometry.Space.gradedPullRestriction`) is, in each degree, adjoint along `φ^* ⊣ φ_*` to
a morphism `φ^*(f^*𝒜_n) ⟶ f'^*𝒜_n`.  This file identifies that morphism: **it is the composition
comparison `φ^* ∘ f^* ≅ (φ ≫ f)^*` of inverse images of Stacks 03LU**
(`AlgebraicGeometry.Space.modulePullbackCompIso`), followed by the transport along `φ ≫ f = f'`.

Both are comparisons of left adjoints induced by comparisons of direct images: the transposed
restriction map by the comparison `AlgebraicGeometry.Space.pushforwardModulesCompAt` of the direct
images of the morphisms of small étale ringed topoi, and the comparison of Stacks 03LU by
`AlgebraicGeometry.Space.modulePushforwardCompIso`, which is the former transported along the
equalities `AlgebraicGeometry.Space.pushforwardModules_eq_modulePushforward`.  The abstract fact
used is that a comparison of left adjoints does not change when the right adjoints are retyped
along equalities of functors
(`CategoryTheory.Adjunction.leftAdjointCompIso_ofNatIsoRight_eqToIso`).

## References

* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 0FQX](https://stacks.math.columbia.edu/tag/0FQX)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor
open DCAG.Sheaves.GradedAlgebraEssentiallySmall (gradedPull gradedPush gradedAdj)

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X P P' : AlgebraicSpaces B S hS}

/-- The inverse-image adjunction of Stacks 03LU is the adjunction of the morphism of small étale
ringed topoi with its right adjoint retyped along
`AlgebraicGeometry.Space.pushforwardModules_eq_modulePushforward`. -/
theorem modulePullbackAdjunction_eq_etaleModuleAdjunction_ofNatIsoRight (f : P ⟶ X) :
    modulePullbackAdjunction B S hS f =
      (etaleModuleAdjunction f).ofNatIsoRight
        (eqToIso (pushforwardModules_eq_modulePushforward B S hS f)) :=
  (Adjunction.ofNatIsoRight_trans _ _ _).symm.trans
    (congrArg (fun i => (etaleModuleAdjunction f).ofNatIsoRight i)
      (pushforwardModulesIsoModulePushforward_eq_eqToIso B S hS f))

/-- The degreewise components of the inverse of the comparison of direct images of sheaves of
graded algebras are those of the comparison of direct images of sheaves of modules. -/
theorem gradedAlgebraPushforwardCompIso_inv_app_app (φ : P' ⟶ P) (f : P ⟶ X)
    (E : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf B S hS P')) (n : ℤ) :
    ((gradedAlgebraPushforwardCompIso B S hS φ f).inv.app E).app n =
      (pushforwardModulesCompAt B S hS φ f).inv.app (E.piece n) := by
  refine (cancel_mono ((pushforwardModulesCompAt B S hS φ f).hom.app _)).1 ?_
  refine Eq.trans ?_ (Iso.inv_hom_id_app (pushforwardModulesCompAt B S hS φ f) _).symm
  exact congrArg (fun k => SheafOfModules.GradedAlgebra.Hom.app k n)
    ((gradedAlgebraPushforwardCompIso B S hS φ f).inv_hom_id_app E)

end AlgebraicGeometry.Space

end
