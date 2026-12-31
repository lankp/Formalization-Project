/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleDerivedSheafHomDinaturality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; notation.
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedSheafHom
public import Preliminaries.Categories.Adjunction.TransportedTensorHomAdjunction
public import Preliminaries.CohomologyOnSites.DerivedTensor.Associativity
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedCurryingHomEquivNaturality
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedTensorHomAdjunction

/-!
# Dinaturality of the tensor–internal-Hom adjunction on an algebraic space

For an algebraic space `X` and objects `P, P'` of `D(𝒪_X)`, the adjunctions `- ⊗^L P ⊣ R𝓗om(P, -)`
(`AlgebraicGeometry.Space.smallEtaleDerivedTensorSheafHomAdjunction`, [Stacks, Tag 08J8]) are
compatible with morphisms `φ : P' ⟶ P`: postcomposing `ψ : A ⟶ R𝓗om(P, C)` with `R𝓗om(φ, C)`
corresponds to precomposing the transpose of `ψ` with `1 ⊗ φ`.

## Main results

* `AlgebraicGeometry.Space.smallEtaleDerivedTensorSheafHomAdjunction_homEquiv_symm_dinatural`.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

namespace AlgebraicGeometry.Space

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] hasMapBifunctor_sheafTensor_smallEtaleModel

/-- On a ringed site, for `v : Q' ⟶ Q` and `ψ : A ⟶ RSheafHom(Q, C)`, the transpose of
`ψ ≫ RSheafHom(v, C)` is the transpose of `ψ` precomposed with `1 ⊗ v`. -/
private theorem homEquiv_symm_dinatural (Y : RingedSite.{u, u, u})
    [HasSheafify Y.J AddCommGrpCat.{u}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (A C : DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)))
    {Q Q' : DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))}
    (v : Q' ⟶ Q) (ψ : A ⟶ ((RingedSite.derivedSheafHomBifunctor Y).obj (op Q)).obj C) :
    ((RingedSite.derivedTensorSheafHomAdjunction Y Q').homEquiv A C).symm
        (ψ ≫ ((RingedSite.derivedSheafHomBifunctor Y).map v.op).app C) =
      ((DCAG.SheafOfModules.derivedTensorProductFunctor Y).obj A).map v ≫
        ((RingedSite.derivedTensorSheafHomAdjunction Y Q).homEquiv A C).symm ψ := by
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
  simp only [RingedSite.derivedTensorSheafHomAdjunction_counit_app]
  have h := RingedSite.derivedCurryHomEquiv_dinaturality Y A C v ψ
  rw [RingedSite.derivedCurryHomEquiv_apply, RingedSite.derivedCurryHomEquiv_apply] at h
  exact h

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (X : AlgebraicSpaces B S hS)

/-- The adjunction of `- ⊗^L P` and `R𝓗om(P, -)` ([Stacks, Tag 08J8]) on an algebraic space is the
adjunction of its model transported along the derived equivalence. -/
theorem smallEtaleDerivedTensorSheafHomAdjunction_eq_transported
    (P : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))) :
    smallEtaleDerivedTensorSheafHomAdjunction B S hS X P =
      TransportedTensorHom.adjunction (smallEtaleModelDerivedEquivalence B S hS X)
        (smallEtaleDerivedTensor B S hS X)
        (DCAG.SheafOfModules.derivedTensorProductFunctor
          (smallEtaleModelRingedSite B S hS X.1 X.2))
        (RingedSite.derivedSheafHomBifunctor (smallEtaleModelRingedSite B S hS X.1 X.2))
        (smallEtaleModelDerivedTensorIso B S hS X)
        (RingedSite.derivedTensorSheafHomAdjunction (smallEtaleModelRingedSite B S hS X.1 X.2))
        P :=
  rfl

/-- **Stacks 08J8 on an algebraic space, in the internal-Hom variable.** For `φ : P' ⟶ P` and
`ψ : A ⟶ R𝓗om(P, C)`, the transpose of `ψ ≫ R𝓗om(φ, C)` is the transpose of `ψ` precomposed
with `1 ⊗ φ`. -/
theorem smallEtaleDerivedTensorSheafHomAdjunction_homEquiv_symm_dinatural
    (A C : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
    {P P' : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))}
    (φ : P' ⟶ P) (ψ : A ⟶ ((smallEtaleDerivedSheafHom B S hS X).obj (op P)).obj C) :
    ((smallEtaleDerivedTensorSheafHomAdjunction B S hS X P').homEquiv A C).symm
        (ψ ≫ ((smallEtaleDerivedSheafHom B S hS X).map φ.op).app C) =
      ((smallEtaleDerivedTensor B S hS X).obj A).map φ ≫
        ((smallEtaleDerivedTensorSheafHomAdjunction B S hS X P).homEquiv A C).symm ψ := by
  rw [smallEtaleDerivedTensorSheafHomAdjunction_eq_transported,
    smallEtaleDerivedTensorSheafHomAdjunction_eq_transported]
  exact TransportedTensorHom.adjunction_homEquiv_symm_dinatural
    (smallEtaleModelDerivedEquivalence B S hS X) (smallEtaleDerivedTensor B S hS X)
    (DCAG.SheafOfModules.derivedTensorProductFunctor (smallEtaleModelRingedSite B S hS X.1 X.2))
    (RingedSite.derivedSheafHomBifunctor (smallEtaleModelRingedSite B S hS X.1 X.2))
    (smallEtaleModelDerivedTensorIso B S hS X)
    (RingedSite.derivedTensorSheafHomAdjunction (smallEtaleModelRingedSite B S hS X.1 X.2))
    (fun A C _ _ v ψ ↦ by
      convert homEquiv_symm_dinatural (smallEtaleModelRingedSite B S hS X.1 X.2) A C v ψ
        using 2)
    A C φ ψ

end AlgebraicGeometry.Space

end
