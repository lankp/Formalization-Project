/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChowLemma/SelfProdUnderlying.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AlternatingCech.DiagonalComplement

/-!
# Powers in the site of étale algebraic spaces over `X` as iterated fibre products

## Main definitions

* `AlgebraicGeometry.Space.SpacesEtale.underlyingSelfProdSuccIso`: the algebraic space `Uⁿ⁺¹` is the
  fibre product of `U` and `Uⁿ` over `X`.

## References

* [Stacks Project, Tag 0DF3](https://stacks.math.columbia.edu/tag/0DF3)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace DCAG.OverProducts

variable {C : Type u} [Category.{v} C] [HasPullbacks C] {X : C}

attribute [local instance] Over.ConstructProducts.over_binaryProduct_of_pullback
  Over.over_hasTerminal hasFiniteProducts_of_has_binary_and_terminal

/-- The power `Aⁿ⁺¹` in the category over `X` is `A × Aⁿ`. -/
def prodFinSuccIso (A : Over X) (n : ℕ) :
    (∏ᶜ fun _ : Fin (n + 1) ↦ A) ≅ A ⨯ (∏ᶜ fun _ : Fin n ↦ A) :=
  (productIsProduct fun _ : Fin (n + 1) ↦ A).conePointUniqueUpToIso
    (extendFanIsLimit (fun _ : Fin (n + 1) ↦ A) (productIsProduct fun _ : Fin n ↦ A)
      (prodIsProd A (∏ᶜ fun _ : Fin n ↦ A)))

end DCAG.OverProducts

namespace AlgebraicGeometry.Space

open DCAG.OverProducts

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The fibre product of algebraic spaces is the fibre product of presheaves. -/
def pullbackFiberProductIso {F G H : AlgebraicSpaces B S hS} (f : F ⟶ H) (g : G ⟶ H) :
    (pullback f g).1 ≅ pullback f.hom g.hom :=
  (ObjectProperty.ι (algebraicSpaceProperty B S hS)).mapIso
    ((IsPullback.of_hasPullback f g).isoIsPullback _ _
      (AlgebraicSpaces.isPullback_fiberProduct B S hS f g))

end AlgebraicGeometry.Space

namespace AlgebraicGeometry.Space.SpacesEtale

open DCAG.OverProducts

attribute [local instance] CategoryTheory.Over.ConstructProducts.over_binaryProduct_of_pullback
  CategoryTheory.Over.over_hasTerminal hasFiniteProducts_of_has_binary_and_terminal

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)

/-- The inclusion of the étale algebraic spaces over `X` in all algebraic spaces over `X` preserves
finite products. -/
instance inclusion_preservesFiniteProducts (n : ℕ) :
    PreservesLimitsOfShape (Discrete (Fin n)) (inclusion B S hS X) :=
  have _ : HasFiniteLimits (SpacesEtale B S hS X) :=
    hasFiniteLimits_of_hasTerminal_and_pullbacks
  have _ : PreservesFiniteLimits (inclusion B S hS X) :=
    preservesFiniteLimits_of_preservesTerminal_and_pullbacks _
  inferInstance

/-- The power `Uⁿ⁺¹` of an étale algebraic space `U` over `X` is `U × Uⁿ` over `X`. -/
def inclusionSelfProdSuccIso (U : SpacesEtale B S hS X) (n : ℕ) :
    (inclusion B S hS X).obj (selfProd B S hS X U (n + 1)) ≅
      ((inclusion B S hS X).obj U ⨯ (inclusion B S hS X).obj (selfProd B S hS X U n)) :=
  PreservesProduct.iso (inclusion B S hS X) (fun _ : Fin (n + 1) ↦ U) ≪≫
    prodFinSuccIso ((inclusion B S hS X).obj U) n ≪≫
    prod.mapIso (Iso.refl _)
      (PreservesProduct.iso (inclusion B S hS X) (fun _ : Fin n ↦ U)).symm

/-- The algebraic space underlying the power `Uⁿ⁺¹` is `U ×_X Uⁿ`. -/
def underlyingSelfProdSuccIso (U : SpacesEtale B S hS X) (n : ℕ) :
    underlying B S hS X (selfProd B S hS X U (n + 1)) ≅
      pullback ((inclusion B S hS X).obj U).hom
        ((inclusion B S hS X).obj (selfProd B S hS X U n)).hom :=
  (Over.forget X).mapIso (inclusionSelfProdSuccIso B S hS X U n) ≪≫
    Over.prodLeftIsoPullback ((inclusion B S hS X).obj U)
      ((inclusion B S hS X).obj (selfProd B S hS X U n))

end AlgebraicGeometry.Space.SpacesEtale

end
