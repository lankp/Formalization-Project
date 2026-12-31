/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/SmallEtaleDerivedPullbackSheafHomMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; notation.
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedSheafHomDinaturality
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalk.StalkwiseIsomorphism
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectBoundedBelow
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.InternalHomEquivalenceTransport
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.InternalHomPullbackDevissage
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.InternalHomPullbackModelAbstract

/-!
# The derived pullback of a derived internal Hom on algebraic spaces

Let `f : X ⟶ Y` be a morphism of algebraic spaces and `K, L ∈ D(𝒪_Y)`. For the small étale ringed
topoi there is the canonical map ([Stacks, Tag 08I3])

`Lf^*R𝓗om_{𝒪_Y}(K, L) ⟶ R𝓗om_{𝒪_X}(Lf^*K, Lf^*L)`.

It is natural in `K` and in `L`, and its invertibility passes to retracts of `K`.

By the adjunction of `⊗^L` and `R𝓗om` on `X`
(`AlgebraicGeometry.Space.smallEtaleDerivedTensorSheafHomAdjunction`, [Stacks, Tag 08J8]) the map is
the same datum as a map `Lf^*R𝓗om(K, L) ⊗^L Lf^*K ⟶ Lf^*L`, and that is the derived pullback of the
evaluation `R𝓗om(K, L) ⊗^L K ⟶ L` preceded by the isomorphism `Lf^*A ⊗^L Lf^*B ≅ Lf^*(A ⊗^L B)`
(`AlgebraicGeometry.Space.smallEtaleDerivedPullbackTensorIso`, [Stacks, Tag 07A4]).

## Main definitions

* `AlgebraicGeometry.Space.smallEtaleTensorHomEquiv`: the bijection `Hom(A, R𝓗om(P, C)) ≃ Hom(A ⊗^L
  P, C)` on an algebraic space.
* `AlgebraicGeometry.Space.smallEtaleDerivedPullbackSheafHomMap`: **the canonical map** `Lf^*R𝓗om(K,
  L) ⟶ R𝓗om(Lf^*K, Lf^*L)` for a morphism of algebraic spaces.
* `AlgebraicGeometry.Space.smallEtaleDerivedPullbackSheafHomNatTrans`: the same map as a natural
  transformation of functors of `K` on `D(𝒪_Y)ᵒᵖ`.

## Main results

* `AlgebraicGeometry.Space.tensorHomEquivNaturalLeft_smallEtale`,
  `AlgebraicGeometry.Space.tensorHomEquivDinatural_smallEtale` and
  `AlgebraicGeometry.Space.tensorHomEquivTargetNatural_smallEtale`: the bijection is natural in `A`
  and in `C` and dinatural in `P`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped CategoryTheory.Prod
open DCAG.Cohomology.DerivedInternalHomPullback

namespace AlgebraicGeometry.Space

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] hasMapBifunctor_sheafTensor_smallEtaleModel

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

section Bijection

variable (X : AlgebraicSpaces B S hS)

/-- **The tensor–internal-Hom bijection on an algebraic space**: `Hom(A, R𝓗om(P, C)) ≃ Hom(A ⊗^L P,
C)`, the inverse of the bijection of the adjunction `- ⊗^L P ⊣ R𝓗om(P, -)` ([Stacks, Tag 08J8]). -/
def smallEtaleTensorHomEquiv
    (A P C : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))) :
    (A ⟶ ((smallEtaleDerivedSheafHom B S hS X).obj (op P)).obj C) ≃
      ((Functor.uncurry.obj (smallEtaleDerivedTensor B S hS X)).obj (A, P) ⟶ C) :=
  ((smallEtaleDerivedTensorSheafHomAdjunction B S hS X P).homEquiv A C).symm

/-- **Stacks 08J8 on an algebraic space, in the source variable**: the transpose of `φ ≫ ψ` is the
transpose of `ψ` precomposed with `φ ⊗ 1`. -/
theorem tensorHomEquivNaturalLeft_smallEtale :
    Transpose.TensorHomEquivNaturalLeft (smallEtaleDerivedSheafHom B S hS X)
      (Functor.uncurry.obj (smallEtaleDerivedTensor B S hS X))
      (smallEtaleTensorHomEquiv B S hS X) := by
  intro A A' P C φ ψ
  rw [EquivalenceTranspose.uncurryObj_map_mkHom_id]
  exact (smallEtaleDerivedTensorSheafHomAdjunction B S hS X P).homEquiv_naturality_left_symm φ ψ

/-- **Stacks 08J8 on an algebraic space, in the target variable**: the transpose of
`ψ ≫ R𝓗om(P, φ)` is the transpose of `ψ` followed by `φ`. -/
theorem tensorHomEquivTargetNatural_smallEtale :
    EquivalenceTranspose.CurriedTargetNatural (smallEtaleDerivedSheafHom B S hS X)
      (Functor.uncurry.obj (smallEtaleDerivedTensor B S hS X))
      (smallEtaleTensorHomEquiv B S hS X) :=
  fun _ P _ _ φ ψ ↦
    (smallEtaleDerivedTensorSheafHomAdjunction B S hS X P).homEquiv_naturality_right_symm ψ φ

/-- **Stacks 08J8 on an algebraic space, in the internal-Hom variable**: for `φ : P' ⟶ P`, the
transpose of `ψ ≫ R𝓗om(φ, C)` is the transpose of `ψ` precomposed with `1 ⊗ φ`. -/
theorem tensorHomEquivDinatural_smallEtale :
    Transpose.TensorHomEquivDinatural (smallEtaleDerivedSheafHom B S hS X)
      (Functor.uncurry.obj (smallEtaleDerivedTensor B S hS X))
      (smallEtaleTensorHomEquiv B S hS X) := by
  intro A P P' C φ ψ
  rw [uncurry_map_id_mkHom]
  exact smallEtaleDerivedTensorSheafHomAdjunction_homEquiv_symm_dinatural B S hS X A C φ ψ

end Bijection

section Map

variable {B S hS} {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)

/-- **The pullback map of the derived internal Hom for a morphism of algebraic spaces** ([Stacks,
Tag 08I3]): the canonical map

`Lf^*R𝓗om_{𝒪_Y}(K, L) ⟶ R𝓗om_{𝒪_X}(Lf^*K, Lf^*L)`.

By the bijection `smallEtaleTensorHomEquiv` on `X` it is the same datum as a map `Lf^*R𝓗om(K, L) ⊗^L
Lf^*K ⟶ Lf^*L`, and that is the derived pullback of the evaluation `R𝓗om(K, L) ⊗^L K ⟶ L` preceded
by the isomorphism `Lf^*A ⊗^L Lf^*B ≅ Lf^*(A ⊗^L B)`. -/
def smallEtaleDerivedPullbackSheafHomMap
    (K L : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y))) :
    (smallEtaleDerivedModulePullback B S hS f).obj
        (((smallEtaleDerivedSheafHom B S hS Y).obj (op K)).obj L) ⟶
      ((smallEtaleDerivedSheafHom B S hS X).obj
          (op ((smallEtaleDerivedModulePullback B S hS f).obj K))).obj
        ((smallEtaleDerivedModulePullback B S hS f).obj L) :=
  Transpose.homComparison (smallEtaleDerivedModulePullback B S hS f)
    (smallEtaleDerivedSheafHom B S hS Y) (smallEtaleDerivedSheafHom B S hS X)
    (Functor.uncurry.obj (smallEtaleDerivedTensor B S hS Y))
    (Functor.uncurry.obj (smallEtaleDerivedTensor B S hS X))
    (smallEtaleTensorHomEquiv B S hS Y) (smallEtaleTensorHomEquiv B S hS X)
    (smallEtaleDerivedPullbackTensorIso f) K L

/-- **The transpose of the pullback map** `Lf^*R𝓗om(K, L) ⟶ R𝓗om(Lf^*K, Lf^*L)` under the bijection
`smallEtaleTensorHomEquiv` on `X` is the isomorphism `Lf^*R𝓗om(K, L) ⊗^L Lf^*K ≅ Lf^*(R𝓗om(K, L) ⊗^L
K)` followed by the derived pullback of the evaluation. -/
theorem smallEtaleTensorHomEquiv_smallEtaleDerivedPullbackSheafHomMap
    (K L : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y))) :
    smallEtaleTensorHomEquiv B S hS X _ _ _ (smallEtaleDerivedPullbackSheafHomMap f K L) =
      (smallEtaleDerivedPullbackTensorIso f).inv.app
          (((smallEtaleDerivedSheafHom B S hS Y).obj (op K)).obj L, K) ≫
        (smallEtaleDerivedModulePullback B S hS f).map
          (smallEtaleTensorHomEquiv B S hS Y _ _ _ (𝟙 _)) :=
  Transpose.homComparison_adjoint (smallEtaleDerivedModulePullback B S hS f)
    (smallEtaleDerivedSheafHom B S hS Y) (smallEtaleDerivedSheafHom B S hS X)
    (Functor.uncurry.obj (smallEtaleDerivedTensor B S hS Y))
    (Functor.uncurry.obj (smallEtaleDerivedTensor B S hS X))
    (smallEtaleTensorHomEquiv B S hS Y) (smallEtaleTensorHomEquiv B S hS X)
    (smallEtaleDerivedPullbackTensorIso f) K L

/-- **The pullback map of the derived internal Hom as a natural transformation of its first
variable**, from
`K ↦ Lf^*R𝓗om(K, L)` to `K ↦ R𝓗om(Lf^*K, Lf^*L)` on `D(𝒪_Y)ᵒᵖ`. Its components are
`smallEtaleDerivedPullbackSheafHomMap`. -/
abbrev smallEtaleDerivedPullbackSheafHomNatTrans
    (L : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y))) :
    Transpose.comparisonSourceFunctor (smallEtaleDerivedModulePullback B S hS f)
        (smallEtaleDerivedSheafHom B S hS Y) L ⟶
      Transpose.comparisonTargetFunctor (smallEtaleDerivedModulePullback B S hS f)
        (smallEtaleDerivedSheafHom B S hS X) L :=
  Transpose.homComparisonNatTrans (smallEtaleDerivedModulePullback B S hS f)
    (smallEtaleDerivedSheafHom B S hS Y) (smallEtaleDerivedSheafHom B S hS X)
    (Functor.uncurry.obj (smallEtaleDerivedTensor B S hS Y))
    (Functor.uncurry.obj (smallEtaleDerivedTensor B S hS X))
    (smallEtaleTensorHomEquiv B S hS Y) (smallEtaleTensorHomEquiv B S hS X)
    (smallEtaleDerivedPullbackTensorIso f)
    (tensorHomEquivNaturalLeft_smallEtale B S hS Y) (tensorHomEquivDinatural_smallEtale B S hS Y)
    (tensorHomEquivNaturalLeft_smallEtale B S hS X) (tensorHomEquivDinatural_smallEtale B S hS X) L

end Map

end AlgebraicGeometry.Space

end
