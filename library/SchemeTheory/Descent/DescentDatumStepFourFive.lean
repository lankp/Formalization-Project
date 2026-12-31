/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/DescentDatumStepFourFive.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.DescendedRingOpenSubset
public import SchemeTheory.Descent.DescentDatumAlgebraPushout

/-!
# The descent datum on the ring of functions of an invariant subset

Let `f : X ⟶ S` be a morphism of affine schemes, `(V, φ)` a descent datum relative to `f`, and `E` a
subset of `V`. We write `A = Γ(X)`, `R = Γ(S)`, and `C` for the ring of functions on `E`.

## Main definitions

* `AlgebraicGeometry.DescentDatum.descentAlgebraTransition`: the isomorphism
  `C ⊗[R] A ≃ₐ[R] A ⊗[R] C` given by `φ`.

## Main results

* `AlgebraicGeometry.DescentDatum.isPushout_descentInvariants_of_cocycle`: if it satisfies the
  cocycle condition, then `C` is the base change of its ring of invariants.

## References

* [Stacks Project, Tag 0APK](https://stacks.math.columbia.edu/tag/0APK)
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits TensorProduct

universe u

namespace AlgebraicGeometry

namespace DescentDatum

variable {S X : Scheme.{u}} {f : X ⟶ S} (D : DescentDatum f) (E : Set D.over.left)
    [Algebra ↥Γ(S, ⊤) ↥Γ(X, ⊤)] [Algebra ↥Γ(S, ⊤) ↥(D.over.left.sectionsRingOnSubset E)]
    [Algebra ↥Γ(X, ⊤) ↥(D.over.left.sectionsRingOnSubset E)]
    [IsScalarTower ↥Γ(S, ⊤) ↥Γ(X, ⊤) ↥(D.over.left.sectionsRingOnSubset E)]
    (hRA : CommRingCat.ofHom (algebraMap ↥Γ(S, ⊤) ↥Γ(X, ⊤)) = f.appTop)
    (hRC : CommRingCat.ofHom (algebraMap ↥Γ(S, ⊤) ↥(D.over.left.sectionsRingOnSubset E)) =
      (D.over.hom ≫ f).appTop ≫ D.over.left.topToSubset E)
    (hAC : CommRingCat.ofHom (algebraMap ↥Γ(X, ⊤) ↥(D.over.left.sectionsRingOnSubset E)) =
      D.over.hom.appTop ≫ D.over.left.topToSubset E)
    [IsAffine S] [IsAffine X] [Flat f] [QuasiSeparatedSpace D.over.left]

/-- The isomorphism `C ⊗[R] A ≃ₐ[R] A ⊗[R] C` over `A ⊗[R] A` given by the gluing isomorphism, for
`f` flat and `E` an invariant intersection of quasi-compact open subsets. -/
def descentAlgebraTransition {I : Type u} [Nonempty I] (U : I → D.over.left.Opens)
    (hU : ∀ i, IsCompact (U i : Set D.over.left)) (hE : E = ⋂ i, (U i : Set D.over.left))
    (h₁ : (⇑(pullback.fst (D.over.hom ≫ f) f) ⁻¹' E) ⊆
      ⇑D.transitionPullbackIso.hom ⁻¹' (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' E))
    (h₂ : (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' E) ⊆
      ⇑D.transitionPullbackIso.inv ⁻¹' (⇑(pullback.fst (D.over.hom ≫ f) f) ⁻¹' E)) :
    (↥(D.over.left.sectionsRingOnSubset E) ⊗[↥Γ(S, ⊤)] ↥Γ(X, ⊤)) ≃ₐ[↥Γ(S, ⊤)]
      (↥Γ(X, ⊤) ⊗[↥Γ(S, ⊤)] ↥(D.over.left.sectionsRingOnSubset E)) :=
  ModuleCat.algebraTransitionOfPushout
    (D.isPushout_algebraMap_transitionSource E hRA hRC U hU hE)
    (D.isPushout_algebraMap_transitionTarget E hRA hRC U hU hE)
    (D.transitionSectionsIso E h₁ h₂)
    (D.algebraMap_comp_transitionSectionsIso_hom E hAC h₁ h₂)
    (D.transitionSectionsIso_hom_eq_algebraMap_comp E hAC h₁ h₂)

variable [Module.FaithfullyFlat ↥Γ(S, ⊤) ↥Γ(X, ⊤)] {I : Type u} [Nonempty I]
    (U : I → D.over.left.Opens) (hU : ∀ i, IsCompact (U i : Set D.over.left))
    (hE : E = ⋂ i, (U i : Set D.over.left))
    (h₁ : (⇑(pullback.fst (D.over.hom ≫ f) f) ⁻¹' E) ⊆
      ⇑D.transitionPullbackIso.hom ⁻¹' (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' E))
    (h₂ : (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' E) ⊆
      ⇑D.transitionPullbackIso.inv ⁻¹' (⇑(pullback.fst (D.over.hom ≫ f) f) ⁻¹' E))

include hRA hRC hAC in
/-- Let `R → A` be faithfully flat. If the unit of `descentAlgebraTransition` is coassociative, then
`C` is the base change to `A` of its `R`-subalgebra of invariants. -/
theorem isPushout_descentInvariants_of_cocycle
    (hkey : ∀ c : ↥(D.over.left.sectionsRingOnSubset E),
      LinearMap.lTensor ↥Γ(X, ⊤)
          (ModuleCat.algebraUnitTransition ↥Γ(S, ⊤) ↥Γ(X, ⊤) _
            (D.descentAlgebraTransition E hRA hRC hAC U hU hE h₁ h₂))
          (ModuleCat.algebraUnitTransition ↥Γ(S, ⊤) ↥Γ(X, ⊤) _
            (D.descentAlgebraTransition E hRA hRC hAC U hU hE h₁ h₂) c) =
        LinearMap.lTensor ↥Γ(X, ⊤)
          (TensorProduct.mk ↥Γ(S, ⊤) ↥Γ(X, ⊤) ↥(D.over.left.sectionsRingOnSubset E) 1)
          (ModuleCat.algebraUnitTransition ↥Γ(S, ⊤) ↥Γ(X, ⊤) _
            (D.descentAlgebraTransition E hRA hRC hAC U hU hE h₁ h₂) c)) :
    Algebra.IsPushout ↥Γ(S, ⊤) ↥Γ(X, ⊤)
      (ModuleCat.descentInvariants ↥Γ(S, ⊤) ↥Γ(X, ⊤) ↥(D.over.left.sectionsRingOnSubset E)
        (D.descentAlgebraTransition E hRA hRC hAC U hU hE h₁ h₂))
      ↥(D.over.left.sectionsRingOnSubset E) :=
  ModuleCat.isPushout_descentInvariants_of_isPushout
    (D.isPushout_algebraMap_transitionSource E hRA hRC U hU hE)
    (D.isPushout_algebraMap_transitionTarget E hRA hRC U hU hE)
    (D.transitionSectionsIso E h₁ h₂)
    (D.algebraMap_comp_transitionSectionsIso_hom E hAC h₁ h₂)
    (D.transitionSectionsIso_hom_eq_algebraMap_comp E hAC h₁ h₂) hkey

end DescentDatum

end AlgebraicGeometry
