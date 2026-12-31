/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/DescentDatumStepThreeToFive.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.DescentDatumStepFourFive
public import SchemeTheory.Descent.IntersectionOpenImage

/-!
# Invariant open subsets with a descended ring of functions

Let `f : X ⟶ S` be a morphism of affine schemes, `(V, φ)` a descent datum relative to `f`, and `E` a
subset of `V`. We write `A = Γ(X)`, `R = Γ(S)`, and `C` for the ring of functions on `E`.

## Main results

* `AlgebraicGeometry.faithfullyFlat_of_algebraMap_eq_appTop`: `A` is faithfully flat over `R` if `f`
  is flat and surjective.
* `AlgebraicGeometry.exists_mem_isTransitionInvariant_invariantSet_opens_descentDatum`: every point
  of `V` has an invariant open neighbourhood in an invariant intersection `E` of quasi-compact open
  subsets.
* `AlgebraicGeometry.DescentDatum.isPushout_descentInvariants_of_invariantSet`: for such `E`, the
  ring `C` is the base change of its ring of invariants if the cocycle condition holds.

## References

* [Stacks Project, Tag 0API](https://stacks.math.columbia.edu/tag/0API)
* [Stacks Project, Tag 0APK](https://stacks.math.columbia.edu/tag/0APK)
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits TensorProduct

universe u

namespace AlgebraicGeometry

/-! ### Faithful flatness and quasi-separatedness -/

/-- For a flat surjection `X ⟶ S` of affine schemes, `Γ(X)` is a faithfully flat `Γ(S)`-module. -/
theorem faithfullyFlat_of_algebraMap_eq_appTop {S X : Scheme.{u}} (f : X ⟶ S)
    [IsAffine S] [IsAffine X] [Flat f] [Surjective f] [Algebra ↥Γ(S, ⊤) ↥Γ(X, ⊤)]
    (hRA : CommRingCat.ofHom (algebraMap ↥Γ(S, ⊤) ↥Γ(X, ⊤)) = f.appTop) :
    Module.FaithfullyFlat ↥Γ(S, ⊤) ↥Γ(X, ⊤) := by
  have h : f.appTop.hom.FaithfullyFlat :=
    (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine f).1 ⟨‹Flat f›, ‹Surjective f›⟩
  rw [← RingHom.faithfullyFlat_algebraMap_iff,
    show (algebraMap ↥Γ(S, ⊤) ↥Γ(X, ⊤)) = f.appTop.hom from congrArg CommRingCat.Hom.hom hRA]
  exact h

/-- A scheme ind-quasi-affine over an affine scheme is quasi-separated. -/
theorem quasiSeparatedSpace_of_isIndQuasiAffineHom_hom {X : Scheme.{u}} [IsAffine X]
    (V : Over X) [IsIndQuasiAffineHom V.hom] :
    QuasiSeparatedSpace V.left :=
  have : IsIndQuasiAffine V.left := isIndQuasiAffine_of_isIndQuasiAffineHom_hom V
  quasiSeparatedSpace_of_isIndQuasiAffine V.left

/-! ### Step 3 with its family of quasi-compact opens presented as opens -/

/-- Let `f` be flat and quasi-compact, and `V` over `X` with a descent datum. Every point of
`V` lies in an invariant open subset `W` that is contained in an invariant intersection `E` of
quasi-compact open subsets. -/
theorem exists_mem_isTransitionInvariant_invariantSet_opens_descentDatum
    {S X : Scheme.{u}} {f : X ⟶ S} (D : DescentDatum f) [Flat f] [QuasiCompact f]
    (v : D.over.left) :
    ∃ (W : D.over.left.Opens) (E : Set D.over.left) (I : Type u) (_ : Nonempty I)
        (U : I → D.over.left.Opens),
      D.IsTransitionInvariant W ∧ (∀ i, IsCompact (U i : Set D.over.left)) ∧
        E = ⋂ i, (U i : Set D.over.left) ∧ D.IsTransitionInvariantSet E ∧
          v ∈ W ∧ (W : Set D.over.left) ⊆ E := by
  obtain ⟨W, E, I, hI, U, hWinv, hU, hEeq, hEinv, hv, hWE⟩ :=
    exists_mem_isTransitionInvariant_isTransitionInvariantSet_descentDatum D v
  exact ⟨W, E, I, hI, fun i ↦ ⟨U i, (hU i).1⟩, hWinv, fun i ↦ (hU i).2, hEeq, hEinv, hv, hWE⟩

/-! ### Steps 4 and 5 from invariance of the subset -/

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
    [IsAffine S] [IsAffine X] [Flat f] [Surjective f]
    [QuasiSeparatedSpace D.over.left]
    {I : Type u} [Nonempty I] (U : I → D.over.left.Opens)
    (hU : ∀ i, IsCompact (U i : Set D.over.left)) (hE : E = ⋂ i, (U i : Set D.over.left))
    (hEinv : D.IsTransitionInvariantSet E)

include hRA hRC hAC hEinv in
/-- Let `f` be flat and surjective and `E` an invariant intersection of quasi-compact open subsets.
If the unit of `descentAlgebraTransition` is coassociative, then `C` is the base change to `A` of
its `R`-subalgebra of invariants. -/
theorem isPushout_descentInvariants_of_invariantSet
    (hkey : ∀ c : ↥(D.over.left.sectionsRingOnSubset E),
      LinearMap.lTensor ↥Γ(X, ⊤)
          (ModuleCat.algebraUnitTransition ↥Γ(S, ⊤) ↥Γ(X, ⊤) _
            (D.descentAlgebraTransition E hRA hRC hAC U hU hE
              (D.subset_preimage_transitionPullbackIso_hom E hEinv)
              (D.subset_preimage_transitionPullbackIso_inv E hEinv)))
          (ModuleCat.algebraUnitTransition ↥Γ(S, ⊤) ↥Γ(X, ⊤) _
            (D.descentAlgebraTransition E hRA hRC hAC U hU hE
              (D.subset_preimage_transitionPullbackIso_hom E hEinv)
              (D.subset_preimage_transitionPullbackIso_inv E hEinv)) c) =
        LinearMap.lTensor ↥Γ(X, ⊤)
          (TensorProduct.mk ↥Γ(S, ⊤) ↥Γ(X, ⊤) ↥(D.over.left.sectionsRingOnSubset E) 1)
          (ModuleCat.algebraUnitTransition ↥Γ(S, ⊤) ↥Γ(X, ⊤) _
            (D.descentAlgebraTransition E hRA hRC hAC U hU hE
              (D.subset_preimage_transitionPullbackIso_hom E hEinv)
              (D.subset_preimage_transitionPullbackIso_inv E hEinv)) c)) :
    Algebra.IsPushout ↥Γ(S, ⊤) ↥Γ(X, ⊤)
      (ModuleCat.descentInvariants ↥Γ(S, ⊤) ↥Γ(X, ⊤) ↥(D.over.left.sectionsRingOnSubset E)
        (D.descentAlgebraTransition E hRA hRC hAC U hU hE
          (D.subset_preimage_transitionPullbackIso_hom E hEinv)
          (D.subset_preimage_transitionPullbackIso_inv E hEinv)))
      ↥(D.over.left.sectionsRingOnSubset E) :=
  have : Module.FaithfullyFlat ↥Γ(S, ⊤) ↥Γ(X, ⊤) := faithfullyFlat_of_algebraMap_eq_appTop f hRA
  D.isPushout_descentInvariants_of_cocycle E hRA hRC hAC U hU hE _ _ hkey

end DescentDatum

/-! ### Step 3 together with the open subscheme `j(W)` that step 5 descends -/

namespace DescentDatum

variable {S X : Scheme.{u}} {f : X ⟶ S} (D : DescentDatum f)

/-- Let `f` be flat and quasi-compact, `X` affine, and `V` ind-quasi-affine over `X`. Every point of
`V` lies in an invariant open subset `W` that is contained in an invariant intersection `E` of
quasi-compact open subsets, and the image of `W` in `Spec C` is open. -/
theorem exists_mem_isTransitionInvariant_subsetΓSpecOpens [IsAffine X] [Flat f] [QuasiCompact f]
    [IsIndQuasiAffineHom D.over.hom] (v : D.over.left) :
    ∃ (W : D.over.left.Opens) (E : Set D.over.left) (I : Type u) (_ : Nonempty I)
        (U : I → D.over.left.Opens),
      D.IsTransitionInvariant W ∧ (∀ i, IsCompact (U i : Set D.over.left)) ∧
        E = ⋂ i, (U i : Set D.over.left) ∧ D.IsTransitionInvariantSet E ∧
          v ∈ W ∧ (W : Set D.over.left) ⊆ E ∧
            ∃ W₀ : (Spec (D.over.left.sectionsRingOnSubset E)).Opens,
              (W₀ : Set (Spec (D.over.left.sectionsRingOnSubset E))) =
                subsetΓSpecImage D.over.left E (W : Set D.over.left) := by
  obtain ⟨W, E, I, hI, U, hWinv, hU, hEeq, hEinv, hv, hWE⟩ :=
    exists_mem_isTransitionInvariant_invariantSet_opens_descentDatum D v
  exact ⟨W, E, I, hI, U, hWinv, hU, hEeq, hEinv, hv, hWE,
    D.exists_opens_coe_eq_subsetΓSpecImage U hU E (W : Set D.over.left) hEeq hWE W.isOpen⟩

end DescentDatum

end AlgebraicGeometry
