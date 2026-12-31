/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/DescentDatumUnitCoassoc.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.DescentDatumStepFourFive

/-!
# Coassociativity from the cocycle condition

Let `f : X ⟶ S` be a morphism of affine schemes, `(V, φ)` a descent datum relative to `f`, and `E` a
subset of `V`. We write `A = Γ(X)`, `R = Γ(S)`, and `C` for the ring of functions on `E`.

## Main results

* `AlgebraicGeometry.DescentDatum.isPushout_algebraMap_transitionTargetBaseChange`: the ring of
  functions on `(X ×[S] E) ×[S] X` is the pushout `A ⊗[R] (A ⊗[R] C)`.
* `AlgebraicGeometry.DescentDatum.unitCoassoc_descentAlgebraTransition`: the coaction given by `φ`
  is coassociative if the cocycle condition holds on this pushout.

## References

* [Stacks Project, Tag 023G](https://stacks.math.columbia.edu/tag/023G)
* [Stacks Project, Tag 0APJ](https://stacks.math.columbia.edu/tag/0APJ)
* [Stacks Project, Tag 0APK](https://stacks.math.columbia.edu/tag/0APK)
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits TensorProduct

universe u

namespace AlgebraicGeometry.DescentDatum

section StepFour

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
    {I : Type u} [Nonempty I] (U : I → D.over.left.Opens)
    (hU : ∀ i, IsCompact (U i : Set D.over.left)) (hE : E = ⋂ i, (U i : Set D.over.left))
    (h₁ : (⇑(pullback.fst (D.over.hom ≫ f) f) ⁻¹' E) ⊆
      ⇑D.transitionPullbackIso.hom ⁻¹' (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' E))
    (h₂ : (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' E) ⊆
      ⇑D.transitionPullbackIso.inv ⁻¹' (⇑(pullback.fst (D.over.hom ≫ f) f) ⁻¹' E))

omit [Algebra ↥Γ(S, ⊤) ↥(D.over.left.sectionsRingOnSubset E)]
  [Algebra ↥Γ(X, ⊤) ↥(D.over.left.sectionsRingOnSubset E)]
  [IsScalarTower ↥Γ(S, ⊤) ↥Γ(X, ⊤) ↥(D.over.left.sectionsRingOnSubset E)] in
include hRA hU hE in
/-- Let `f` be flat and `E` an intersection of quasi-compact open subsets. The ring of functions on
`(X ×[S] E) ×[S] X` is the pushout of `A` and the ring of functions on `X ×[S] E` over `R`. -/
theorem isPushout_algebraMap_transitionTargetBaseChange :
    IsPushout (CommRingCat.ofHom (algebraMap ↥Γ(S, ⊤) ↥Γ(X, ⊤)))
      (CommRingCat.ofHom (algebraMap ↥Γ(S, ⊤) ↥Γ(X, ⊤)) ≫
        (pullback.fst f (D.over.hom ≫ f)).appTop ≫
          (pullback f (D.over.hom ≫ f)).topToSubset
            (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' E))
      ((pullback.snd (pullback.fst f (D.over.hom ≫ f) ≫ f) f).appTop ≫
        (pullback (pullback.fst f (D.over.hom ≫ f) ≫ f) f).topToSubset
          (⇑(pullback.fst (pullback.fst f (D.over.hom ≫ f) ≫ f) f) ⁻¹'
            (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' E)))
      (Scheme.sectionsRingOnSubsetMap (pullback.fst (pullback.fst f (D.over.hom ≫ f) ≫ f) f)
        (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' E)
        (⇑(pullback.fst (pullback.fst f (D.over.hom ≫ f) ≫ f) f) ⁻¹'
          (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' E)) (Set.Subset.refl _)) := by
  have _hqs : QuasiSeparatedSpace ((pullback f (D.over.hom ≫ f) : Scheme.{u}) : Type u) :=
    quasiSeparatedSpace_of_quasiSeparated (pullback.snd f (D.over.hom ≫ f))
  have hπ : IsPullback (pullback.fst (pullback.fst f (D.over.hom ≫ f) ≫ f) f)
      (pullback.snd (pullback.fst f (D.over.hom ≫ f) ≫ f) f)
      (pullback.fst f (D.over.hom ≫ f) ≫ f) f := IsPullback.of_hasPullback _ _
  obtain ⟨U', hU'eq⟩ : ∃ U' : I → (pullback f (D.over.hom ≫ f)).Opens,
      ∀ i, U' i = (pullback.snd f (D.over.hom ≫ f)) ⁻¹ᵁ (U i) :=
    ⟨fun i ↦ (pullback.snd f (D.over.hom ≫ f)) ⁻¹ᵁ (U i), fun _ ↦ rfl⟩
  have hU'c : ∀ i, IsCompact (U' i : Set ↥(pullback f (D.over.hom ≫ f) : Scheme.{u})) := fun i ↦ by
    rw [hU'eq]
    exact QuasiCompact.isCompact_preimage (f := pullback.snd f (D.over.hom ≫ f)) _
      (U i).isOpen (hU i)
  have hE' : (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' E) =
      ⋂ i, (U' i : Set ↥(pullback f (D.over.hom ≫ f) : Scheme.{u})) := by
    rw [hE, Set.preimage_iInter]
    exact Set.iInter_congr fun i ↦ by rw [hU'eq]; rfl
  have hpush := (isPushout_sectionsRingOnSubsetMap_of_flat_of_isAffine hπ _ hU'c
    (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' E) hE').flip
  rw [hRA]
  have hcomp : (pullback.fst f (D.over.hom ≫ f) ≫ f).appTop ≫
      (pullback f (D.over.hom ≫ f)).topToSubset (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' E)
      = f.appTop ≫ (pullback.fst f (D.over.hom ≫ f)).appTop ≫
        (pullback f (D.over.hom ≫ f)).topToSubset
          (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' E) := by
    rw [Scheme.Hom.comp_appTop, Category.assoc]
  rw [← hcomp]
  exact hpush

include hRA hRC hAC in
/-- Let `Q₃` be a pushout of `A` and the ring of functions on `X ×[S] E` over `R`. If the cocycle
condition holds for two ring maps `Λ` and `Λ'` to `Q₃`, then the unit of `descentAlgebraTransition`
is coassociative. -/
theorem unitCoassoc_descentAlgebraTransition
    {Q₃ : CommRingCat.{u}} {i₃ : CommRingCat.of ↥Γ(X, ⊤) ⟶ Q₃}
    {j₃ : (pullback f (D.over.hom ≫ f)).sectionsRingOnSubset
        (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' E) ⟶ Q₃}
    (hQ₃ : IsPushout (CommRingCat.ofHom (algebraMap ↥Γ(S, ⊤) ↥Γ(X, ⊤)))
      (CommRingCat.ofHom (algebraMap ↥Γ(S, ⊤) ↥Γ(X, ⊤)) ≫
        (pullback.fst f (D.over.hom ≫ f)).appTop ≫
          (pullback f (D.over.hom ≫ f)).topToSubset
            (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' E)) i₃ j₃)
    {Λ Λ' : (pullback f (D.over.hom ≫ f)).sectionsRingOnSubset
        (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' E) ⟶ Q₃}
    (hΛ₁ : ((pullback.fst f (D.over.hom ≫ f)).appTop ≫
        (pullback f (D.over.hom ≫ f)).topToSubset
          (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' E)) ≫ Λ = i₃)
    (hΛ₂ : Scheme.sectionsRingOnSubsetMap (pullback.snd f (D.over.hom ≫ f)) E
        (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' E) (Set.Subset.refl _) ≫ Λ =
      (Scheme.sectionsRingOnSubsetMap (pullback.fst (D.over.hom ≫ f) f) E
          (⇑(pullback.fst (D.over.hom ≫ f) f) ⁻¹' E) (Set.Subset.refl _) ≫
        (D.transitionSectionsIso E h₁ h₂).hom) ≫ j₃)
    (hΛ₁' : ((pullback.fst f (D.over.hom ≫ f)).appTop ≫
        (pullback f (D.over.hom ≫ f)).topToSubset
          (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' E)) ≫ Λ' = i₃)
    (hΛ₂' : Scheme.sectionsRingOnSubsetMap (pullback.snd f (D.over.hom ≫ f)) E
        (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' E) (Set.Subset.refl _) ≫ Λ' =
      Scheme.sectionsRingOnSubsetMap (pullback.snd f (D.over.hom ≫ f)) E
        (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' E) (Set.Subset.refl _) ≫ j₃)
    (hcoc : (Scheme.sectionsRingOnSubsetMap (pullback.fst (D.over.hom ≫ f) f) E
          (⇑(pullback.fst (D.over.hom ≫ f) f) ⁻¹' E) (Set.Subset.refl _) ≫
        (D.transitionSectionsIso E h₁ h₂).hom) ≫ Λ =
      (Scheme.sectionsRingOnSubsetMap (pullback.fst (D.over.hom ≫ f) f) E
          (⇑(pullback.fst (D.over.hom ≫ f) f) ⁻¹' E) (Set.Subset.refl _) ≫
        (D.transitionSectionsIso E h₁ h₂).hom) ≫ Λ') :
    ∀ c : ↥(D.over.left.sectionsRingOnSubset E),
      LinearMap.lTensor ↥Γ(X, ⊤)
          (ModuleCat.algebraUnitTransition ↥Γ(S, ⊤) ↥Γ(X, ⊤) _
            (D.descentAlgebraTransition E hRA hRC hAC U hU hE h₁ h₂))
          (ModuleCat.algebraUnitTransition ↥Γ(S, ⊤) ↥Γ(X, ⊤) _
            (D.descentAlgebraTransition E hRA hRC hAC U hU hE h₁ h₂) c) =
        LinearMap.lTensor ↥Γ(X, ⊤)
          (TensorProduct.mk ↥Γ(S, ⊤) ↥Γ(X, ⊤) ↥(D.over.left.sectionsRingOnSubset E) 1)
          (ModuleCat.algebraUnitTransition ↥Γ(S, ⊤) ↥Γ(X, ⊤) _
            (D.descentAlgebraTransition E hRA hRC hAC U hU hE h₁ h₂) c) :=
  ModuleCat.unitCoassoc_algebraTransitionOfPushout
    (D.isPushout_algebraMap_transitionSource E hRA hRC U hU hE)
    (D.isPushout_algebraMap_transitionTarget E hRA hRC U hU hE)
    (D.transitionSectionsIso E h₁ h₂)
    (D.algebraMap_comp_transitionSectionsIso_hom E hAC h₁ h₂)
    (D.transitionSectionsIso_hom_eq_algebraMap_comp E hAC h₁ h₂)
    hQ₃ hΛ₁ hΛ₂ hΛ₁' hΛ₂' hcoc

end StepFour

end AlgebraicGeometry.DescentDatum
