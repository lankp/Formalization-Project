/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/DescentDatumAlgebraPushout.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Descent.DescentDatumSectionsPushout

/-!
# Rings of functions of a descent datum as tensor products

Let `f : X ⟶ S` be a morphism of affine schemes, `(V, φ)` a descent datum relative to `f`, and `E` a
subset of `V`. We write `A = Γ(X)`, `R = Γ(S)`, and `C` for the ring of functions on `E`.

## Main results

* `AlgebraicGeometry.DescentDatum.isPushout_algebraMap_transitionSource`: the ring of functions on
  `E ×[S] X` is `C ⊗[R] A`.
* `AlgebraicGeometry.DescentDatum.isPushout_algebraMap_transitionTarget`: the ring of functions on
  `X ×[S] E` is `A ⊗[R] C`.
* `AlgebraicGeometry.DescentDatum.algebraMap_comp_transitionSectionsIso_hom`,
  `AlgebraicGeometry.DescentDatum.transitionSectionsIso_hom_eq_algebraMap_comp`: the isomorphism of
  these rings given by `φ` lies over `A ⊗[R] A`.

## References

* [Stacks Project, Tag 0APJ](https://stacks.math.columbia.edu/tag/0APJ)
* [Stacks Project, Tag 0APK](https://stacks.math.columbia.edu/tag/0APK)
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

namespace DescentDatum

variable {S X : Scheme.{u}} {f : X ⟶ S} (D : DescentDatum f) (E : Set D.over.left)

/-! ### The two pushout squares with `algebraMap` legs -/

section Squares

variable [Algebra ↥Γ(S, ⊤) ↥Γ(X, ⊤)]
    [Algebra ↥Γ(S, ⊤) ↥(D.over.left.sectionsRingOnSubset E)]
    (hRA : CommRingCat.ofHom (algebraMap ↥Γ(S, ⊤) ↥Γ(X, ⊤)) = f.appTop)
    (hRC : CommRingCat.ofHom (algebraMap ↥Γ(S, ⊤) ↥(D.over.left.sectionsRingOnSubset E)) =
      (D.over.hom ≫ f).appTop ≫ D.over.left.topToSubset E)
    [IsAffine S] [IsAffine X] [Flat f] [QuasiSeparatedSpace D.over.left]

include hRA hRC in
/-- For `f` flat and `E` an intersection of quasi-compact open subsets, the ring of functions on
`E ×[S] X` is the pushout `C ⊗[R] A`. -/
theorem isPushout_algebraMap_transitionSource {I : Type u} [Nonempty I]
    (U : I → D.over.left.Opens) (hU : ∀ i, IsCompact (U i : Set D.over.left))
    (hE : E = ⋂ i, (U i : Set D.over.left)) :
    IsPushout (CommRingCat.ofHom (algebraMap ↥Γ(S, ⊤) ↥(D.over.left.sectionsRingOnSubset E)))
      (CommRingCat.ofHom (algebraMap ↥Γ(S, ⊤) ↥Γ(X, ⊤)))
      (Scheme.sectionsRingOnSubsetMap (pullback.fst (D.over.hom ≫ f) f) E
        (⇑(pullback.fst (D.over.hom ≫ f) f) ⁻¹' E) (Set.Subset.refl _))
      ((pullback.snd (D.over.hom ≫ f) f).appTop ≫
        (pullback (D.over.hom ≫ f) f).topToSubset
          (⇑(pullback.fst (D.over.hom ≫ f) f) ⁻¹' E)) := by
  rw [hRA, hRC]
  exact D.isPushout_sectionsRingOnSubset_transitionSource U hU E hE

include hRA hRC in
/-- For `f` flat and `E` an intersection of quasi-compact open subsets, the ring of functions on
`X ×[S] E` is the pushout `A ⊗[R] C`. -/
theorem isPushout_algebraMap_transitionTarget {I : Type u} [Nonempty I]
    (U : I → D.over.left.Opens) (hU : ∀ i, IsCompact (U i : Set D.over.left))
    (hE : E = ⋂ i, (U i : Set D.over.left)) :
    IsPushout (CommRingCat.ofHom (algebraMap ↥Γ(S, ⊤) ↥Γ(X, ⊤)))
      (CommRingCat.ofHom (algebraMap ↥Γ(S, ⊤) ↥(D.over.left.sectionsRingOnSubset E)))
      ((pullback.fst f (D.over.hom ≫ f)).appTop ≫
        (pullback f (D.over.hom ≫ f)).topToSubset
          (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' E))
      (Scheme.sectionsRingOnSubsetMap (pullback.snd f (D.over.hom ≫ f)) E
        (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' E) (Set.Subset.refl _)) := by
  rw [hRA, hRC]
  exact (D.isPushout_sectionsRingOnSubset_transitionTarget U hU E hE).flip

end Squares

/-! ### `Φ` lies over `A ⊗[R] A`, with `algebraMap` legs -/

section Compatibility

variable [Algebra ↥Γ(X, ⊤) ↥(D.over.left.sectionsRingOnSubset E)]
    (hAC : CommRingCat.ofHom
        (algebraMap ↥Γ(X, ⊤) ↥(D.over.left.sectionsRingOnSubset E)) =
      D.over.hom.appTop ≫ D.over.left.topToSubset E)
    (h₁ : (⇑(pullback.fst (D.over.hom ≫ f) f) ⁻¹' E) ⊆
      ⇑D.transitionPullbackIso.hom ⁻¹' (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' E))
    (h₂ : (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' E) ⊆
      ⇑D.transitionPullbackIso.inv ⁻¹' (⇑(pullback.fst (D.over.hom ≫ f) f) ⁻¹' E))

include hAC in
/-- The isomorphism of the rings of functions given by `φ` is compatible with the maps from `A` for
the first factor of `X ×[S] X`. -/
theorem algebraMap_comp_transitionSectionsIso_hom :
    CommRingCat.ofHom (algebraMap ↥Γ(X, ⊤) ↥(D.over.left.sectionsRingOnSubset E)) ≫
        Scheme.sectionsRingOnSubsetMap (pullback.fst (D.over.hom ≫ f) f) E
            (⇑(pullback.fst (D.over.hom ≫ f) f) ⁻¹' E) (Set.Subset.refl _) ≫
          (D.transitionSectionsIso E h₁ h₂).hom =
      (pullback.fst f (D.over.hom ≫ f)).appTop ≫
        (pullback f (D.over.hom ≫ f)).topToSubset
          (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' E) := by
  rw [hAC]
  exact D.structureMap_comp_transitionSectionsIso_hom E h₁ h₂

include hAC in
/-- The isomorphism of the rings of functions given by `φ` is compatible with the maps from `A` for
the second factor of `X ×[S] X`. -/
theorem transitionSectionsIso_hom_eq_algebraMap_comp :
    ((pullback.snd (D.over.hom ≫ f) f).appTop ≫
          (pullback (D.over.hom ≫ f) f).topToSubset
            (⇑(pullback.fst (D.over.hom ≫ f) f) ⁻¹' E)) ≫
        (D.transitionSectionsIso E h₁ h₂).hom =
      CommRingCat.ofHom (algebraMap ↥Γ(X, ⊤) ↥(D.over.left.sectionsRingOnSubset E)) ≫
        Scheme.sectionsRingOnSubsetMap (pullback.snd f (D.over.hom ≫ f)) E
          (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' E) (Set.Subset.refl _) := by
  rw [hAC]
  exact D.base_comp_transitionSectionsIso_hom E h₁ h₂

end Compatibility

end DescentDatum

end AlgebraicGeometry
