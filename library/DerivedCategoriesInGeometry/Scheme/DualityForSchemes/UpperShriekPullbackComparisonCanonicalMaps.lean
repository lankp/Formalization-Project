/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/UpperShriekPullbackComparisonCanonicalMaps.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointPushforward.ProjectionFormulaQuasiCoherent
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.UpperShriekPullbackComparison
public import Preliminaries.CohomologyOnSites.InternalHom.IntoAKInjectiveComplexGlobalNaturality
public import Preliminaries.DifferentialGradedAlgebra.Module.BimoduleTensorBimoduleCoproduct

/-!
# The comparison map from the derived pullback to the upper shriek functor

For a morphism `f` of schemes separated and of finite type over `S`, with compactification `f = f̄
∘ j`, there is a map `Lf^* K ⊗ f^! 𝒪_Y ⟶ f^! K`, natural in `K`.  It is the restriction to `X` of
the map `Lf̄^* K ⊗ f̄^× 𝒪_Y ⟶ f̄^× K` of [Stacks, Tag 0A9S].

## Main definitions

* `DCAG.Duality.quasiCoherentDerivedPullbackCompactificationIsoOfComp`: `Lj^* ∘ Lf̄^* ≅ Lf^*`.
* `DCAG.Duality.upperShriekCompareWithPullbackCanonical`: the map, [Stacks, Tag 0B6T].

## Main results

* `DCAG.Duality.upperShriekCompareWithPullbackCanonical_naturality`: the map is natural in `K`.

## References

* [Stacks Project, Tag 0A9S](https://stacks.math.columbia.edu/tag/0A9S)
* [Stacks Project, Tag 0B6T](https://stacks.math.columbia.edu/tag/0B6T)
-/

-- The locally small derived categories, which are not global instances.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.Duality.DerivedPushforward

universe u

namespace DCAG.Duality

variable {S : Scheme.{u}} {X Y : AlgebraicGeometry.FTS S} (f : X ⟶ Y)
  (j : AlgebraicGeometry.CompactificationOf (Over.mk f.left))

/-- `Lj^* ∘ Lf̄^* ≅ Lf^*` on `D_QCoh`, for a compactification `f = f̄ ∘ j`. -/
public def quasiCoherentDerivedPullbackCompactificationIsoOfComp :
    quasiCoherentDerivedPullback' j.toBase ⋙
        quasiCoherentDerivedPullback' j.immersion ≅
      quasiCoherentDerivedPullback' f.left :=
  quasiCoherentDerivedPullbackCompIso j.immersion j.toBase ≪≫
    quasiCoherentDerivedPullbackCongr (immersion_comp_toBase f j)

variable [CompactSpace S] [QuasiSeparatedSpace S]

/-- **Stacks Project, Tag 0B6T.** The map `Lf^* K ⊗ f^! 𝒪_Y ⟶ f^! K` for a morphism `f : X ⟶ Y` in
`FTS S` with compactification `f = f̄ ∘ j`: the restriction to `X` of the map `Lf̄^* K ⊗ f̄^× 𝒪_Y ⟶
f̄^× K` of [Stacks, Tag 0A9S]. -/
@[stacks 0B6T "the maps μ_{f,K}"]
public def upperShriekCompareWithPullbackCanonical (K : quasiCoherentDerivedCategory Y.left) :
    ((quasiCoherentDerivedTensor X.left).obj
        ((quasiCoherentDerivedPullback' f.left).obj K)).obj
        ((schemeShriek f j).obj (derivedStructureSheaf Y.left)) ⟶
      (schemeShriek f j).obj K :=
  ((quasiCoherentDerivedTensor X.left).map
        ((quasiCoherentDerivedPullbackCompactificationIsoOfComp f j).inv.app
          K)).app
      ((schemeShriek f j).obj (derivedStructureSheaf Y.left)) ≫
    (quasiCoherentDerivedPullbackTensorIso j.immersion).inv.app ((twistedInverseImage j.toBase
        (isQuasicoherent_homology_derivedPushforward_of_qcqs j.toBase)).obj
          (derivedStructureSheaf Y.left),
      (quasiCoherentDerivedPullback' j.toBase).obj K) ≫
    (quasiCoherentDerivedPullback' j.immersion).map
      (twistedInverseImageCompareWithPullback j.toBase
        (isQuasicoherent_homology_derivedPushforward_of_qcqs j.toBase)
        (quasiCoherentDerivedPullbackTensorIso j.toBase).hom
        (quasiCoherentDerivedTensorRightUnitor Y.left) K)

/-- Three commutative squares, pasted along two edges. -/
private theorem comp_paste_eq {C : Type*} [Category* C] {X₁ X₂ X₃ X₄ X₅ Z₃ Z₄ Z₅ : C}
    (a : X₁ ⟶ X₂) (b : X₂ ⟶ X₃) (c : X₃ ⟶ X₄) (d : X₄ ⟶ X₅) (a' : X₁ ⟶ Z₃) (u : Z₃ ⟶ X₃)
    (c' : Z₃ ⟶ Z₄) (v : Z₄ ⟶ X₄) (e : Z₄ ⟶ Z₅) (g : Z₅ ⟶ X₅) (h₁ : a ≫ b = a' ≫ u)
    (h₂ : u ≫ c = c' ≫ v) (h₃ : v ≫ d = e ≫ g) : a ≫ b ≫ c ≫ d = (a' ≫ c' ≫ e) ≫ g := by
  simp only [Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% h₂, h₃]

/-- The isomorphism of `Lj^*(A ⊗ B)` with `Lj^* A ⊗ Lj^* B` is natural, at the objects of the
comparison map. -/
private theorem quasiCoherentDerivedPullbackTensorIso_inv_naturality
    {K K' : quasiCoherentDerivedCategory Y.left} (h : K ⟶ K') :
    ((quasiCoherentDerivedTensor X.left).map
          ((quasiCoherentDerivedPullback' j.immersion).map
            ((quasiCoherentDerivedPullback' j.toBase).map h))).app
        ((schemeShriek f j).obj (derivedStructureSheaf Y.left)) ≫
      (quasiCoherentDerivedPullbackTensorIso j.immersion).inv.app
        ((twistedInverseImage j.toBase
            (isQuasicoherent_homology_derivedPushforward_of_qcqs j.toBase)).obj
              (derivedStructureSheaf Y.left),
          (quasiCoherentDerivedPullback' j.toBase).obj K') =
    (quasiCoherentDerivedPullbackTensorIso j.immersion).inv.app
        ((twistedInverseImage j.toBase
            (isQuasicoherent_homology_derivedPushforward_of_qcqs j.toBase)).obj
              (derivedStructureSheaf Y.left),
          (quasiCoherentDerivedPullback' j.toBase).obj K) ≫
      (quasiCoherentDerivedPullback' j.immersion).map
        (((quasiCoherentDerivedTensor j.space).map
            ((quasiCoherentDerivedPullback' j.toBase).map h)).app
          ((twistedInverseImage j.toBase
            (isQuasicoherent_homology_derivedPushforward_of_qcqs j.toBase)).obj
              (derivedStructureSheaf Y.left))) := by
  have hq := isQuasicoherent_homology_derivedPushforward_of_qcqs j.toBase
  have hα := (quasiCoherentDerivedPullbackTensorIso j.immersion).inv.naturality
    (((𝟙 ((twistedInverseImage j.toBase hq).obj (derivedStructureSheaf Y.left))),
      (quasiCoherentDerivedPullback' j.toBase).map h) :
      ((twistedInverseImage j.toBase hq).obj (derivedStructureSheaf Y.left),
        (quasiCoherentDerivedPullback' j.toBase).obj K) ⟶
      ((twistedInverseImage j.toBase hq).obj (derivedStructureSheaf Y.left),
        (quasiCoherentDerivedPullback' j.toBase).obj K'))
  simp only [Functor.comp_map, Functor.prod_map, CategoryTheory.Prod.swap_map,
    Functor.uncurry_obj_map, CategoryTheory.Prod.swap_obj, Functor.prod_obj,
    CategoryTheory.Functor.map_id, Category.comp_id] at hα
  exact hα

/-- The map `Lf^* K ⊗ f^! 𝒪_Y ⟶ f^! K` is natural in `K`. -/
@[stacks 0B6T "functoriality of μ_{f,K} in K"]
public theorem upperShriekCompareWithPullbackCanonical_naturality
    {K K' : quasiCoherentDerivedCategory Y.left} (h : K ⟶ K') :
    ((quasiCoherentDerivedTensor X.left).map
          ((quasiCoherentDerivedPullback' f.left).map h)).app
          ((schemeShriek f j).obj (derivedStructureSheaf Y.left)) ≫
        upperShriekCompareWithPullbackCanonical f j K' =
      upperShriekCompareWithPullbackCanonical f j K ≫
        (schemeShriek f j).map h := by
  have hq := isQuasicoherent_homology_derivedPushforward_of_qcqs j.toBase
  have hκ :=
    (quasiCoherentDerivedPullbackCompactificationIsoOfComp f j).inv.naturality h
  have hc := compareWithPullback_naturality j.toBase hq
    (quasiCoherentDerivedPullbackTensorIso j.toBase).hom
    (twistedInverseImageAdjunction j.toBase hq) (quasiCoherentDerivedTensorRightUnitor Y.left) h
  have hα := quasiCoherentDerivedPullbackTensorIso_inv_naturality f j h
  have h1 := congrArg (fun z ↦ ((quasiCoherentDerivedTensor X.left).map z).app
    ((schemeShriek f j).obj (derivedStructureSheaf Y.left))) hκ
  simp only [Functor.map_comp, NatTrans.comp_app, Functor.comp_map] at h1
  have h3 := congrArg (quasiCoherentDerivedPullback' j.immersion).map hc
  simp only [Functor.map_comp] at h3
  simp only [upperShriekCompareWithPullbackCanonical, upperShriek_map f j h]
  exact comp_paste_eq _ _ _ _ _ _ _ _ _ _ h1 hα h3

end DCAG.Duality

end
