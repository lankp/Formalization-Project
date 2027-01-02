/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.Orlov.PostnikovComparison
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.ProjectiveSchemes.Orlov.BoxTransform

/-!
# Functors on perfect complexes and transforms of external products

Let `k` be a field, `X` a proper `k`-scheme with structure morphism `f`, `Y` a `k`-scheme and
`F : D_perf(𝒪_X) ⥤ D_perf(𝒪_Y)` a `k`-linear functor. For perfect complexes `K`, `E` and `G` on `X`
such that `V = Rf_*(K ⊗ E)` is a finite sum of copies of `𝒪_{Spec k}[0]`, the transforms of the
external products `E ⊠ G` on `X ×_k X` and `E ⊠ F(G)` on `X ×_k Y` satisfy

`F(R pr_{2,*}(L pr_1^*K ⊗ (E ⊠ G))) = F(V ⊗_k G) = V ⊗_k F(G) = R pr_{2,*}(L pr_1^*K ⊗ (E ⊠ F(G)))`.

This file constructs the isomorphism and proves that it is natural in `K`, `E` and `G`.

## Main definitions

* `AlgebraicGeometry.pushforwardTensor`: the perfect complex `Rf_*(K ⊗ E)` on `Spec k`.
* `AlgebraicGeometry.perfectBoxTransform`: the perfect complex `R pr_{2,*}(L pr_1^*K ⊗ (E ⊠ G))`.
* `AlgebraicGeometry.functorBoxTransformIso`: the isomorphism.

## Main results

* `AlgebraicGeometry.functorBoxTransformIso_comm`: compatibility with morphisms.

## References

* [Bal09, Lemmas 7.7 and 7.11]
* [Stacks Project, Section 0G07](https://stacks.math.columbia.edu/tag/0G07)
-/

@[expose] public section

open AlgebraicGeometry.Scheme.Modules (derivedPushforward)
open CategoryTheory CategoryTheory.Limits
open DCAG.DerivedTensor.RingedSite
open DCAG.Cohomology.PerfectComplexes (IsPerfect)
open DCAG.Perfect.BoundedLocallyFreeComplexes (PerfectDerivedCategory)

universe u

attribute [local instance 100000] HasDerivedCategory.standard

noncomputable section

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {A : Over (Spec (.of k))} [IsProper A.hom]

section Transform

variable (K E G : PerfectDerivedCategory A.left)

/-- The perfect complex `Rf_*(K ⊗ E)` on `Spec k`, for perfect complexes `K` and `E` on a proper
`k`-scheme with structure morphism `f`. -/
def pushforwardTensor : PerfectDerivedCategory (Spec (.of k)) :=
  ⟨(derivedPushforward A.hom).obj
    (((derivedTensorProductFunctor A.left.toRingedSpace.sheaf).obj K.obj).obj
      E.obj),
    isPerfect_derivedPushforward_of_perfect_of_isProper A.hom _
      (isPerfect_derivedTensor _ _ K.property E.property)⟩

/-- The comparison `Rf_*(K ⊗ E) ⊗ G ≅ R pr_{2,*}(L pr_1^*K ⊗ (E ⊠ G))` for a `k`-scheme `Y` and a
perfect complex `G` on `Y`. -/
def boxTransformIso (B : Over (Spec (.of k))) (G : PerfectDerivedCategory B.left) :
    ((perfectTwist B.hom (pushforwardTensor K E)).obj G).obj ≅
      (kernelIntegralTransform A.hom B.hom K.obj).obj (derivedBox A.hom B.hom E.obj G.obj) :=
  haveI := isIso_boxTransformHom A.hom B.hom K.obj E.obj G.obj (isQCohAll_of_isPerfect K.property)
    (isQCohAll_of_isPerfect E.property) (isQCohAll_of_isPerfect G.property)
  (asIso (boxTransformHom A.hom B.hom K.obj E.obj G.obj) :)

/-- The perfect complex `R pr_{2,*}(L pr_1^*K ⊗ (E ⊠ G))` on `X`. -/
def perfectBoxTransform : PerfectDerivedCategory A.left :=
  ⟨(kernelIntegralTransform A.hom A.hom K.obj).obj (derivedBox A.hom A.hom E.obj G.obj),
    DCAG.Cohomology.PerfectComplexTriangles.isPerfect_of_iso (X := A.left.toRingedSpace)
      (boxTransformIso K E A G) ((perfectTwist A.hom (pushforwardTensor K E)).obj G).property⟩

/-- The comparison `boxTransformIso` in the category of perfect complexes. -/
def perfectBoxTransformIso :
    (perfectTwist A.hom (pushforwardTensor K E)).obj G ≅ perfectBoxTransform K E G :=
  ObjectProperty.isoMk _ (boxTransformIso K E A G)

variable {K E G} in
/-- The morphism `Rf_*(K ⊗ E) ⟶ Rf_*(K' ⊗ E)` induced by a morphism `K ⟶ K'`. -/
def pushforwardTensorMapLeft {K' : PerfectDerivedCategory A.left} (a : K ⟶ K')
    (E : PerfectDerivedCategory A.left) : pushforwardTensor K E ⟶ pushforwardTensor K' E :=
  ObjectProperty.homMk ((derivedPushforward A.hom).map
    (((derivedTensorProductFunctor A.left.toRingedSpace.sheaf).map a.hom).app E.obj))

variable {E} in
/-- The morphism `Rf_*(K ⊗ E) ⟶ Rf_*(K ⊗ E')` induced by a morphism `E ⟶ E'`. -/
def pushforwardTensorMapRight {E' : PerfectDerivedCategory A.left} (a : E ⟶ E') :
    pushforwardTensor K E ⟶ pushforwardTensor K E' :=
  ObjectProperty.homMk ((derivedPushforward A.hom).map
    (((derivedTensorProductFunctor A.left.toRingedSpace.sheaf).obj K.obj).map a.hom))

/-- The comparison `boxTransformIso` is natural in `K`. -/
theorem boxTransformIso_naturality_transform {K' : PerfectDerivedCategory A.left} (a : K ⟶ K')
    (B : Over (Spec (.of k))) (G : PerfectDerivedCategory B.left) :
    ((perfectTwistMap B.hom (pushforwardTensorMapLeft a E)).app G).hom ≫
        (boxTransformIso K' E B G).hom =
      (boxTransformIso K E B G).hom ≫
        (kernelIntegralTransformMap A.hom B.hom a.hom).app (derivedBox A.hom B.hom E.obj G.obj) :=
  boxTransformHom_naturality_transform A.hom B.hom a.hom E.obj G.obj

/-- The comparison `boxTransformIso` is natural in `E` and `G`. -/
theorem boxTransformIso_naturality_box {E' : PerfectDerivedCategory A.left} (a : E ⟶ E')
    (B : Over (Spec (.of k))) {G G' : PerfectDerivedCategory B.left} (b : G ⟶ G') :
    ((perfectTwistMap B.hom (pushforwardTensorMapRight K a)).app G).hom ≫
        ((perfectTwist B.hom (pushforwardTensor K E')).map b).hom ≫
          (boxTransformIso K E' B G').hom =
      (boxTransformIso K E B G).hom ≫ (kernelIntegralTransform A.hom B.hom K.obj).map
        (derivedBoxMap A.hom B.hom a.hom b.hom) := by
  have h₁ := boxTransformHom_naturality_left A.hom B.hom K.obj a.hom G.obj
  have h₂ := boxTransformHom_naturality_right A.hom B.hom K.obj E'.obj b.hom
  exact (congrArg (_ ≫ ·) h₂).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) h₁).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      ((kernelIntegralTransform A.hom B.hom K.obj).map_comp _ _).symm))))

/-- The morphism of the perfect complexes `R pr_{2,*}(L pr_1^*K ⊗ (E ⊠ G))` induced by a morphism
`K ⟶ K'`. -/
def perfectBoxTransformMapTransform {K' : PerfectDerivedCategory A.left} (a : K ⟶ K') :
    perfectBoxTransform K E G ⟶ perfectBoxTransform K' E G :=
  ObjectProperty.homMk ((kernelIntegralTransformMap A.hom A.hom a.hom).app
    (derivedBox A.hom A.hom E.obj G.obj))

/-- The morphism of the perfect complexes `R pr_{2,*}(L pr_1^*K ⊗ (E ⊠ G))` induced by a morphism
`E ⊠ G ⟶ E' ⊠ G'`. -/
def perfectBoxTransformMap {E' G' : PerfectDerivedCategory A.left}
    (φ : derivedBox A.hom A.hom E.obj G.obj ⟶ derivedBox A.hom A.hom E'.obj G'.obj) :
    perfectBoxTransform K E G ⟶ perfectBoxTransform K E' G' :=
  ObjectProperty.homMk ((kernelIntegralTransform A.hom A.hom K.obj).map φ)

end Transform

variable (B : Over (Spec (.of k)))
  (F : PerfectDerivedCategory A.left ⥤ PerfectDerivedCategory B.left) [F.Additive]

/-- Functors from the perfect complexes on `X` to `D(𝒪_Y)` have finite biproducts. -/
local instance : HasFiniteBiproducts
    (PerfectDerivedCategory A.left ⥤ DerivedCategory B.left.Modules) :=
  HasFiniteBiproducts.of_hasFiniteProducts

/-- **The isomorphism `F(R pr_{2,*}(L pr_1^*K ⊗ (E ⊠ G))) ≅ R pr_{2,*}(L pr_1^*K ⊗ (E ⊠ F(G)))`**
for perfect complexes with `Rf_*(K ⊗ E)` a finite sum of copies of `𝒪_{Spec k}[0]`. -/
def functorBoxTransformIso (K E G : PerfectDerivedCategory A.left) {r : ℕ}
    (e : pushforwardTensor K E ≅ ⨁ fun _ : Fin r ↦ perfectUnitSpecField (k := k)) :
    (F.obj (perfectBoxTransform K E G)).obj ≅
      (kernelIntegralTransform A.hom B.hom K.obj).obj
        (derivedBox A.hom B.hom E.obj (F.obj G).obj) :=
  (ObjectProperty.ι _).mapIso (F.mapIso (perfectBoxTransformIso K E G).symm) ≪≫
    (Linear.scalarBiproductIso (twistThenApply A.hom F) (applyThenTwist B.hom F)
      (twistApplyUnitIso A.hom B.hom F) e).app G ≪≫
    boxTransformIso K E B (F.obj G)

variable (hF : letI := modulesLinear k A; letI := modulesLinear k B; F.Linear k)

include hF in
/-- **Compatibility of `functorBoxTransformIso` with morphisms.** Let `φ` be a morphism
`Rf_*(K ⊗ E) ⟶ Rf_*(K' ⊗ E')` and `β : G ⟶ G'`. If `ψ` and `ψ'` are the morphisms of transforms on
`X` and on `Y` which correspond to `φ ⊗ β` and `φ ⊗ F(β)`, then `F(ψ)` corresponds to `ψ'`. -/
theorem functorBoxTransformIso_comm {K K' E E' G G' : PerfectDerivedCategory A.left} {r r' : ℕ}
    (e : pushforwardTensor K E ≅ ⨁ fun _ : Fin r ↦ perfectUnitSpecField (k := k))
    (e' : pushforwardTensor K' E' ≅ ⨁ fun _ : Fin r' ↦ perfectUnitSpecField (k := k))
    (φ : pushforwardTensor K E ⟶ pushforwardTensor K' E') (β : G ⟶ G')
    (ψ : perfectBoxTransform K E G ⟶ perfectBoxTransform K' E' G')
    (ψ' : (kernelIntegralTransform A.hom B.hom K.obj).obj
        (derivedBox A.hom B.hom E.obj (F.obj G).obj) ⟶
      (kernelIntegralTransform A.hom B.hom K'.obj).obj
        (derivedBox A.hom B.hom E'.obj (F.obj G').obj))
    (hψ : (perfectTwistMap A.hom φ).app G ≫ (perfectTwist A.hom _).map β ≫
      (perfectBoxTransformIso K' E' G').hom = (perfectBoxTransformIso K E G).hom ≫ ψ)
    (hψ' : ((perfectTwistMap B.hom φ).app (F.obj G)).hom ≫
      ((perfectTwist B.hom _).map (F.map β)).hom ≫ (boxTransformIso K' E' B (F.obj G')).hom =
        (boxTransformIso K E B (F.obj G)).hom ≫ ψ') :
    (F.map ψ).hom ≫ (functorBoxTransformIso B F K' E' G' e').hom =
      (functorBoxTransformIso B F K E G e).hom ≫ ψ' := by
  let _ : Linear k (Spec (.of k)).Modules := modulesLinear k (specFieldOver k)
  let _ : Linear k B.left.Modules := modulesLinear k B
  have hM₀ : ψ ≫ (perfectBoxTransformIso K' E' G').inv =
      (perfectBoxTransformIso K E G).inv ≫ (perfectTwistMap A.hom φ).app G ≫
        (perfectTwist A.hom _).map β := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, Category.assoc, hψ]
  have hM := congrArg (fun x ↦ (F.map x).hom) hM₀
  simp only [Functor.map_comp] at hM
  exact DiagonalResolution.comparison_paste _ _ _ _ _ _ _ _ _ _ _ _ _ hM
    ((Linear.scalarBiproductIso (twistThenApply A.hom F) (applyThenTwist B.hom F)
      (twistApplyUnitIso A.hom B.hom F) e').hom.naturality β)
    (NatTrans.congr_app (twistApply_comm A B F hF e e' φ) G) hψ'

include hF in
/-- **The isomorphism `functorBoxTransformIso` is natural in `K`.** -/
theorem functorBoxTransformIso_naturality_transform {K K' : PerfectDerivedCategory A.left}
    (a : K ⟶ K') (E G : PerfectDerivedCategory A.left) {r r' : ℕ}
    (e : pushforwardTensor K E ≅ ⨁ fun _ : Fin r ↦ perfectUnitSpecField (k := k))
    (e' : pushforwardTensor K' E ≅ ⨁ fun _ : Fin r' ↦ perfectUnitSpecField (k := k)) :
    (F.map (perfectBoxTransformMapTransform K E G a)).hom ≫
        (functorBoxTransformIso B F K' E G e').hom =
      (functorBoxTransformIso B F K E G e).hom ≫
        (kernelIntegralTransformMap A.hom B.hom a.hom).app
          (derivedBox A.hom B.hom E.obj (F.obj G).obj) := by
  refine functorBoxTransformIso_comm B F hF e e' (pushforwardTensorMapLeft a E) (𝟙 G) _ _ ?_ ?_
  · have h := (perfectTwist A.hom (pushforwardTensor K' E)).map_id G
    refine (congrArg (_ ≫ ·) ((congrArg (· ≫ _) h).trans (Category.id_comp _))).trans ?_
    ext
    exact boxTransformIso_naturality_transform K E a A G
  · have h : (perfectTwist B.hom (pushforwardTensor K' E)).map (F.map (𝟙 G)) = 𝟙 _ :=
      (congrArg _ (F.map_id G)).trans (CategoryTheory.Functor.map_id _ _)
    exact (congrArg (_ ≫ ·) ((congrArg (fun x ↦ x.hom ≫ _) h).trans (Category.id_comp _))).trans
      (boxTransformIso_naturality_transform K E a B (F.obj G))

include hF in
/-- **The isomorphism `functorBoxTransformIso` is natural in `E` and `G`.** -/
theorem functorBoxTransformIso_naturality_box (K : PerfectDerivedCategory A.left)
    {E E' G G' : PerfectDerivedCategory A.left} (a : E ⟶ E') (b : G ⟶ G') {r r' : ℕ}
    (e : pushforwardTensor K E ≅ ⨁ fun _ : Fin r ↦ perfectUnitSpecField (k := k))
    (e' : pushforwardTensor K E' ≅ ⨁ fun _ : Fin r' ↦ perfectUnitSpecField (k := k)) :
    (F.map (perfectBoxTransformMap K E G (derivedBoxMap A.hom A.hom a.hom b.hom))).hom ≫
        (functorBoxTransformIso B F K E' G' e').hom =
      (functorBoxTransformIso B F K E G e).hom ≫ (kernelIntegralTransform A.hom B.hom K.obj).map
        (derivedBoxMap A.hom B.hom a.hom (F.map b).hom) := by
  refine functorBoxTransformIso_comm B F hF e e' (pushforwardTensorMapRight K a) b _ _ ?_ ?_
  · ext
    exact boxTransformIso_naturality_box K E a A b
  · exact boxTransformIso_naturality_box K E a B (F.map b)

end AlgebraicGeometry
