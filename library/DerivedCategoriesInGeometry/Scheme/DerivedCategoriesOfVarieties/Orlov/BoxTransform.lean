/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/Orlov/BoxTransform.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BaseChangeUnitSingle
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.Composition
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedVarieties.FourierMukai.ProjectionFormulaDischarged
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectFibres
public import SchemeTheory.PropertiesOfSchemes.DerivedMonoidal

/-!
# The integral transform of a derived external product

Let `X` and `Y` be schemes over `S`. For `E ∈ D(𝒪_X)` and `B ∈ D(𝒪_Y)` write
`E ⊠ B = L pr_1^* E ⊗^𝐋 L pr_2^* B` on `X ×_S Y`. For `𝓕 ∈ D(𝒪_X)` the integral transform of
`E ⊠ B` is

`R pr_{2,*}(L pr_1^* 𝓕 ⊗^𝐋 (E ⊠ B)) ≅ L g^* R f_*(𝓕 ⊗^𝐋 E) ⊗^𝐋 B`

as soon as `f` is quasi-compact, quasi-separated and flat and the three objects have
quasi-coherent cohomology: associativity of `⊗^𝐋`, the compatibility of derived pullback with the
derived tensor product ([Stacks, Tag 079U]), the projection formula along `pr_2`
([Stacks, Tag 08EU]) and flat base change ([Stacks, Tag 08IB]). The comparison is written as a
morphism from the right-hand side, natural in `E` and in `B`, which is how the computations of
[Stacks, Section 0G07] consume it.

## Main definitions

* `AlgebraicGeometry.derivedBox`: the derived external product `E ⊠ B` on `X ×_S Y`.
* `AlgebraicGeometry.boxTransformMap`: the comparison morphism
  `L g^* R f_*(𝓕 ⊗^𝐋 E) ⊗^𝐋 B ⟶ R pr_{2,*}(L pr_1^* 𝓕 ⊗^𝐋 (E ⊠ B))`.

## Main results

* `AlgebraicGeometry.isIso_boxTransformMap`: the comparison is an isomorphism.

## References

* [Stacks Project, Tag 08EU](https://stacks.math.columbia.edu/tag/08EU)
* [Stacks Project, Tag 08IB](https://stacks.math.columbia.edu/tag/08IB)
* [Stacks Project, Section 0G07](https://stacks.math.columbia.edu/tag/0G07)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open DCAG.DerivedTensor.RingedSite

universe u

namespace AlgebraicGeometry

attribute [local instance 100000] HasDerivedCategory.standard

variable {S X Y : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)

/-- **The derived external product** `E ⊠ B = L pr_1^* E ⊗^𝐋 L pr_2^* B` on `X ×_S Y`. -/
def derivedBox (E : DerivedCategory X.Modules) (B : DerivedCategory Y.Modules) :
    DerivedCategory (pullback f g).Modules :=
  ((derivedTensorProductFunctor (pullback f g).toRingedSpace.sheaf).obj
    ((fourierMukaiPullback f g).obj E)).obj ((dpull (pullback.snd f g)).obj B)

/-- The morphism of derived external products induced by a morphism in the first factor. -/
def derivedBoxMapLeft {E E' : DerivedCategory X.Modules} (a : E ⟶ E')
    (B : DerivedCategory Y.Modules) : derivedBox f g E B ⟶ derivedBox f g E' B :=
  ((derivedTensorProductFunctor (pullback f g).toRingedSpace.sheaf).map
    ((fourierMukaiPullback f g).map a)).app ((dpull (pullback.snd f g)).obj B)

/-- The morphism of derived external products induced by a morphism in the second factor. -/
def derivedBoxMapRight (E : DerivedCategory X.Modules) {B B' : DerivedCategory Y.Modules}
    (b : B ⟶ B') : derivedBox f g E B ⟶ derivedBox f g E B' :=
  ((derivedTensorProductFunctor (pullback f g).toRingedSpace.sheaf).obj
    ((fourierMukaiPullback f g).obj E)).map ((dpull (pullback.snd f g)).map b)

/-- The integral transform `N ↦ R pr_{2,*}(L pr_1^* 𝓕 ⊗^𝐋 N)` with a fixed argument `𝓕`, as a
functor of the kernel `N`. -/
abbrev kernelIntegralTransform (𝓕 : DerivedCategory X.Modules) :
    DerivedCategory (pullback f g).Modules ⥤ DerivedCategory Y.Modules :=
  (derivedTensorProductFunctor (pullback f g).toRingedSpace.sheaf).obj
    ((fourierMukaiPullback f g).obj 𝓕) ⋙ fourierMukaiPushforward f g

/-- The value `L g^* R f_*(𝓕 ⊗^𝐋 E) ⊗^𝐋 B` that the transform of `E ⊠ B` is compared with. -/
abbrev boxTransformTarget (𝓕 E : DerivedCategory X.Modules) (B : DerivedCategory Y.Modules) :
    DerivedCategory Y.Modules :=
  ((derivedTensorProductFunctor Y.toRingedSpace.sheaf).obj
    ((dpull g).obj ((dpush f).obj
      (((derivedTensorProductFunctor X.toRingedSpace.sheaf).obj 𝓕).obj E)))).obj B

/-- The square of ringed spaces underlying the cartesian square of `X ×_S Y`. -/
theorem pullback_condition_shHom :
    (pullback.fst f g).toLRSHom.toShHom ≫ f.toLRSHom.toShHom =
      (pullback.snd f g).toLRSHom.toShHom ≫ g.toLRSHom.toShHom :=
  shHom_comp_eq pullback.condition

/-- **The comparison morphism for the transform of a derived external product**:
`L g^* R f_*(𝓕 ⊗^𝐋 E) ⊗^𝐋 B ⟶ R pr_{2,*}(L pr_1^* 𝓕 ⊗^𝐋 (E ⊠ B))`, the composite of flat base
change, the projection formula along `pr_2`, the compatibility of `L pr_1^*` with `⊗^𝐋` and the
associator. -/
def boxTransformMap (𝓕 E : DerivedCategory X.Modules) (B : DerivedCategory Y.Modules) :
    boxTransformTarget f g 𝓕 E B ⟶ (kernelIntegralTransform f g 𝓕).obj (derivedBox f g E B) :=
  letI := Scheme.Modules.canonicalDerivedMonoidal (pullback f g)
  ((derivedTensorProductFunctor Y.toRingedSpace.sheaf).map
      ((dbaseChange (pullback.fst f g) (pullback.snd f g) f g (pullback_condition_shHom f g)).app
        (((derivedTensorProductFunctor X.toRingedSpace.sheaf).obj 𝓕).obj E))).app B ≫
    DCAG.Cohomology.DerivedProjectionFormula.projectionFormulaMap
      (pullback.snd f g).toLRSHom.toShHom
      ((fourierMukaiPullback f g).obj
        (((derivedTensorProductFunctor X.toRingedSpace.sheaf).obj 𝓕).obj E)) B ≫
    (fourierMukaiPushforward f g).map
      (((derivedTensorProductFunctor (pullback f g).toRingedSpace.sheaf).map
          ((DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackTensorIso
            (pullback.fst f g).toLRSHom.toShHom).hom.app (𝓕, E))).app
          ((dpull (pullback.snd f g)).obj B)) ≫
    (fourierMukaiPushforward f g).map
        (α_ ((fourierMukaiPullback f g).obj 𝓕) ((fourierMukaiPullback f g).obj E)
          ((dpull (pullback.snd f g)).obj B)).hom

variable [QuasiCompact f] [QuasiSeparated f] [Flat f]

/-- Flat base change ([Stacks, Tag 08IB]) for the square of `X ×_S Y`. -/
theorem isIso_dbaseChange_app (M : DerivedCategory X.Modules) (hM : IsQCohAll M) :
    IsIso ((dbaseChange (pullback.fst f g) (pullback.snd f g) f g
      (pullback_condition_shHom f g)).app M) :=
  derivedBaseChangeIsIsoOnQuasicoherent _ _ f g (IsPullback.of_hasPullback f g)
    inferInstance inferInstance (torIndependent_of_flat f g) _ _ hM

/-- A bifunctor carries an isomorphism in its first variable to an isomorphism at every
object. -/
theorem isIso_app_map_of_isIso {C D E : Type*} [Category C] [Category D] [Category E]
    (T : C ⥤ D ⥤ E) {x y : C} (φ : x ⟶ y) [IsIso φ] (d : D) : IsIso ((T.map φ).app d) :=
  inferInstance

/-- Flat base change, tensored with a fixed object. -/
theorem isIso_tensor_dbaseChange_app (M : DerivedCategory X.Modules)
    (B : DerivedCategory Y.Modules) (hM : IsQCohAll M) :
    IsIso (((derivedTensorProductFunctor Y.toRingedSpace.sheaf).map
      ((dbaseChange (pullback.fst f g) (pullback.snd f g) f g
        (pullback_condition_shHom f g)).app M)).app B) := by
  have := isIso_dbaseChange_app f g M hM
  exact @isIso_app_map_of_isIso _ _ _ _ _ _ _ _ _ _ this B

omit [Flat f] in
/-- The projection formula ([Stacks, Tag 08EU]) along `pr_2`. -/
theorem isIso_projectionFormulaMap_snd (E₁ : DerivedCategory (pullback f g).Modules)
    (B : DerivedCategory Y.Modules) (hE₁ : IsQCohAll E₁) (hB : IsQCohAll B) :
    IsIso (DCAG.Cohomology.DerivedProjectionFormula.projectionFormulaMap
      (pullback.snd f g).toLRSHom.toShHom E₁ B) :=
  projectionFormulaIsIsoOnQuasicoherent _ inferInstance inferInstance _ _ hE₁ hB

/-- **The transform of a derived external product**: for `f` quasi-compact, quasi-separated and
flat, and `𝓕`, `E`, `B` with quasi-coherent cohomology, the comparison
`L g^* R f_*(𝓕 ⊗^𝐋 E) ⊗^𝐋 B ⟶ R pr_{2,*}(L pr_1^* 𝓕 ⊗^𝐋 (E ⊠ B))` is an isomorphism. -/
theorem isIso_boxTransformMap (𝓕 E : DerivedCategory X.Modules) (B : DerivedCategory Y.Modules)
    (h𝓕 : IsQCohAll 𝓕) (hE : IsQCohAll E) (hB : IsQCohAll B) :
    IsIso (boxTransformMap f g 𝓕 E B) := by
  have hW : IsQCohAll (((derivedTensorProductFunctor X.toRingedSpace.sheaf).obj 𝓕).obj E) :=
    isQCohAll_dtenR h𝓕 hE
  have h₁ := isIso_dbaseChange_app f g _ hW
  have h₂ := isIso_projectionFormulaMap_snd f g ((fourierMukaiPullback f g).obj
    (((derivedTensorProductFunctor X.toRingedSpace.sheaf).obj 𝓕).obj E)) B
    (isQCohAll_dpull (pullback.fst f g) hW) hB
  let := Scheme.Modules.canonicalDerivedMonoidal (pullback f g)
  unfold boxTransformMap
  refine @IsIso.comp_isIso _ _ _ _ _ _ _ ?_
    (@IsIso.comp_isIso _ _ _ _ _ _ _ h₂ (@IsIso.comp_isIso _ _ _ _ _ _ _ ?_ ?_))
  · exact isIso_tensor_dbaseChange_app f g _ B hW
  · exact ((fourierMukaiPushforward f g).mapIso
      (((derivedTensorProductFunctor (pullback f g).toRingedSpace.sheaf).mapIso
          ((DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackTensorIso
            (pullback.fst f g).toLRSHom.toShHom).app (𝓕, E))).app
          ((dpull (pullback.snd f g)).obj B))).isIso_hom
  · exact ((fourierMukaiPushforward f g).mapIso
        (α_ ((fourierMukaiPullback f g).obj 𝓕) ((fourierMukaiPullback f g).obj E)
          ((dpull (pullback.snd f g)).obj B))).isIso_hom

end AlgebraicGeometry
