/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FunctorsAndMorphisms/IntegralTransformQcoh/Equivalence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import SchemeTheory.MorphismsOfSchemes.AffineQcohUnit.Equivalence
public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
public import SchemeTheory.Divisors.AssociatedPoints.Quasicoherent
public import Preliminaries.SheavesOfModules.Divisors.TensorPower
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.CategoryTheory.Limits.Constructions.Filtered
public import Mathlib.CategoryTheory.Preadditive.SingleObj
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Indization.ParallelPair
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import Mathlib.CategoryTheory.ObjectProperty.Kernels
public import Mathlib.CategoryTheory.Preadditive.LeftExact
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Preadditive.LiftToFinset
public import Mathlib.CategoryTheory.Limits.Filtered
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.FGModuleCat.EssentiallySmall
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.CategoryTheory.ObjectProperty.Ind
public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.CategoryTheory.Limits.Preserves.Filtered
public import Mathlib.CategoryTheory.Presentable.Adjunction
public import Mathlib.CategoryTheory.Presentable.Finite
public import Mathlib.CategoryTheory.Presentable.Limits
public import Mathlib.CategoryTheory.Presentable.Type
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.CategoryTheory.Filtered.FinallySmall
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CommutativeAlgebra.Coherent.Basic
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.CategoryTheory.Adjunction.PartialAdjoint
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import SchemeTheory.CohomologyOfSchemes.Duality.AffinePushforwardQcohExact
public import SchemeTheory.FunctorsAndMorphisms.IntegralTransformQcoh.Basic
public import SchemeTheory.MorphismsOfSchemes.QcohLimits.RestrictScalars
public import Preliminaries.ModulesOnSites.Colimits
public import Preliminaries.SheavesOfModules.Quasicoherent
import Preliminaries.HomologicalAlgebra.DerivedCoherent.SerreClass
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Quasi-coherent kernels and right exact linear functors

Let `R` be a commutative ring and let `X` and `Y` be schemes over `R` with `X` **affine**.
A quasi-coherent module `K` on `X ×_R Y` has an integral transform
`F ↦ pr_{2,*}(pr_1^* F ⊗ K)` from quasi-coherent modules on `X` to quasi-coherent modules on
`Y`, which is `R`-linear, right exact and commutes with arbitrary direct sums.  This file makes
that assignment a functor of the kernel and shows that it is an equivalence of categories.

## Main definitions

* `AlgebraicGeometry.integralTransformQcohFunctorLift` restricts its codomain to the full
  subcategory `AlgebraicGeometry.rightExactLinearCoproductFunctor` of the functors that are
  `R`-linear, right exact and commute with arbitrary direct sums.

## Implementation notes

`R`-linearity is `CategoryTheory.Functor.Additive` together with
`CategoryTheory.Functor.Linear R` for the linear structure `AlgebraicGeometry.modulesLinear`
induced by the structure morphism to `Spec R`; right exactness is
`CategoryTheory.Limits.PreservesFiniteColimits`; and commuting with arbitrary direct sums is
preservation of colimits of discrete diagrams indexed by every type in the universe of the
modules.  That the integral transform satisfies all three is
`AlgebraicGeometry.rightExactLinearCoproductFunctor_quasicoherentIntegralTransform`.

Functoriality in the kernel is obtained by lifting the pullback--tensor--pushforward formula,
which is functorial in the kernel because the sheaf tensor product is a bifunctor, through the
inclusion of the quasi-coherent modules; that inclusion is fully faithful, so the lift is
determined on morphisms by the comparison isomorphisms of Tag 0FZB.

Faithfulness reduces to the value of the functor on the structure sheaf.  The value of the
integral transform of `K` there is `pr_{2,*}K` (`integralTransformUnitIso`), a natural
transformation out of a right exact, coproduct-preserving functor on the quasi-coherent modules
of an affine scheme is determined by its value on the structure sheaf (`affineNatTrans_ext`,
which rests on the equivalence between modules over `Γ(X, ⊤)` and quasi-coherent modules on `X`
and on Tag 0GNQ), and direct image along the affine morphism `pr_2` is an equivalence onto the
quasi-coherent `pr_{2,*}𝒪_{X ×_R Y}`-modules by Tag 01SB.

Fullness reduces to the structure sheaf in the same way.  The value there of a natural
transformation of integral transforms is a morphism of direct images along `pr_2` commuting
with the action of `Γ(X, ⊤)`; over an affine open of `Y` the sections of
`pr_{2,*}𝒪_{X ×_R Y}` are a pushout of the sections of `𝒪_Y` and the global functions of `X`
over those of `Spec R`, so such a morphism is automatically linear over that sheaf of rings
(`affine_pushforward_map_smul`) and Tag 01SB returns a morphism of kernels inducing it.

Essential surjectivity runs the same argument backwards.  The value of a right exact,
coproduct-preserving functor on the structure sheaf carries an action of `Γ(X, ⊤)` extending
the base action (`valueAction`), which `exists_pushforwardModule_of_sectionAction` descends to
a module over `pr_{2,*}𝒪_{X ×_R Y}`, again because those sections are a pushout of rings.  By
Tag 01SB that module is the direct image of a quasi-coherent kernel, and
`affineFunctorIsoOfUnitIso` upgrades the resulting equivariant isomorphism of values on the
structure sheaf to an isomorphism of functors.

The elaborator is kept away from the large concrete terms involved: `fullPreimageHom` is made
irreducible, and the morphism identities are assembled from `congrArg` and `Eq.trans` over
small intermediate terms rather than by rewriting inside them.

## References

* [Stacks Project, Tag 0FZD](https://stacks.math.columbia.edu/tag/0FZD)
* [Stacks Project, Tag 0FZB](https://stacks.math.columbia.edu/tag/0FZB)
* [Stacks Project, Tag 01SB](https://stacks.math.columbia.edu/tag/01SB)
* [Stacks Project, Tag 0GNQ](https://stacks.math.columbia.edu/tag/0GNQ)
-/
@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry TopologicalSpace

universe u

namespace AlgebraicGeometry.IntegralTransformQcoh

attribute [local implicit_reducible] TopCat.Sheaf
  AlgebraicGeometry.Scheme.Modules CategoryTheory.sheafCompose
  AlgebraicGeometry.SheafedSpace.sheaf

open DCAG.AlgebraicGeometry.AffineQcohPushforward
open scoped IsMulCommutative

/-- Multiplication by a global section `a` of the structure sheaf, as an endomorphism of a
sheaf of modules: on sections over `U` it is scalar multiplication by the restriction of `a`. -/
noncomputable def sectionScalar (X : Scheme.{u}) (a : Γ(X, ⊤))
    (M : X.Modules) : M ⟶ M where
  val.app U := by
    let : CommRing (X.ringCatSheaf.obj.obj U) :=
      inferInstanceAs (CommRing (X.presheaf.obj U))
    exact ModuleCat.ofHom
      ((show X.ringCatSheaf.obj.obj U from X.presheaf.map U.unop.leTop.op a) •
        LinearMap.id (R := X.ringCatSheaf.obj.obj U) (M := M.val.obj U))
  val.naturality {U V} f := by
    ext x
    change (show X.ringCatSheaf.obj.obj V from X.presheaf.map V.unop.leTop.op a) •
        (show M.val.obj V from M.val.map f x) =
      M.val.map f
        ((show X.ringCatSheaf.obj.obj U from X.presheaf.map U.unop.leTop.op a) • x)
    rw [M.val.map_smul]
    congr 1
    exact (congrArg (fun k => k a) (X.presheaf.map_comp U.unop.leTop.op f))

/-- Every endomorphism of the structure sheaf as a module over itself is multiplication by a
global section, namely the image of `1` under the endomorphism. -/
lemma sectionScalar_unit_surjective (X : Scheme.{u})
    (f : SheafOfModules.unit X.ringCatSheaf ⟶ SheafOfModules.unit X.ringCatSheaf) :
    ∃ a, sectionScalar X a _ = f := by
  refine ⟨f.val.app (.op ⊤) (1 : Γ(X, ⊤)), ?_⟩
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change X.presheaf.obj U at x
  have h := PresheafOfModules.naturality_apply f.val U.unop.leTop.op (1 : Γ(X, ⊤))
  change f.val.app U (X.presheaf.map U.unop.leTop.op 1) =
    X.presheaf.map U.unop.leTop.op (f.val.app (.op ⊤) (1 : Γ(X, ⊤))) at h
  rw [map_one] at h
  change X.presheaf.map U.unop.leTop.op (f.val.app (.op ⊤) (1 : Γ(X, ⊤))) * x = f.val.app U x
  exact (congrArg (fun r => r * x) h.symm).trans
    ((mul_comm _ _).trans
      (((f.val.app U).hom.map_smul x (1 : X.presheaf.obj U)).symm.trans
        (congrArg (f.val.app U).hom (mul_one x))))

/-- For a scheme over `R`, multiplication by the image of `r : R` in the global sections of the
structure sheaf is the action of `r` coming from the `R`-linear structure on module sheaves. -/
lemma sectionScalar_base (R : Type u) [CommRing R]
    (X : Over (Spec (.of R))) (r : R) (M : X.left.Modules) :
    letI : Linear R X.left.Modules := AlgebraicGeometry.modulesLinear R X
    sectionScalar X.left (X.hom.appTop ((Scheme.ΓSpecIso (.of R)).inv r)) M = r • 𝟙 M := by
  dsimp only
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (show X.left.ringCatSheaf.obj.obj U from X.left.presheaf.map U.unop.leTop.op
      (X.hom.appTop ((Scheme.ΓSpecIso (.of R)).inv r))) • x =
    ((AlgebraicGeometry.baseScalar R X r).app M).val.app U x
  rfl

end AlgebraicGeometry.IntegralTransformQcoh

end
