/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/QuasiCoherent/AffineReconstruction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.PullbackInvertible.Basic
public import SchemeTheory.Descent.FpqcQuasicoherent
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.CategoryTheory.Center.Linear
public import Mathlib.CategoryTheory.Center.Localization
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.Algebra.Category.ModuleCat.Subobject
public import Mathlib.CategoryTheory.Abelian.Subobject
public import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems
public import Mathlib.CategoryTheory.Limits.Shapes.NormalMono.Equalizers
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.CategoryTheory.Limits.Constructions.Filtered
public import Mathlib.CategoryTheory.Preadditive.SingleObj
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
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.CategoryTheory.Limits.Preserves.Filtered
public import Mathlib.CategoryTheory.Presentable.Adjunction
public import Mathlib.CategoryTheory.Presentable.Finite
public import Mathlib.CategoryTheory.Presentable.Limits
public import Mathlib.CategoryTheory.Presentable.Type
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.CategoryTheory.Filtered.FinallySmall
public import Preliminaries.CommutativeAlgebra.Coherent.Basic
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.CategoryTheory.Adjunction.PartialAdjoint
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
public import Mathlib.CategoryTheory.Monoidal.Linear
public import SchemeTheory.Schemes.QuasiCoherent.EquivalenceOfIso
public import SchemeTheory.Schemes.Schemes.ZariskiAndSeparation.AffineTensor

/-!
# Gabriel–Rosenberg reconstruction for affine schemes

Let `X` and `Y` be affine schemes and let `F : QCoh(𝒪_X) ⥤ QCoh(𝒪_Y)` be an equivalence of
their categories of quasi-coherent modules.  Then there are an isomorphism of schemes
`f : Y ≅ X` and an invertible sheaf `L` of `𝒪_Y`-modules such that `F` is inverse image along
`f` followed by `- ⊗_{𝒪_Y} L`.  The same statement is also recorded with the invertible object
read as a `Γ(Y, ⊤)`-module.

## Main definitions

* `AlgebraicGeometry.affineQuasicoherentModulesEquiv` — for `X` affine, the equivalence
  `ModuleCat Γ(X, ⊤) ≌ QCoh(𝒪_X)` given by the tilde construction on `Spec Γ(X, ⊤)` and
  transport along `X.isoSpec`.

## References

* [Stacks Project, Proposition 56.6.6 (Tag 0GPJ)](https://stacks.math.columbia.edu/tag/0GPJ)
* [Stacks Project, Lemma 56.6.1 (Tag 0GP0)](https://stacks.math.columbia.edu/tag/0GP0)
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory

universe u

namespace AlgebraicGeometry

/-- **For an affine scheme `X`, modules over `Γ(X, ⊤)` are the quasi-coherent
`𝒪_X`-modules.** This is the tilde equivalence on `Spec Γ(X, ⊤)` followed by transport along
the isomorphism `X.isoSpec`. -/
noncomputable def affineQuasicoherentModulesEquiv (X : Scheme.{u}) [IsAffine X] :
    ModuleCat.{u} Γ(X, ⊤) ≌ (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory :=
  tildeEquiv.trans (quasicoherentModulesEquivOfSchemeIso X.isoSpec).symm

/-- Forgetting quasi-coherence, the affine comparison is the tilde functor followed by
restriction along `X.isoSpec.hom`. -/
lemma affineQuasicoherentModulesEquiv_functor_comp_ι (X : Scheme.{u}) [IsAffine X] :
    (affineQuasicoherentModulesEquiv X).functor ⋙
        ObjectProperty.ι (SheafOfModules.isQuasicoherent X.ringCatSheaf) =
      tilde.functor Γ(X, ⊤) ⋙
        Scheme.Modules.restrictFunctor (f := X.isoSpec.hom) := rfl

/-- Forgetting quasi-coherence, the affine comparison is the tilde functor followed by inverse
image along `X.isoSpec.hom`. -/
noncomputable def affineQuasicoherentModulesEquivCompι (X : Scheme.{u}) [IsAffine X] :
    (affineQuasicoherentModulesEquiv X).functor ⋙
        ObjectProperty.ι (SheafOfModules.isQuasicoherent X.ringCatSheaf) ≅
      tilde.functor Γ(X, ⊤) ⋙ Scheme.Modules.pullback X.isoSpec.hom :=
  eqToIso (affineQuasicoherentModulesEquiv_functor_comp_ι X) ≪≫
    Functor.isoWhiskerLeft _ (Scheme.Modules.restrictFunctorIsoPullback X.isoSpec.hom)

end AlgebraicGeometry

end
