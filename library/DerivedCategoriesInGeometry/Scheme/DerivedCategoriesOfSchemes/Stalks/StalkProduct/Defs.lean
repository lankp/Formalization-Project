/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Stalks.ProductWithGenerator.Defs
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FibreTensorStalkInstance
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.Composition

/-!
# Products on the stalks of a derived tensor product with a pullback

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.pullbackStalkClass`: the map `M_{p(v)} → H⁰((Lp^*M)_v)`,
  `m ↦ m ⊗ 1`.
* `AlgebraicGeometry.Scheme.Hom.stalkProduct`: the product
  `Hⁿ(E_v) × M_{p(v)} → Hⁿ((E ⊗ᴸ Lp^*M)_v)`.
* `AlgebraicGeometry.Scheme.Hom.tensorStalkProduct`: the induced map on the tensor product.
* `AlgebraicGeometry.Scheme.Hom.derivedPullbackSingleStalkIso`: the stalk of the derived
  pullback of a module.
-/

@[expose] public noncomputable section

open AlgebraicGeometry.Scheme.Modules (derivedPullback)
open CategoryTheory DerivedCategory RingTheory.TorProducts
  CochainComplex.DerivedTensor CochainComplex.DerivedExtensionScalars
open DCAG.ModuleSkyscraper (modulesStalkFunctor)
open scoped TensorProduct

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace AlgebraicGeometry.Scheme.Hom

variable {W Y : Scheme.{u}} (p : W ⟶ Y) (v : W)

/-- The stalk at `v` of the derived pullback of a module in degree zero is the derived extension of
scalars of its stalk at `p(v)`. -/
def derivedPullbackSingleStalkIso (M : Y.Modules) :
    (derivedStalkFunctor v).obj ((derivedPullback p).obj ((singleFunctor Y.Modules 0).obj M)) ≅
      (totalDerivedExtensionScalars.{u, u, u} (p.stalkMap v).hom).functor.obj
        ((singleFunctor (ModuleCat.{u} (Y.presheaf.stalk (p v))) 0).obj
          ((modulesStalkFunctor Y (p v)).obj M)) :=
  (derivedPullbackStalkIso p v).app _ ≪≫
    (totalDerivedExtensionScalars.{u, u, u} (p.stalkMap v).hom).functor.mapIso
      (((modulesStalkFunctor Y (p v)).mapDerivedCategorySingleFunctor 0).app M)

/-- The map `M_{p(v)} → H⁰((Lp^*M)_v)`, `m ↦ m ⊗ 1`. -/
def pullbackStalkClass (M : Y.Modules) :
    (modulesStalkFunctor Y (p v)).obj M →ₛₗ[(p.stalkMap v).hom]
      (homologyFunctor (ModuleCat.{u} (W.presheaf.stalk v)) 0).obj
        ((derivedStalkFunctor v).obj
          ((derivedPullback p).obj ((singleFunctor Y.Modules 0).obj M))) :=
  ((homologyFunctor (ModuleCat.{u} (W.presheaf.stalk v)) 0).map
      (p.derivedPullbackSingleStalkIso v M).inv).hom ∘ₛₗ
    extendClass (p.stalkMap v).hom _ 0 ∘ₛₗ
      ((singleFunctorCompHomologyFunctorIso (ModuleCat.{u} (Y.presheaf.stalk (p v))) 0).inv.app
        ((modulesStalkFunctor Y (p v)).obj M)).hom

/-- The product `Hⁿ(E_v) × M_{p(v)} → Hⁿ((E ⊗ᴸ Lp^*M)_v)`, `(e, m) ↦ e · (m ⊗ 1)`, where `·` is the
product of cohomology classes `RingTheory.TorProducts.cohomologyTensorProduct` over the stalk of
`𝒪_W`. -/
def stalkProduct (E : DerivedCategory W.Modules) (M : Y.Modules) (n : ℤ)
    (e : (homologyFunctor (ModuleCat.{u} (W.presheaf.stalk v)) n).obj
      ((derivedStalkFunctor v).obj E)) (m : (modulesStalkFunctor Y (p v)).obj M) :
    (homologyFunctor (ModuleCat.{u} (W.presheaf.stalk v)) (n + 0)).obj ((derivedStalkFunctor v).obj
      (((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor W.toRingedSpace.sheaf).obj
        E).obj ((derivedPullback p).obj ((singleFunctor Y.Modules 0).obj M)))) :=
  (homologyFunctor (ModuleCat.{u} (W.presheaf.stalk v)) (n + 0)).map
    (derivedStalkTensorIso W v E _).inv (product _ _ n 0 e (p.pullbackStalkClass v M m))

/-- The product `Hⁿ(E_v) ⊗ M_{p(v)} → Hⁿ((E ⊗ᴸ Lp^*M)_v)` over the local ring of `Y` at `p(v)`,
which acts on the cohomology through the map of the local rings ([Stacks, Tag 068G]). -/
def tensorStalkProduct (E : DerivedCategory W.Modules) (M : Y.Modules) (n : ℤ) :
    (ModuleCat.restrictScalars (p.stalkMap v).hom).obj
        ((homologyFunctor (ModuleCat.{u} (W.presheaf.stalk v)) n).obj
          ((derivedStalkFunctor v).obj E)) ⊗[Y.presheaf.stalk (p v)]
      (modulesStalkFunctor Y (p v)).obj M →ₗ[Y.presheaf.stalk (p v)]
    (ModuleCat.restrictScalars (p.stalkMap v).hom).obj
      ((homologyFunctor (ModuleCat.{u} (W.presheaf.stalk v)) (n + 0)).obj
        ((derivedStalkFunctor v).obj
          (((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor W.toRingedSpace.sheaf).obj
            E).obj ((derivedPullback p).obj ((singleFunctor Y.Modules 0).obj M))))) :=
  let μ := (product ((derivedStalkFunctor v).obj E)
    ((derivedStalkFunctor v).obj ((derivedPullback p).obj ((singleFunctor Y.Modules 0).obj M))) n
      0).compr₂
      ((homologyFunctor (ModuleCat.{u} (W.presheaf.stalk v)) (n + 0)).map
        (derivedStalkTensorIso W v E _).inv).hom
  TensorProduct.lift (LinearMap.mk₂ _ (p.stalkProduct v E M n)
    (fun a a' _ ↦ μ.map_add₂ a a' _) (fun _ a _ ↦ μ.map_smul₂ _ a _)
    (fun a m m' ↦ congr(μ a $(map_add _ m m')).trans (map_add (μ a) _ _))
    fun c a m ↦ congr(μ a $((p.pullbackStalkClass v M).map_smulₛₗ c m)).trans
      ((μ a).map_smul _ _))

end AlgebraicGeometry.Scheme.Hom
