/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/StalkCohomologyMapTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.StalkCohomologyMap
public import Preliminaries.MoreOnAlgebra.Tor.DerivedBaseChangeComparison

/-!
# The base change map on cohomology of stalks and isomorphisms

Let `X' ⟶ X` over `S' ⟶ S` be a commutative square of schemes, `K` in `D(𝒪_X)`, `K'` in `D(𝒪_{X'})`
and `φ : L(g')^* K ⟶ K'`.  At a point of `X'` this gives the base change map on cohomology
([Stacks, Tag 0DJ7]). It is natural in `K` and `K'`; in particular, whether it is an isomorphism
depends only on the isomorphism class of `(K, K', φ)`.

## Main definitions

* `RingTheory.TorIndependence.baseChangeCohomologyMapHom`: the map `Hⁿ(K₁ ⊗ᴸ_R R') ⟶ Hⁿ(K₂ ⊗ᴸ_R
  R')` of `A ⊗_R R'`-modules induced by `K₁ ⟶ K₂`.

## Main results

* `AlgebraicGeometry.baseChangeCohomologyMap_comp_source`: naturality in `K`.
* `AlgebraicGeometry.isIso_baseChangeCohomologyMap_iff_of_isIso_source`: isomorphisms of `K`.
* `AlgebraicGeometry.isIso_baseChangeCohomologyMap_iff_of_isIso_target`: isomorphisms of `K'`.

## References

* [Stacks Project, Tag 0DJ7](https://stacks.math.columbia.edu/tag/0DJ7)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open RingTheory.TorIndependence
open scoped TensorProduct
open scoped ChangeOfRings

universe u w w'

namespace RingTheory.TorIndependence

variable {R A R' : Type u} [CommRing R] [CommRing A] [CommRing R']
  [Algebra R A] [Algebra R R']
  [HasDerivedCategory.{w} (ModuleCat.{u} R)] [HasDerivedCategory.{w} (ModuleCat.{u} A)]
  [HasDerivedCategory.{w} (ModuleCat.{u} R')]

/-- The `R'`-linear map `Hⁿ(K₁ ⊗ᴸ_R R') ⟶ Hⁿ(K₂ ⊗ᴸ_R R')` induced by `θ : K₁ ⟶ K₂`. -/
abbrev baseChangeCohomologyOverBaseMap (K₁ K₂ : DerivedCategory (ModuleCat.{u} A))
    (θ : K₁ ⟶ K₂) (n : ℤ) :
    baseChangeCohomologyOverBase (R := R) (R' := R') K₁ n ⟶
      baseChangeCohomologyOverBase (R := R) (R' := R') K₂ n :=
  (DerivedCategory.homologyFunctor (ModuleCat.{u} R') n).map
    ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
      (algebraMap R R')).functor.map
      ((ModuleCat.restrictScalars (algebraMap R A)).mapDerivedCategory.map θ))

/-- The `R'`-linear map induced by the identity is the identity. -/
private theorem baseChangeCohomologyOverBaseMap_id (K : DerivedCategory (ModuleCat.{u} A))
    (n : ℤ) : baseChangeCohomologyOverBaseMap (R := R) (R' := R') K K (𝟙 K) n = 𝟙 _ := by
  simp only [baseChangeCohomologyOverBaseMap, CategoryTheory.Functor.map_id]

/-- The `R'`-linear map induced by a composite is the composite of the induced maps. -/
private theorem baseChangeCohomologyOverBaseMap_comp {K₁ K₂ K₃ : DerivedCategory (ModuleCat.{u} A)}
    (θ : K₁ ⟶ K₂) (θ' : K₂ ⟶ K₃) (n : ℤ) :
    baseChangeCohomologyOverBaseMap (R := R) (R' := R') K₁ K₃ (θ ≫ θ') n =
      baseChangeCohomologyOverBaseMap (R := R) (R' := R') K₁ K₂ θ n ≫
        baseChangeCohomologyOverBaseMap (R := R) (R' := R') K₂ K₃ θ' n := by
  simp only [baseChangeCohomologyOverBaseMap, CategoryTheory.Functor.map_comp]

/-- The induced map is linear over `R'`, acting through `A ⊗_R R'`. -/
theorem baseChangeCohomologyOverBaseMap_includeRight_smul
    (K₁ K₂ : DerivedCategory (ModuleCat.{u} A)) (θ : K₁ ⟶ K₂) (n : ℤ)
    (r : R') (m : baseChangeCohomology (R := R) (R' := R') K₁ n) :
    (baseChangeCohomologyOverBaseMap (R := R) (R' := R') K₁ K₂ θ n).hom
        ((Algebra.TensorProduct.includeRight r : A ⊗[R] R') • m) =
      (Algebra.TensorProduct.includeRight r : A ⊗[R] R') •
        (show baseChangeCohomology (R := R) (R' := R') K₂ n from
          (baseChangeCohomologyOverBaseMap (R := R) (R' := R') K₁ K₂ θ n).hom m) := by
  rw [baseChangeCohomology_includeRight_smul, baseChangeCohomology_includeRight_smul]
  exact (baseChangeCohomologyOverBaseMap (R := R) (R' := R') K₁ K₂ θ n).hom.map_smul r m

/-- The induced map is linear over `A`, acting through `A ⊗_R R'`. -/
theorem baseChangeCohomologyOverBaseMap_includeLeft_smul
    (K₁ K₂ : DerivedCategory (ModuleCat.{u} A)) (θ : K₁ ⟶ K₂) (n : ℤ)
    (a : A) (m : baseChangeCohomology (R := R) (R' := R') K₁ n) :
    (baseChangeCohomologyOverBaseMap (R := R) (R' := R') K₁ K₂ θ n).hom
        ((Algebra.TensorProduct.includeLeft (R := R) (S := R) a : A ⊗[R] R') • m) =
      (Algebra.TensorProduct.includeLeft (R := R) (S := R) a : A ⊗[R] R') •
        (show baseChangeCohomology (R := R) (R' := R') K₂ n from
          (baseChangeCohomologyOverBaseMap (R := R) (R' := R') K₁ K₂ θ n).hom m) := by
  rw [baseChangeCohomology_includeLeft_smul, baseChangeCohomology_includeLeft_smul]
  have hc : baseChangeCohomologyOverBaseMap (R := R) (R' := R') K₁ K₁ (a • 𝟙 K₁) n ≫
        baseChangeCohomologyOverBaseMap (R := R) (R' := R') K₁ K₂ θ n =
      baseChangeCohomologyOverBaseMap (R := R) (R' := R') K₁ K₂ θ n ≫
        baseChangeCohomologyOverBaseMap (R := R) (R' := R') K₂ K₂ (a • 𝟙 K₂) n := by
    rw [← baseChangeCohomologyOverBaseMap_comp, ← baseChangeCohomologyOverBaseMap_comp]
    simp only [Linear.smul_comp, Category.id_comp, Linear.comp_smul, Category.comp_id]
  exact congrArg (fun l ↦ l.hom m) hc

/-- The `A ⊗_R R'`-linear map `Hⁿ(K₁ ⊗ᴸ_R R') ⟶ Hⁿ(K₂ ⊗ᴸ_R R')` induced by `θ : K₁ ⟶ K₂`. -/
def baseChangeCohomologyMapHom (K₁ K₂ : DerivedCategory (ModuleCat.{u} A)) (θ : K₁ ⟶ K₂)
    (n : ℤ) :
    baseChangeCohomology (R := R) (R' := R') K₁ n ⟶
      baseChangeCohomology (R := R) (R' := R') K₂ n :=
  ModuleCat.ofHom
    (X := baseChangeCohomology (R := R) (R' := R') K₁ n)
    (Y := baseChangeCohomology (R := R) (R' := R') K₂ n)
    (show baseChangeCohomology (R := R) (R' := R') K₁ n →ₗ[A ⊗[R] R']
        baseChangeCohomology (R := R) (R' := R') K₂ n from
      { toFun := fun m ↦
          (baseChangeCohomologyOverBaseMap (R := R) (R' := R') K₁ K₂ θ n).hom m
        map_add' := fun x y ↦ map_add _ x y
        map_smul' := fun t m ↦ by
          induction t using TensorProduct.inductionOn with
          | add x y hx hy =>
            simp only [RingHom.id_apply] at hx hy ⊢
            rw [add_smul]
            exact (map_add _ _ _).trans
              ((congrArg₂ (· + ·) hx hy).trans (add_smul x y _).symm)
          | tmul a r =>
            have ht : a ⊗ₜ[R] r =
                (Algebra.TensorProduct.includeLeft (R := R) (S := R) a : A ⊗[R] R') *
                  Algebra.TensorProduct.includeRight r := by
              change a ⊗ₜ[R] r = (a ⊗ₜ[R] 1) * (1 ⊗ₜ[R] r)
              rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
            rw [ht, mul_smul, baseChangeCohomologyOverBaseMap_includeLeft_smul,
              baseChangeCohomologyOverBaseMap_includeRight_smul, ← mul_smul, ← ht]
            rfl })

/-- The map induced by the identity is the identity. -/
theorem baseChangeCohomologyMapHom_id (K : DerivedCategory (ModuleCat.{u} A)) (n : ℤ) :
    baseChangeCohomologyMapHom (R := R) (R' := R') K K (𝟙 K) n = 𝟙 _ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  exact congrArg (fun l ↦ l.hom m) (baseChangeCohomologyOverBaseMap_id (R := R) (R' := R') K n)

/-- The map induced by a composite is the composite of the induced maps. -/
theorem baseChangeCohomologyMapHom_comp {K₁ K₂ K₃ : DerivedCategory (ModuleCat.{u} A)}
    (θ : K₁ ⟶ K₂) (θ' : K₂ ⟶ K₃) (n : ℤ) :
    baseChangeCohomologyMapHom (R := R) (R' := R') K₁ K₃ (θ ≫ θ') n =
      baseChangeCohomologyMapHom (R := R) (R' := R') K₁ K₂ θ n ≫
        baseChangeCohomologyMapHom (R := R) (R' := R') K₂ K₃ θ' n := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  exact congrArg (fun l ↦ l.hom m)
    (baseChangeCohomologyOverBaseMap_comp (R := R) (R' := R') θ θ' n)

/-- The map induced by an isomorphism is an isomorphism. -/
theorem isIso_baseChangeCohomologyMapHom {K₁ K₂ : DerivedCategory (ModuleCat.{u} A)}
    (θ : K₁ ⟶ K₂) (hθ : IsIso θ) (n : ℤ) :
    IsIso (baseChangeCohomologyMapHom (R := R) (R' := R') K₁ K₂ θ n) := by
  let := hθ
  exact ⟨baseChangeCohomologyMapHom (R := R) (R' := R') K₂ K₁ (inv θ) n,
    by rw [← baseChangeCohomologyMapHom_comp, IsIso.hom_inv_id, baseChangeCohomologyMapHom_id],
    by rw [← baseChangeCohomologyMapHom_comp, IsIso.inv_hom_id, baseChangeCohomologyMapHom_id]⟩

section Comparison

variable {A' : Type u} [CommRing A'] [Algebra R A'] [Algebra A A'] [Algebra R' A']
  [IsScalarTower R A A'] [IsScalarTower R R' A'] [HasDerivedCategory.{w} (ModuleCat.{u} A')]

/-- The comparison map on cohomology `Hⁿ(K₁ ⊗ᴸ_R R') ⟶ Hⁿ(K')` for the composite of `θ` and `φ` is
the map induced by `θ` followed by the comparison map for `φ`. -/
private theorem homologyFunctor_map_comparison_comp_source
    (K₁ K₂ : DerivedCategory (ModuleCat.{u} A)) (K' : DerivedCategory (ModuleCat.{u} A'))
    (θ : K₁ ⟶ K₂) (φ : (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u,
      u} (algebraMap A A')).functor.obj K₂ ⟶ K') (n : ℤ) :
    let Tg := CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
      (algebraMap R R')
    let Th := CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
      (algebraMap A A')
    let τ := (@derivedBaseChangeComparison.{u, u, u, u, u, w, w, w, w}
      R A R' A' _ _ _ _ _ _ _ _ (algebraMap R A) (algebraMap R R') (algebraMap A A')
      (algebraMap R' A') ((IsScalarTower.algebraMap_eq R A A').symm.trans
        (IsScalarTower.algebraMap_eq R R' A')) Tg.functor Th.functor Tg.comparison
      Th.comparison Tg.isLeftDerived Th.isLeftDerived).2.1
    let C := (ModuleCat.restrictScalars (algebraMap R' A')).mapDerivedCategory
    let J := DerivedCategory.homologyFunctor (ModuleCat.{u} R') n
    J.map (τ.app K₁ ≫ C.map (Th.functor.map θ ≫ φ)) =
      baseChangeCohomologyOverBaseMap (R := R) (R' := R') K₁ K₂ θ n ≫
        J.map (τ.app K₂ ≫ C.map φ) := by
  intro Tg Th τ C J
  have hτ : τ.app K₁ ≫ C.map (Th.functor.map θ) =
      Tg.functor.map ((ModuleCat.restrictScalars (algebraMap R A)).mapDerivedCategory.map θ) ≫
        τ.app K₂ := (τ.naturality θ).symm
  rw [CategoryTheory.Functor.map_comp C, ← Category.assoc, hτ, Category.assoc,
    CategoryTheory.Functor.map_comp J]

/-- The base change map on cohomology for the composite of `θ` and `φ` is the extension of scalars
of the map induced by `θ` followed by the base change map for `φ`. -/
private theorem choose_ringBaseChangeCohomologyMap_comp_source
    (K₁ K₂ : DerivedCategory (ModuleCat.{u} A)) (K' : DerivedCategory (ModuleCat.{u} A'))
    (θ : K₁ ⟶ K₂) (φ : (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u,
      u} (algebraMap A A')).functor.obj K₂ ⟶ K') (n : ℤ) :
    Classical.choose (existsUnique_baseChangeCohomologyMap (R := R) (R' := R') K₁ K'
        ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
          (algebraMap A A')).functor.map θ ≫ φ) n).exists =
      (ModuleCat.extendScalars _).map (baseChangeCohomologyMapHom K₁ K₂ θ n) ≫
        Classical.choose (existsUnique_baseChangeCohomologyMap (R := R) (R' := R') K₂ K'
          φ n).exists := by
  let P₁ := existsUnique_baseChangeCohomologyMap (R := R) (R' := R') K₁ K'
    ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
      (algebraMap A A')).functor.map θ ≫ φ) n
  let P₂ := existsUnique_baseChangeCohomologyMap (R := R) (R' := R') K₂ K' φ n
  have h₁ := Classical.choose_spec P₁.exists
  have h₂ := Classical.choose_spec P₂.exists
  apply ModuleCat.ExtendScalars.hom_ext
  intro m
  let m₀ : baseChangeCohomologyOverBase (R := R) (R' := R') K₁ n := m
  let m₁ : baseChangeCohomologyOverBase (R := R) (R' := R') K₂ n :=
    (baseChangeCohomologyOverBaseMap (R := R) (R' := R') K₁ K₂ θ n).hom m
  change (Classical.choose P₁.exists).hom
      ((1 : A') ⊗ₜ[((A ⊗[R] R')),
        (Algebra.TensorProduct.lift
          (IsScalarTower.toAlgHom R A A')
          (IsScalarTower.toAlgHom R R' A')
          (fun _ _ ↦ Commute.all _ _)).toRingHom] m) =
    (Classical.choose P₂.exists).hom
      ((1 : A') ⊗ₜ[((A ⊗[R] R')),
        (Algebra.TensorProduct.lift
          (IsScalarTower.toAlgHom R A A')
          (IsScalarTower.toAlgHom R R' A')
          (fun _ _ ↦ Commute.all _ _)).toRingHom] m₁)
  rw [h₁ m₀, h₂ m₁]
  exact congrArg (fun z ↦ (((ModuleCat.restrictScalars
    (algebraMap R' A')).mapDerivedCategoryHomologyIso n).app K').hom.hom z)
      (congrArg (fun l ↦ l.hom m₀)
        (homologyFunctor_map_comparison_comp_source (R := R) (R' := R') K₁ K₂ K' θ φ n))

end Comparison

end RingTheory.TorIndependence

namespace AlgebraicGeometry

open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)

attribute [local instance] instHasDerivedCategoryRingedSpaceModules

attribute [local implicit_reducible] structureSheafRing

/-- Let `θ : K₁ ⟶ K₂` be a map in `D(𝒪_X)` and `φ : L(g')^* K₂ ⟶ K'`.  The base change map
`AlgebraicGeometry.baseChangeCohomologyMap` for `L(g')^*(θ) ≫ φ` is the extension of scalars of the
map on cohomology induced by `θ`, followed by the base change map for `φ`. -/
theorem baseChangeCohomologyMap_comp_source {X X' S S' : Scheme.{u}}
    (f : X ⟶ S) (g : S' ⟶ S) (f' : X' ⟶ S') (g' : X' ⟶ X) (w : g' ≫ f = f' ≫ g)
    [HasDerivedCategory.{w'} X.Modules] [HasDerivedCategory.{w'} X'.Modules]
    (K₁ K₂ : DerivedCategory X.Modules) (K' : DerivedCategory X'.Modules)
    (θ : K₁ ⟶ K₂) (φ : (derivedPullback g'.toLRSHom.toShHom).obj K₂ ⟶ K') (x' : X')
    [HasDerivedCategory.{w'} (ModuleCat.{u} (S.presheaf.stalk (f (g' x'))))]
    [HasDerivedCategory.{w'} (ModuleCat.{u} (X.presheaf.stalk (g' x')))]
    [HasDerivedCategory.{w'} (ModuleCat.{u} (S'.presheaf.stalk (f' x')))]
    [HasDerivedCategory.{w'} (ModuleCat.{u} (X'.presheaf.stalk x'))]
    (n : ℤ) :
    letI : Algebra (S.presheaf.stalk (f (g' x'))) (X.presheaf.stalk (g' x')) :=
      ((f.stalkMap (g' x')).hom).toAlgebra
    letI : Algebra (S.presheaf.stalk (f (g' x'))) (S'.presheaf.stalk (f' x')) :=
      (baseStalkMap f g f' g' w x').toAlgebra
    letI : Algebra (S.presheaf.stalk (f (g' x'))) (X'.presheaf.stalk x') :=
      (((g'.stalkMap x').hom).comp ((f.stalkMap (g' x')).hom)).toAlgebra
    letI : Algebra (X.presheaf.stalk (g' x')) (X'.presheaf.stalk x') :=
      ((g'.stalkMap x').hom).toAlgebra
    letI : Algebra (S'.presheaf.stalk (f' x')) (X'.presheaf.stalk x') :=
      ((f'.stalkMap x').hom).toAlgebra
    letI : IsScalarTower (S.presheaf.stalk (f (g' x'))) (X.presheaf.stalk (g' x'))
        (X'.presheaf.stalk x') := IsScalarTower.of_algebraMap_eq' rfl
    letI : IsScalarTower (S.presheaf.stalk (f (g' x'))) (S'.presheaf.stalk (f' x'))
        (X'.presheaf.stalk x') := IsScalarTower.of_algebraMap_eq' (stalkMap_square f g f' g' w x')
    baseChangeCohomologyMap f g f' g' w K₁ K'
        ((derivedPullback g'.toLRSHom.toShHom).map θ ≫ φ) x' n =
      (ModuleCat.extendScalars _).map
          (baseChangeCohomologyMapHom ((derivedStalkFunctor (g' x')).obj K₁)
            ((derivedStalkFunctor (g' x')).obj K₂) ((derivedStalkFunctor (g' x')).map θ) n) ≫
        baseChangeCohomologyMap f g f' g' w K₂ K' φ x' n := by
  let : Algebra (S.presheaf.stalk (f (g' x'))) (X.presheaf.stalk (g' x')) :=
    ((f.stalkMap (g' x')).hom).toAlgebra
  let : Algebra (S.presheaf.stalk (f (g' x'))) (S'.presheaf.stalk (f' x')) :=
    (baseStalkMap f g f' g' w x').toAlgebra
  let : Algebra (S.presheaf.stalk (f (g' x'))) (X'.presheaf.stalk x') :=
    (((g'.stalkMap x').hom).comp ((f.stalkMap (g' x')).hom)).toAlgebra
  let : Algebra (X.presheaf.stalk (g' x')) (X'.presheaf.stalk x') :=
    ((g'.stalkMap x').hom).toAlgebra
  let : Algebra (S'.presheaf.stalk (f' x')) (X'.presheaf.stalk x') :=
    ((f'.stalkMap x').hom).toAlgebra
  let : IsScalarTower (S.presheaf.stalk (f (g' x'))) (X.presheaf.stalk (g' x'))
      (X'.presheaf.stalk x') := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower (S.presheaf.stalk (f (g' x'))) (S'.presheaf.stalk (f' x'))
      (X'.presheaf.stalk x') := IsScalarTower.of_algebraMap_eq' (stalkMap_square f g f' g' w x')
  let F := derivedStalkFunctor x'
  let ι₁ := (derivedPullbackStalkIso g' x').inv.app K₁
  let ι₂ := (derivedPullbackStalkIso g' x').inv.app K₂
  let T := CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
    (algebraMap (X.presheaf.stalk (g' x')) (X'.presheaf.stalk x'))
  have hι : T.functor.map ((derivedStalkFunctor (g' x')).map θ) ≫ ι₂ =
      ι₁ ≫ F.map ((derivedPullback g'.toLRSHom.toShHom).map θ) :=
    (derivedPullbackStalkIso g' x').inv.naturality θ
  have hin : ι₁ ≫ F.map ((derivedPullback g'.toLRSHom.toShHom).map θ ≫ φ) =
      T.functor.map ((derivedStalkFunctor (g' x')).map θ) ≫ ι₂ ≫ F.map φ := by
    rw [← Category.assoc, hι, Category.assoc]
    exact congrArg (fun z ↦ ι₁ ≫ z) (F.map_comp _ _)
  exact (congrArg (fun ψ ↦ Classical.choose (existsUnique_baseChangeCohomologyMap
    (R := S.presheaf.stalk (f (g' x'))) (R' := S'.presheaf.stalk (f' x'))
    ((derivedStalkFunctor (g' x')).obj K₁) (F.obj K') ψ n).exists) hin).trans
      (choose_ringBaseChangeCohomologyMap_comp_source _ _ _ _ _ n)

/-- Let `θ : K₁ ⟶ K₂` be an isomorphism in `D(𝒪_X)` and `φ : L(g')^* K₂ ⟶ K'`.  The base change map
`AlgebraicGeometry.baseChangeCohomologyMap` for `L(g')^*(θ) ≫ φ` is an isomorphism if and only if
that for `φ` is one. -/
theorem isIso_baseChangeCohomologyMap_iff_of_isIso_source {X X' S S' : Scheme.{u}}
    (f : X ⟶ S) (g : S' ⟶ S) (f' : X' ⟶ S') (g' : X' ⟶ X) (w : g' ≫ f = f' ≫ g)
    [HasDerivedCategory.{w'} X.Modules] [HasDerivedCategory.{w'} X'.Modules]
    (K₁ K₂ : DerivedCategory X.Modules) (K' : DerivedCategory X'.Modules)
    (θ : K₁ ⟶ K₂) (hθ : IsIso θ)
    (φ : (derivedPullback g'.toLRSHom.toShHom).obj K₂ ⟶ K') (x' : X')
    [HasDerivedCategory.{w'} (ModuleCat.{u} (S.presheaf.stalk (f (g' x'))))]
    [HasDerivedCategory.{w'} (ModuleCat.{u} (X.presheaf.stalk (g' x')))]
    [HasDerivedCategory.{w'} (ModuleCat.{u} (S'.presheaf.stalk (f' x')))]
    [HasDerivedCategory.{w'} (ModuleCat.{u} (X'.presheaf.stalk x'))]
    (n : ℤ) :
    IsIso (baseChangeCohomologyMap f g f' g' w K₁ K'
        ((derivedPullback g'.toLRSHom.toShHom).map θ ≫ φ) x' n) ↔
      IsIso (baseChangeCohomologyMap f g f' g' w K₂ K' φ x' n) := by
  let : Algebra (S.presheaf.stalk (f (g' x'))) (X.presheaf.stalk (g' x')) :=
    ((f.stalkMap (g' x')).hom).toAlgebra
  let : Algebra (S.presheaf.stalk (f (g' x'))) (S'.presheaf.stalk (f' x')) :=
    (baseStalkMap f g f' g' w x').toAlgebra
  let : Algebra (S.presheaf.stalk (f (g' x'))) (X'.presheaf.stalk x') :=
    (((g'.stalkMap x').hom).comp ((f.stalkMap (g' x')).hom)).toAlgebra
  let : Algebra (X.presheaf.stalk (g' x')) (X'.presheaf.stalk x') :=
    ((g'.stalkMap x').hom).toAlgebra
  let : Algebra (S'.presheaf.stalk (f' x')) (X'.presheaf.stalk x') :=
    ((f'.stalkMap x').hom).toAlgebra
  let : IsScalarTower (S.presheaf.stalk (f (g' x'))) (X.presheaf.stalk (g' x'))
      (X'.presheaf.stalk x') := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower (S.presheaf.stalk (f (g' x'))) (S'.presheaf.stalk (f' x'))
      (X'.presheaf.stalk x') := IsScalarTower.of_algebraMap_eq' (stalkMap_square f g f' g' w x')
  rw [baseChangeCohomologyMap_comp_source f g f' g' w K₁ K₂ K' θ φ x' n]
  have hθx : IsIso ((derivedStalkFunctor (g' x')).map θ) :=
    ((derivedStalkFunctor (g' x')).mapIso (@asIso _ _ _ _ _ hθ)).isIso_hom
  have hb := isIso_baseChangeCohomologyMapHom (R := S.presheaf.stalk (f (g' x')))
    (R' := S'.presheaf.stalk (f' x')) ((derivedStalkFunctor (g' x')).map θ) hθx n
  exact isIso_comp_left_iff _ _

/-- Let `ψ : K' ⟶ K''` be an isomorphism in `D(𝒪_{X'})` and `φ : L(g')^* K ⟶ K'`.  The base change
map `AlgebraicGeometry.baseChangeCohomologyMap` for `φ ≫ ψ` is an isomorphism if and only if that
for `φ` is one. -/
theorem isIso_baseChangeCohomologyMap_iff_of_isIso_target {X X' S S' : Scheme.{u}}
    (f : X ⟶ S) (g : S' ⟶ S) (f' : X' ⟶ S') (g' : X' ⟶ X) (w : g' ≫ f = f' ≫ g)
    [HasDerivedCategory.{w'} X.Modules] [HasDerivedCategory.{w'} X'.Modules]
    (K : DerivedCategory X.Modules) (K' K'' : DerivedCategory X'.Modules)
    (φ : (derivedPullback g'.toLRSHom.toShHom).obj K ⟶ K') (ψ : K' ⟶ K'') (hψ : IsIso ψ)
    (x' : X')
    [HasDerivedCategory.{w'} (ModuleCat.{u} (S.presheaf.stalk (f (g' x'))))]
    [HasDerivedCategory.{w'} (ModuleCat.{u} (X.presheaf.stalk (g' x')))]
    [HasDerivedCategory.{w'} (ModuleCat.{u} (S'.presheaf.stalk (f' x')))]
    [HasDerivedCategory.{w'} (ModuleCat.{u} (X'.presheaf.stalk x'))]
    (n : ℤ) :
    IsIso (baseChangeCohomologyMap f g f' g' w K K'' (φ ≫ ψ) x' n) ↔
      IsIso (baseChangeCohomologyMap f g f' g' w K K' φ x' n) := by
  rw [baseChangeCohomologyMap_comp]
  have hm : IsIso ((DerivedCategory.homologyFunctor
      (ModuleCat.{u} (X'.presheaf.stalk x')) n).map ((derivedStalkFunctor x').map ψ)) := by
    let := hψ
    infer_instance
  exact isIso_comp_right_iff _ _

end AlgebraicGeometry

end
