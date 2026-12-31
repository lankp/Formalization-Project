/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/LaurentPullbackCongr.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.QuadrupleChartGlue
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.QuadrupleSmall

/-!
# Maps of quadruples on an open covering

Let `g : T' ⟶ T` be a morphism, `L` and `L'` invertible sheaves on `T` and `T'` and `g^*L ≅ L'` an
isomorphism. It gives isomorphisms `g^*(L^{⊗i}) ≅ L'^{⊗i}` for all `i ∈ ℤ`. For an open immersion
`g` a map `ψ` on `T'` with values in the powers of `L'` gives morphisms between restrictions to
`T'`. If components on `T` have these restrictions on an open covering, then they satisfy the
conditions for a map of a quadruple.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.laurentPullbackCongrIso`: the isomorphisms
  `g^*(L^{⊗i}) ≅ L'^{⊗i}`.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.restrictLaurentPullbackCongrIso`: their form for the
  restriction along an open immersion.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Twisting.congrModuleInv`: a map `ψ` for `M'` as a
  map for an isomorphic sheaf `M`.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.chartLocalApp`: the morphisms between the
  restrictions given by a map `ψ`.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.pullbackFamily_congrIso_of_restrictFunctor_map_eq`:
  components with these restrictions have `ψ` as their inverse image.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.mul_of_chartLocal_cover`,
  `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.one_of_chartLocal_cover`,
  `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.epi_of_chartLocal_cover`: compatibility with
  products, with the unit, and surjectivity, from an open covering.

## References

* [Stacks Project, Tag 01NS](https://stacks.math.columbia.edu/tag/01NS)
* [Stacks Project, Tag 01NV](https://stacks.math.columbia.edu/tag/01NV)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

open AlgebraicGeometry DCAG.RingedSpace DCAG.PullbackTensorCoherence
open DCAG.SheafOfModules.TensorPower

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentCongr
open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentPullback

attribute [local instance] DCAG.PullbackGradedAlgebra.monoidalCategory

variable {T' T S : Scheme.{u}}

/-! ### The comparison of the powers -/

section Comparison

variable (g : T' ⟶ T) (L : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace))
  [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L]
  {L' : SheafOfModules.{u} (structureRingSheaf T'.toRingedSpace)}
  [DCAG.SheafOfModules.IsInvertible T'.toRingedSpace.presheaf (isSheafStruct T') L']
  (e : (pullbackFunctor (ringedSpaceHom g)).obj L ≅ L')

/-- The isomorphism `g^*(L^{⊗i}) ≅ L'^{⊗i}` given by an isomorphism `g^*L ≅ L'`. -/
def laurentPullbackCongrIso (i : ℤ) :
    (pullbackFunctor (ringedSpaceHom g)).obj ((laurent L).piece i) ≅ (laurent L').piece i :=
  asIso (laurentPullback g L i) ≪≫ congrIso e i

/-- This isomorphism is the composite of `g^*(L^{⊗i}) ≅ (g^*L)^{⊗i}` with the `i`-th power of
`g^*L ≅ L'`. -/
theorem laurentPullbackCongrIso_hom (i : ℤ) :
    (laurentPullbackCongrIso g L e i).hom = laurentPullback g L i ≫ (congrIso e i).hom :=
  rfl

/-- In a monoidal category, let `c` carry the product `m` to the product `m'`. The tensor product of
two composites, followed by `m'`, is the composite of the first tensor product with `m` and `c`. -/
theorem tensorMulTransport {C : Type*} [Category C] [MonoidalCategory C]
    {P₁ P₂ Q₁ Q₂ R₁ R₂ M N : C}
    (u₁ : P₁ ⟶ Q₁) (u₂ : P₂ ⟶ Q₂) (v₁ : Q₁ ⟶ R₁) (v₂ : Q₂ ⟶ R₂)
    (m : MonoidalCategoryStruct.tensorObj Q₁ Q₂ ⟶ M)
    (m' : MonoidalCategoryStruct.tensorObj R₁ R₂ ⟶ N) (c : M ⟶ N)
    (t : MonoidalCategoryStruct.tensorObj P₁ P₂ ⟶ M)
    (hc : m ≫ c = (v₁ ⊗ₘ v₂) ≫ m') (hmul : (u₁ ⊗ₘ u₂) ≫ m = t) :
    ((u₁ ≫ v₁) ⊗ₘ (u₂ ≫ v₂)) ≫ m' = t ≫ c := by
  rw [← MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc, ← hc, ← hmul]
  simp only [Category.assoc]

end Comparison

/-- The isomorphism of the restriction of `L^{⊗i}` along an open immersion `a` with `L'^{⊗i}` given
by an isomorphism `a^*L ≅ L'`. -/
def restrictLaurentPullbackCongrIso {V : Scheme.{u}} (a : V ⟶ T) [IsOpenImmersion a]
    (L : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace))
    [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L]
    {L' : SheafOfModules.{u} (structureRingSheaf V.toRingedSpace)}
    [DCAG.SheafOfModules.IsInvertible V.toRingedSpace.presheaf (isSheafStruct V) L']
    (e : (pullbackFunctor (ringedSpaceHom a)).obj L ≅ L') (i : ℤ) :
    Scheme.Modules.restrict ((laurent L).piece i) a ≅ (laurent L').piece i :=
  (Scheme.Modules.restrictFunctorIsoPullback a).app _ ≪≫ laurentPullbackCongrIso a L e i

/-! ### Maps for isomorphic invertible sheaves -/

namespace Twisting

variable {f : T ⟶ S}
  {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)} {d : ℤ}
  {M M' : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace)}
  [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) M]
  [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) M']

/-- A map `ψ` with values in the powers of `M'` gives a map with values in the powers of an
isomorphic sheaf `M`. -/
def congrModuleInv (ψ : Twisting f A d M') (e : M ≅ M') : Twisting f A d M where
  app i := ψ.app i ≫ (congrIso e i).inv
  app_mul i j :=
    (tensorMulTransport (ψ.app i) (ψ.app j) (congrIso e i).inv (congrIso e j).inv
      (SheafOfModules.GradedAlgebra.mulSheaf (laurent M') i j)
      (SheafOfModules.GradedAlgebra.mulSheaf (laurent M) i j) (congrIso e (i + j)).inv
      (inv (pullbackTensorComparison (ringedSpaceHom f) (A.piece (i * d)) (A.piece (j * d))) ≫
        (pullbackFunctor (ringedSpaceHom f)).map
          (A.mulSheaf (i * d) (j * d) ≫
            eqToHom (congrArg A.piece (by ring : i * d + j * d = (i + j) * d))) ≫ ψ.app (i + j))
      (LaurentAlgebraCongr.congrIso_inv_mulSheaf e i j) (ψ.app_mul i j)).trans
    ((Category.assoc _ _ _).trans
      (congrArg (fun z ↦ inv (pullbackTensorComparison (ringedSpaceHom f)
          (A.piece (i * d)) (A.piece (j * d))) ≫ z) (Category.assoc _ _ _)))
  app_one := by
    refine Eq.trans ?_ (ψ.app_one.trans ((oneHom_laurent M').trans (oneHom_laurent M).symm))
    rw [congrIso_zero]
    exact congrArg (fun z ↦ DCAG.PullbackGradedAlgebra.pullbackOne (ringedSpaceHom f) A ≫
      (pullbackFunctor (ringedSpaceHom f)).map
        (eqToHom (congrArg A.piece (by ring : (0 : ℤ) = 0 * d))) ≫ z)
      (Category.comp_id (ψ.app 0))

/-- The components of this map are the components of `ψ` followed by the inverses of the
isomorphisms `M^{⊗i} ≅ M'^{⊗i}`. -/
@[simp] theorem congrModuleInv_app (ψ : Twisting f A d M') (e : M ≅ M') (i : ℤ) :
    (ψ.congrModuleInv e).app i = ψ.app i ≫ (congrIso e i).inv :=
  rfl

end Twisting

/-! ### Components on an open covering -/

section Local

variable {f : T ⟶ S}
  {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)} {d : ℤ}
  {L : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace)}
  [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L]
  {V : Scheme.{u}} {L' : SheafOfModules.{u} (structureRingSheaf V.toRingedSpace)}
  [DCAG.SheafOfModules.IsInvertible V.toRingedSpace.presheaf (isSheafStruct V) L']

/-- Let `a : V ⟶ T` be an open immersion and `a^*L ≅ L'` an isomorphism. Components on `V` with
values in the powers of `L'` give morphisms from the restrictions of the inverse images of the
pieces of `𝒜` to the restrictions of the powers of `L`. -/
def chartLocalApp (f : T ⟶ S) (a : V ⟶ T) [IsOpenImmersion a]
    (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)) (d : ℤ)
    (L : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace))
    [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L]
    (e : (pullbackFunctor (ringedSpaceHom a)).obj L ≅ L')
    (q : ∀ i : ℤ, (pullbackFunctor (ringedSpaceHom (a ≫ f))).obj (A.piece (i * d)) ⟶
      (laurent L').piece i) (i : ℤ) :
    Scheme.Modules.restrict ((pullbackFunctor (ringedSpaceHom f)).obj (A.piece (i * d))) a ⟶
      Scheme.Modules.restrict ((laurent L).piece i) a :=
  (restrictPullbackFunctorCompIso f a (A.piece (i * d))).hom ≫ q i ≫
    (restrictLaurentPullbackCongrIso a L e i).inv

/-- Two ways to write a composite of five morphisms. -/
private theorem reassocFivefold {C : Type*} [Category C] {M₁ M₂ M₃ N₁ N₂ N₃ : C}
    (h₁ : M₁ ⟶ M₂) (h₂ : M₂ ⟶ M₃) (q : M₃ ⟶ N₁) (v : N₁ ⟶ N₂) (w : N₂ ⟶ N₃) :
    (h₁ ≫ h₂) ≫ q ≫ v ≫ w = h₁ ≫ (h₂ ≫ q ≫ v) ≫ w := by
  simp only [Category.assoc]

/-- These morphisms of restrictions correspond to the morphisms of inverse images given by the
components. -/
theorem chartLocalApp_eq_ofPullback (f : T ⟶ S) (a : V ⟶ T) [IsOpenImmersion a]
    (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)) (d : ℤ)
    (L : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace))
    [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L]
    (e : (pullbackFunctor (ringedSpaceHom a)).obj L ≅ L')
    (q : ∀ i : ℤ, (pullbackFunctor (ringedSpaceHom (a ≫ f))).obj (A.piece (i * d)) ⟶
      (laurent L').piece i) (i : ℤ) :
    chartLocalApp f a A d L e q i =
      ModuleHomGlue.ofPullback a
        ((Scheme.Modules.pullbackComp a f).hom.app (A.piece (i * d)) ≫ q i ≫
          (laurentPullbackCongrIso a L e i).inv) :=
  reassocFivefold _ _ _ _ _

/-- A commutative square with two isomorphisms on each side, with the isomorphisms moved to the
other side. -/
private theorem cancelRestrictSquare {C : Type*} [Category C] {M₁ M₂ M₃ N₁ N₂ N₃ : C}
    (rM : M₁ ≅ M₂) (rN : N₁ ≅ N₂) (pc : M₂ ≅ M₃) (lp : N₂ ≅ N₃)
    (q : M₃ ⟶ N₃) (w : M₂ ⟶ N₂) (cc : M₃ ⟶ M₂) (lph : N₂ ⟶ N₃)
    (hcc : cc = pc.inv) (hlph : lph = lp.hom)
    (hnat : ((rM.hom ≫ pc.hom) ≫ q ≫ (rN ≪≫ lp).inv) ≫ rN.hom = rM.hom ≫ w) :
    cc ≫ w ≫ lph = q := by
  subst hcc
  subst hlph
  rw [Iso.trans_inv] at hnat
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at hnat
  rw [← (cancel_epi rM.hom).mp hnat]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]

/-- If the restrictions of components on `T` along an open immersion `a` are the morphisms given by
components `q` on `V`, then their inverse images, followed by the powers of `a^*L ≅ L'`, are `q`. -/
theorem pullbackFamily_congrIso_of_restrictFunctor_map_eq (a : V ⟶ T) [IsOpenImmersion a]
    (e : (pullbackFunctor (ringedSpaceHom a)).obj L ≅ L')
    (app : ∀ i : ℤ,
      (pullbackFunctor (ringedSpaceHom f)).obj (A.piece (i * d)) ⟶ (laurent L).piece i)
    (q : ∀ i : ℤ, (pullbackFunctor (ringedSpaceHom (a ≫ f))).obj (A.piece (i * d)) ⟶
      (laurent L').piece i)
    (h : ∀ i, (Scheme.Modules.restrictFunctor a).map (app i) = chartLocalApp f a A d L e q i)
    (i : ℤ) :
    pullbackFamily app a i ≫ (congrIso e i).hom = q i := by
  have hnat := (Scheme.Modules.restrictFunctorIsoPullback a).hom.naturality (app i)
  rw [h i] at hnat
  refine Eq.trans ?_ (cancelRestrictSquare
    ((Scheme.Modules.restrictFunctorIsoPullback a).app
      ((pullbackFunctor (ringedSpaceHom f)).obj (A.piece (i * d))))
    ((Scheme.Modules.restrictFunctorIsoPullback a).app ((laurent L).piece i))
    ((Scheme.Modules.pullbackComp a f).app (A.piece (i * d)))
    (laurentPullbackCongrIso a L e i) (q i)
    ((pullbackFunctor (ringedSpaceHom a)).map (app i))
    (compComparison a f (A.piece (i * d)))
    (laurentPullback a L i ≫ (congrIso e i).hom)
    (compComparison_eq_pullbackComp_inv a f (A.piece (i * d)))
    (laurentPullbackCongrIso_hom a L e i) hnat)
  exact (Category.assoc _ _ _).trans
    (congrArg (fun z ↦ compComparison a f (A.piece (i * d)) ≫ z) (Category.assoc _ _ _))

/-- If the restrictions of components on `T` along an open immersion `a` are the morphisms given by
components `q` on `V`, then their inverse images are `q`, followed by the inverses of the powers of
`a^*L ≅ L'`. -/
theorem pullbackFamily_eq_of_restrictFunctor_map_eq (a : V ⟶ T) [IsOpenImmersion a]
    (e : (pullbackFunctor (ringedSpaceHom a)).obj L ≅ L')
    (app : ∀ i : ℤ,
      (pullbackFunctor (ringedSpaceHom f)).obj (A.piece (i * d)) ⟶ (laurent L).piece i)
    (q : ∀ i : ℤ, (pullbackFunctor (ringedSpaceHom (a ≫ f))).obj (A.piece (i * d)) ⟶
      (laurent L').piece i)
    (h : ∀ i, (Scheme.Modules.restrictFunctor a).map (app i) = chartLocalApp f a A d L e q i)
    (i : ℤ) :
    pullbackFamily app a i = q i ≫ (congrIso e i).inv :=
  (Iso.eq_comp_inv (congrIso e i)).mpr
    (pullbackFamily_congrIso_of_restrictFunctor_map_eq a e app q h i)

/-- If the restrictions of components on `T` along an open immersion `a` are the morphisms given by
a map `ψ`, then their inverse images are the components of `ψ`, taken as a map with values in the
powers of `a^*L`. -/
private theorem pullbackFamily_eq_congrModuleInv_app (a : V ⟶ T) [IsOpenImmersion a]
    (e : (pullbackFunctor (ringedSpaceHom a)).obj L ≅ L')
    (app : ∀ i : ℤ,
      (pullbackFunctor (ringedSpaceHom f)).obj (A.piece (i * d)) ⟶ (laurent L).piece i)
    (ψ : Twisting (a ≫ f) A d L')
    (h : ∀ i, (Scheme.Modules.restrictFunctor a).map (app i) = chartLocalApp f a A d L e ψ.app i) :
    pullbackFamily app a = (ψ.congrModuleInv e).app :=
  funext fun n ↦ pullbackFamily_eq_of_restrictFunctor_map_eq a e app ψ.app h n

/-- If the restrictions of components on `T` to an open covering are given by maps `ψ_k`, then the
components are compatible with products. -/
theorem mul_of_chartLocal_cover
    {ι : Type*} {Z : ι → Scheme.{u}} (g : ∀ k, Z k ⟶ T) [∀ k, IsOpenImmersion (g k)]
    (hg : ⨆ k, (g k).opensRange = ⊤)
    {Lc : ∀ k, SheafOfModules.{u} (structureRingSheaf (Z k).toRingedSpace)}
    [∀ k, DCAG.SheafOfModules.IsInvertible (Z k).toRingedSpace.presheaf
      (isSheafStruct (Z k)) (Lc k)]
    (e : ∀ k, (pullbackFunctor (ringedSpaceHom (g k))).obj L ≅ Lc k)
    (ψ : ∀ k, Twisting (g k ≫ f) A d (Lc k))
    (app : ∀ i : ℤ,
      (pullbackFunctor (ringedSpaceHom f)).obj (A.piece (i * d)) ⟶ (laurent L).piece i)
    (h : ∀ (k : ι) (i : ℤ), (Scheme.Modules.restrictFunctor (g k)).map (app i) =
      chartLocalApp f (g k) A d L (e k) (ψ k).app i)
    (i j : ℤ) :
    MonoidalCategoryStruct.tensorHom (app i) (app j) ≫ (laurent L).mulSheaf i j =
      inv (pullbackTensorComparison (ringedSpaceHom f) (A.piece (i * d)) (A.piece (j * d))) ≫
        (pullbackFunctor (ringedSpaceHom f)).map
          (A.mulSheaf (i * d) (j * d) ≫
            eqToHom (congrArg A.piece (by ring : i * d + j * d = (i + j) * d))) ≫
          app (i + j) :=
  mul_of_pullbackFamily_mul_cover app g hg i j fun k ↦ by
    rw [pullbackFamily_eq_congrModuleInv_app (g k) (e k) app (ψ k) (h k)]
    exact ((ψ k).congrModuleInv (e k)).app_mul i j

/-- If the restrictions of components on `T` to an open covering are given by maps `ψ_k`, then the
component of degree `0` is compatible with the unit. -/
theorem one_of_chartLocal_cover
    {ι : Type*} {Z : ι → Scheme.{u}} (g : ∀ k, Z k ⟶ T) [∀ k, IsOpenImmersion (g k)]
    (hg : ⨆ k, (g k).opensRange = ⊤)
    {Lc : ∀ k, SheafOfModules.{u} (structureRingSheaf (Z k).toRingedSpace)}
    [∀ k, DCAG.SheafOfModules.IsInvertible (Z k).toRingedSpace.presheaf
      (isSheafStruct (Z k)) (Lc k)]
    (e : ∀ k, (pullbackFunctor (ringedSpaceHom (g k))).obj L ≅ Lc k)
    (ψ : ∀ k, Twisting (g k ≫ f) A d (Lc k))
    (app : ∀ i : ℤ,
      (pullbackFunctor (ringedSpaceHom f)).obj (A.piece (i * d)) ⟶ (laurent L).piece i)
    (h : ∀ (k : ι) (i : ℤ), (Scheme.Modules.restrictFunctor (g k)).map (app i) =
      chartLocalApp f (g k) A d L (e k) (ψ k).app i) :
    DCAG.PullbackGradedAlgebra.pullbackOne (ringedSpaceHom f) A ≫
        (pullbackFunctor (ringedSpaceHom f)).map
          (eqToHom (congrArg A.piece (by ring : (0 : ℤ) = 0 * d))) ≫
        app 0 =
      SheafOfModules.GradedAlgebra.oneHom (laurent L) :=
  one_of_pullbackFamily_one_cover app g hg fun k ↦ by
    rw [pullbackFamily_eq_congrModuleInv_app (g k) (e k) app (ψ k) (h k)]
    exact ((ψ k).congrModuleInv (e k)).app_one

/-- If the restrictions of components on `T` to an open covering are given by maps `ψ_k` whose
components of degree `n` are epimorphisms, then the component of degree `n` is an epimorphism. -/
theorem epi_of_chartLocal_cover
    {ι : Type*} {Z : ι → Scheme.{u}} (g : ∀ k, Z k ⟶ T) [∀ k, IsOpenImmersion (g k)]
    (hg : ⨆ k, (g k).opensRange = ⊤)
    {Lc : ∀ k, SheafOfModules.{u} (structureRingSheaf (Z k).toRingedSpace)}
    [∀ k, DCAG.SheafOfModules.IsInvertible (Z k).toRingedSpace.presheaf
      (isSheafStruct (Z k)) (Lc k)]
    (e : ∀ k, (pullbackFunctor (ringedSpaceHom (g k))).obj L ≅ Lc k)
    (ψ : ∀ k, Twisting (g k ≫ f) A d (Lc k))
    (app : ∀ i : ℤ,
      (pullbackFunctor (ringedSpaceHom f)).obj (A.piece (i * d)) ⟶ (laurent L).piece i)
    (h : ∀ (k : ι) (i : ℤ), (Scheme.Modules.restrictFunctor (g k)).map (app i) =
      chartLocalApp f (g k) A d L (e k) (ψ k).app i)
    (n : ℤ) (hepi : ∀ k, Epi ((ψ k).app n)) : Epi (app n) := by
  have : ∀ k : ι, IsIso ((congrIso (e k) n).hom) := fun k ↦ inferInstance
  refine epi_of_pullbackFamily_comp_epi_cover app g hg n (fun k ↦ (laurent (Lc k)).piece n)
    (fun k ↦ (congrIso (e k) n).hom) fun k ↦ ?_
  rw [pullbackFamily_congrIso_of_restrictFunctor_map_eq (g k) (e k) app (ψ k).app (h k) n]
  exact hepi k

end Local

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

end
