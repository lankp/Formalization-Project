/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/ProjectiveCorepresents.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import Mathlib.Algebra.Homology.Linear
public import Mathlib.Algebra.Homology.ShortComplex.Linear
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.ExtOneAndVanishing
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.SplittingAndResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.HomFromSingle
public import Preliminaries.DerivedCategories.DerivedCategory.TruncGELTSingle
public import Preliminaries.DerivedCategories.DerivedHomologyLinear
public import Preliminaries.DerivedCategories.HomologyFunctorLinear

/-!
# Projective objects and cohomology in the derived category

Let `𝒜` be an abelian category, `P` an object of `𝒜` and `q` an integer. A morphism `P[q] ⟶ Y` in
`D(𝒜)` gives a morphism `P ⟶ H^q(Y)`. This is a bijection if `P` is projective or if `Y` lies in
degrees `≥ q`.

## Main definitions

* `DerivedCategory.homologyFromSingle`: the map `Hom(P[q], Y) →+ Hom(P, H^q(Y))`.
* `DerivedCategory.homologyFromSingleAddEquiv`, `DerivedCategory.homologyFromSingleLinearEquiv`: for
  projective `P`, this map as an isomorphism of groups, and of `R`-modules if `𝒜` is `R`-linear.

## Main results

* `DerivedCategory.from_singleFunctor_obj_eq_zero_of_isLE_of_projective`: if `P` is projective, then
  a morphism from `P[q]` to an object in degrees `≤ n`, where `n < q`, is zero.
* `DerivedCategory.bijective_homologyFromSingle_of_isGE`,
  `DerivedCategory.bijective_homologyFromSingle_of_projective`: the two cases of the bijection.

## References

* [Stacks Project, Tag 06XS](https://stacks.math.columbia.edu/tag/06XS)
-/

@[expose] public noncomputable section

open CategoryTheory Category Limits Pretriangulated Triangulated

universe w v u

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- If `P` is projective and `Y` lies in degrees `≤ n`, where `n < q`, then every morphism `P[q] ⟶
Y` is zero. -/
theorem from_singleFunctor_obj_eq_zero_of_isLE_of_projective {P : C} [Projective P] {q n : ℤ}
    (hn : n < q) (Y : DerivedCategory C) [Y.IsLE n]
    (f : (singleFunctor C q).obj P ⟶ Y) : f = 0 := by
  obtain ⟨L, _, ⟨e⟩⟩ := Y.exists_iso_Q_obj_of_isLE n
  have he := (singleFunctorIsoCompQ C q).app P
  rw [← cancel_mono e.hom, ← cancel_epi he.inv, zero_comp, comp_zero]
  exact from_singleFunctor_obj_eq_zero_of_projective (he.inv ≫ f ≫ e.hom) n hn

variable (P : C) (Y : DerivedCategory C) (q : ℤ)

/-- The map `Hom(P[q], Y) → Hom(P, H^q(Y))`, which is `P ≅ H^q(P[q])` followed by cohomology in
degree `q`. -/
def homologyFromSingle :
    ((singleFunctor C q).obj P ⟶ Y) →+ (P ⟶ (homologyFunctor C q).obj Y) where
  toFun f := (singleFunctorCompHomologyFunctorIso C q).inv.app P ≫ (homologyFunctor C q).map f
  map_zero' := by simp
  map_add' f g := by simp only [Functor.map_add, Preadditive.comp_add]

/-- The value of `homologyFromSingle` at a morphism. -/
@[simp]
lemma homologyFromSingle_apply (f : (singleFunctor C q).obj P ⟶ Y) :
    homologyFromSingle P Y q f =
      (singleFunctorCompHomologyFunctorIso C q).inv.app P ≫ (homologyFunctor C q).map f :=
  rfl

/-- The map `homologyFromSingle` is natural in `Y`. -/
lemma homologyFromSingle_comp {Y' : DerivedCategory C}
    (f : (singleFunctor C q).obj P ⟶ Y) (g : Y ⟶ Y') :
    homologyFromSingle P Y' q (f ≫ g) =
      homologyFromSingle P Y q f ≫ (homologyFunctor C q).map g := by
  simp

/-- If `H^q` is bijective on `Hom(P[q], Y)`, then so is `homologyFromSingle`. -/
private lemma bijective_homologyFromSingle
    (h : Function.Bijective fun f : (singleFunctor C q).obj P ⟶ Y ↦ (homologyFunctor C q).map f) :
    Function.Bijective (homologyFromSingle P Y q) :=
  (Iso.homFromEquiv ((singleFunctorCompHomologyFunctorIso C q).app P)).bijective.comp h

/-- For every object `P` of `𝒜` and every object `Y` of `D(𝒜)` in degrees `≥ q`, the map
`Hom(P[q], Y) → Hom(P, H^q(Y))` is bijective. -/
theorem bijective_homologyFromSingle_of_isGE [Y.IsGE q] :
    Function.Bijective (homologyFromSingle P Y q) :=
  bijective_homologyFromSingle P Y q (bijective_homologyFunctor_map_of_isLE_of_isGE _ Y q)

/-- For a projective object `P` of `𝒜` and every object `Y` of `D(𝒜)`, the map
`Hom(P[q], Y) → Hom(P, H^q(Y))` is bijective. -/
theorem bijective_homologyFromSingle_of_projective [Projective P] :
    Function.Bijective (homologyFromSingle P Y q) := by
  let T := (TStructure.t.triangleLTGE q).obj Y
  have : T.obj₁.IsLE (q - 1) := TStructure.t.isLE_truncLT_obj Y q (q - 1)
  have : (T.obj₁⟦(1 : ℤ)⟧).IsLE (q - 2) := TStructure.t.isLE_shift _ (q - 1) 1 (q - 2) (by lia)
  have : IsIso ((homologyFunctor C q).map T.mor₂) := isIso_homologyMap_truncGEπ_app q q le_rfl Y
  have h := Triangle.bijective_comp_mor₂ T (TStructure.t.triangleLTGE_distinguished q Y)
    ((singleFunctor C q).obj P)
    (from_singleFunctor_obj_eq_zero_of_isLE_of_projective (n := q - 1) (by lia) _)
    (from_singleFunctor_obj_eq_zero_of_isLE_of_projective (n := q - 2) (by lia) _)
  exact bijective_homologyFromSingle P Y q
    (((homologyFunctor C q).bijective_map_iff_of_postcomp _ h).1
      (bijective_homologyFunctor_map_of_isLE_of_isGE _ ((TStructure.t.truncGE q).obj Y) q))

/-- For a projective object `P` the map `homologyFromSingle` is an isomorphism `Hom(P[q], Y) ≃+
Hom(P, H^q(Y))`. -/
def homologyFromSingleAddEquiv [Projective P] :
    ((singleFunctor C q).obj P ⟶ Y) ≃+ (P ⟶ (homologyFunctor C q).obj Y) :=
  AddEquiv.ofBijective (homologyFromSingle P Y q) (bijective_homologyFromSingle_of_projective ..)

/-- The value of `homologyFromSingleAddEquiv` at a morphism. -/
@[simp]
lemma homologyFromSingleAddEquiv_apply [Projective P] (f : (singleFunctor C q).obj P ⟶ Y) :
    homologyFromSingleAddEquiv P Y q f =
      (singleFunctorCompHomologyFunctorIso C q).inv.app P ≫ (homologyFunctor C q).map f :=
  rfl

section Linear

variable (R : Type*) [Ring R] [Linear R C]

/-- The map `homologyFromSingle` as an `R`-linear map, if `𝒜` is `R`-linear. -/
def homologyFromSingleLinearMap :
    ((singleFunctor C q).obj P ⟶ Y) →ₗ[R] (P ⟶ (homologyFunctor C q).obj Y) where
  toFun := homologyFromSingle P Y q
  map_add' := (homologyFromSingle P Y q).map_add
  map_smul' r f := by
    have : Functor.Linear R (homologyFunctor C q) := homologyFunctor_linear R q
    simp only [homologyFromSingle_apply, Functor.map_smul, Linear.comp_smul, RingHom.id_apply]

/-- For a projective object `P` of an `R`-linear abelian category, the isomorphism `Hom(P[q], Y)
≃ₗ[R] Hom(P, H^q(Y))`. -/
def homologyFromSingleLinearEquiv [Projective P] :
    ((singleFunctor C q).obj P ⟶ Y) ≃ₗ[R] (P ⟶ (homologyFunctor C q).obj Y) :=
  LinearEquiv.ofBijective (homologyFromSingleLinearMap P Y q R)
    (bijective_homologyFromSingle_of_projective P Y q)

/-- The value of `homologyFromSingleLinearEquiv` at a morphism. -/
@[simp]
lemma homologyFromSingleLinearEquiv_apply [Projective P] (f : (singleFunctor C q).obj P ⟶ Y) :
    homologyFromSingleLinearEquiv P Y q R f =
      (singleFunctorCompHomologyFunctorIso C q).inv.app P ≫ (homologyFunctor C q).map f :=
  rfl

/-- The isomorphism `homologyFromSingleLinearEquiv` is natural in `Y`. -/
lemma homologyFromSingleLinearEquiv_comp [Projective P] {Y' : DerivedCategory C}
    (f : (singleFunctor C q).obj P ⟶ Y) (g : Y ⟶ Y') :
    homologyFromSingleLinearEquiv P Y' q R (f ≫ g) =
      homologyFromSingleLinearEquiv P Y q R f ≫ (homologyFunctor C q).map g :=
  homologyFromSingle_comp P Y q f g

end Linear

end DerivedCategory
