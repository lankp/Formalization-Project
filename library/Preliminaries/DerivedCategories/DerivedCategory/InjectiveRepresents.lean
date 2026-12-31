/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/InjectiveRepresents.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.ExtOneAndVanishing
public import Preliminaries.DerivedCategories.DerivedCategory.ProjectiveCorepresents

/-!
# An injective object represents cohomology in the derived category

Let `E` be an injective object of an abelian category `𝒜` and let `E[q]` be the complex with `E` in
degree `q`. For every object `X` of the derived category of `𝒜`, taking cohomology in degree `q` is
a bijection `Hom(X, E[q]) → Hom(H^q(X), E)`.

## Main definitions

* `DerivedCategory.homologyToSingle`: the map `Hom(X, E[q]) →+ Hom(H^q(X), E)`, for every `E`.
* `DerivedCategory.homologyToSingleAddEquiv`: the isomorphism, for injective `E`.
* `DerivedCategory.homologyToSingleShiftAddEquiv`: the isomorphism
  `Ext^i(X, E[0]) ≃+ Hom(H^{-i}(X), E)`, for injective `E`.

## Main results

* `DerivedCategory.to_singleFunctor_obj_eq_zero_of_isGE_of_injective`: a morphism `X ⟶ E[q]` is zero
  for injective `E` and `X` in degrees `> q`.
* `DerivedCategory.bijective_homologyFunctor_map_singleFunctor_of_injective`: the bijection.
* `DerivedCategory.bijective_homologyToSingle_of_isLE`: the bijection for every `E`, if `X` lies in
  degrees `≤ q`.

## References

* [Stacks Project, Tag 06XS](https://stacks.math.columbia.edu/tag/06XS)
-/

@[expose] public noncomputable section

open CategoryTheory Category Limits Pretriangulated

universe w v u

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- A morphism `X ⟶ E[q]` is zero if `E` is injective and `X` lies in degrees `≥ n`, where
`q < n`. -/
theorem to_singleFunctor_obj_eq_zero_of_isGE_of_injective {E : C} [Injective E] {q n : ℤ}
    (hn : q < n) (X : DerivedCategory C) [X.IsGE n]
    (f : X ⟶ (singleFunctor C q).obj E) : f = 0 := by
  obtain ⟨L, _, ⟨e⟩⟩ := X.exists_iso_Q_obj_of_isGE n
  have he := (singleFunctorIsoCompQ C q).app E
  rw [← cancel_epi e.inv, ← cancel_mono he.hom, comp_zero, zero_comp, assoc]
  exact to_singleFunctor_obj_eq_zero_of_injective (e.inv ≫ f ≫ he.hom) n hn

/-- Let `T` be a distinguished triangle and `Y` an object such that `Hom(T₃, Y)` and
`Hom(T₃⟦-1⟧, Y)` are zero. Then composition with `T₁ ⟶ T₂` is a bijection
`Hom(T₂, Y) → Hom(T₁, Y)`. -/
private lemma bijective_mor₁_comp (T : Triangle (DerivedCategory C)) (hT : T ∈ distTriang _)
    (Y : DerivedCategory C) (h : ∀ f : T.obj₃ ⟶ Y, f = 0) (h' : ∀ f : T.obj₃⟦(-1 : ℤ)⟧ ⟶ Y, f = 0) :
    Function.Bijective fun f : T.obj₂ ⟶ Y ↦ T.mor₁ ≫ f := by
  refine ⟨fun g₁ g₂ hg ↦ ?_, fun k ↦ ?_⟩
  · obtain ⟨g, hg'⟩ := Triangle.yoneda_exact₂ _ hT (g₁ - g₂)
      ((Preadditive.comp_sub _ _ _).trans (sub_eq_zero.2 hg))
    rwa [h g, comp_zero, sub_eq_zero] at hg'
  · obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ (inv_rot_of_distTriang _ hT) k (h' _)
    exact ⟨g, hg.symm⟩

variable (X : DerivedCategory C) (E : C) (q : ℤ)

/-- For an injective object `E` and every object `X` of the derived category, taking cohomology in
degree `q` is a bijection `Hom(X, E[q]) → Hom(H^q(X), H^q(E[q]))`. -/
theorem bijective_homologyFunctor_map_singleFunctor_of_injective [Injective E] :
    Function.Bijective
      (fun f : X ⟶ (singleFunctor C q).obj E ↦ (homologyFunctor C q).map f) := by
  let T := (TStructure.t.triangleLTGE (q + 1)).obj X
  have hT : T ∈ distTriang _ := TStructure.t.triangleLTGE_distinguished (q + 1) X
  have : T.obj₁.IsLE q := TStructure.t.isLE_truncLT_obj X (q + 1) q
  have : T.obj₃.IsGE (q + 1) := inferInstanceAs (((TStructure.t.truncGE (q + 1)).obj X).IsGE _)
  have : (T.obj₃⟦(-1 : ℤ)⟧).IsGE (q + 2) :=
    TStructure.t.isGE_shift _ (q + 1) (-1) (q + 2) (by lia)
  have : IsIso ((homologyFunctor C q).map T.mor₁) := isIso_homologyMap_mor₁ T hT q
    (isZero_of_isGE _ (q + 1) q (by lia)) (isZero_of_isGE _ (q + 1) (q - 1) (by lia))
  exact (Functor.bijective_map_iff_of_precomp _ _ (bijective_mor₁_comp T hT _
    (to_singleFunctor_obj_eq_zero_of_isGE_of_injective (n := q + 1) (by lia) _)
    (to_singleFunctor_obj_eq_zero_of_isGE_of_injective (n := q + 2) (by lia) _))).1
    (bijective_homologyFunctor_map_of_isLE_of_isGE _ _ q)

/-- The map `Hom(X, E[q]) → Hom(H^q(X), E)`, which is cohomology in degree `q` followed by
`H^q(E[q]) ≅ E`. -/
def homologyToSingle :
    (X ⟶ (singleFunctor C q).obj E) →+ ((homologyFunctor C q).obj X ⟶ E) where
  toFun f := (homologyFunctor C q).map f ≫ (singleFunctorCompHomologyFunctorIso C q).hom.app E
  map_zero' := by simp
  map_add' f g := by simp only [Functor.map_add, Preadditive.add_comp]

/-- The value of `homologyToSingle` at a morphism. -/
@[simp]
lemma homologyToSingle_apply (f : X ⟶ (singleFunctor C q).obj E) :
    homologyToSingle X E q f =
      (homologyFunctor C q).map f ≫ (singleFunctorCompHomologyFunctorIso C q).hom.app E :=
  rfl

/-- If `X` has no cohomology above degree `q`, then `homologyToSingle` is a bijection for every
object `E`. -/
theorem bijective_homologyToSingle_of_isLE [X.IsLE q] :
    Function.Bijective (homologyToSingle X E q) :=
  (Iso.homToEquiv ((singleFunctorCompHomologyFunctorIso C q).app E)).bijective.comp
    (bijective_homologyFunctor_map_of_isLE_of_isGE X _ q)

/-- For an injective object `E` the map `homologyToSingle` is an isomorphism
`Hom(X, E[q]) ≃+ Hom(H^q(X), E)`. -/
def homologyToSingleAddEquiv [Injective E] :
    (X ⟶ (singleFunctor C q).obj E) ≃+ ((homologyFunctor C q).obj X ⟶ E) :=
  AddEquiv.ofBijective (homologyToSingle X E q)
    ((Iso.homToEquiv ((singleFunctorCompHomologyFunctorIso C q).app E)).bijective.comp
      (bijective_homologyFunctor_map_singleFunctor_of_injective X E q))

/-- The value of `homologyToSingleAddEquiv` at a morphism. -/
@[simp]
lemma homologyToSingleAddEquiv_apply [Injective E] (f : X ⟶ (singleFunctor C q).obj E) :
    homologyToSingleAddEquiv X E q f =
      (homologyFunctor C q).map f ≫ (singleFunctorCompHomologyFunctorIso C q).hom.app E :=
  rfl

/-- For an injective object `E`, the isomorphism `Ext^i(X, E[0]) ≃+ Hom(H^{-i}(X), E)`. -/
def homologyToSingleShiftAddEquiv [Injective E] (i : ℤ) :
    DerivedCategory.Ext X ((singleFunctor C 0).obj E) i ≃+
      ((homologyFunctor C (-i)).obj X ⟶ E) :=
  (AddEquiv.mk' (Iso.homToEquiv (((singleFunctors C).shiftIso i (-i) 0 (by lia)).app E))
    fun _ _ ↦ Preadditive.add_comp _ _ _ _ _ _).trans (homologyToSingleAddEquiv X E (-i))

/-- The isomorphism `homologyToSingleShiftAddEquiv` is natural in `X`. -/
lemma homologyToSingleShiftAddEquiv_comp [Injective E] (i : ℤ) {X' : DerivedCategory C}
    (g : X' ⟶ X) (f : DerivedCategory.Ext X ((singleFunctor C 0).obj E) i) :
    homologyToSingleShiftAddEquiv X' E i (g ≫ f) =
      (homologyFunctor C (-i)).map g ≫ homologyToSingleShiftAddEquiv X E i f := by
  change (homologyFunctor C (-i)).map ((g ≫ f) ≫ _) ≫ _ =
    (homologyFunctor C (-i)).map g ≫ (homologyFunctor C (-i)).map (f ≫ _) ≫ _
  simp only [Functor.map_comp, assoc]

end DerivedCategory
