/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/Ext/Basic/ExtOneAndVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Mathlib.Data.Int.Interval
public import Preliminaries.DerivedCategories.DerivedCategory.SingleDegreeHom
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.ReduceModChar
import Preliminaries.DerivedCategories.Elementary
import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.YonedaClassMap

/-!
# `Ext^1` and extensions, and vanishing of `Ext`

## Main results

* `CategoryTheory.hasProjectiveDimensionLT_of_forall_ext_eq_zero`: vanishing of `Ext^p_𝒜(X, -)`
  implies `HasProjectiveDimensionLT X p`, in an arbitrary abelian category.
* `DerivedCategory.bijective_homologyFunctor_shiftMap_of_isLE_of_isGE`: taking homology in
  degree `a` is a bijection `Ext^n_𝒜(X, Y) → Hom_𝒜(H^a(X), H^{a'}(Y))` when `X` lives in
  degrees `≤ a`, `Y` in degrees `≥ b`, and `n + a = a' ≤ b`.
* `DerivedCategory.zExt_subsingleton_of_neg_and_bijective_mk₀`: for objects `A`, `B` of `𝒜`,
  `Ext^i_𝒜(B, A) = 0` for `i < 0` and `Ext^0_𝒜(B, A) = Hom_𝒜(B, A)`.

## References

* [Stacks Project 06XS](https://stacks.math.columbia.edu/tag/06XS)
* [Stacks Project 06XV](https://stacks.math.columbia.edu/tag/06XV)
* [Stacks Project 0EWW](https://stacks.math.columbia.edu/tag/0EWW)
* [Stacks Project 0GSM](https://stacks.math.columbia.edu/tag/0GSM)
-/

@[expose] public section

universe w' w v u

namespace CategoryTheory

/-! ### Vanishing of `Ext` and projective dimension -/

section

open Limits Abelian

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜] [HasExt.{w} 𝒜]

/-- An object all of whose degree `0` `Ext` groups out of it vanish is a zero object: its
identity is the zero morphism. -/
private lemma isZero_of_forall_ext_eq_zero (X : 𝒜)
    (h : ∀ (Y : 𝒜) (e : Ext.{w} X Y 0), e = 0) : IsZero X := by
  rw [IsZero.iff_id_eq_zero]
  refine (Ext.mk₀_bijective X X).injective ?_
  rw [Ext.mk₀_zero]
  exact h X _

/-- **Dimension shifting along Yoneda extensions.** If `p ≥ 1` and `Ext^p_𝒜(X, Y) = 0` for every
`Y`, then `Ext^i_𝒜(X, Y) = 0` for every `i ≥ p` and every `Y`: a class in `Ext^{j + 1}_𝒜(X, Y)`
with `p ≤ j` is the class `δ(E)` of a Yoneda extension `E` of `X` by `Y` of degree `j + 1`
([Stacks, Tag 06XU]); as `j ≥ 1`, cutting `E` at its left end (`Abelian.exists_cut`)
factors `δ(E)` through a class of degree `j`, which vanishes by induction. -/
private lemma ext_eq_zero_of_le (X : 𝒜) (p : ℕ) (hp : 1 ≤ p)
    (h : ∀ (Y : 𝒜) (e : Ext.{w} X Y p), e = 0) :
    ∀ (i : ℕ), p ≤ i → ∀ (Y : 𝒜) (e : Ext.{w} X Y i), e = 0 := by
  intro i
  induction i with
  | zero => exact fun h0 => absurd (hp.trans h0) (by omega)
  | succ j ih =>
    intro hi Y e
    rcases eq_or_lt_of_le hi with heq | hlt
    · subst heq
      exact h Y e
    · have hpj : p ≤ j := by omega
      obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
      obtain ⟨E, rfl⟩ := Abelian.surjective_extClassMap X Y (n + 1) e
      obtain ⟨C, E', q, hq, hS, φ, hc₁, hc₂⟩ := Abelian.exists_cut E
      dsimp only
      rw [Abelian.extClassMap_succ_of_cut E E' q hq hS φ hc₁ hc₂,
        ih hpj C (Abelian.extClassMap n E'), Ext.zero_comp]

/-- **Vanishing of `Ext^p_𝒜(X, -)` forces projective dimension `< p`.**
If `𝒜` is an abelian category and `Ext^p_𝒜(X, Y) = 0` for every object `Y` of `𝒜`, then `X` has
projective dimension `< p`, i.e. `Ext^i_𝒜(X, Y) = 0` for every `i ≥ p` and every `Y`. This
generalizes `CategoryTheory.hasProjectiveDimensionLT_of_enoughInjectives` by dropping the
assumption `[EnoughInjectives 𝒜]`. [Stacks, Tag 0EWW] states the reading for all pairs of
objects at once, which follows by applying this to every object of `𝒜`. -/
@[stacks 0EWW]
public theorem hasProjectiveDimensionLT_of_forall_ext_eq_zero (X : 𝒜) (p : ℕ)
    (h : ∀ (Y : 𝒜) (e : Abelian.Ext.{w} X Y p), e = 0) : HasProjectiveDimensionLT X p := by
  obtain _ | q := p
  · exact (isZero_of_forall_ext_eq_zero X h).hasProjectiveDimensionLT_zero
  · exact HasProjectiveDimensionLT.mk
      (fun i hi Y e => ext_eq_zero_of_le X (q + 1) (by omega) h i hi Y e)

end

end CategoryTheory

/-! ### Ext between objects of the derived category with disjoint homology ranges -/

namespace DerivedCategory

section

open CategoryTheory Category Limits Pretriangulated Triangulated

variable {D : Type*} [Category D]

/-- Postcomposition with an isomorphism is bijective on morphisms: this is
`CategoryTheory.Iso.homToEquiv`. -/
private lemma bijective_comp_right {X Y Y' : D} (β : Y ⟶ Y') [IsIso β] :
    Function.Bijective (fun f : X ⟶ Y ↦ f ≫ β) :=
  (Iso.homToEquiv (asIso β)).bijective

/-- Pre- and postcomposition with isomorphisms is bijective on morphisms: this is
`CategoryTheory.Iso.homCongr`. -/
private lemma bijective_comp_comp {X X' Y Y' : D} (α : X ⟶ X') [IsIso α] (β : Y ⟶ Y')
    [IsIso β] : Function.Bijective (fun f : X' ⟶ Y ↦ α ≫ f ≫ β) :=
  ((asIso α).symm.homCongr (asIso β)).bijective

end

section

open CategoryTheory Category Limits Pretriangulated Triangulated TStructure

variable {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]

/-- If the first vertex of a distinguished triangle has vanishing homology in degrees `a`
and `a + 1`, then the second morphism of the triangle induces an isomorphism on `H^a`. -/
private lemma isIso_homologyFunctor_map_mor₂ (T : Triangle (DerivedCategory C))
    (hT : T ∈ distTriang _) (a : ℤ) (h₀ : IsZero ((homologyFunctor C a).obj T.obj₁))
    (h₁ : IsZero ((homologyFunctor C (a + 1)).obj T.obj₁)) :
    IsIso ((homologyFunctor C a).map T.mor₂) := by
  have : Mono ((homologyFunctor C a).map T.mor₂) :=
    (HomologySequence.mono_homologyMap_mor₂_iff T hT a).2 (h₀.eq_of_src _ _)
  have : Epi ((homologyFunctor C a).map T.mor₂) :=
    (HomologySequence.epi_homologyMap_mor₂_iff T hT a (a + 1) rfl).2 (h₁.eq_of_tgt _ _)
  apply isIso_of_mono_of_epi

/-- If the third vertex of a distinguished triangle has vanishing homology in degrees `a - 1`
and `a`, then the first morphism of the triangle induces an isomorphism on `H^a`. -/
private lemma isIso_homologyFunctor_map_mor₁ (T : Triangle (DerivedCategory C))
    (hT : T ∈ distTriang _) (a : ℤ) (h₀ : IsZero ((homologyFunctor C a).obj T.obj₃))
    (h₁ : IsZero ((homologyFunctor C (a - 1)).obj T.obj₃)) :
    IsIso ((homologyFunctor C a).map T.mor₁) := by
  have : Epi ((homologyFunctor C a).map T.mor₁) :=
    (HomologySequence.epi_homologyMap_mor₁_iff T hT a).2 (h₀.eq_of_tgt _ _)
  have : Mono ((homologyFunctor C a).map T.mor₁) :=
    (HomologySequence.mono_homologyMap_mor₁_iff T hT (a - 1) a (by omega)).2 (h₁.eq_of_src _ _)
  apply isIso_of_mono_of_epi

/-- Let `X`, `Z` be objects of `D(𝒜)` with `X` in degrees `≤ a` and `Z` in degrees `≥ a`.
Then taking homology in degree `a` is a bijection
`Hom_{D(𝒜)}(X, Z) → Hom_𝒜(H^a(X), H^a(Z))`. -/
public theorem bijective_homologyFunctor_map_of_isLE_of_isGE (X Z : DerivedCategory C) (a : ℤ)
    [X.IsLE a] [Z.IsGE a] :
    Function.Bijective (fun f : X ⟶ Z ↦ (homologyFunctor C a).map f) := by
  have hUle : t.IsLE ((t.truncGE a).obj X) a :=
    t.isLE_of_iso ((t.truncGTIsoTruncGE (a - 1) a (by omega)).app X) a
  have hUle' : t.IsLE ((t.truncGE a).obj X) (a + 1 - 1) :=
    t.isLE_of_le _ a _ (by omega)
  have hVge : t.IsGE ((t.truncLT (a + 1)).obj Z) a :=
    t.isGE_of_iso ((t.truncLEIsoTruncLT a (a + 1) rfl).app Z) a
  -- the two comparison maps induce isomorphisms on `H^a`
  have hp : IsIso ((homologyFunctor C a).map ((t.truncGEπ a).app X)) := by
    refine isIso_homologyFunctor_map_mor₂ ((t.triangleLTGE a).obj X)
      (t.triangleLTGE_distinguished a X) a ?_ ?_
    · exact isZero_of_isLE _ (a - 1) a (by omega)
    · exact isZero_of_isLE _ (a - 1) (a + 1) (by omega)
  have hi : IsIso ((homologyFunctor C a).map ((t.truncLTι (a + 1)).app Z)) := by
    refine isIso_homologyFunctor_map_mor₁ ((t.triangleLTGE (a + 1)).obj Z)
      (t.triangleLTGE_distinguished (a + 1) Z) a ?_ ?_
    · exact isZero_of_isGE _ (a + 1) a (by omega)
    · exact isZero_of_isGE _ (a + 1) (a - 1) (by omega)
  -- `Hom(τ_{≥a}X, τ_{<a+1}Z) ≅ Hom(X, Z)`
  have hα : Function.Bijective
      (fun h : (t.truncGE a).obj X ⟶ (t.truncLT (a + 1)).obj Z ↦
        h ≫ (t.truncLTι (a + 1)).app Z) :=
    ⟨fun _ _ hh ↦ t.to_truncLT_obj_ext hh,
      fun f ↦ ⟨t.liftTruncLT f a (a + 1) rfl, t.liftTruncLT_ι f a (a + 1) rfl⟩⟩
  have hβ : Function.Bijective
      (fun k : (t.truncGE a).obj X ⟶ Z ↦ (t.truncGEπ a).app X ≫ k) :=
    ⟨fun _ _ hk ↦ t.from_truncGE_obj_ext hk, fun f ↦ ⟨t.descTruncGE f a, t.π_descTruncGE f a⟩⟩
  refine (Function.Bijective.of_comp_iff _ (hβ.comp hα)).mp ?_
  have key : ((fun f : X ⟶ Z ↦ (homologyFunctor C a).map f) ∘
      ((fun k : (t.truncGE a).obj X ⟶ Z ↦ (t.truncGEπ a).app X ≫ k) ∘
        (fun h : (t.truncGE a).obj X ⟶ (t.truncLT (a + 1)).obj Z ↦
          h ≫ (t.truncLTι (a + 1)).app Z))) =
      (fun k : (homologyFunctor C a).obj ((t.truncGE a).obj X) ⟶
          (homologyFunctor C a).obj ((t.truncLT (a + 1)).obj Z) ↦
        (homologyFunctor C a).map ((t.truncGEπ a).app X) ≫ k ≫
          (homologyFunctor C a).map ((t.truncLTι (a + 1)).app Z)) ∘
        (fun g : (t.truncGE a).obj X ⟶ (t.truncLT (a + 1)).obj Z ↦
          (homologyFunctor C a).map g) := by
    funext g
    simp
  rw [key]
  exact (bijective_comp_comp _ _).comp
    (bijective_homologyFunctor_map a _ _ inferInstance inferInstance inferInstance inferInstance)

/-- Let `𝒜` be an abelian category and let `X`, `Y` be objects of `D(𝒜)` such that
`H^i(X) = 0` for `i > a` and `H^j(Y) = 0` for `j < b`. If `n + a = a'` and `a' ≤ b`, then taking
homology in degree `a`,
`Ext^n_𝒜(X, Y) = Hom_{D(𝒜)}(X, Y⟦n⟧) → Hom_𝒜(H^a(X), H^{a'}(Y))`,
is bijective. For `a' < b` the target is the zero group, so this says that
`Ext^n_𝒜(X, Y) = 0` for `n < b - a`; for `a' = b` it is the identification
`Ext^{b - a}_𝒜(X, Y) = Hom_𝒜(H^a(X), H^b(Y))`. -/
@[stacks 06XS "(1)"]
public theorem bijective_homologyFunctor_shiftMap_of_isLE_of_isGE
    (X Y : DerivedCategory C) (a b n a' : ℤ) [X.IsLE a] [Y.IsGE b]
    (ha' : n + a = a') (hab : a' ≤ b) :
    Function.Bijective (fun f : DerivedCategory.Ext X Y n ↦
      ((homologyFunctor C 0).shiftMap f a a' ha' :
        (homologyFunctor C a).obj X ⟶ (homologyFunctor C a').obj Y)) := by
  have : (Y⟦n⟧).IsGE (b - n) := t.isGE_shift Y b n (b - n) (by omega)
  have : (Y⟦n⟧).IsGE a := t.isGE_of_ge _ a (b - n) (by omega)
  change Function.Bijective (fun f : X ⟶ Y⟦n⟧ ↦
    ((homologyFunctor C 0).shiftMap f a a' ha' :
      (homologyFunctor C a).obj X ⟶ (homologyFunctor C a').obj Y))
  have key : (fun f : X ⟶ Y⟦n⟧ ↦
      ((homologyFunctor C 0).shiftMap f a a' ha' :
        (homologyFunctor C a).obj X ⟶ (homologyFunctor C a').obj Y)) =
      (fun k : (homologyFunctor C a).obj X ⟶ (homologyFunctor C a).obj (Y⟦n⟧) ↦
        k ≫ ((homologyFunctor C 0).shiftIso n a a' ha').hom.app Y) ∘
        (fun f : X ⟶ Y⟦n⟧ ↦ (homologyFunctor C a).map f) := rfl
  rw [key]
  exact (bijective_comp_right (((homologyFunctor C 0).shiftIso n a a' ha').hom.app Y)).comp
    (bijective_homologyFunctor_map_of_isLE_of_isGE X (Y⟦n⟧) a)

/-- Let `𝒜` be an abelian category and let `A`, `B` be objects of `𝒜`. For `i < 0` we have
`Ext^i_𝒜(B, A) = 0`, and `Ext^0_𝒜(B, A) = Hom_𝒜(B, A)`: the map sending `f : B ⟶ A` to the
class of `f[0] : B[0] ⟶ A[0]` in `Ext^0_𝒜(B, A)` is bijective. Here
`Ext^i_𝒜(B, A) = Hom_{D(𝒜)}(B[0], A[0]⟦i⟧)` is `CategoryTheory.Abelian.zExt B A i`.

The vanishing is the case `X = B[0]`, `Y = A[0]`, `a = b = 0` of
`bijective_homologyFunctor_shiftMap_of_isLE_of_isGE`, whose target `Hom_𝒜(B, H^i(A[0]))` is
zero for `i < 0`; the degree-zero statement is the full faithfulness of `𝒜 ⥤ D(𝒜)`. -/
@[stacks 06XS "(2)"]
public theorem zExt_subsingleton_of_neg_and_bijective_mk₀ (B A : C) :
    (∀ i < 0, Subsingleton (Abelian.zExt B A i)) ∧
      Function.Bijective (fun f : B ⟶ A ↦
        (ShiftedHom.mk₀ (0 : ℤ) rfl ((singleFunctor C 0).map f) : Abelian.zExt B A 0)) := by
  refine ⟨fun i hi ↦ ⟨fun f g ↦ ?_⟩, ?_⟩
  · have hZ := isZero_of_isGE ((singleFunctor C 0).obj A) 0 i hi
    exact (bijective_homologyFunctor_shiftMap_of_isLE_of_isGE ((singleFunctor C 0).obj B)
      ((singleFunctor C 0).obj A) 0 0 i i (add_zero i) hi.le).1 (hZ.eq_of_tgt _ _)
  · exact (ShiftedHom.homEquiv (0 : ℤ) rfl).bijective.comp
      ((Functor.FullyFaithful.ofFullyFaithful (singleFunctor C 0)).map_bijective B A)

end

end DerivedCategory

end
