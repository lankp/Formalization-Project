/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/Ext/Basic/ExtOneAndVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Mathlib.Data.Int.Interval
public import Preliminaries.DerivedCategories.DerivedCategory.SingleDegreeHom
public import Preliminaries.DerivedCategories.DerivedCategory.TriangleMorphismHomology
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.ReduceModChar
import Preliminaries.DerivedCategories.Elementary
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Ext groups in the derived category, and their vanishing

Let `𝒜` be an abelian category. The extension groups of objects of its derived category are
`Ext^i(X, Y) = Hom(X, Y⟦i⟧)`; for objects `A`, `B` of `𝒜` and `i = (n : ℕ)`, `Ext^i(A[0], B[0])` is
Mathlib's `CategoryTheory.Abelian.Ext A B n`.

## Main definitions

* `CategoryTheory.DerivedCategory.Ext`, `CategoryTheory.Abelian.zExt`: the extension groups.

## Main results

* `CategoryTheory.Abelian.exists_mono_comp_mk₀_eq_zero`: a class of positive degree in `Ext(B, A)`
  vanishes after a monomorphism `A ⟶ Z`.
* `CategoryTheory.hasProjectiveDimensionLT_of_forall_ext_eq_zero`: if `Ext^p(X, -) = 0`, then `X`
  has projective dimension `< p`.
* `DerivedCategory.bijective_homologyFunctor_shiftMap_of_isLE_of_isGE`:
  `Ext^n(X, Y) = Hom(H^a(X), H^{n + a}(Y))` for `X` in degrees `≤ a` and `Y` in degrees `≥ n + a`.
* `DerivedCategory.zExt_subsingleton_of_neg_and_bijective_mk₀`: `Ext^i(B, A) = 0` for `i < 0`, and
  `Ext^0(B, A) = Hom(B, A)`.

## References

* [Stacks Project 06XQ](https://stacks.math.columbia.edu/tag/06XQ)
* [Stacks Project 06XS](https://stacks.math.columbia.edu/tag/06XS)
* [Stacks Project 0EWW](https://stacks.math.columbia.edu/tag/0EWW)
-/

@[expose] public section

universe w v u

namespace CategoryTheory

open Limits

/-! ### Ext groups in the derived category -/

section

variable {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]

/-- The extension group `Ext^i(X, Y) = Hom(X, Y⟦i⟧)` of objects `X`, `Y` of the derived category of
an abelian category, for `i : ℤ`. -/
@[stacks 06XQ, sga "4½ Etat_0 3.2.1"]
noncomputable abbrev DerivedCategory.Ext (X Y : DerivedCategory C) (i : ℤ) : Type _ :=
  ShiftedHom X Y i

/-- The extension group `Ext^i(A, B) = Ext^i(A[0], B[0])` of objects `A`, `B` of an abelian
category, for `i : ℤ`. -/
@[stacks 06XQ]
noncomputable abbrev Abelian.zExt (A B : C) (i : ℤ) : Type _ :=
  DerivedCategory.Ext ((DerivedCategory.singleFunctor C 0).obj A)
    ((DerivedCategory.singleFunctor C 0).obj B) i

end

/-! ### Vanishing of `Ext` and projective dimension -/

section

open Abelian CochainComplex.HomComplex

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜]

/-- Let `L` be a cochain complex whose differential `d^m` is a monomorphism. A morphism from `L` to
an object `A` in degree `m` becomes null-homotopic after a monomorphism `A ⟶ Z`: take for `Z` the
pushout of `d^m` along `L^m ⟶ A`. -/
private lemma exists_mono_nonempty_homotopy {L : CochainComplex 𝒜 ℤ} {m : ℤ} {A : 𝒜}
    [Mono (L.d m (m + 1))] (g : L ⟶ (CochainComplex.singleFunctor 𝒜 m).obj A) :
    ∃ (Z : 𝒜) (ι : A ⟶ Z) (_ : Mono ι),
      Nonempty (Homotopy (g ≫ (CochainComplex.singleFunctor 𝒜 m).map ι) 0) := by
  obtain ⟨γ, hγ⟩ := Cochain.toSingleMk_surjective (Cochain.ofHom g) m (add_zero m)
  refine ⟨pushout (L.d m (m + 1)) γ, pushout.inr _ _, inferInstance,
    ⟨(Cochain.equivHomotopy _ _).symm
      ⟨Cochain.toSingleMk (pushout.inl (L.d m (m + 1)) γ) (by lia), ?_⟩⟩⟩
  rw [Cochain.δ_toSingleMk _ _ 0 m (add_zero m), pushout.condition, Cochain.toSingleMk_postcomp,
    hγ, Cochain.ofHom_comp]
  simp

variable [HasExt.{w} 𝒜]

/-- For every class `ξ` in `Ext^{n + 1}(B, A)` there is a monomorphism `f : A ⟶ Z` such that `ξ`
vanishes in `Ext^{n + 1}(B, Z)`. -/
lemma Abelian.exists_mono_comp_mk₀_eq_zero {B A : 𝒜} {n : ℕ} (ξ : Ext.{w} B A (n + 1)) :
    ∃ (Z : 𝒜) (f : A ⟶ Z) (_ : Mono f), ξ.comp (Ext.mk₀ f) (add_zero (n + 1)) = 0 := by
  let := HasDerivedCategory.standard 𝒜
  set m : ℤ := -((n + 1 : ℕ) : ℤ)
  have : ((CochainComplex.singleFunctor 𝒜 0).obj B).IsStrictlyGE m :=
    CochainComplex.isStrictlyGE_of_ge _ m 0 (by lia)
  let e := (DerivedCategory.singleFunctors 𝒜).shiftIso ((n + 1 : ℕ) : ℤ) m 0 (by lia)
  obtain ⟨L, _, _, s, hs, g, hfac⟩ :=
    DerivedCategory.right_fac_of_isStrictlyLE_of_isStrictlyGE
      (X := (CochainComplex.singleFunctor 𝒜 0).obj B)
      (Y := (CochainComplex.singleFunctor 𝒜 m).obj A) m 0 (ξ.hom ≫ e.hom.app A)
  have : QuasiIso s := (DerivedCategory.isIso_Q_map_iff_quasiIso 𝒜 s).1 hs
  have hL : L.ExactAt m := (exactAt_iff_of_quasiIsoAt s m).2 (.of_isZero
    (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 B m (by lia)))
  have : Mono (L.d m (m + 1)) :=
    (ShortComplex.exact_iff_mono _
      ((L.isZero_of_isStrictlyGE m (m - 1) (by lia)).eq_of_src _ 0)).1
      ((HomologicalComplex.exactAt_iff' L (m - 1) m (m + 1) (by simp) (by simp)).1 hL)
  obtain ⟨Z, ι, _, ⟨H⟩⟩ := exists_mono_nonempty_homotopy g
  refine ⟨Z, ι, inferInstance, Ext.ext ?_⟩
  have hnat : (shiftFunctor (DerivedCategory 𝒜) ((n + 1 : ℕ) : ℤ)).map
        ((DerivedCategory.singleFunctor 𝒜 0).map ι) ≫ e.hom.app Z =
      e.hom.app A ≫ DerivedCategory.Q.map ((CochainComplex.singleFunctor 𝒜 m).map ι) :=
    e.hom.naturality ι
  rw [Ext.comp_hom, Ext.mk₀_hom, Ext.zero_hom, ShiftedHom.comp_mk₀,
    ← cancel_mono (e.hom.app Z), zero_comp, Category.assoc, hnat, ← Category.assoc, hfac,
    Category.assoc, ← Functor.map_comp, DerivedCategory.Q_map_eq_of_homotopy _ H, Functor.map_zero,
    comp_zero]

/-- If `Ext^p(X, Y) = 0` for every object `Y` of an abelian category, then `X` has projective
dimension `< p`, that is, `Ext^i(X, Y) = 0` for all `i ≥ p` and all `Y`. [Stacks, Tag 0EWW] states
this for all objects `X` at once. -/
@[stacks 0EWW]
theorem hasProjectiveDimensionLT_of_forall_ext_eq_zero (X : 𝒜) (p : ℕ)
    (h : ∀ (Y : 𝒜) (e : Abelian.Ext.{w} X Y p), e = 0) : HasProjectiveDimensionLT X p := by
  refine HasProjectiveDimensionLT.mk fun i hi ↦ ?_
  induction i, hi using Nat.le_induction with
  | base => exact h
  | succ j _ ih =>
    intro Y e
    obtain ⟨Z, f, _, hf⟩ := Abelian.exists_mono_comp_mk₀_eq_zero e
    obtain ⟨x, rfl⟩ := Ext.covariant_sequence_exact₁ X (S := .mk f (cokernel.π f) (by simp))
      { exact := ShortComplex.exact_cokernel f } e hf rfl
    rw [ih x, Ext.zero_comp]

end

/-! ### Bijectivity of a functor on morphisms -/

section

variable {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)

/-- Let `i : Y ⟶ Y'` be a morphism such that `F(i)` is an isomorphism and composition with `i` is a
bijection `Hom(X, Y) → Hom(X, Y')`. Then `F` is bijective on `Hom(X, Y')` if and only if it is
bijective on `Hom(X, Y)`. -/
lemma Functor.bijective_map_iff_of_postcomp {X Y Y' : C} (i : Y ⟶ Y') [IsIso (F.map i)]
    (hi : Function.Bijective fun f : X ⟶ Y ↦ f ≫ i) :
    (Function.Bijective fun f : X ⟶ Y' ↦ F.map f) ↔
      Function.Bijective fun f : X ⟶ Y ↦ F.map f := by
  rw [← Function.Bijective.of_comp_iff _ hi,
    ← Function.Bijective.of_comp_iff' (Iso.homToEquiv (asIso (F.map i))).bijective]
  simp [Function.comp_def]

/-- Let `p : X' ⟶ X` be a morphism such that `F(p)` is an isomorphism and composition with `p` is a
bijection `Hom(X, Y) → Hom(X', Y)`. Then `F` is bijective on `Hom(X', Y)` if and only if it is
bijective on `Hom(X, Y)`. -/
lemma Functor.bijective_map_iff_of_precomp {X' X Y : C} (p : X' ⟶ X) [IsIso (F.map p)]
    (hp : Function.Bijective fun f : X ⟶ Y ↦ p ≫ f) :
    (Function.Bijective fun f : X' ⟶ Y ↦ F.map f) ↔
      Function.Bijective fun f : X ⟶ Y ↦ F.map f := by
  rw [← Function.Bijective.of_comp_iff _ hp, ← Function.Bijective.of_comp_iff'
    (Iso.homFromEquiv (asIso (F.map p)).symm).bijective]
  simp [Function.comp_def]

end

end CategoryTheory

/-! ### Ext between objects of the derived category in given degrees -/

namespace DerivedCategory

open CategoryTheory Category Limits Pretriangulated TStructure

variable {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]

/-- For `X` in degrees `≤ a` and `Z` in degrees `≥ a`, taking homology in degree `a` is a bijection
`Hom(X, Z) → Hom(H^a(X), H^a(Z))`. -/
theorem bijective_homologyFunctor_map_of_isLE_of_isGE (X Z : DerivedCategory C) (a : ℤ)
    [X.IsLE a] [Z.IsGE a] :
    Function.Bijective (fun f : X ⟶ Z ↦ (homologyFunctor C a).map f) := by
  have : t.IsLE ((t.truncGE a).obj X) a :=
    t.isLE_of_iso ((t.truncGTIsoTruncGE (a - 1) a (by lia)).app X) a
  have : t.IsLE ((t.truncGE a).obj X) (a + 1 - 1) := t.isLE_of_le _ a _ (by lia)
  have : t.IsGE ((t.truncLT (a + 1)).obj Z) a :=
    t.isGE_of_iso ((t.truncLEIsoTruncLT a (a + 1) rfl).app Z) a
  have : IsIso ((homologyFunctor C a).map ((t.truncGEπ a).app X)) :=
    isIso_homologyMap_mor₂ ((t.triangleLTGE a).obj X) (t.triangleLTGE_distinguished a X) a
      (isZero_of_isLE _ (a - 1) a (by lia)) (isZero_of_isLE _ (a - 1) (a + 1) (by lia))
  have : IsIso ((homologyFunctor C a).map ((t.truncLTι (a + 1)).app Z)) :=
    isIso_homologyMap_mor₁ ((t.triangleLTGE (a + 1)).obj Z)
      (t.triangleLTGE_distinguished (a + 1) Z) a
      (isZero_of_isGE _ (a + 1) a (by lia)) (isZero_of_isGE _ (a + 1) (a - 1) (by lia))
  have hX : Function.Bijective fun f : (t.truncGE a).obj X ⟶ Z ↦ (t.truncGEπ a).app X ≫ f :=
    ⟨fun _ _ h ↦ t.from_truncGE_obj_ext h, fun f ↦ ⟨t.descTruncGE f a, t.π_descTruncGE f a⟩⟩
  have hZ : Function.Bijective fun f : (t.truncGE a).obj X ⟶ (t.truncLT (a + 1)).obj Z ↦
      f ≫ (t.truncLTι (a + 1)).app Z :=
    ⟨fun _ _ h ↦ t.to_truncLT_obj_ext h,
      fun f ↦ ⟨t.liftTruncLT f a (a + 1) rfl, t.liftTruncLT_ι f a (a + 1) rfl⟩⟩
  exact (Functor.bijective_map_iff_of_precomp _ _ hX).2 <|
    (Functor.bijective_map_iff_of_postcomp _ _ hZ).2 <|
    bijective_homologyFunctor_map a _ _ inferInstance inferInstance inferInstance inferInstance

/-- Let `X`, `Y` be objects of the derived category with `H^i(X) = 0` for `i > a` and `H^j(Y) = 0`
for `j < b`. If `n + a = a' ≤ b`, then taking homology in degree `a` is a bijection
`Ext^n(X, Y) → Hom(H^a(X), H^{a'}(Y))`. So `Ext^n(X, Y) = 0` for `n < b - a`, and
`Ext^{b - a}(X, Y) = Hom(H^a(X), H^b(Y))`. -/
@[stacks 06XS "(1)"]
theorem bijective_homologyFunctor_shiftMap_of_isLE_of_isGE
    (X Y : DerivedCategory C) (a b n a' : ℤ) [X.IsLE a] [Y.IsGE b]
    (ha' : n + a = a') (hab : a' ≤ b) :
    Function.Bijective (fun f : DerivedCategory.Ext X Y n ↦
      ((homologyFunctor C 0).shiftMap f a a' ha' :
        (homologyFunctor C a).obj X ⟶ (homologyFunctor C a').obj Y)) := by
  have : (Y⟦n⟧).IsGE (b - n) := t.isGE_shift Y b n (b - n) (by lia)
  have : (Y⟦n⟧).IsGE a := t.isGE_of_ge _ a (b - n) (by lia)
  exact (Iso.homToEquiv (((homologyFunctor C 0).shiftIso n a a' ha').app Y)).bijective.comp
    (bijective_homologyFunctor_map_of_isLE_of_isGE X (Y⟦n⟧) a)

/-- For objects `A`, `B` of an abelian category, `Ext^i(B, A) = 0` for `i < 0`, and `f ↦ f[0]` is a
bijection `Hom(B, A) → Ext^0(B, A)`. -/
@[stacks 06XS "(2)"]
theorem zExt_subsingleton_of_neg_and_bijective_mk₀ (B A : C) :
    (∀ i < 0, Subsingleton (Abelian.zExt B A i)) ∧
      Function.Bijective (fun f : B ⟶ A ↦
        (ShiftedHom.mk₀ (0 : ℤ) rfl ((singleFunctor C 0).map f) : Abelian.zExt B A 0)) := by
  refine ⟨fun i hi ↦ ⟨fun f g ↦ ?_⟩, ?_⟩
  · exact (bijective_homologyFunctor_shiftMap_of_isLE_of_isGE ((singleFunctor C 0).obj B)
      ((singleFunctor C 0).obj A) 0 0 i i (add_zero i) hi.le).1
      ((isZero_of_isGE ((singleFunctor C 0).obj A) 0 i hi).eq_of_tgt _ _)
  · exact (ShiftedHom.homEquiv (0 : ℤ) rfl).bijective.comp
      ((Functor.FullyFaithful.ofFullyFaithful (singleFunctor C 0)).map_bijective B A)

end DerivedCategory
