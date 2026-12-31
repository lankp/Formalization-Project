/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/Ext/Basic/SplittingAndResolutions.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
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
public import Preliminaries.DerivedCategories.DerivedCategory.SingleDegree
public import Preliminaries.DerivedCategories.DerivedCategory.SingleDegreeHom
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.ReduceModChar
import Preliminaries.DerivedCategories.Elementary
import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.ExtOneAndVanishing

/-!
# Splitting a bounded complex into its cohomologies

Let `𝒜` be an abelian category and `K` an object of its derived category with cohomology in the
degrees `[a, b]`. If the groups `Ext^p(H^i(K), H^j(K))` vanish for `p ≥ 2` and `i > j`, then `K` is
isomorphic to `⨁ H^i(K)[-i]`.

## Main results

* `DerivedCategory.nonempty_iso_biproduct_singleFunctor_obj_homology_of_forall_ext_eq_zero`: the
  statement above.
* `DerivedCategory.nonempty_iso_biproduct_singleFunctor_obj_homology_of_forall_ext_two_eq_zero`: the
  same for every bounded object, if `Ext²` vanishes on `𝒜`.

## Implementation notes

The isomorphism depends on the choice of a splitting of each truncation triangle, so only its
existence is stated. The sum is the biproduct over `Finset.Icc a b`.

## References

* [Stacks Project 0EWX](https://stacks.math.columbia.edu/tag/0EWX)
* [Stacks Project 0GM4](https://stacks.math.columbia.edu/tag/0GM4)
-/

@[expose] public section

universe w' w v u

namespace DerivedCategory

open CategoryTheory Limits Pretriangulated

/-! ### Biproducts over an interval of integers -/

section

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasFiniteBiproducts D]
  [HasBinaryBiproducts D]

/-- A finite biproduct is the biproduct of the summands of index `≠ j₀` and the summand of index
`j₀`. -/
private noncomputable def biproductIsoBiprodRestrict {J : Type} [Fintype J] [DecidableEq J]
    (F : J → D) (j₀ : J) : (⨁ F) ≅ (⨁ Subtype.restrict (· ≠ j₀) F) ⊞ F j₀ where
  hom := biprod.lift (biproduct.toSubtype F _) (biproduct.π F j₀)
  inv := biprod.desc (biproduct.fromSubtype F _) (biproduct.ι F j₀)
  hom_inv_id := by
    rw [biprod.lift_desc]
    refine biproduct.hom_ext' _ _ fun j ↦ biproduct.hom_ext _ _ fun k ↦ ?_
    by_cases hj : j = j₀ <;> by_cases hk : k = j₀ <;>
      subst_vars <;> simp_all [biproduct.ι_π]
  inv_hom_id := by
    refine biprod.hom_ext' _ _ ?_ ?_ <;> refine biprod.hom_ext _ _ ?_ ?_ <;>
      simp [biproduct.fromSubtype_π, biproduct.ι_toSubtype]

/-- The elements of `[a, b]` other than `b` are the elements of `[a, b - 1]`. -/
private def iccSubtypeNeEquiv (a b : ℤ) (hab : a ≤ b) :
    {j : Finset.Icc a b // j ≠ ⟨b, by simpa using hab⟩} ≃ Finset.Icc a (b - 1) where
  toFun j := ⟨j.1.1, by
    have h₁ := Finset.mem_Icc.1 j.1.2
    have h₂ : j.1.1 ≠ b := fun h ↦ j.2 (Subtype.ext h)
    exact Finset.mem_Icc.2 (by lia)⟩
  invFun i := ⟨⟨i.1, by have := Finset.mem_Icc.1 i.2; exact Finset.mem_Icc.2 (by lia)⟩, by
    have := Finset.mem_Icc.1 i.2
    simp only [ne_eq, Subtype.mk.injEq]
    lia⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The biproduct over `[a, b]` is the biproduct over `[a, b - 1]` and the summand of index `b`. -/
private noncomputable def biproductIccIso (F : ℤ → D) (a b : ℤ) (hab : a ≤ b) :
    (⨁ fun i : Finset.Icc a b ↦ F i.1) ≅ (⨁ fun i : Finset.Icc a (b - 1) ↦ F i.1) ⊞ F b :=
  biproductIsoBiprodRestrict _ ⟨b, by simpa using hab⟩ ≪≫
    biprod.mapIso (biproduct.whiskerEquiv (g := fun i : Finset.Icc a (b - 1) ↦ F i.1)
      (iccSubtypeNeEquiv a b hab) fun _ ↦ Iso.refl _) (Iso.refl _)

omit [HasBinaryBiproducts D] in
private lemma isZero_biproductIcc (F : ℤ → D) (a b : ℤ) (hab : b < a) :
    IsZero (⨁ fun i : Finset.Icc a b ↦ F i.1) := by
  rw [IsZero.iff_id_eq_zero]
  refine biproduct.hom_ext _ _ fun j ↦ ?_
  have := Finset.mem_Icc.1 j.2
  lia

/-- If every morphism `X' ⟶ Y'` is zero, then so is every morphism between objects isomorphic to
`X'` and `Y'`. -/
private lemma hom_eq_zero_of_iso {D : Type u} [Category.{v} D] [HasZeroMorphisms D]
    {X X' Y Y' : D} (eX : X ≅ X') (eY : Y ≅ Y') (h : ∀ g : X' ⟶ Y', g = 0) (f : X ⟶ Y) :
    f = 0 := by
  rw [← cancel_epi eX.inv, ← cancel_mono eY.hom]
  simpa using h (eX.inv ≫ f ≫ eY.hom)

end

/-! ### The induction on the amplitude -/

section

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- The morphism `τ_{< b}K ⟶ K` is an isomorphism on `H^i` for `i < b`. -/
private noncomputable def homologyTruncLTIso (K : DerivedCategory C) (i b : ℤ) (hi : i < b) :
    (homologyFunctor C i).obj ((TStructure.t.truncLT b).obj K) ≅ (homologyFunctor C i).obj K :=
  have : IsIso ((homologyFunctor C i).map ((TStructure.t.truncLTι b).app K)) :=
    isIso_homologyMap_mor₁ ((TStructure.t.triangleLTGE b).obj K)
      (TStructure.t.triangleLTGE_distinguished b K) i
      (isZero_of_isGE _ b i hi) (isZero_of_isGE _ b (i - 1) (by lia))
  asIso ((homologyFunctor C i).map ((TStructure.t.truncLTι b).app K))

/-- The morphism `K ⟶ τ_{≥ b}K` is an isomorphism on `H^b`. -/
private noncomputable def homologyTruncGEIso (K : DerivedCategory C) (b : ℤ) :
    (homologyFunctor C b).obj ((TStructure.t.truncGE b).obj K) ≅ (homologyFunctor C b).obj K :=
  have : IsIso ((homologyFunctor C b).map ((TStructure.t.truncGEπ b).app K)) :=
    isIso_homologyMap_mor₂ ((TStructure.t.triangleLTGE b).obj K)
      (TStructure.t.triangleLTGE_distinguished b K) b
      (isZero_of_isLE _ (b - 1) b (by lia)) (isZero_of_isLE _ (b - 1) (b + 1) (by lia))
  (asIso ((homologyFunctor C b).map ((TStructure.t.truncGEπ b).app K))).symm

/-- If `K` has cohomology in degrees `≤ b`, then `τ_{≥ b}K` is `H^b(K)` in degree `b`. -/
private lemma nonempty_truncGE_iso (K : DerivedCategory C) (b : ℤ) [K.IsLE b] :
    Nonempty ((TStructure.t.truncGE b).obj K ≅
      (singleFunctor C b).obj ((homologyFunctor C b).obj K)) :=
  (nonempty_iso_singleFunctor_homologyFunctor ((TStructure.t.truncGE b).obj K) b).map
    (· ≪≫ (singleFunctor C b).mapIso (homologyTruncGEIso K b))

/-- Let `Y` have cohomology in `[a, b]`. If every morphism from `X` to `H^j(Y)` in degree `j` is
zero for `a ≤ j ≤ b`, then every morphism `X ⟶ Y` is zero. The number `n` with `b ≤ a + n` serves
the induction. -/
private lemma hom_eq_zero_of_forall_hom_singleFunctor_obj_homology_eq_zero
    (X : DerivedCategory C) (n : ℕ) (a b : ℤ) (Y : DerivedCategory C) (hb : b < a + n)
    [Y.IsGE a] [Y.IsLE b]
    (hyp : ∀ j, a ≤ j → j ≤ b →
      ∀ g : X ⟶ (singleFunctor C j).obj ((homologyFunctor C j).obj Y), g = 0)
    (f : X ⟶ Y) : f = 0 := by
  induction n generalizing b Y with
  | zero => exact (TStructure.t.isZero Y b a (by lia)).eq_of_tgt _ _
  | succ n ih =>
    rcases lt_or_ge b a with hba | hba
    · exact (TStructure.t.isZero Y b a hba).eq_of_tgt _ _
    obtain ⟨e⟩ := nonempty_truncGE_iso Y b
    obtain ⟨g, hg⟩ := (Triangle.mk _ _ _).coyoneda_exact₂
      (TStructure.t.triangleLTGE_distinguished b Y) f
      (hom_eq_zero_of_iso (Iso.refl X) e (hyp b hba le_rfl) _)
    have hg0 : g = 0 := ih (b - 1) ((TStructure.t.truncLT b).obj Y) (by lia)
      (fun j hj hj' ↦ hom_eq_zero_of_iso (Iso.refl X)
        ((singleFunctor C j).mapIso (homologyTruncLTIso Y j b (by lia)))
        (hyp j hj (by lia))) g
    simpa [hg0] using hg

/-- There is no nonzero morphism `H^i(K)[-i] ⟶ H^j(K)[-k]` for `k + 1 = j < i`. -/
private def HasNoConnectingHom (K : DerivedCategory C) : Prop :=
  ∀ i j k : ℤ, j < i → k + 1 = j →
    ∀ f : (singleFunctor C i).obj ((homologyFunctor C i).obj K) ⟶
      (singleFunctor C k).obj ((homologyFunctor C j).obj K), f = 0

/-- The property passes to the truncations `τ_{< b}K`. -/
private lemma HasNoConnectingHom.truncLT {K : DerivedCategory C} (hK : HasNoConnectingHom K)
    (b : ℤ) : HasNoConnectingHom ((TStructure.t.truncLT b).obj K) := by
  intro i j k hij hkj f
  by_cases hi : i < b
  · exact hom_eq_zero_of_iso ((singleFunctor C i).mapIso (homologyTruncLTIso K i b hi))
      ((singleFunctor C k).mapIso (homologyTruncLTIso K j b (by lia))) (hK i j k hij hkj) f
  · exact ((singleFunctor C i).map_isZero (isZero_of_isLE _ (b - 1) i (by lia))).eq_of_src _ _

/-- For `K` with cohomology in `[a, b]`, the connecting morphism `τ_{≥ b}K ⟶ (τ_{< b}K)[1]` is zero:
its source is `H^b(K)[-b]`, and the cohomology of its target in degree `j` is `H^{j + 1}(K)`, for
`j + 1 < b`. -/
private lemma HasNoConnectingHom.truncGEδLT_app_eq_zero {K : DerivedCategory C}
    (hK : HasNoConnectingHom K) (a b : ℤ) [K.IsGE a] [K.IsLE b] :
    (TStructure.t.truncGEδLT b).app K = 0 := by
  have : (((TStructure.t.truncLT b).obj K)⟦(1 : ℤ)⟧).IsGE (a - 1) :=
    TStructure.t.isGE_shift _ a 1 (a - 1) (by lia)
  have : (((TStructure.t.truncLT b).obj K)⟦(1 : ℤ)⟧).IsLE (b - 2) :=
    TStructure.t.isLE_shift _ (b - 1) 1 (b - 2) (by lia)
  obtain ⟨e⟩ := nonempty_truncGE_iso K b
  refine hom_eq_zero_of_forall_hom_singleFunctor_obj_homology_eq_zero _ (b - a).toNat (a - 1)
    (b - 2) (((TStructure.t.truncLT b).obj K)⟦(1 : ℤ)⟧) (by lia) (fun j _ hj ↦ ?_) _
  exact hom_eq_zero_of_iso e ((singleFunctor C j).mapIso
    (((homologyFunctor C 0).shiftIso 1 j (j + 1) (by lia)).app _ ≪≫
      homologyTruncLTIso K (j + 1) b (by lia))) (hK b (j + 1) j (by lia) rfl)

/-- An object `K` with cohomology in `[a, b]` and with the property above is the biproduct of its
cohomologies. The number `n` with `b < a + n` serves the induction. -/
private lemma HasNoConnectingHom.nonempty_iso_biproduct (n : ℕ) (a b : ℤ) (K : DerivedCategory C)
    (hb : b < a + n) [K.IsGE a] [K.IsLE b] (hK : HasNoConnectingHom K) :
    Nonempty (K ≅ ⨁ fun i : Finset.Icc a b ↦
      (singleFunctor C i.1).obj ((homologyFunctor C i.1).obj K)) := by
  have hzero (h : b < a) := (TStructure.t.isZero K b a h).iso (isZero_biproductIcc
    (fun i ↦ (singleFunctor C i).obj ((homologyFunctor C i).obj K)) a b h)
  induction n generalizing b K with
  | zero => exact ⟨hzero (by lia)⟩
  | succ n ih =>
    rcases lt_or_ge b a with hba | hba
    · exact ⟨hzero hba⟩
    obtain ⟨e₁, -⟩ := exists_iso_binaryBiproduct_of_distTriang _
      (TStructure.t.triangleLTGE_distinguished b K) (hK.truncGEδLT_app_eq_zero a b)
    obtain ⟨e₂⟩ := ih (b - 1) ((TStructure.t.truncLT b).obj K) (by lia) (hK.truncLT b)
      fun h ↦ (TStructure.t.isZero _ (b - 1) a h).iso (isZero_biproductIcc
        (fun i ↦ (singleFunctor C i).obj ((homologyFunctor C i).obj _)) a (b - 1) h)
    obtain ⟨e₃⟩ := nonempty_truncGE_iso K b
    exact ⟨e₁ ≪≫ biprod.mapIso (e₂ ≪≫ biproduct.mapIso fun i ↦ (singleFunctor C i.1).mapIso
        (homologyTruncLTIso K i.1 b (by have := Finset.mem_Icc.1 i.2; lia))) e₃ ≪≫
      (biproductIccIso (fun i ↦ (singleFunctor C i).obj ((homologyFunctor C i).obj K)) a b
        hba).symm⟩

end

/-! ### The splitting -/

section

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C] [HasExt.{w'} C]

/-- If `Ext^p(A, B) = 0`, then every morphism from `A` in degree `m` to `B` in degree `k` is zero,
where `p + k = m`. -/
private lemma hom_eq_zero_of_forall_ext_eq_zero (A B : C) (m k : ℤ) (p : ℕ)
    (hp : (p : ℤ) + k = m) (h : ∀ e : Abelian.Ext.{w'} A B p, e = 0)
    (f : (singleFunctor C m).obj A ⟶ (singleFunctor C k).obj B) : f = 0 := by
  refine (shiftFunctor (DerivedCategory C) m).map_injective ?_
  rw [Functor.map_zero]
  refine hom_eq_zero_of_iso (((singleFunctors C).shiftIso m 0 m (by lia)).app A)
    (((singleFunctors C).shiftIso m (k - m) k (by lia)).app B ≪≫
      (((singleFunctors C).shiftIso (p : ℤ) (k - m) 0 (by lia)).app B).symm) (fun g ↦ ?_) _
  exact Abelian.Ext.homEquiv.symm.injective ((h _).trans (h _).symm)

/-- Let `K` be an object of the derived category of an abelian category, with cohomology in the
degrees `[a, b]`. If `Ext^p(H^i(K), H^j(K)) = 0` for all `p ≥ 2` and all `i > j`, then `K` is
isomorphic to `⨁_{a ≤ i ≤ b} H^i(K)[-i]`. -/
@[stacks 0GM4]
theorem nonempty_iso_biproduct_singleFunctor_obj_homology_of_forall_ext_eq_zero
    (K : DerivedCategory C) (a b : ℤ) [K.IsGE a] [K.IsLE b]
    (h : ∀ (i j : ℤ) (p : ℕ), j < i → 2 ≤ p →
      ∀ e : Abelian.Ext.{w'} ((homologyFunctor C i).obj K) ((homologyFunctor C j).obj K) p,
        e = 0) :
    Nonempty (K ≅ ⨁ fun i : Finset.Icc a b ↦
      (singleFunctor C i.1).obj ((homologyFunctor C i.1).obj K)) :=
  HasNoConnectingHom.nonempty_iso_biproduct (b + 1 - a).toNat a b K (by lia)
    fun i j k hij hkj ↦ hom_eq_zero_of_forall_ext_eq_zero _ _ i k (i - k).toNat (by lia)
      (h i j (i - k).toNat hij (by lia))

/-- Let `𝒜` be an abelian category with `Ext²(B, A) = 0` for all objects `A` and `B`. An object `K`
of its derived category with cohomology in the degrees `[a, b]` is isomorphic to
`⨁_{a ≤ i ≤ b} H^i(K)[-i]`. -/
@[stacks 0EWX]
theorem nonempty_iso_biproduct_singleFunctor_obj_homology_of_forall_ext_two_eq_zero
    (K : DerivedCategory C) (a b : ℤ) [K.IsGE a] [K.IsLE b]
    (h : ∀ (A B : C) (e : Abelian.Ext.{w'} B A 2), e = 0) :
    Nonempty (K ≅ ⨁ fun i : Finset.Icc a b ↦
      (singleFunctor C i.1).obj ((homologyFunctor C i.1).obj K)) :=
  nonempty_iso_biproduct_singleFunctor_obj_homology_of_forall_ext_eq_zero K a b
    fun i _ _ _ hp e ↦
      have := hasProjectiveDimensionLT_of_forall_ext_eq_zero ((homologyFunctor C i).obj K) 2
        fun Y e ↦ h Y _ e
      e.eq_zero_of_hasProjectiveDimensionLT 2 hp

end

end DerivedCategory
