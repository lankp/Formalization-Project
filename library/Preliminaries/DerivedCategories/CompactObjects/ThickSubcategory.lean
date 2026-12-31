/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Triangulated/CompactObjects/ThickSubcategory.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

import Mathlib.Algebra.Order.Ring.Star
public import Preliminaries.DerivedCategories.BrownRepresentability
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Triangulated.Orthogonal
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.ReduceModChar
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedColimits
import Preliminaries.DerivedCategories.Elementary
public import Preliminaries.DerivedCategories.Generators
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Compact objects

An object `K` of a preadditive category is compact if `Hom(K, -)` commutes with the direct sums that
exist. In a triangulated category with direct sums the compact objects form a thick subcategory.
Compactness is transferred along equivalences and along fully faithful functors that preserve direct
sums.

## Main definitions

* `CategoryTheory.IsCompactObject`
* `CategoryTheory.cofanMap`: the map `⨁ᵢ Hom(K, Eᵢ) → Hom(K, S)` given by morphisms `Eᵢ ⟶ S`.

## Main results

* `CategoryTheory.isCompactObject_of_fullyFaithful`,
  `CategoryTheory.isCompactObject_iff_isCompactObject_obj`: compactness under functors.
* `CategoryTheory.isCompactObject_obj₃`, `CategoryTheory.isCompactObject_sigma`: compactness of
  cones and of finite direct sums.
* `isClosedUnderIsomorphisms_isTriangulated_isSaturated_and_isIdempotentComplete_isCompactObject`:
  the compact objects form a thick subcategory, in which idempotents split.

## References

* [Stacks Project, Tag 07LS](https://stacks.math.columbia.edu/tag/07LS)
* [Stacks Project, Tag 09QH](https://stacks.math.columbia.edu/tag/09QH)
-/

@[expose] public section

universe w v u v₂ u₂

namespace CategoryTheory

open Limits Preadditive Pretriangulated ZeroObject

/-- An object `K` of a preadditive category is *compact* if for every family `E` whose direct sum
exists the map `⨁ᵢ Hom(K, Eᵢ) → Hom(K, ∐ E)`, which sends a finitely supported family `(fᵢ)` to the
sum of the composites of `fᵢ` with the inclusions `Eᵢ ⟶ ∐ E`, is bijective. -/
@[stacks 07LS]
public class IsCompactObject {C : Type u} [Category.{v} C] [Preadditive C] (K : C) : Prop where
  /-- The map `⨁ᵢ Hom(K, Eᵢ) → Hom(K, ∐ E)` is bijective. -/
  bijective_toAddMonoid_rightComp_sigmaι {I : Type w} [DecidableEq I] (E : I → C)
      [HasCoproduct E] :
    Function.Bijective
      (DirectSum.toAddMonoid fun i ↦ Preadditive.rightComp K (Limits.Sigma.ι E i))

/-! ### Bijective maps and direct sums of maps -/

section Maps

/-- In a commutative square with bijective horizontal maps one vertical map is bijective if and only
if the other is. -/
private lemma bijective_iff_of_comp_eq {A B A' B' : Type*} {f : A → B} {g : A' → B'} {α : A → A'}
    {β : B → B'} (hα : Function.Bijective α) (hβ : Function.Bijective β)
    (h : ∀ x, g (α x) = β (f x)) : Function.Bijective g ↔ Function.Bijective f := by
  rw [← Function.Bijective.of_comp_iff g hα, show g ∘ α = β ∘ f from funext h,
    Function.Bijective.of_comp_iff' hβ]

/-- A retract of a bijective map is bijective. -/
private lemma bijective_of_retract {A B A' B' : Type*} {φ : A → B} {ψ : A' → B'}
    {α : A' → A} {β : A → A'} {γ : B' → B} {δ : B → B'}
    (hβα : Function.LeftInverse β α) (hδγ : Function.LeftInverse δ γ)
    (h₁ : ∀ a, φ (α a) = γ (ψ a)) (h₂ : ∀ a, ψ (β a) = δ (φ a))
    (hφ : Function.Bijective φ) : Function.Bijective ψ :=
  ⟨.of_comp (f := γ) ((funext h₁ : φ ∘ α = γ ∘ ψ) ▸ hφ.1.comp hβα.injective),
    .of_comp (g := β) ((funext h₂ : ψ ∘ β = δ ∘ φ) ▸ hδγ.surjective.comp hφ.2)⟩

variable {ι : Type*} {α β γ : ι → Type*} [∀ i, AddCommGroup (α i)] [∀ i, AddCommGroup (β i)]
  [∀ i, AddCommGroup (γ i)]

/-- The direct sum of bijective additive maps is bijective. -/
lemma bijective_directSumMap (f : ∀ i, β i →+ γ i)
    (hf : ∀ i, Function.Bijective (f i)) : Function.Bijective (DirectSum.map f) :=
  ⟨(DirectSum.map_injective f).2 fun i ↦ (hf i).1, (DirectSum.map_surjective f).2 fun i ↦ (hf i).2⟩

/-- An element of a direct sum whose components lie in the images of additive maps `fᵢ` lies in the
image of their direct sum. -/
private lemma exists_directSumMap_eq (f : ∀ i, β i →+ γ i)
    (z : DirectSum ι fun i ↦ γ i) (h : ∀ i, ∃ y, f i y = z i) : ∃ x, DirectSum.map f x = z := by
  classical
  refine ⟨DFinsupp.mk (DFinsupp.support z) fun i ↦ (h i).choose, DFinsupp.ext fun i ↦ ?_⟩
  rw [DirectSum.map_apply, DFinsupp.mk_apply]
  split_ifs with hi
  · exact (h i).choose_spec
  · rw [map_zero, DFinsupp.notMem_support_iff.1 hi]

/-- A direct sum of exact sequences of abelian groups is exact. -/
private lemma exact_directSumMap (f : ∀ i, α i →+ β i) (g : ∀ i, β i →+ γ i)
    (h : ∀ i, Function.Exact (f i) (g i)) :
    Function.Exact (DirectSum.map f) (DirectSum.map g) := by
  refine fun y ↦ ⟨fun hy ↦ exists_directSumMap_eq f y fun i ↦
    (h i (y i)).1 (DFunLike.congr_fun hy i), ?_⟩
  rintro ⟨x, rfl⟩
  exact DFinsupp.ext fun i ↦ (h i (f i (x i))).2 ⟨x i, rfl⟩

end Maps

/-! ### The map of a cofan -/

section Preadditive

variable {D : Type u} [Category.{v} D] [Preadditive D] {I : Type*} {E : I → D} {S : D}

/-- The map `⨁ᵢ Hom(K, Eᵢ) → Hom(K, S)` given by morphisms `jᵢ : Eᵢ ⟶ S`. It sends a finitely
supported family `(fᵢ)` to `∑ᵢ fᵢ ≫ jᵢ`. -/
def cofanMap (K : D) {I : Type*} [DecidableEq I] {E : I → D} {S : D}
    (j : ∀ i, E i ⟶ S) : (DirectSum I fun i ↦ (K ⟶ E i)) →+ (K ⟶ S) :=
  DirectSum.toAddMonoid fun i ↦ Preadditive.rightComp K (j i)

/-- The map `cofanMap K j` sends `y : K ⟶ Eᵢ` to `y ≫ jᵢ`. -/
lemma cofanMap_of (K : D) {I : Type*} [DecidableEq I] {E : I → D} {S : D}
    (j : ∀ i, E i ⟶ S) (i : I) (y : K ⟶ E i) :
    cofanMap K j (DirectSum.of _ i y) = y ≫ j i :=
  DirectSum.toAddMonoid_of _ _ _

/-- Morphisms `fᵢ : Aᵢ ⟶ Bᵢ` over a morphism `g : X ⟶ Y` are compatible with the maps `cofanMap`. -/
lemma cofanMap_naturality (K : D) {I : Type*} [DecidableEq I] {A B : I → D} {X Y : D}
    (a : ∀ i, A i ⟶ X) (b : ∀ i, B i ⟶ Y) (f : ∀ i, A i ⟶ B i) (g : X ⟶ Y)
    (h : ∀ i, a i ≫ g = f i ≫ b i) (x : DirectSum I fun i ↦ (K ⟶ A i)) :
    cofanMap K b ((DirectSum.map fun i ↦ Preadditive.rightComp K (f i)) x) =
      cofanMap K a x ≫ g := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of i y =>
    rw [DirectSum.map_of, cofanMap_of, cofanMap_of]
    exact (Category.assoc _ _ _).trans ((congrArg (y ≫ ·) (h i).symm).trans
      (Category.assoc _ _ _).symm)
  | add x y hx hy => simp only [map_add, Preadditive.add_comp, hx, hy]

private lemma bijective_rightComp_of_isIso (K : D) {S T : D} (v : S ⟶ T) [IsIso v] :
    Function.Bijective (Preadditive.rightComp K v) :=
  ⟨fun _ _ h ↦ (cancel_mono v).1 h, fun g ↦ ⟨g ≫ inv v, by simp [Preadditive.rightComp]⟩⟩

/-- Whether `cofanMap K a` is bijective depends only on the family `a` up to isomorphism. -/
lemma bijective_cofanMap_of_iso (K : D) {I : Type*} [DecidableEq I] {A B : I → D} {X Y : D}
    (a : ∀ i, A i ⟶ X) (b : ∀ i, B i ⟶ Y) (e : ∀ i, A i ≅ B i) (eS : X ≅ Y)
    (h : ∀ i, a i ≫ eS.hom = (e i).hom ≫ b i)
    (ha : Function.Bijective (cofanMap K a)) : Function.Bijective (cofanMap K b) :=
  (bijective_iff_of_comp_eq
    (bijective_directSumMap _ fun i ↦ bijective_rightComp_of_isIso K (e i).hom)
    (bijective_rightComp_of_isIso K eS.hom)
    (cofanMap_naturality K a b (fun i ↦ (e i).hom) eS.hom h)).2 ha

private lemma bijective_cofanMap_sigmaι (K : D) (hK : IsCompactObject.{w} K) {I : Type w}
    [DecidableEq I] (E : I → D) [HasCoproduct E] :
    Function.Bijective (cofanMap K (Limits.Sigma.ι E)) :=
  hK.bijective_toAddMonoid_rightComp_sigmaι E

/-- If `K` is compact and the morphisms `jᵢ : Eᵢ ⟶ S` exhibit `S` as a direct sum, then the map
`⨁ᵢ Hom(K, Eᵢ) → Hom(K, S)` is bijective. -/
lemma bijective_cofanMap (K : D) (hK : IsCompactObject.{w} K) {I : Type w}
    [DecidableEq I] {E : I → D} {S : D} (j : ∀ i, E i ⟶ S)
    (hc : IsColimit (Cofan.mk S j)) : Function.Bijective (cofanMap K j) :=
  have : HasCoproduct E := ⟨_, hc⟩
  bijective_cofanMap_of_iso K (Limits.Sigma.ι E) j (fun _ ↦ Iso.refl _)
    ((coproductIsCoproduct E).coconePointUniqueUpToIso hc)
    (fun i ↦ ((coproductIsCoproduct E).comp_coconePointUniqueUpToIso_hom hc ⟨i⟩).trans
      (Category.id_comp _).symm) (bijective_cofanMap_sigmaι K hK E)

/-- If the morphisms `jᵢ : Eᵢ ⟶ S` exhibit `S` as a direct sum, then each `jᵢ` has a retraction that
is zero on the other summands. -/
lemma exists_comp_eq_id_of_isColimit_cofan (j : ∀ i, E i ⟶ S)
    (hc : IsColimit (Cofan.mk S j)) (i : I) :
    ∃ r : S ⟶ E i, j i ≫ r = 𝟙 _ ∧ ∀ k ≠ i, j k ≫ r = 0 := by
  classical
  have : HasCoproduct E := ⟨_, hc⟩
  have h (k : I) : j k ≫ ((coproductIsCoproduct E).coconePointUniqueUpToIso hc).inv =
      Limits.Sigma.ι E k :=
    (coproductIsCoproduct E).comp_coconePointUniqueUpToIso_inv hc ⟨k⟩
  exact ⟨((coproductIsCoproduct E).coconePointUniqueUpToIso hc).inv ≫ Limits.Sigma.π E i,
    by rw [reassoc_of% h i, Limits.Sigma.ι_π_eq_id],
    fun k hk ↦ by rw [reassoc_of% h k, Limits.Sigma.ι_π_of_ne E hk]⟩

/-- The `i`-th component of an element of `⨁ᵢ Hom(K, Eᵢ)` is obtained from its image in `Hom(K, S)`
by a retraction of `jᵢ` that is zero on the other summands. -/
lemma cofanMap_comp_eq [DecidableEq I] (K : D) (j : ∀ i, E i ⟶ S) {i : I} {r : S ⟶ E i}
    (h : j i ≫ r = 𝟙 _) (h' : ∀ k ≠ i, j k ≫ r = 0) (x : DirectSum I fun i ↦ (K ⟶ E i)) :
    cofanMap K j x ≫ r = x i := by
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero, zero_comp, DFinsupp.zero_apply]
  | of k y =>
    rw [cofanMap_of, Category.assoc]
    by_cases hk : k = i
    · subst hk
      rw [h, Category.comp_id, DirectSum.of_eq_same]
    · rw [h' k hk, comp_zero, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hk)]
  | add x y hx hy => rw [map_add, Preadditive.add_comp, hx, hy, DFinsupp.add_apply]

/-- If the morphisms `jᵢ : Eᵢ ⟶ S` exhibit `S` as a direct sum, then the map
`⨁ᵢ Hom(K, Eᵢ) → Hom(K, S)` is injective. -/
lemma injective_cofanMap (K : D) {I : Type*} [DecidableEq I] {E : I → D} {S : D}
    (j : ∀ i, E i ⟶ S) (hc : IsColimit (Cofan.mk S j)) :
    Function.Injective (cofanMap K j) := by
  refine fun x y hxy ↦ DFinsupp.ext fun i ↦ ?_
  obtain ⟨r, h, h'⟩ := exists_comp_eq_id_of_isColimit_cofan j hc i
  rw [← cofanMap_comp_eq K j h h', ← cofanMap_comp_eq K j h h', hxy]

/-- The map `⨁ᵢ Hom(K, Eᵢ) → ⨁ᵢ Hom(L, Eᵢ)` given by a morphism `u : L ⟶ K`. -/
private def precompMap (E : I → D) {K L : D} (u : L ⟶ K) :
    (DirectSum I fun i ↦ (K ⟶ E i)) →+ DirectSum I fun i ↦ (L ⟶ E i) :=
  DirectSum.map fun i ↦ Preadditive.leftComp (E i) u

private lemma precompMap_apply {K L : D} (u : L ⟶ K)
    (x : DirectSum I fun i ↦ (K ⟶ E i)) (i : I) : precompMap E u x i = u ≫ x i :=
  DirectSum.map_apply _ _ _

private lemma precompMap_precompMap {K L M : D} (u : L ⟶ K) (v : K ⟶ M)
    (x : DirectSum I fun i ↦ (M ⟶ E i)) :
    precompMap E u (precompMap E v x) = precompMap E (u ≫ v) x :=
  DFinsupp.ext fun i ↦ by simp only [precompMap_apply, Category.assoc]

private lemma cofanMap_precompMap [DecidableEq I] (j : ∀ i, E i ⟶ S) {K L : D} (u : L ⟶ K)
    (x : DirectSum I fun i ↦ (K ⟶ E i)) :
    cofanMap L j (precompMap E u x) = u ≫ cofanMap K j x := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of i y =>
    rw [precompMap, DirectSum.map_of, cofanMap_of, cofanMap_of]
    exact Category.assoc _ _ _
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, Preadditive.comp_add]

/-- If every morphism from `B` that is zero on `A` factors through `C`, then every element of
`⨁ᵢ Hom(B, Eᵢ)` that is zero on `A` comes from `⨁ᵢ Hom(C, Eᵢ)`. -/
private lemma exists_precompMap_eq {A B C : D} (u : A ⟶ B) (w : B ⟶ C)
    (h : ∀ {X : D} (f : B ⟶ X), u ≫ f = 0 → ∃ g : C ⟶ X, f = w ≫ g)
    (a : DirectSum I fun i ↦ (B ⟶ E i)) (ha : precompMap E u a = 0) :
    ∃ b, precompMap E w b = a :=
  exists_directSumMap_eq (fun i ↦ Preadditive.leftComp (E i) w) a fun i ↦
    (h (a i) (by rw [← precompMap_apply, ha, DFinsupp.zero_apply])).imp fun _ hy ↦ hy.symm

/-- A retract of a compact object is compact. -/
lemma isCompactObject_of_retract {X Y : D} (hX : IsCompactObject.{w} X)
    (i : Y ⟶ X) (e : X ⟶ Y) (hie : i ≫ e = 𝟙 Y) : IsCompactObject.{w} Y where
  bijective_toAddMonoid_rightComp_sigmaι E _ :=
    bijective_of_retract (α := precompMap E e) (β := precompMap E i)
      (γ := (e ≫ ·)) (δ := (i ≫ ·))
      (fun a ↦ DFinsupp.ext fun k ↦ by
        rw [precompMap_precompMap, hie, precompMap_apply, Category.id_comp])
      (fun b ↦ by simp [reassoc_of% hie])
      (cofanMap_precompMap _ e) (cofanMap_precompMap _ i) (bijective_cofanMap_sigmaι X hX E)

/-- An object isomorphic to a compact object is compact. -/
lemma isCompactObject_of_iso {K L : D} (e : K ≅ L) (hL : IsCompactObject.{w} L) :
    IsCompactObject.{w} K :=
  isCompactObject_of_retract hL e.hom e.inv e.hom_inv_id

/-- The compact objects are closed under isomorphisms. -/
lemma isClosedUnderIsomorphisms_isCompactObject :
    ObjectProperty.IsClosedUnderIsomorphisms (IsCompactObject.{w, _, _} (C := D)) :=
  ⟨fun e hX ↦ isCompactObject_of_iso e.symm hX⟩

attribute [local instance] isClosedUnderIsomorphisms_isCompactObject

/-- A direct summand of a compact object is compact. -/
private lemma isSaturated_isCompactObject :
    ObjectProperty.IsSaturated (IsCompactObject.{w, _, _} (C := D)) where
  isoClosure_of_biprod_left {X Y} _ h := by
    rw [ObjectProperty.isoClosure_eq_self] at h ⊢
    exact isCompactObject_of_retract h biprod.inl biprod.fst biprod.inl_fst
  isoClosure_of_biprod_right {X Y} _ h := by
    rw [ObjectProperty.isoClosure_eq_self] at h ⊢
    exact isCompactObject_of_retract h biprod.inr biprod.snd biprod.inr_snd

/-- The zero object is compact. -/
lemma isCompactObject_zero [HasZeroObject D] : IsCompactObject.{w} (0 : D) where
  bijective_toAddMonoid_rightComp_sigmaι _ _ :=
    ⟨fun _ _ _ ↦ DFinsupp.ext fun _ ↦ (isZero_zero D).eq_of_src _ _,
      fun _ ↦ ⟨0, (isZero_zero D).eq_of_src _ _⟩⟩

end Preadditive

/-! ### Compactness and functors -/

section Functors

variable {D : Type u} [Category.{v} D] [Preadditive D] {E : Type u₂} [Category.{v₂} E]
  [Preadditive E]

/-- Let `L ⊣ G` be an adjunction of additive functors. If the map `⨁ᵢ Hom(L(K), Aᵢ) → Hom(L(K), S)`
is bijective, then so is the map `⨁ᵢ Hom(K, G(Aᵢ)) → Hom(K, G(S))`. -/
lemma bijective_cofanMap_of_adjunction_of_bijective {L : D ⥤ E} {G : E ⥤ D} [L.Additive]
    [G.Additive] (adj : L ⊣ G) (K : D) {I : Type*} [DecidableEq I]
    {A : I → E} {S : E} (j : ∀ i, A i ⟶ S) (h : Function.Bijective (cofanMap (L.obj K) j)) :
    Function.Bijective (cofanMap K fun i ↦ G.map (j i)) := by
  have hj : (cofanMap K fun i ↦ G.map (j i)).comp
        (DirectSum.map fun i ↦ (adj.homAddEquiv K (A i)).toAddMonoidHom) =
      (adj.homAddEquiv K S).toAddMonoidHom.comp (cofanMap (L.obj K) j) := by
    refine DirectSum.addHom_ext fun i f ↦ ?_
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, DirectSum.map_of,
      AddEquiv.coe_toAddMonoidHom, cofanMap_of, Adjunction.homAddEquiv_apply]
    exact (adj.homEquiv_naturality_right f (j i)).symm
  exact (bijective_iff_of_comp_eq
    (bijective_directSumMap _ fun i ↦ (adj.homAddEquiv K (A i)).bijective)
    (adj.homAddEquiv K S).bijective (DFunLike.congr_fun hj)).2 h

/-- Let `L ⊣ G` be an adjunction of additive functors and `K` an object with `L(K)` compact. If the
morphisms `jᵢ : Aᵢ ⟶ S` exhibit `S` as a direct sum, then the map `⨁ᵢ Hom(K, G(Aᵢ)) → Hom(K, G(S))`
is bijective. -/
lemma bijective_cofanMap_of_adjunction {L : D ⥤ E} {G : E ⥤ D} [L.Additive] [G.Additive]
    (adj : L ⊣ G) (K : D) (hLK : IsCompactObject.{w} (L.obj K)) {I : Type w} [DecidableEq I]
    {A : I → E} {S : E} (j : ∀ i, A i ⟶ S) (hc : IsColimit (Cofan.mk S j)) :
    Function.Bijective (cofanMap K fun i ↦ G.map (j i)) :=
  bijective_cofanMap_of_adjunction_of_bijective adj K j (bijective_cofanMap (L.obj K) hLK j hc)

/-- Let `F` be a fully faithful additive functor that preserves direct sums. If `F(K)` is compact,
then `K` is compact. -/
lemma isCompactObject_of_fullyFaithful (F : D ⥤ E) [F.Full] [F.Faithful] [F.Additive]
    [∀ I : Type w, PreservesColimitsOfShape (Discrete I) F] (K : D)
    (hFK : IsCompactObject.{w} (F.obj K)) : IsCompactObject.{w} K where
  bijective_toAddMonoid_rightComp_sigmaι {I} _ A _ := by
    have hF (X : D) : Function.Bijective (F.mapAddHom (X := K) (Y := X)) :=
      ⟨F.map_injective, F.map_surjective⟩
    have h : (cofanMap (F.obj K) fun i ↦ F.map (Limits.Sigma.ι A i)).comp
          (DirectSum.map fun i ↦ F.mapAddHom (X := K) (Y := A i)) =
        F.mapAddHom.comp (cofanMap K (Limits.Sigma.ι A)) := by
      refine DirectSum.addHom_ext fun i f ↦ ?_
      simp only [AddMonoidHom.coe_comp, Function.comp_apply, DirectSum.map_of, cofanMap_of,
        Functor.coe_mapAddHom, Functor.map_comp]
    exact (bijective_iff_of_comp_eq (bijective_directSumMap _ fun i ↦ hF (A i)) (hF (∐ A))
      (DFunLike.congr_fun h)).1 (bijective_cofanMap (F.obj K) hFK _
        ((isColimitMapCoconeCofanMkEquiv F A (Limits.Sigma.ι A))
          (isColimitOfPreserves F (coproductIsCoproduct A))))

/-- An additive equivalence of categories preserves and reflects compact objects. -/
lemma isCompactObject_iff_isCompactObject_obj (F : D ⥤ E) [F.IsEquivalence] [F.Additive] (K : D) :
    IsCompactObject.{w} K ↔ IsCompactObject.{w} (F.obj K) := by
  have : F.asEquivalence.functor.Additive := ‹F.Additive›
  have : F.asEquivalence.inverse.Additive :=
    F.asEquivalence.toAdjunction.right_adjoint_additive
  refine ⟨fun h ↦ ?_, fun h ↦ isCompactObject_of_fullyFaithful F K h⟩
  exact isCompactObject_of_fullyFaithful F.asEquivalence.inverse _
    (isCompactObject_of_iso (F.asEquivalence.unitIso.app K).symm h)

/-- A shift of a compact object is compact. -/
lemma isCompactObject_shift [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] {K : D}
    (hK : IsCompactObject.{w} K) (n : ℤ) : IsCompactObject.{w} (K⟦n⟧) :=
  (isCompactObject_iff_isCompactObject_obj (shiftFunctor D n) K).1 hK

end Functors

/-! ### Compactness in triangulated categories -/

section Pretriangulated

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- For a distinguished triangle `X ⟶ Y ⟶ Z ⟶ X⟦1⟧`, a morphism from `X⟦1⟧` that is zero on `Z`
factors through `X⟦1⟧ ⟶ Y⟦1⟧`. -/
private lemma triangle_yoneda_exact₁ (T : Triangle D) (hT : T ∈ distTriang D) {X : D}
    (f : T.obj₁⟦(1 : ℤ)⟧ ⟶ X) (hf : T.mor₃ ≫ f = 0) :
    ∃ g : T.obj₂⟦(1 : ℤ)⟧ ⟶ X, f = T.mor₁⟦(1 : ℤ)⟧' ≫ g := by
  have hrot : Triangle.mk T.mor₂ T.mor₃ (-T.mor₁⟦(1 : ℤ)⟧') ∈ distTriang D :=
    rot_of_distTriang T hT
  obtain ⟨g, hg⟩ := Pretriangulated.Triangle.yoneda_exact₃ _ hrot f hf
  exact ⟨-g, by simpa using hg⟩

section Cone

variable (T : Triangle D) (hT : T ∈ distTriang D) {I : Type*} {E : I → D} {S : D}

variable [DecidableEq I] (j : ∀ i, E i ⟶ S)

include hT in
private lemma injective_cofanMap_obj₃ (h₂ : Function.Injective (cofanMap T.obj₂ j))
    (h₁' : Function.Injective (cofanMap (T.obj₁⟦(1 : ℤ)⟧) j))
    (h₂' : Function.Surjective (cofanMap (T.obj₂⟦(1 : ℤ)⟧) j)) :
    Function.Injective (cofanMap T.obj₃ j) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨b, rfl⟩ := exists_precompMap_eq T.mor₂ T.mor₃ (Triangle.yoneda_exact₃ T hT) a
    (h₂ (by rw [map_zero, cofanMap_precompMap, ha, comp_zero]))
  obtain ⟨s, hs⟩ := triangle_yoneda_exact₁ T hT (cofanMap _ j b)
    (by rw [← cofanMap_precompMap, ha])
  obtain ⟨c, rfl⟩ := h₂' s
  obtain rfl : b = precompMap E (T.mor₁⟦(1 : ℤ)⟧') c := h₁' (by rw [cofanMap_precompMap, hs])
  rw [precompMap_precompMap, comp_distTriang_mor_zero₃₁ T hT]
  exact DFinsupp.ext fun i ↦ by rw [precompMap_apply, zero_comp, DFinsupp.zero_apply]

include hT in
private lemma surjective_cofanMap_obj₃ (h₁ : Function.Injective (cofanMap T.obj₁ j))
    (h₂ : Function.Surjective (cofanMap T.obj₂ j))
    (h₁' : Function.Surjective (cofanMap (T.obj₁⟦(1 : ℤ)⟧) j)) :
    Function.Surjective (cofanMap T.obj₃ j) := by
  intro t
  obtain ⟨v, hv⟩ := h₂ (T.mor₂ ≫ t)
  obtain ⟨y, rfl⟩ := exists_precompMap_eq T.mor₁ T.mor₂ (Triangle.yoneda_exact₂ T hT) v
    (h₁ (by rw [map_zero, cofanMap_precompMap, hv, comp_distTriang_mor_zero₁₂_assoc T hT,
      zero_comp]))
  obtain ⟨r, hr⟩ := Triangle.yoneda_exact₃ T hT (t - cofanMap T.obj₃ j y)
    (by rw [Preadditive.comp_sub, ← cofanMap_precompMap, hv, sub_self])
  obtain ⟨c, rfl⟩ := h₁' r
  exact ⟨y + precompMap E T.mor₃ c,
    by rw [map_add, cofanMap_precompMap, ← hr, add_sub_cancel]⟩

/-- Let `X ⟶ Y ⟶ Z ⟶ X⟦1⟧` be a distinguished triangle and `jᵢ : Eᵢ ⟶ S` a family of morphisms. If
the map `⨁ᵢ Hom(K, Eᵢ) → Hom(K, S)` is bijective for `K = X`, `Y`, `X⟦1⟧` and `Y⟦1⟧`, then it is
bijective for `K = Z`. -/
lemma bijective_cofanMap_obj₃ (T : Triangle D) (hT : T ∈ distTriang D) {I : Type*}
    [DecidableEq I] {E : I → D} {S : D} (j : ∀ i, E i ⟶ S)
    (h₁ : Function.Bijective (cofanMap T.obj₁ j)) (h₂ : Function.Bijective (cofanMap T.obj₂ j))
    (h₁' : Function.Bijective (cofanMap (T.obj₁⟦(1 : ℤ)⟧) j))
    (h₂' : Function.Bijective (cofanMap (T.obj₂⟦(1 : ℤ)⟧) j)) :
    Function.Bijective (cofanMap T.obj₃ j) :=
  ⟨injective_cofanMap_obj₃ T hT j h₂.1 h₁'.1 h₂'.2, surjective_cofanMap_obj₃ T hT j h₁.1 h₂.2 h₁'.2⟩

end Cone

/-- If the first two objects of a distinguished triangle are compact, then so is the third. -/
lemma isCompactObject_obj₃ (T : Triangle D) (hT : T ∈ distTriang D)
    (h₁ : IsCompactObject.{w} T.obj₁) (h₂ : IsCompactObject.{w} T.obj₂) :
    IsCompactObject.{w} T.obj₃ where
  bijective_toAddMonoid_rightComp_sigmaι E _ :=
    bijective_cofanMap_obj₃ T hT (Limits.Sigma.ι E) (bijective_cofanMap_sigmaι _ h₁ E)
      (bijective_cofanMap_sigmaι _ h₂ E)
      (bijective_cofanMap_sigmaι _ (isCompactObject_shift h₁ 1) E)
      (bijective_cofanMap_sigmaι _ (isCompactObject_shift h₂ 1) E)

/-- The direct sum of two compact objects is compact. -/
lemma isCompactObject_biprod {X Y : D} [HasBinaryBiproduct X Y] (hX : IsCompactObject.{w} X)
    (hY : IsCompactObject.{w} Y) : IsCompactObject.{w} (X ⊞ Y) :=
  isCompactObject_obj₃ _ (inv_rot_of_distTriang _ (binaryBiproductTriangle_distinguished X Y))
    (isCompactObject_shift hY (-1)) hX

/-- A strictly full triangulated subcategory is closed under finite direct sums. -/
lemma ObjectProperty.prop_coproduct_of_isTriangulated (P : ObjectProperty D)
    [P.IsClosedUnderIsomorphisms] [P.IsTriangulated] {J : Type*} [Finite J] {f : J → D}
    [HasCoproduct f] (h : ∀ j, P (f j)) : P (∐ f) :=
  have : P.IsClosedUnderFiniteCoproducts :=
    ⟨fun _ _ ↦ P.isClosedUnderColimitsOfShape_of_preservesColimitsOfShape_ι _⟩
  P.prop_coproduct h

attribute [local instance] isClosedUnderIsomorphisms_isCompactObject

/-- The compact objects form a triangulated subcategory. -/
lemma isTriangulated_isCompactObject :
    ObjectProperty.IsTriangulated (IsCompactObject.{w, _, _} (C := D)) :=
  have : ObjectProperty.IsStableUnderShift (IsCompactObject.{w, _, _} (C := D)) ℤ :=
    ⟨fun n ↦ ⟨fun _ hX ↦ isCompactObject_shift hX n⟩⟩
  have : ObjectProperty.ContainsZero (IsCompactObject.{w, _, _} (C := D)) :=
    ⟨⟨0, isZero_zero D, isCompactObject_zero⟩⟩
  have : ObjectProperty.IsTriangulatedClosed₃ (IsCompactObject.{w, _, _} (C := D)) :=
    .mk' isCompactObject_obj₃
  have := ObjectProperty.IsTriangulatedClosed₂.of_isTriangulatedClosed₃
    (P := IsCompactObject.{w, _, _} (C := D))
  { }

/-- A finite direct sum of compact objects is compact. -/
lemma isCompactObject_sigma {J : Type*} [Finite J] (Z : J → D) [HasCoproduct Z]
    (hZ : ∀ j, IsCompactObject.{w} (Z j)) : IsCompactObject.{w} (∐ Z) :=
  have := isTriangulated_isCompactObject.{w} (D := D)
  ObjectProperty.prop_coproduct_of_isTriangulated (IsCompactObject.{w, _, _} (C := D)) hZ

/-- Idempotents split in the category of compact objects of a triangulated category with direct
sums. -/
private lemma isIdempotentComplete_fullSubcategory [HasCoproducts.{w} D] :
    IsIdempotentComplete
      (ObjectProperty.FullSubcategory (IsCompactObject.{w, _, _} (C := D))) := by
  have : IsIdempotentComplete D :=
    (isIdempotentComplete_of_hasCountableProducts_or_coproducts D).2
  constructor
  intro X p hp
  obtain ⟨Y, i, e, hie, hei⟩ := IsIdempotentComplete.idempotents_split X.obj p.hom
    (by rw [← ObjectProperty.FullSubcategory.comp_hom, hp])
  exact ⟨⟨Y, isCompactObject_of_retract X.property i e hie⟩,
    ObjectProperty.homMk i, ObjectProperty.homMk e, by ext; simpa using hie,
    by ext; simpa using hei⟩

/-- Let `D` be a pre-triangulated category with direct sums. The compact objects of `D` form a
strictly full, pre-triangulated and saturated subcategory, in which idempotents split. -/
@[stacks 09QH]
public theorem
    isClosedUnderIsomorphisms_isTriangulated_isSaturated_and_isIdempotentComplete_isCompactObject
    [HasCoproducts.{w} D] :
    ObjectProperty.IsClosedUnderIsomorphisms (IsCompactObject.{w, _, _} (C := D)) ∧
      ObjectProperty.IsTriangulated (IsCompactObject.{w, _, _} (C := D)) ∧
      ObjectProperty.IsSaturated (IsCompactObject.{w, _, _} (C := D)) ∧
      IsIdempotentComplete
        (ObjectProperty.FullSubcategory (IsCompactObject.{w, _, _} (C := D))) :=
  ⟨isClosedUnderIsomorphisms_isCompactObject, isTriangulated_isCompactObject,
    isSaturated_isCompactObject, isIdempotentComplete_fullSubcategory⟩

/-- For a distinguished triangle `X ⟶ Y ⟶ Z ⟶ X⟦1⟧` the sequence `Hom(K, X) → Hom(K, Y) → Hom(K, Z)`
is exact. -/
private lemma exact_rightComp (K : D) (T : Triangle D) (hT : T ∈ distTriang D) :
    Function.Exact (Preadditive.rightComp K T.mor₁) (Preadditive.rightComp K T.mor₂) := by
  refine fun f ↦ ⟨fun hf ↦ (T.coyoneda_exact₂ hT f hf).imp fun _ hg ↦ hg.symm, ?_⟩
  rintro ⟨g, rfl⟩
  exact (Category.assoc _ _ _).trans
    ((congrArg (g ≫ ·) (comp_distTriang_mor_zero₁₂ T hT)).trans comp_zero)

/-- Let `φᵢ : Tᵢ ⟶ U` be morphisms of distinguished triangles. If the map `⨁ᵢ Hom(K, -) → Hom(K, -)`
is surjective for the second objects and for the first objects of the inversely rotated triangles,
and injective for the third objects, then it is surjective for the first objects. -/
lemma surjective_cofanMap_of_triangleHom (K : D) {I : Type*} [DecidableEq I]
    (T : I → Triangle D) (U : Triangle D) (φ : ∀ i, T i ⟶ U)
    (hT : ∀ i, T i ∈ distTriang D) (hU : U ∈ distTriang D)
    (h₂ : Function.Surjective (cofanMap K fun i ↦ (φ i).hom₂))
    (h₃ : Function.Injective (cofanMap K fun i ↦ (φ i).hom₃))
    (h₀ : Function.Surjective (cofanMap K fun i ↦ ((invRotate D).map (φ i)).hom₁)) :
    Function.Surjective (cofanMap K fun i ↦ (φ i).hom₁) := by
  intro f
  obtain ⟨b, hb⟩ := h₂ (f ≫ U.mor₁)
  have hb' : DirectSum.map (fun i ↦ Preadditive.rightComp K (T i).mor₂) b = 0 := h₃ <| by
    rw [map_zero, cofanMap_naturality K _ _ _ _ (fun i ↦ (φ i).comm₂.symm), hb,
      Category.assoc, comp_distTriang_mor_zero₁₂ U hU, comp_zero]
  obtain ⟨a, rfl⟩ := (exact_directSumMap _ _ (fun i ↦ exact_rightComp K (T i) (hT i)) b).1 hb'
  rw [cofanMap_naturality K _ _ _ _ (fun i ↦ (φ i).comm₁.symm)] at hb
  obtain ⟨c, hc⟩ := U.invRotate.coyoneda_exact₂ (inv_rot_of_distTriang _ hU)
    (f - cofanMap K (fun i ↦ (φ i).hom₁) a)
    ((Preadditive.sub_comp _ _ _).trans (sub_eq_zero.2 hb.symm))
  obtain ⟨z, rfl⟩ := h₀ c
  let z' : DirectSum I fun i ↦ (K ⟶ (T i).obj₁) :=
    DirectSum.map (fun i ↦ Preadditive.rightComp K ((invRotate D).obj (T i)).mor₁) z
  have hz : cofanMap K (fun i ↦ (φ i).hom₁) z' = f - cofanMap K (fun i ↦ (φ i).hom₁) a :=
    (cofanMap_naturality K _ _ _ _ (fun i ↦ ((invRotate D).map (φ i)).comm₁.symm) z).trans hc.symm
  exact ⟨a + z', by rw [map_add, hz, add_sub_cancel]⟩

end Pretriangulated

end CategoryTheory
