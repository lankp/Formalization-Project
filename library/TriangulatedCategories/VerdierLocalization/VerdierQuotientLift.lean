/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Tactic.Ring
public import Preliminaries.DerivedCategories.Quotient
public import Preliminaries.Tags.Attribute

/-!
# Morphisms and functors on a Verdier quotient

Let `A` be a triangulated subcategory of a triangulated category `C`, with quotient functor
`q : C ⥤ C/A`.  A morphism is zero in the quotient if and only if it factors through an object of
`A`.  An exact functor on `C` which sends the objects of `A` to zero factors uniquely through `q`,
and the factorization is exact.  The natural transformations between functors on `C/A` are those
between their composites with `q`.

A Verdier quotient of `C` by `A` is any functor which is a localization at `A.trW`, the morphisms
whose cone lies in `A`.  That an object is zero in the quotient by a thick subcategory if and only
if it lies in it is `CategoryTheory.ObjectProperty.isZero_trW_Q_obj_iff`.

## Main definitions

* `CategoryTheory.Functor.liftVerdierQuotient`: the functor on the quotient given by an exact
  functor which sends `A` to zero.
* `CategoryTheory.Functor.liftVerdierQuotientIso`: its composite with `q` is the given functor.

## Main results

* `CategoryTheory.ObjectProperty.map_eq_zero_iff_exists_fac`: the morphisms which become zero.
* `CategoryTheory.Functor.isTriangulated_liftVerdierQuotient`: the functor on the quotient is exact.
* `CategoryTheory.Functor.existsUnique_iso_liftVerdierQuotient`: it is unique.
* `CategoryTheory.Functor.existsUnique_trW_Q_comp_eq`: the same as an equality of functors.
* `CategoryTheory.ObjectProperty.bijective_whiskerLeft`: the natural transformations.

## References

* [Lan26m] P. Lank, Lemma 2.1.
* [Stacks] The Stacks Project, Tags 04VJ, 05RI and 05RJ.

## Tags

triangulated category, Verdier quotient, localization
-/

@[expose] public noncomputable section

namespace CategoryTheory

open Limits Pretriangulated ZeroObject

variable {C D C' E : Type*} [Category* C] [Category* D] [Category* C'] [Category* E]
  [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ] [Preadditive C] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]

namespace ObjectProperty

variable (A : ObjectProperty C)

/-- The quotient functor sends the objects of `A` to zero. -/
theorem isZero_obj_of_isLocalization_trW (q : C ⥤ E) [HasZeroMorphisms E]
    [q.PreservesZeroMorphisms] [q.IsLocalization A.trW] {K : C} (hK : A K) : IsZero (q.obj K) := by
  have : IsIso (q.map (0 : 0 ⟶ K)) := Localization.inverts q A.trW _
    ⟨K, 𝟙 K, 0, contractible_distinguished₁ K, hK⟩
  exact (q.map_isZero (isZero_zero C)).of_iso (asIso (q.map (0 : 0 ⟶ K))).symm

/-- **Lemma 2.1** (`lem:preliminaries-verdier`), (1): a morphism is zero in the Verdier quotient by
a triangulated subcategory `A` if and only if it factors through an object of `A`.

Source statement: "Let $\mathcal{D}$ be a triangulated category, $\mathcal{K} \subseteq \mathcal{D}$
a triangulated subcategory, and $Q\colon \mathcal{D} \to \mathcal{D}/\mathcal{K}$ the quotient
functor. Then [...] A morphism $\varphi$ of $\mathcal{D}$ satisfies $Q(\varphi) = 0$ if, and only
if, $\varphi$ factors through an object of $\mathcal{K}$." -/
@[paper Lan26m "lem:preliminaries-verdier-morphism"]
theorem map_eq_zero_iff_exists_fac [IsTriangulated C] [A.IsTriangulated] (q : C ⥤ E)
    [HasZeroMorphisms E] [q.PreservesZeroMorphisms] [q.IsLocalization A.trW] {X Y : C}
    (f : X ⟶ Y) :
    q.map f = 0 ↔ ∃ (K : C) (_ : A K) (a : X ⟶ K) (b : K ⟶ Y), a ≫ b = f := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rw [← q.map_zero, MorphismProperty.map_eq_iff_precomp q A.trW] at h
    obtain ⟨X', t, ⟨K, a, _, hT, hK⟩, ht⟩ := h
    obtain ⟨b, hb⟩ := Triangle.yoneda_exact₂ _ hT f (ht.trans comp_zero)
    exact ⟨K, hK, a, b, hb.symm⟩
  · rintro ⟨K, hK, a, b, rfl⟩
    rw [q.map_comp, (A.isZero_obj_of_isLocalization_trW q hK).eq_of_tgt (q.map a) 0, zero_comp]

/-- **Lemma 2.1** (`lem:preliminaries-verdier`), (4): for functors `F` and `G` on the Verdier
quotient, the natural transformations `F ⟶ G` are those between the composites with the quotient
functor (Mathlib's `Localization.full_whiskeringLeft` and `Localization.faithful_whiskeringLeft`).

Source statement: "Let $F$ and $G$ be functors from $\mathcal{D}/\mathcal{K}$ to a category
$\mathcal{C}$. Then every natural transformation $F \circ Q \to G \circ Q$ is a natural
transformation $F \to G$." -/
@[paper Lan26m "lem:preliminaries-verdier-natural"]
theorem bijective_whiskerLeft (q : C ⥤ C') [q.IsLocalization A.trW] (F G : C' ⥤ E) :
    Function.Bijective (fun τ : F ⟶ G ↦ Functor.whiskerLeft q τ) := by
  have := Localization.full_whiskeringLeft q A.trW E
  have := Localization.faithful_whiskeringLeft q A.trW E
  exact ⟨((Functor.whiskeringLeft C C' E).obj q).map_injective,
    ((Functor.whiskeringLeft C C' E).obj q).map_surjective⟩

end ObjectProperty

namespace Functor

variable {A : ObjectProperty C} (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
  (hF : A ≤ F.kernel) (q : C ⥤ C') [q.IsLocalization A.trW]

include hF in
/-- An exact functor which sends the objects of `A` to zero inverts the morphisms with cone in
`A`. -/
theorem isInvertedBy_trW_of_le_kernel : A.trW.IsInvertedBy F := by
  rintro X Y f ⟨Z, g, h, hT, hZ⟩
  exact (Triangle.isZero₃_iff_isIso₁ _ (F.map_distinguished _ hT)).1 (hF Z hZ)

/-- The functor `C/A ⥤ D` given by an exact functor `F : C ⥤ D` which sends the objects of `A` to
zero (Stacks, Tag 05RJ). -/
def liftVerdierQuotient : C' ⥤ D :=
  Localization.lift F (F.isInvertedBy_trW_of_le_kernel hF) q

instance : Localization.Lifting q A.trW F (F.liftVerdierQuotient hF q) :=
  Localization.liftingLift _ _ _

/-- The composite of the quotient functor and the functor given by `F` on the quotient is `F`. -/
def liftVerdierQuotientIso : q ⋙ F.liftVerdierQuotient hF q ≅ F :=
  Localization.Lifting.iso q A.trW F (F.liftVerdierQuotient hF q)

/-- **Lemma 2.1** (`lem:preliminaries-verdier`), the uniqueness in (3): a functor on the Verdier
quotient whose composite with the quotient functor is `F` is the functor given by `F`, by a unique
isomorphism compatible with the two composites.

Source statement: "Let $\Psi\colon \mathcal{D} \to \mathcal{C}$ be an exact functor of triangulated
categories with $\Psi(K) \cong 0$ for all $K \in \mathcal{K}$. Then $\Psi$ factors uniquely as
$\Psi = \Psi^\prime \circ Q$ with $\Psi^\prime\colon \mathcal{D}/\mathcal{K} \to \mathcal{C}$
exact." -/
@[paper Lan26m "lem:preliminaries-verdier-universal" "(uniqueness)"]
theorem existsUnique_iso_liftVerdierQuotient (G : C' ⥤ D) (α : q ⋙ G ≅ F) :
    ∃! e : G ≅ F.liftVerdierQuotient hF q,
      whiskerLeft q e.hom ≫ (F.liftVerdierQuotientIso hF q).hom = α.hom := by
  have := Localization.full_whiskeringLeft q A.trW D
  have := Localization.faithful_whiskeringLeft q A.trW D
  let W := (whiskeringLeft C C' D).obj q
  have h : W.map (W.preimageIso (α ≪≫ (F.liftVerdierQuotientIso hF q).symm)).hom =
      α.hom ≫ (F.liftVerdierQuotientIso hF q).inv := by simp
  refine ⟨W.preimageIso (α ≪≫ (F.liftVerdierQuotientIso hF q).symm), ?_, fun e he ↦ ?_⟩
  · exact (Iso.eq_comp_inv _).1 h
  · exact Iso.ext (W.map_injective (((Iso.eq_comp_inv _).2 he).trans h.symm))

include hF in
/-- **Lemma 2.1** (`lem:preliminaries-verdier`), the equality in (3): for the quotient functor
`A.trW.Q` itself, there is exactly one functor on `C/A` whose composite with it equals `F`
(Mathlib's `Localization.Construction.fac` and `Localization.Construction.uniq`).  It is isomorphic
to `CategoryTheory.Functor.liftVerdierQuotient`, by
`CategoryTheory.Functor.existsUnique_iso_liftVerdierQuotient`.

Source statement: "Then $\Psi$ factors uniquely as $\Psi = \Psi^\prime \circ Q$". -/
@[paper Lan26m "lem:preliminaries-verdier-universal" "(equality)"]
theorem existsUnique_trW_Q_comp_eq : ∃! G : A.trW.Localization ⥤ D, A.trW.Q ⋙ G = F :=
  ⟨Localization.Construction.lift F (F.isInvertedBy_trW_of_le_kernel hF),
    Localization.Construction.fac F _, fun _ hG ↦ Localization.Construction.uniq _ _
      (hG.trans (Localization.Construction.fac F _).symm)⟩

section Triangulated

variable [HasShift C' ℤ] [q.CommShift ℤ] [A.IsTriangulated]

/-- The functor on the quotient commutes with the shifts. -/
instance instCommShiftLiftVerdierQuotient : (F.liftVerdierQuotient hF q).CommShift ℤ :=
  commShiftOfLocalization q A.trW ℤ F _

instance commShift_liftVerdierQuotientIso_hom :
    NatTrans.CommShift (F.liftVerdierQuotientIso hF q).hom ℤ :=
  NatTrans.commShift_iso_hom_of_localization q A.trW ℤ F _

variable [HasZeroObject C'] [Preadditive C'] [∀ n : ℤ, (shiftFunctor C' n).Additive]
  [Pretriangulated C'] [CategoryTheory.IsTriangulated C] [q.IsTriangulated]

/-- **Lemma 2.1** (`lem:preliminaries-verdier`), (3): the functor on the Verdier quotient given by
an exact functor `F` which sends the objects of `A` to zero is exact (Stacks, Tag 05RJ).  Its
composite with the quotient functor is `F`, by `CategoryTheory.Functor.liftVerdierQuotientIso`.

Source statement: "Let $\Psi\colon \mathcal{D} \to \mathcal{C}$ be an exact functor of triangulated
categories with $\Psi(K) \cong 0$ for all $K \in \mathcal{K}$. Then $\Psi$ factors uniquely as
$\Psi = \Psi^\prime \circ Q$ with $\Psi^\prime\colon \mathcal{D}/\mathcal{K} \to \mathcal{C}$
exact." -/
@[paper Lan26m "lem:preliminaries-verdier-universal" "(existence)"]
instance isTriangulated_liftVerdierQuotient : (F.liftVerdierQuotient hF q).IsTriangulated :=
  have := Localization.essSurj_mapArrow q A.trW
  isTriangulated_of_precomp_iso (F.liftVerdierQuotientIso hF q)

end Triangulated

end Functor

end CategoryTheory
