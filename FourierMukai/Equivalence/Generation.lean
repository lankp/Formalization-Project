/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.Statements.Notions
import FourierMukai.CategoricalPreliminaries.StacksBridges
import FourierMukai.CategoricalPreliminaries.CompactAdjunction
import FourierMukai.CategoricalPreliminaries.CompactObjects
import StacksFrontier.Homology.Devissage.CompactGeneratedNatTransLocallySmall

/-!
# GL26 Lemma 10.9, categorical core: testing full faithfulness on compacts and on a generator

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §10
(`sec:fully_faithful_and_equivalences`).  The proof of **Lemma 10.9** (`lem:equivalences_induced`)
is categorical once the integral transform `Φ_K`, its right adjoint `Φ_{K'}` (Proposition 9.3)
and the subcategories `Perf ⊆ D^b_coh` are given.  This file proves that categorical part for
an adjunction `F ⊣ R` of pretriangulated categories with a compact generator, compactness being
against `Type w`-indexed direct sums (`IsCompactAb.{w}`, Stacks 07LS; for `D_qc` of an
algebraic space, `w = u` while the Hom universe is `u + 1`).

## What is proved

* `isIso_of_bijective_postcomp`: a morphism `f` such that postcomposition with `f` is bijective on
  morphisms out of every compact object is an isomorphism (Stacks 09SJ).
* `isIso_unit_app_of_fullyFaithfulOn`: if `F` restricts to a fully faithful functor on compact
  objects, the unit of `F ⊣ R` is invertible at every compact object.
* `isIso_unit_of_generator`, `isIso_counit_of_generator`: the unit (counit) is invertible as soon
  as it is invertible at a compact generator `G` (AxiomMath's dévissage
  `isIso_app_of_isCompactlyGenerated_of_forall_shift_of_locallySmall`, Stacks 09SN, for
  `LocallySmall` categories; the shifts of `G` are handled by the compatibility of the unit with
  the shift).
* `isEquivalence_iff_isEquivalenceOn_compactObjectProperty`: **Lemma 2.5** for coproducts indexed by
  `Type w`.
* `fullyFaithful_tfae` and `isEquivalence_tfae`: **the categorical form of Lemma 10.9**.  Let
  `F` preserve compact objects, let `Q ⊇ (compacts)` and `Q' ⊇ (compacts)` with `F(Q) ⊆ Q'`
  (and `R(Q') ⊆ Q` for equivalences).  Then the following are equivalent: `F` is fully faithful
  (an equivalence); `F` restricts to a fully faithful functor (an equivalence) `Q → Q'`; `F`
  restricts to a fully faithful functor (an equivalence) on compact objects.
* `fullyFaithful_iff_and_isEquivalence_iff_generator`: `F` is fully faithful iff the unit is
  invertible at `G₁`, and an equivalence iff moreover the counit is at `G₂`: GL26's "in
  particular" clause.

## Proof

"Fully faithful on `Perf` ⇒ fully faithful" uses the right adjoint: for `P, A` compact, `Hom(A, P) →
Hom(A, RFP)` is `Hom(A, P) → Hom(FA, FP)` followed by adjunction, so the unit at `P` is invertible
by the criterion above.  The right adjoint preserves coproducts because `F` preserves compact
objects (Neeman 1996, Theorem 5.1: `Adjunction.preservesColimitsOfShape_iff`), so the iso-locus of
the unit is all of the category (dévissage).  For equivalences, "on `D_qc`" and "on `Perf`" agree by
Lemma 2.5; from "on `D^b_coh`" one has full faithfulness, and the counit is invertible on `D^b_coh`,
hence on `Perf`, hence everywhere.  It is applied to Lemma 10.9 in
`FourierMukai/Equivalence/Induced.lean`.

## Implementation notes

The categories are pretriangulated and `LocallySmall.{w}`, with coproducts indexed by `Type w` and a
compact generator in the sense of [GL26, §2.1] (`IsZeroDetecting`: the shifts of `G` detect zero
objects); `F` is triangulated.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
  FourierMukai.WeakApproximability

namespace FourierMukai.Equivalence

open FourierMukai.CategoricalPreliminaries

universe w v₁ v₂ u₁ u₂

/-! ### Restriction to full subcategories through bijectivity on morphisms -/

section Restriction

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- If `F` restricts to a fully faithful functor `P → Q`, then `F` is bijective on morphisms
between objects of `P`. -/
theorem _root_.FourierMukai.CategoricalPreliminaries.FullyFaithfulOn.map_bijective
    {P : ObjectProperty C} {Q : ObjectProperty D} {F : C ⥤ D}
    (hF : FullyFaithfulOn P Q F) {X Y : C} (hX : P X) (hY : P Y) :
    Function.Bijective (F.map : (X ⟶ Y) → (F.obj X ⟶ F.obj Y)) := by
  obtain ⟨h, hfull, hfaith⟩ := hF
  let Φ := Q.lift (P.ι ⋙ F) fun X => h X.obj X.property
  refine ⟨fun a b hab => ?_, fun φ => ?_⟩
  · have : Φ.map (ObjectProperty.homMk a : (⟨X, hX⟩ : P.FullSubcategory) ⟶ ⟨Y, hY⟩) =
        Φ.map (ObjectProperty.homMk b) := by
      ext
      exact hab
    exact congrArg (fun g => g.hom) (Φ.map_injective this)
  · refine ⟨(Φ.preimage (ObjectProperty.homMk φ : Φ.obj ⟨X, hX⟩ ⟶ Φ.obj ⟨Y, hY⟩)).hom, ?_⟩
    exact congrArg (fun g => g.hom) (Φ.map_preimage (ObjectProperty.homMk φ :
      Φ.obj ⟨X, hX⟩ ⟶ Φ.obj ⟨Y, hY⟩))

/-- Conversely, if `F` maps `P` into `Q` and is bijective on morphisms between objects of `P`,
it restricts to a fully faithful functor `P → Q`. -/
theorem fullyFaithfulOn_of_bijective {P : ObjectProperty C} {Q : ObjectProperty D} {F : C ⥤ D}
    (h : ∀ X, P X → Q (F.obj X))
    (hb : ∀ X Y, P X → P Y → Function.Bijective (F.map : (X ⟶ Y) → (F.obj X ⟶ F.obj Y))) :
    FullyFaithfulOn P Q F := by
  refine ⟨h, ⟨fun {X Y} φ => ?_⟩, ⟨fun {X Y} a b hab => ?_⟩⟩
  · obtain ⟨a, ha⟩ := (hb X.obj Y.obj X.property Y.property).2 φ.hom
    exact ⟨ObjectProperty.homMk a, by ext; exact ha⟩
  · ext
    exact (hb X.obj Y.obj X.property Y.property).1 (congrArg (fun g => g.hom) hab)

/-- A fully faithful functor mapping `P` into `Q` restricts to a fully faithful functor
`P → Q`. -/
theorem fullyFaithfulOn_of_full_faithful {P : ObjectProperty C} {Q : ObjectProperty D}
    {F : C ⥤ D} [F.Full] [F.Faithful] (h : ∀ X, P X → Q (F.obj X)) : FullyFaithfulOn P Q F :=
  fullyFaithfulOn_of_bijective h fun X Y _ _ =>
    (Functor.FullyFaithful.ofFullyFaithful F).map_bijective X Y

/-- If `F` restricts to a fully faithful functor `P → Q`, `P' ≤ P` and `F` maps `P'` into
`Q'`, then `F` restricts to a fully faithful functor `P' → Q'`. -/
theorem _root_.FourierMukai.CategoricalPreliminaries.FullyFaithfulOn.mono {P P' : ObjectProperty C}
    {Q Q' : ObjectProperty D} {F : C ⥤ D}
    (hF : FullyFaithfulOn P Q F) (hP : P' ≤ P) (h : ∀ X, P' X → Q' (F.obj X)) :
    FullyFaithfulOn P' Q' F :=
  fullyFaithfulOn_of_bijective h fun _ _ hX hY =>
    FullyFaithfulOn.map_bijective hF (hP _ hX) (hP _ hY)

/-- If `F` induces an equivalence `P → Q`, every object of `Q` is isomorphic to `F A` for some
`A` in `P`. -/
theorem _root_.FourierMukai.CategoricalPreliminaries.IsEquivalenceOn.exists_iso
    {P : ObjectProperty C} {Q : ObjectProperty D} {F : C ⥤ D}
    (hF : IsEquivalenceOn P Q F) {Y : D} (hY : Q Y) : ∃ X, P X ∧ Nonempty (Y ≅ F.obj X) := by
  obtain ⟨h, _⟩ := hF
  let Φ := Q.lift (P.ι ⋙ F) fun X => h X.obj X.property
  refine ⟨(Φ.objPreimage ⟨Y, hY⟩).obj, (Φ.objPreimage ⟨Y, hY⟩).property,
    ⟨(Q.ι.mapIso (Φ.objObjPreimageIso ⟨Y, hY⟩)).symm⟩⟩

/-- `F` induces an equivalence `P → Q` as soon as it restricts to a fully faithful functor
`P → Q` whose image meets every isomorphism class of `Q`. -/
theorem isEquivalenceOn_of_fullyFaithfulOn {P : ObjectProperty C} {Q : ObjectProperty D}
    {F : C ⥤ D} (hF : FullyFaithfulOn P Q F)
    (hes : ∀ Y, Q Y → ∃ X, P X ∧ Nonempty (Y ≅ F.obj X)) : IsEquivalenceOn P Q F := by
  obtain ⟨h, hfull, hfaith⟩ := hF
  refine ⟨h, { full := hfull, faithful := hfaith, essSurj := ⟨fun Y => ?_⟩ }⟩
  obtain ⟨X, hX, ⟨e⟩⟩ := hes Y.obj Y.property
  exact ⟨⟨X, hX⟩, ⟨Q.isoMk e.symm⟩⟩

/-- `F` restricts to a fully faithful functor `P → Q` iff it maps `P` into `Q` and is bijective on
morphisms between objects of `P`. -/
theorem fullyFaithfulOn_iff {P : ObjectProperty C} {Q : ObjectProperty D} {F : C ⥤ D} :
    FullyFaithfulOn P Q F ↔ (∀ X, P X → Q (F.obj X)) ∧
      ∀ X Y, P X → P Y → Function.Bijective (F.map : (X ⟶ Y) → (F.obj X ⟶ F.obj Y)) :=
  ⟨fun hF => ⟨hF.choose, fun _ _ hX hY => FullyFaithfulOn.map_bijective hF hX hY⟩,
    fun ⟨h, hb⟩ => fullyFaithfulOn_of_bijective h hb⟩

/-- `F` induces an equivalence `P → Q` iff it restricts to a fully faithful functor `P → Q`
whose image meets every isomorphism class of `Q`. -/
theorem isEquivalenceOn_iff {P : ObjectProperty C} {Q : ObjectProperty D} {F : C ⥤ D} :
    IsEquivalenceOn P Q F ↔
      FullyFaithfulOn P Q F ∧ ∀ Y, Q Y → ∃ X, P X ∧ Nonempty (Y ≅ F.obj X) :=
  ⟨fun hF => ⟨hF.fullyFaithfulOn, fun _ hY => IsEquivalenceOn.exists_iso hF hY⟩,
    fun ⟨h, hes⟩ => isEquivalenceOn_of_fullyFaithfulOn h hes⟩

/-- On properties satisfied by every object, "fully faithful on `P → Q`" is "fully faithful". -/
theorem fullyFaithfulOn_iff_of_forall {P : ObjectProperty C} {Q : ObjectProperty D}
    {F : C ⥤ D} (hP : ∀ X, P X) (hQ : ∀ Y, Q Y) : FullyFaithfulOn P Q F ↔ F.Full ∧ F.Faithful := by
  rw [fullyFaithfulOn_iff]
  refine ⟨fun ⟨_, hb⟩ => ⟨⟨fun {X Y} φ => (hb X Y (hP X) (hP Y)).2 φ⟩,
    ⟨fun {X Y} _ _ h => (hb X Y (hP X) (hP Y)).1 h⟩⟩, fun ⟨_, _⟩ => ⟨fun X _ => hQ _,
    fun X Y _ _ => (Functor.FullyFaithful.ofFullyFaithful F).map_bijective X Y⟩⟩

/-- On properties satisfied by every object, "an equivalence `P → Q`" is "an equivalence". -/
theorem isEquivalenceOn_iff_of_forall {P : ObjectProperty C} {Q : ObjectProperty D}
    {F : C ⥤ D} (hP : ∀ X, P X) (hQ : ∀ Y, Q Y) : IsEquivalenceOn P Q F ↔ F.IsEquivalence := by
  rw [isEquivalenceOn_iff, fullyFaithfulOn_iff_of_forall hP hQ]
  refine ⟨fun ⟨⟨_, _⟩, hes⟩ => { essSurj := ⟨fun Y => ?_⟩ }, fun _ => ⟨⟨inferInstance,
    inferInstance⟩, fun Y _ => ⟨F.objPreimage Y, hP _, ⟨(F.objObjPreimageIso Y).symm⟩⟩⟩⟩
  obtain ⟨X, -, ⟨e⟩⟩ := hes Y (hQ Y)
  exact ⟨X, ⟨e.symm⟩⟩

/-- **Restriction along full subcategories.**  Let `F : C ⥤ D` and
`F' : P.FullSubcategory ⥤ P'.FullSubcategory` agree up to `e : F' ⋙ P'.ι ≅ P.ι ⋙ F`, and let
`Q ≤ P`, `Q'` closed under isomorphisms.  Then `F` restricts to a fully faithful functor `Q → Q'`
iff `F'` restricts to one on the corresponding properties of the full subcategories. -/
theorem fullyFaithfulOn_iff_of_iso {P : ObjectProperty C} {P' : ObjectProperty D} {F : C ⥤ D}
    {F' : P.FullSubcategory ⥤ P'.FullSubcategory} (e : F' ⋙ P'.ι ≅ P.ι ⋙ F)
    {Q : ObjectProperty C} {Q' : ObjectProperty D} [Q'.IsClosedUnderIsomorphisms]
    (hQ : Q ≤ P) :
    FullyFaithfulOn Q Q' F ↔
      FullyFaithfulOn (fun X : P.FullSubcategory => Q X.obj)
        (fun Y : P'.FullSubcategory => Q' Y.obj) F' := by
  rw [fullyFaithfulOn_iff, fullyFaithfulOn_iff]
  have hmap : ∀ {X Y : P.FullSubcategory} (g : X ⟶ Y),
      (F'.map g).hom = e.hom.app X ≫ F.map g.hom ≫ e.inv.app Y := fun {X Y} g => by
    have := e.hom.naturality g
    simp only [Functor.comp_map, ObjectProperty.ι_map] at this
    rw [← Category.assoc, ← this, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  refine and_congr ⟨fun h X hX => Q'.prop_of_iso (e.app X).symm (h X.obj hX),
    fun h X hX => Q'.prop_of_iso (e.app ⟨X, hQ X hX⟩) (h ⟨X, hQ X hX⟩ hX)⟩ ?_
  have key : ∀ (X Y : P.FullSubcategory), Function.Bijective (F'.map : (X ⟶ Y) → _) ↔
      Function.Bijective (F.map : (X.obj ⟶ Y.obj) → _) := fun X Y => by
    let a : (X ⟶ Y) ≃ (X.obj ⟶ Y.obj) :=
      ⟨fun g => g.hom, fun g => ObjectProperty.homMk g, fun _ => rfl, fun _ => rfl⟩
    let b : (F'.obj X ⟶ F'.obj Y) ≃ (F.obj X.obj ⟶ F.obj Y.obj) :=
      ⟨fun g => e.inv.app X ≫ g.hom ≫ e.hom.app Y,
        fun g => ObjectProperty.homMk (e.hom.app X ≫ g ≫ e.inv.app Y),
        fun g => by ext; simp, fun g => by simp⟩
    have hc : (F.map : (X.obj ⟶ Y.obj) → _) = b ∘ F'.map ∘ a.symm := by
      funext g
      simp [a, b, hmap]
    rw [hc, Function.Bijective.of_comp_iff' b.bijective, Function.Bijective.of_comp_iff _
      a.symm.bijective]
  exact ⟨fun h X Y hX hY => (key X Y).2 (h X.obj Y.obj hX hY),
    fun h X Y hX hY => (key ⟨X, hQ X hX⟩ ⟨Y, hQ Y hY⟩).1 (h _ _ hX hY)⟩

/-- **Restriction along full subcategories, equivalences**: as `fullyFaithfulOn_iff_of_iso`, with
`Q' ≤ P'`, for "an equivalence `Q → Q'`". -/
theorem isEquivalenceOn_iff_of_iso {P : ObjectProperty C} {P' : ObjectProperty D} {F : C ⥤ D}
    {F' : P.FullSubcategory ⥤ P'.FullSubcategory} (e : F' ⋙ P'.ι ≅ P.ι ⋙ F)
    {Q : ObjectProperty C} {Q' : ObjectProperty D} [Q'.IsClosedUnderIsomorphisms]
    (hQ : Q ≤ P) (hQ' : Q' ≤ P') :
    IsEquivalenceOn Q Q' F ↔
      IsEquivalenceOn (fun X : P.FullSubcategory => Q X.obj)
        (fun Y : P'.FullSubcategory => Q' Y.obj) F' := by
  rw [isEquivalenceOn_iff, isEquivalenceOn_iff, fullyFaithfulOn_iff_of_iso e hQ]
  refine and_congr Iff.rfl ⟨fun h Y hY => ?_, fun h Y hY => ?_⟩
  · obtain ⟨X, hX, ⟨i⟩⟩ := h Y.obj hY
    exact ⟨⟨X, hQ X hX⟩, hX, ⟨P'.isoMk (i ≪≫ (e.app ⟨X, hQ X hX⟩).symm)⟩⟩
  · obtain ⟨X, hX, ⟨i⟩⟩ := h ⟨Y, hQ' Y hY⟩ hY
    exact ⟨X.obj, hX, ⟨P'.ι.mapIso i ≪≫ e.app X⟩⟩

/-- A fully faithful functor restricts to an equivalence `P → Q`, for `Q` closed under isomorphisms,
if and only if `Q` is the image of `P`. -/
theorem isEquivalenceOn_iff_map_eq (F : C ⥤ D) [F.Full] [F.Faithful] {P : ObjectProperty C}
    {Q : ObjectProperty D} [Q.IsClosedUnderIsomorphisms] : IsEquivalenceOn P Q F ↔ P.map F = Q := by
  constructor
  · rintro ⟨h, hF⟩
    refine le_antisymm (fun Y ⟨X, hX, ⟨e⟩⟩ ↦ Q.prop_of_iso e (h X hX)) fun Y hY ↦ ?_
    obtain ⟨X, ⟨e⟩⟩ := hF.essSurj.mem_essImage ⟨Y, hY⟩
    exact ⟨X.obj, X.property, ⟨Q.ι.mapIso e⟩⟩
  · rintro rfl
    refine ⟨fun X ↦ P.prop_map_obj F, { essSurj := ⟨?_⟩ }⟩
    rintro ⟨Y, X, hX, ⟨e⟩⟩
    exact ⟨⟨X, hX⟩, ⟨(P.map F).isoMk e⟩⟩

/-- If an equivalence `G` of the full subcategories `P` and `Q` is isomorphic to a functor `F` on
`P`, for `Q` closed under isomorphisms, then `F` restricts to an equivalence `P → Q`. -/
theorem isEquivalenceOn_of_iso {F : C ⥤ D} {P : ObjectProperty C} {Q : ObjectProperty D}
    [Q.IsClosedUnderIsomorphisms] (G : P.FullSubcategory ⥤ Q.FullSubcategory) [G.IsEquivalence]
    (α : G ⋙ Q.ι ≅ P.ι ⋙ F) : IsEquivalenceOn P Q F :=
  ⟨fun X hX ↦ Q.prop_of_iso (α.app ⟨X, hX⟩) (G.obj ⟨X, hX⟩).property,
    Functor.isEquivalence_of_iso (Functor.fullyFaithfulCancelRight Q.ι (G := Q.lift (P.ι ⋙ F) _) α)⟩

/-- Let $R_1 \colon \mathcal{A} \to \mathcal{C}$ and $R_2 \colon \mathcal{B} \to \mathcal{D}$ be
fully faithful functors, let $L_2$ be left adjoint to $R_2$, and let
$F \colon \mathcal{C} \to \mathcal{D}$ restrict to an equivalence between the essential images of
$R_1$ and $R_2$. Then $L_2 \circ F \circ R_1$ is an equivalence. -/
theorem _root_.FourierMukai.CategoricalPreliminaries.IsEquivalenceOn.isEquivalence_comp
    {A B : Type*}
    [Category* A] [Category* B] {R₁ : A ⥤ C} {R₂ : B ⥤ D} {L₂ : D ⥤ B} (adj : L₂ ⊣ R₂)
    [R₁.Full] [R₁.Faithful] [R₂.Full] [R₂.Faithful]
    {F : C ⥤ D} (hF : IsEquivalenceOn R₁.essImage R₂.essImage F) :
    (R₁ ⋙ F ⋙ L₂).IsEquivalence := by
  obtain ⟨h, _⟩ := hF
  have h₂ : (R₂.toEssImage ⋙ R₂.essImage.ι ⋙ L₂).IsEquivalence :=
    Functor.isEquivalence_of_iso (asIso adj.counit).symm
  have h₃ : (R₂.essImage.ι ⋙ L₂).IsEquivalence :=
    Functor.isEquivalence_of_comp_left R₂.toEssImage _
  exact inferInstanceAs (R₁.toEssImage ⋙ (R₂.essImage.lift (R₁.essImage.ι ⋙ F)
    fun X ↦ h X.obj X.property) ⋙ R₂.essImage.ι ⋙ L₂).IsEquivalence

end Restriction

/-! ### Detecting isomorphisms on compact objects -/

section Criterion

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

omit [HasZeroObject C] [Pretriangulated C] in
/-- A compact generator detects zero through the compact objects: an object receiving only zero
morphisms from compact objects is zero. -/
theorem isZero_of_forall_compact {G : C} (hGc : IsCompactAb.{w} G)
    (hG : IsZeroDetecting G) {Y : C}
    (hY : ∀ A : C, IsCompactAb.{w} A → ∀ a : A ⟶ Y, a = 0) : IsZero Y :=
  hG fun n g => hY _ (isCompactAb_shift _ n hGc) g

/-- **A morphism is invertible if it induces bijections on morphisms out of compact objects**,
in a pretriangulated category with a compact generator (Stacks 09SJ):
`ObjectProperty.isIso_of_postcomp_bijective_of_detectsZero` for the compact objects. -/
theorem isIso_of_bijective_postcomp {G : C} (hGc : IsCompactAb.{w} G)
    (hG : IsZeroDetecting G) {X Y : C} (f : X ⟶ Y)
    (hf : ∀ A : C, IsCompactAb.{w} A →
      Function.Bijective (fun a : A ⟶ X => a ≫ f)) : IsIso f :=
  FourierMukai.CategoricalPreliminaries.ObjectProperty.isIso_of_postcomp_bijective_of_detectsZero
    (P := compactObjectProperty.{w} C)
    (fun _ hY => isZero_of_forall_compact hGc hG fun _ hA a => hY a hA) f hf

omit [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] in
/-- GL26's generation by `G`, in the form of the hypothesis of AxiomMath's dévissage. -/
theorem rightOrthogonal_isZero_of_isZeroDetecting {G : C} (hG : IsZeroDetecting G) (Y : C)
    (hY : ((ObjectProperty.ofObj fun _ : PUnit.{w + 1} => G).shiftClosure ℤ).rightOrthogonal Y) :
    IsZero Y := by
  have heq : ObjectProperty.ofObj (fun _ : PUnit.{w + 1} => G) = ObjectProperty.singleton G := by
    ext K
    simp [ObjectProperty.ofObj_iff]
  rw [heq] at hY
  exact (CategoricalPreliminaries.isWeakTriangulatedGenerator_singleton_iff G).2 hG Y hY

end Criterion

/-! ### The unit and the counit -/

section Adjunction

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {F : C ⥤ D} {R : D ⥤ C} (adj : F ⊣ R) [F.CommShift ℤ] [F.IsTriangulated]

omit [HasShift D ℤ] [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [F.CommShift ℤ] [F.IsTriangulated] in
include adj in
/-- If `F` restricts to a fully faithful functor on compact objects (`Type w`-indexed sums), the
unit of `F ⊣ R` is invertible at every compact object: for compact `A`, postcomposition with
`η_P` on `Hom(A, P)` is `F` on morphisms followed by the adjunction. -/
theorem isIso_unit_app_of_fullyFaithfulOn {G : C} (hGc : IsCompactAb.{w} G)
    (hG : IsZeroDetecting G)
    (hF : FullyFaithfulOn (compactObjectProperty.{w} C) (compactObjectProperty.{w} D) F) {P : C}
    (hP : IsCompactAb.{w} P) : IsIso (adj.unit.app P) := by
  refine isIso_of_bijective_postcomp hGc hG (adj.unit.app P : P ⟶ R.obj (F.obj P))
    fun A hA => ?_
  have key : (fun a : A ⟶ P => a ≫ (adj.unit.app P : P ⟶ R.obj (F.obj P))) =
      adj.homEquiv A (F.obj P) ∘ F.map := by
    funext a
    simp [Adjunction.homEquiv_unit]
  exact (congrArg Function.Bijective key).mpr
    ((adj.homEquiv A (F.obj P)).bijective.comp (FullyFaithfulOn.map_bijective hF hA hP))

omit [Preadditive C] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [Preadditive D] [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [F.IsTriangulated] in
/-- The unit is invertible at every shift of an object at which it is invertible (it commutes
with the shift, `Adjunction.commShift_of_leftAdjoint`). -/
theorem isIso_unit_app_shift {X : C} (hX : IsIso (adj.unit.app X)) (n : ℤ) :
    IsIso (adj.unit.app (X⟦n⟧)) := by
  let _ := adj.rightAdjointCommShift ℤ
  have := adj.commShift_of_leftAdjoint ℤ
  rw [NatTrans.app_shift adj.unit n X]
  infer_instance

omit [Preadditive C] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [Preadditive D] [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [F.IsTriangulated] in
/-- The counit is invertible at every shift of an object at which it is invertible. -/
theorem isIso_counit_app_shift {Y : D} (hY : IsIso (adj.counit.app Y)) (n : ℤ) :
    IsIso (adj.counit.app (Y⟦n⟧)) := by
  let _ := adj.rightAdjointCommShift ℤ
  have := adj.commShift_of_leftAdjoint ℤ
  rw [NatTrans.app_shift adj.counit n Y]
  infer_instance

/-- **The unit is tested on a compact generator** (GL26, proof of Lemma 10.9, last claim): if
`R` preserves `Type w`-indexed coproducts and the unit is invertible at a compact generator `G`,
it is invertible (AxiomMath's dévissage, Stacks 09SN). -/
theorem isIso_unit_of_generator [LocallySmall.{w} C] [HasCoproducts.{w} C]
    [∀ J : Type w, PreservesColimitsOfShape (Discrete J) R] {G : C}
    (hGc : IsCompactAb.{w} G) (hG : IsZeroDetecting G)
    (hη : IsIso (adj.unit.app G)) : IsIso adj.unit := by
  let _ := adj.rightAdjointCommShift ℤ
  have := adj.commShift_of_leftAdjoint ℤ
  have : R.IsTriangulated := adj.isTriangulated_rightAdjoint
  have : PreservesColimitsOfSize.{w, w} F := adj.leftAdjoint_preservesColimits
  have : ∀ X, IsIso (adj.unit.app X) := fun X =>
    StacksDraft.CompactDevissage.isIso_app_of_isCompactlyGenerated_of_forall_shift_of_locallySmall
      adj.unit (fun _ : PUnit.{w + 1} => G)
      (fun _ => (CategoricalPreliminaries.isCompactObject_iff_isCompactAb G).2 hGc)
      (rightOrthogonal_isZero_of_isZeroDetecting hG) (fun _ n => isIso_unit_app_shift adj hη n) X
  exact NatIso.isIso_of_isIso_app _

/-- **The counit is tested on a compact generator**: if `R` preserves `Type w`-indexed coproducts
and the counit is invertible at a compact generator `G` of `D`, it is invertible. -/
theorem isIso_counit_of_generator [LocallySmall.{w} D] [HasCoproducts.{w} D]
    [∀ J : Type w, PreservesColimitsOfShape (Discrete J) R] {G : D}
    (hGc : IsCompactAb.{w} G) (hG : IsZeroDetecting G)
    (hε : IsIso (adj.counit.app G)) : IsIso adj.counit := by
  let _ := adj.rightAdjointCommShift ℤ
  have := adj.commShift_of_leftAdjoint ℤ
  have : R.IsTriangulated := adj.isTriangulated_rightAdjoint
  have : PreservesColimitsOfSize.{w, w} F := adj.leftAdjoint_preservesColimits
  have : ∀ X, IsIso (adj.counit.app X) := fun X =>
    StacksDraft.CompactDevissage.isIso_app_of_isCompactlyGenerated_of_forall_shift_of_locallySmall
      adj.counit (fun _ : PUnit.{w + 1} => G)
      (fun _ => (CategoricalPreliminaries.isCompactObject_iff_isCompactAb G).2 hGc)
      (rightOrthogonal_isZero_of_isZeroDetecting hG)
      (fun _ n => isIso_counit_app_shift adj hε n) X
  exact NatIso.isIso_of_isIso_app _

omit [HasShift D ℤ] [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [F.CommShift ℤ] [F.IsTriangulated] in
include adj in
/-- If `F` preserves compact objects and `C` has a compact generator, `R` preserves
`Type w`-indexed coproducts (Neeman 1996, Theorem 5.1,
`Adjunction.preservesColimitsOfShape_iff`). -/
theorem preservesCoproducts_of_compact [HasCoproducts.{w} C] {G : C}
    (hGc : IsCompactAb.{w} G) (hG : IsZeroDetecting G)
    (hFc : ∀ A : C, IsCompactAb.{w} A → IsCompactAb.{w} (F.obj A))
    (J : Type w) : PreservesColimitsOfShape (Discrete J) R :=
  (FourierMukai.CategoricalPreliminaries.Adjunction.preservesColimitsOfShape_iff.{w} adj
    fun _ hY => isZero_of_forall_compact hGc hG hY).2 hFc J

/-! ### Lemma 2.5 for `Type w`-indexed coproducts -/

variable [LocallySmall.{w} C] [HasCoproducts.{w} C] [LocallySmall.{w} D] [HasCoproducts.{w} D]

include adj in
/-- **Lemma 2.5** (`lem:equivalence_or_fully_faithful_via_compacts`).  Let `F ⊣ R` be an adjunction
of triangulated categories with `Type w`-indexed coproducts, each compactly generated by one object,
with `F` exact and `R` preserving `Type w`-indexed coproducts.  Then `F` is an equivalence iff it
restricts to an equivalence of the compact objects.

The categories are locally `w`-small, which every category with Hom sets in `Type w` is; so small
coproducts and small Hom sets, the printed case, are included, and `D_qc` of an algebraic space is
too, whose Hom sets lie in a larger universe.

`F` preserves compact objects (Neeman 1996, Theorem 5.1); an equivalence restricts to one of the
compact objects; conversely the restriction of `F` has a right adjoint, so `R` preserves compact
objects ([BDS16, Lemma 2.6 (a)]), the adjunction restricts to them, the unit and the counit are
invertible at compact objects, and so everywhere (Stacks 09SN).

Source statement: Suppose $F\colon \mathcal{T} \to \mathcal{S}$ is an exact functor between
triangulated categories which are compactly generated by a single object. Assume $F$ has a right
adjoint $G$ that preserves small coproducts. Then $F$ is an equivalence if, and only if, $F$
restricts to an equivalence $\mathcal{T}^c \to \mathcal{S}^c$. -/
@[paper GL26 "lem:equivalence_or_fully_faithful_via_compacts"]
theorem isEquivalence_iff_isEquivalenceOn_compactObjectProperty
    [∀ J : Type w, PreservesColimitsOfShape (Discrete J) R] {G₁ : C}
    (hG₁c : IsCompactAb.{w} G₁) (hG₁ : IsZeroDetecting G₁) {G₂ : D}
    (hG₂c : IsCompactAb.{w} G₂) (hG₂ : IsZeroDetecting G₂) :
    F.IsEquivalence ↔
      IsEquivalenceOn (compactObjectProperty.{w} C) (compactObjectProperty.{w} D) F := by
  have : F.Additive :=
    FourierMukai.CategoricalPreliminaries.Adjunction.left_adjoint_additive_of_pretriangulated adj
  have : R.Additive := adj.right_adjoint_additive
  have hFc : ∀ A, compactObjectProperty.{w} C A → compactObjectProperty.{w} D (F.obj A) :=
    fun _ hA => isCompactAb_leftAdjoint_obj adj hA
  constructor
  · intro _
    refine isEquivalenceOn_of_fullyFaithfulOn (fullyFaithfulOn_of_full_faithful hFc)
      fun Y hY => ⟨R.obj Y, ?_, ⟨(asIso (adj.counit.app Y)).symm⟩⟩
    have : (adj.toEquivalence).functor.Additive := ‹F.Additive›
    exact (isCompactAb_functor_obj_iff adj.toEquivalence (R.obj Y)).1
      (isCompactAb_of_iso (asIso (adj.counit.app Y)).symm hY)
  · rintro ⟨hF, hFe⟩
    have : (FourierMukai.CategoricalPreliminaries.ObjectProperty.restrictFunctor F
      hF).IsEquivalence := hFe
    have : (compactObjectProperty.{w} C).IsClosedUnderIsomorphisms :=
      ⟨fun e h => isCompactAb_of_iso e h⟩
    obtain ⟨hR, -⟩ :=
      FourierMukai.CategoricalPreliminaries.Adjunction.exists_restrictFunctor_iso_of_adjunction adj
        hF
      (fun _ hY => isZero_of_forall_compact hG₁c hG₁ fun _ hA a => hY a hA)
      (CategoryTheory.Adjunction.ofIsLeftAdjoint _)
    have := isIso_unit_of_generator adj hG₁c hG₁
      (FourierMukai.CategoricalPreliminaries.Adjunction.isIso_unit_app_of_restrict adj hF hR hG₁c)
    have := isIso_counit_of_generator adj hG₂c hG₂
      (FourierMukai.CategoricalPreliminaries.Adjunction.isIso_counit_app_of_restrict adj hF hR hG₂c)
    exact adj.toEquivalence.isEquivalence_functor

/-! ### Lemma 10.9, categorical form -/

omit [LocallySmall.{w} D] [HasCoproducts.{w} D] in
include adj in
/-- **GL26 Lemma 10.9** (`lem:equivalences_induced`), **fully faithful case, categorical form**.
Let `F ⊣ R` be an adjunction of pretriangulated categories with `F` triangulated and preserving
compact objects, `C` with a compact generator `G₁`.  Let `Q ⊇ (compacts)` in `C`, `Q'` in `D` with
`F(Q) ⊆ Q'` (in the application `Q = D^b_coh`, `Q' = D^b_coh`).  The following are equivalent:
1. `F` is fully faithful;
2. `F` restricts to a fully faithful functor `Q → Q'`;
3. `F` restricts to a fully faithful functor on compact objects.

For (3) ⇒ (1), the unit is invertible at every compact object, and the objects at which it is
invertible form a localizing subcategory, `R` preserving coproducts (Neeman 1996, Theorem 5.1). -/
theorem fullyFaithful_tfae
    (hFc : ∀ A : C, IsCompactAb.{w} A → IsCompactAb.{w} (F.obj A))
    (Q : ObjectProperty C) (Q' : ObjectProperty D) (hQ : compactObjectProperty.{w} C ≤ Q)
    (hFQ : ∀ A, Q A → Q' (F.obj A)) {G₁ : C} (hG₁c : IsCompactAb.{w} G₁)
    (hG₁ : IsZeroDetecting G₁) :
    List.TFAE [F.Full ∧ F.Faithful, FullyFaithfulOn Q Q' F,
      FullyFaithfulOn (compactObjectProperty.{w} C) (compactObjectProperty.{w} D) F] := by
  tfae_have 1 → 2 := fun ⟨_, _⟩ => fullyFaithfulOn_of_full_faithful hFQ
  tfae_have 2 → 3 := fun h => FullyFaithfulOn.mono h hQ hFc
  tfae_have 3 → 1 := fun h => by
    have hη : ∀ P : C, IsCompactAb.{w} P → IsIso (adj.unit.app P) := fun _ hP =>
      isIso_unit_app_of_fullyFaithfulOn adj hG₁c hG₁ h hP
    have := preservesCoproducts_of_compact adj hG₁c hG₁ hFc
    have := isIso_unit_of_generator adj hG₁c hG₁ (hη G₁ hG₁c)
    exact ⟨(adj.fullyFaithfulLOfIsIsoUnit).full, (adj.fullyFaithfulLOfIsIsoUnit).faithful⟩
  tfae_finish

include adj in
/-- **GL26 Lemma 10.9** (`lem:equivalences_induced`), **equivalence case, categorical form**.
Let `F ⊣ R` be an adjunction of pretriangulated categories with `F` triangulated and preserving
compact objects, `C` and `D` with compact generators `G₁`, `G₂`.  Let `Q ⊇ (compacts)` in `C` and
`Q' ⊇ (compacts)` in `D` with `F(Q) ⊆ Q'` and `R(Q') ⊆ Q` (in the application `Q = Q' = D^b_coh`,
`R(D^b_coh) ⊆ D^b_coh` being Corollary 9.4).  The following are equivalent:
1. `F` is an equivalence;
2. `F` restricts to an equivalence `Q → Q'`;
3. `F` restricts to an equivalence of the compact objects.

(1) ⇔ (3) is Lemma 2.5.  For (2) ⇒ (1), `F` is fully faithful on compact objects, so fully faithful;
the counit is invertible at every object of `Q'`, and the objects at which it is invertible form a
localizing subcategory. -/
theorem isEquivalence_tfae
    (hFc : ∀ A : C, IsCompactAb.{w} A → IsCompactAb.{w} (F.obj A))
    (Q : ObjectProperty C) (Q' : ObjectProperty D) (hQ : compactObjectProperty.{w} C ≤ Q)
    (hQ' : compactObjectProperty.{w} D ≤ Q') (hFQ : ∀ A, Q A → Q' (F.obj A))
    (hRQ : ∀ B, Q' B → Q (R.obj B)) {G₁ : C} (hG₁c : IsCompactAb.{w} G₁)
    (hG₁ : IsZeroDetecting G₁) {G₂ : D} (hG₂c : IsCompactAb.{w} G₂)
    (hG₂ : IsZeroDetecting G₂) :
    List.TFAE [F.IsEquivalence, IsEquivalenceOn Q Q' F,
      IsEquivalenceOn (compactObjectProperty.{w} C) (compactObjectProperty.{w} D) F] := by
  have := preservesCoproducts_of_compact adj hG₁c hG₁ hFc
  tfae_have 1 ↔ 3 :=
    isEquivalence_iff_isEquivalenceOn_compactObjectProperty adj hG₁c hG₁ hG₂c hG₂
  tfae_have 1 → 2 := fun _ => isEquivalenceOn_of_fullyFaithfulOn
    (fullyFaithfulOn_of_full_faithful hFQ) fun Y hY =>
      ⟨R.obj Y, hRQ Y hY, ⟨(asIso (adj.counit.app Y)).symm⟩⟩
  tfae_have 2 → 1 := fun h => by
    obtain ⟨_, _⟩ := ((fullyFaithful_tfae adj hFc Q Q' hQ hFQ hG₁c hG₁).out 1 2).2
      h.fullyFaithfulOn
    have hε : ∀ Y, Q' Y → IsIso (adj.counit.app Y) := fun Y hY => by
      obtain ⟨X, -, ⟨e⟩⟩ := IsEquivalenceOn.exists_iso h hY
      exact adj.isIso_counit_app_of_iso e
    have := isIso_counit_of_generator adj hG₂c hG₂ (hε G₂ (hQ' _ hG₂c))
    have : IsIso adj.unit := adj.unit_isIso_of_L_fully_faithful
    exact adj.toEquivalence.isEquivalence_functor
  tfae_finish

/-- **GL26 Lemma 10.9** (`lem:equivalences_induced`), **the last claim, categorical form**: for
`F ⊣ R` as in `isEquivalence_tfae` and compact generators `G₁`, `G₂`, `F` is fully faithful iff the
unit is invertible at `G₁`, and an equivalence iff moreover the counit is invertible at `G₂`
(Stacks 09SN). -/
theorem fullyFaithful_iff_and_isEquivalence_iff_generator
    (hFc : ∀ A : C, IsCompactAb.{w} A → IsCompactAb.{w} (F.obj A))
    {G₁ : C} (hG₁c : IsCompactAb.{w} G₁) (hG₁ : IsZeroDetecting G₁) {G₂ : D}
    (hG₂c : IsCompactAb.{w} G₂) (hG₂ : IsZeroDetecting G₂) :
    (F.Full ∧ F.Faithful ↔ IsIso (adj.unit.app G₁)) ∧
      (F.IsEquivalence ↔ IsIso (adj.unit.app G₁) ∧ IsIso (adj.counit.app G₂)) := by
  have := preservesCoproducts_of_compact adj hG₁c hG₁ hFc
  refine ⟨⟨fun ⟨_, _⟩ => inferInstance, fun h => ?_⟩, ⟨fun _ => ⟨inferInstance, inferInstance⟩,
    fun ⟨hη, hε⟩ => ?_⟩⟩
  · have := isIso_unit_of_generator adj hG₁c hG₁ h
    exact ⟨(adj.fullyFaithfulLOfIsIsoUnit).full, (adj.fullyFaithfulLOfIsIsoUnit).faithful⟩
  · have := isIso_unit_of_generator adj hG₁c hG₁ hη
    have := isIso_counit_of_generator adj hG₂c hG₂ hε
    exact adj.toEquivalence.isEquivalence_functor

end Adjunction

end FourierMukai.Equivalence
