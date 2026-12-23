/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.CategoryTheory.Triangulated.Generators
import FourierMukai.CategoricalPreliminaries.Triangulated
import Mathlib.CategoryTheory.Triangulated.Adjunction
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.ObjectProperty.Equivalence
import Mathlib.CategoryTheory.Triangulated.Orthogonal
import FourierMukai.WeakApproximability.CompactAb

/-!
# Lemma 2.5: equivalences of triangulated categories and their compact objects

Lemma 2.5 of

  E. Guisado Villalgordo, P. Lank, *Relative Fourier--Mukai theory for algebraic spaces*:
for an exact functor `F : T ⥤ S` between singly compactly generated
triangulated categories whose right adjoint preserves small coproducts, `F` is an
equivalence if and only if it restricts to an equivalence of compact objects.

**Compactness** is the paper's additive notion, `RelativeWeakApprox.IsCompactAb`: the
`AddCommGrpCat`-valued `Hom(X, -)` preserves `Type v₁`-small coproducts.  (The `Type`-valued
`IsCompact` is satisfied by no object of a category with a zero object, so a lemma stated
with it is vacuous; see `FourierMukai/CategoricalPreliminaries/CompactnessRefutation.lean`.
`IsCompact` is kept only as the refuted notion.)

**Rendering of the hypothesis.**  `SinglyCompactlyGenerated C G` is: `G` is compact and
`⟨G⟩‾ = C`, the latter by the universal property of generation under shifts, cones and
small coproducts (`ObjectProperty.IsLocalizingGenerator`).  The paper's definition ("`G`
compact and detects zero through its shifts") is equivalent to it under Stacks 09SN
(`RelativeFM.singlyCompactlyGenerated_iff`,
`FourierMukai/CategoricalPreliminaries/CompactGeneration.lean`), and
`RelativeFM.isEquivalence_iff_compactRestriction_isEquivalence_of_tag09SN` states the lemma with the
paper's definition; every other hypothesis is the paper's.

**Proof** (the paper's): `F` preserves compacts by Neeman 1996 Thm 5.1
(`Adjunction.isCompactAb_leftAdjoint_obj`, the additive adjunction computation); an
equivalence restricts to compacts; conversely, if `F` restricts to an
equivalence of compacts, this restriction has a right adjoint, so `G` preserves compacts
([BDS16, Lemma 2.6 (a)], `Adjunction.exists_mapCompactObjects_iso_of_adjunction`) and
`F ⊣ G` restricts to compacts (`Adjunction.mapCompactObjectsAdjunction`); the unit and counit are
trinatural (`Trinatural.ofNatTrans`), isomorphisms on compacts, and their iso-loci are localizing
(`Trinatural.isoLocus_isClosedUnderColimitsOfShape`), hence everything.

Besides the main theorem the file provides, and these are used elsewhere in the
development: `Trinatural.ofNatTrans`, `NatTrans.isIso_app_of_isColimit`, and the criterion
`ObjectProperty.isIso_of_localizingGenerator_postcomp_bijective`.

**Compactness and the size of the index type.**  `FactorsFinitely H c` says that every map from `H`
to the point of a cofan `c` is a finite sum of maps through single legs, and
`FactorsFinitelyOfSize.{w} H` that this holds for every colimit cofan indexed by `Type w`.  At the
morphism universe `v` the condition `FactorsFinitelyOfSize.{v} H` is equivalent to `IsCompactAb H`
(`factorsFinitelyOfSize_of_isCompactAb`, `isCompactAb_of_factorsFinitelyOfSize`), it is invariant
under additive equivalences (`factorsFinitelyOfSize_of_equivalence`), and in a locally `w`-small
category with `w`-small coproducts it passes from index types in `Type w` to index types in the
morphism universe (`small_nonzeroSupport`, `factorsFinitelyOfSize_enlarge`).
-/

@[expose] public section

namespace RelativeFM

open CategoryTheory Limits Pretriangulated

universe w v₁ v₂ u₁ u₂

namespace Trinatural

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [Preadditive C] [Preadditive D]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]
  {F G : C ⥤ D} [F.CommShift ℤ] [G.CommShift ℤ]
  [F.IsTriangulated] [G.IsTriangulated]

/-- Every natural transformation compatible with shifts between triangulated
functors is trinatural.  On triangles, its three components are themselves a
morphism of triangles: the first two squares are naturality and the last one is
naturality together with compatibility with the shift. -/
def ofNatTrans (η : F ⟶ G) [NatTrans.CommShift η ℤ] : Trinatural F G where
  toNatTrans := η
  comm_shift X n := NatTrans.shift_app_comm η n X
  triangle_lift T _ := by
    let θ : F.mapTriangle.obj T ⟶ G.mapTriangle.obj T :=
      { hom₁ := η.app T.obj₁
        hom₂ := η.app T.obj₂
        hom₃ := η.app T.obj₃
        comm₁ := η.naturality T.mor₁
        comm₂ := η.naturality T.mor₂
        comm₃ := by
          change (F.map T.mor₃ ≫ (F.commShiftIso (1 : ℤ)).hom.app T.obj₁) ≫
              (η.app T.obj₁)⟦1⟧' =
            η.app T.obj₃ ≫ (G.map T.mor₃ ≫
              (G.commShiftIso (1 : ℤ)).hom.app T.obj₁)
          simp only [Category.assoc, NatTrans.shift_app_comm,
            ← η.naturality_assoc] }
    exact ⟨θ, rfl, rfl, rfl⟩

end Trinatural

namespace NatTrans

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  {F G : C ⥤ D} (η : F ⟶ G)

/-- If a natural transformation is an isomorphism on every object of a diagram,
and both functors preserve a colimit of that diagram, then it is an isomorphism
at the colimit. -/
lemma isIso_app_of_isColimit {J : Type w} [Category.{w} J] {K : J ⥤ C}
    {c : Cocone K} (hcF : IsColimit (F.mapCocone c))
    (hcG : IsColimit (G.mapCocone c)) (hη : ∀ j, IsIso (η.app (K.obj j))) :
    IsIso (η.app c.pt) := by
  let t : Cocone (K ⋙ G) :=
    { pt := F.obj c.pt
      ι :=
        { app := fun j => inv (η.app (K.obj j)) ≫ F.map (c.ι.app j)
          naturality := by
            intro j j' f
            dsimp
            have hnat : G.map (K.map f) ≫ inv (η.app (K.obj j')) =
                inv (η.app (K.obj j)) ≫ F.map (K.map f) := by
              apply (IsIso.eq_inv_comp (η.app (K.obj j))).2
              rw [← Category.assoc, ← η.naturality, Category.assoc,
                IsIso.hom_inv_id, Category.comp_id]
            rw [← Category.assoc, hnat, Category.assoc, ← F.map_comp, c.w,
              Category.comp_id] } }
  let u : G.obj c.pt ⟶ F.obj c.pt := hcG.desc t
  have hu (j : J) : G.map (c.ι.app j) ≫ u =
      inv (η.app (K.obj j)) ≫ F.map (c.ι.app j) := hcG.fac t j
  have hn (j : J) : F.map (c.ι.app j) ≫ η.app c.pt =
      η.app (K.obj j) ≫ G.map (c.ι.app j) := by
    simp
  have h₁ : u ≫ η.app c.pt = 𝟙 _ := by
    apply hcG.hom_ext
    intro j
    simp only [Functor.mapCocone_ι_app]
    rw [← Category.assoc, hu, Category.assoc, hn]
    simp
  have h₂ : η.app c.pt ≫ u = 𝟙 _ := by
    apply hcF.hom_ext
    intro j
    simp only [Functor.mapCocone_ι_app]
    rw [← Category.assoc, hn, Category.assoc, hu]
    simp
  exact ⟨u, h₂, h₁⟩

end NatTrans

namespace ObjectProperty

variable {C : Type u₁} [Category.{v₁} C]
  [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]

/-- `P` generates by shifts, cones and coproducts indexed by types in universe
`w`, expressed directly by the universal property of the localizing envelope.
This does not require constructing that envelope. -/
def IsLocalizingGenerator (P : ObjectProperty C) : Prop :=
  ∀ (Q : ObjectProperty C), Q.IsTriangulated → Q.IsClosedUnderIsomorphisms →
    (∀ (J : Type w), Q.IsClosedUnderColimitsOfShape (Discrete J)) →
    P ≤ Q → ∀ X, Q X

lemma IsLocalizingGenerator.mono {P Q : ObjectProperty C}
    (hP : IsLocalizingGenerator.{w} P) (hPQ : P ≤ Q) :
    IsLocalizingGenerator.{w} Q := by
  intro R hR hRiso hRcolim hQR X
  exact hP R hR hRiso hRcolim (hPQ.trans hQR) X

omit [HasZeroObject C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasShift C ℤ] in
lemma leftOrthogonal_isClosedUnderColimitsOfShape (R : ObjectProperty C)
    (J : Type w) [Category.{w} J] :
    R.leftOrthogonal.IsClosedUnderColimitsOfShape J := by
  apply ObjectProperty.IsClosedUnderColimitsOfShape.mk'
  intro X hX
  obtain ⟨K, hK⟩ := hX
  intro Z f hZ
  apply (colimit.isColimit K).hom_ext
  intro j
  simp only [comp_zero]
  exact hK j _ hZ

/-- A localizing generating class detects zero objects. -/
lemma IsLocalizingGenerator.isZero_of_rightOrthogonal
    {P : ObjectProperty C} [P.IsStableUnderShift ℤ]
    (hP : IsLocalizingGenerator.{w} P) {Y : C}
    (hY : P.rightOrthogonal Y) : IsZero Y := by
  let R := (ObjectProperty.singleton Y).shiftClosure ℤ
  have hle : P ≤ R.leftOrthogonal := by
    intro X hX Z f hZ
    obtain ⟨Z₀, n, e, hZ₀⟩ := hZ
    have hZ₀' : Y = Z₀ := by
      simpa [R, ObjectProperty.singleton_iff] using hZ₀
    subst Z₀
    rw [← cancel_mono e.hom]
    simpa using (ObjectProperty.le_shift P.rightOrthogonal n Y hY) (f ≫ e.hom) hX
  rw [IsZero.iff_id_eq_zero]
  apply hP R.leftOrthogonal inferInstance inferInstance
    (fun J => leftOrthogonal_isClosedUnderColimitsOfShape R (Discrete J)) hle Y (𝟙 Y)
  change ∃ (Z : C) (n : ℤ) (_ : Y ≅ Z⟦n⟧), ObjectProperty.singleton Y Z
  exact ⟨Y, 0, (shiftFunctorZero C ℤ).symm.app Y, by simp⟩

omit [HasZeroObject C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
  [Preadditive C] in
lemma bijective_postcomp_shift {P : ObjectProperty C} [P.IsStableUnderShift ℤ]
    {X Y : C} (f : X ⟶ Y)
    (hf : ∀ (A : C), P A → Function.Bijective (fun (a : A ⟶ X) => a ≫ f))
    (A : C) (hA : P A) (n : ℤ) :
    Function.Bijective (fun (a : A ⟶ X⟦n⟧) => a ≫ f⟦n⟧') := by
  let eX : (A⟦-n⟧ ⟶ X) ≃ (A ⟶ X⟦n⟧) :=
    (shiftEquiv C n).symm.toAdjunction.homEquiv A X
  let eY : (A⟦-n⟧ ⟶ Y) ≃ (A ⟶ Y⟦n⟧) :=
    (shiftEquiv C n).symm.toAdjunction.homEquiv A Y
  let φ := fun (a : A ⟶ X⟦n⟧) => a ≫ f⟦n⟧'
  apply (Function.Bijective.of_comp_iff φ eX.bijective).mp
  have hA' : P (A⟦-n⟧) := ObjectProperty.le_shift P (-n) A hA
  have hb : Function.Bijective (fun (a : A⟦-n⟧ ⟶ X) => eY (a ≫ f)) :=
    eY.bijective.comp (hf _ hA')
  have hs (a : A⟦-n⟧ ⟶ X) : eY (a ≫ f) = eX a ≫ f⟦n⟧' := by
    exact CategoryTheory.Adjunction.homEquiv_naturality_right
      (shiftEquiv C n).symm.toAdjunction a f
  convert hb using 1
  funext a
  simpa [φ] using (hs a).symm

/-- If `P` localizing generates, a morphism is an isomorphism whenever
postcomposition with it is bijective on maps out of every object of `P`. -/
theorem isIso_of_localizingGenerator_postcomp_bijective
    {P : ObjectProperty C} [P.IsStableUnderShift ℤ]
    (hP : IsLocalizingGenerator.{w} P) {X Y : C} (f : X ⟶ Y)
    (hf : ∀ (A : C), P A → Function.Bijective (fun (a : A ⟶ X) => a ≫ f)) :
    IsIso f := by
  obtain ⟨Z, g, h, hT⟩ := distinguished_cocone_triangle f
  apply (Triangle.isZero₃_iff_isIso₁ _ hT).1
  apply hP.isZero_of_rightOrthogonal
  intro A a hA
  change A ⟶ Z at a
  have hf₁ := bijective_postcomp_shift f hf A hA (1 : ℤ)
  have ha : a ≫ h = 0 := by
    apply hf₁.1
    have hz : h ≫ f⟦1⟧' = 0 := comp_distTriang_mor_zero₃₁ (Triangle.mk f g h) hT
    dsimp
    rw [Category.assoc, hz, comp_zero, zero_comp]
  obtain ⟨b, rfl⟩ := Triangle.coyoneda_exact₃ _ hT a ha
  obtain ⟨c, rfl⟩ := (hf A hA).2 b
  have hz : f ≫ g = 0 := comp_distTriang_mor_zero₁₂ (Triangle.mk f g h) hT
  change (c ≫ f) ≫ g = 0
  rw [Category.assoc, hz, comp_zero]

end ObjectProperty

namespace Trinatural

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [Preadditive C] [Preadditive D]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]
  {F G : C ⥤ D} [F.CommShift ℤ] [G.CommShift ℤ]
  [F.IsTriangulated] [G.IsTriangulated]

omit [HasZeroObject D] [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D]
  [F.IsTriangulated] [G.IsTriangulated] [Preadditive D] in
/-- The iso-locus is closed under every colimit shape preserved by both
functors.  In particular, it is localizing when both functors preserve small
coproducts. -/
lemma isoLocus_isClosedUnderColimitsOfShape (η : Trinatural F G)
    (J : Type w) [Category.{w} J]
    [PreservesColimitsOfShape J F] [PreservesColimitsOfShape J G] :
    η.isoLocus.IsClosedUnderColimitsOfShape J := by
  apply ObjectProperty.IsClosedUnderColimitsOfShape.mk'
  intro X hX
  obtain ⟨K, hK⟩ := hX
  exact NatTrans.isIso_app_of_isColimit η.toNatTrans
    (isColimitOfPreserves F (colimit.isColimit K))
    (isColimitOfPreserves G (colimit.isColimit K)) hK

end Trinatural

namespace Adjunction

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [Preadditive C] [Preadditive D]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]
  {F : C ⥤ D} {G : D ⥤ C} [F.CommShift ℤ] [F.IsTriangulated]
  (adj : F ⊣ G) {P : ObjectProperty C} {Q : ObjectProperty D}

/-- The generation step of **Lemma 2.5**.  Let `P` and `Q` generate by shifts,
cones and `w`-small coproducts.  If the unit is an isomorphism on `P`, the
counit is an isomorphism on `Q`, and the right adjoint preserves `w`-small
coproducts, then the adjunction is an adjoint equivalence.

The compactness step of the paper is deliberately separated from this theorem:
here `P` and `Q` may be arbitrary localizing generating classes. -/
theorem isEquivalence_of_unit_counit_on_localizingGenerators
    (hP : ObjectProperty.IsLocalizingGenerator.{w} P)
    (hQ : ObjectProperty.IsLocalizingGenerator.{w} Q)
    [∀ (J : Type w), PreservesColimitsOfShape (Discrete J) G]
    (hunit : ∀ X, P X → IsIso (adj.unit.app X))
    (hcounit : ∀ Y, Q Y → IsIso (adj.counit.app Y)) : F.IsEquivalence := by
  let := adj.rightAdjointCommShift ℤ
  let := adj.commShift_of_leftAdjoint ℤ
  let : G.IsTriangulated := adj.isTriangulated_rightAdjoint
  let : adj.IsTriangulated := Adjunction.IsTriangulated.mk' adj
  let := adj.isLeftAdjoint
  let η := Trinatural.ofNatTrans adj.unit
  let ε := Trinatural.ofNatTrans adj.counit
  have hη : ∀ X, IsIso (adj.unit.app X) := by
    intro X
    exact hP η.isoLocus inferInstance inferInstance
      (fun J => Trinatural.isoLocus_isClosedUnderColimitsOfShape η (Discrete J))
      hunit X
  have hε : ∀ Y, IsIso (adj.counit.app Y) := by
    intro Y
    exact hQ ε.isoLocus inferInstance inferInstance
      (fun J => Trinatural.isoLocus_isClosedUnderColimitsOfShape ε (Discrete J))
      hcounit Y
  let : ∀ X, IsIso (adj.unit.app X) := hη
  let : ∀ Y, IsIso (adj.counit.app Y) := hε
  exact adj.toEquivalence.isEquivalence_functor

end Adjunction

section TypeValuedCompactness

variable {C : Type u₁} [Category.{v₁} C]

/-- The `Type`-valued compactness: the covariant Hom functor `Hom(X, -) : C ⥤ Type v₁`
preserves coproducts indexed by types in universe `w`.

**This is not the paper's notion and it is not used for Lemma 2.4 or Lemma 2.5.**  A
coproduct in `Type` is a disjoint union, so in any category with a zero object no object
satisfies it (`RelativeFM.not_isCompact_of_hasZeroObject`,
`FourierMukai/CategoricalPreliminaries/CompactnessRefutation.lean`). The definition is kept only for
that refutation and for the comparison `RelativeWeakApprox.isCoproductCompact_iff_relativeFM`
(`FourierMukai/WeakApproximability/GluedNormalization.lean`).  The paper's compactness is the
additive one, `RelativeWeakApprox.IsCompactAb`, used below. -/
def IsCompact (X : C) : Prop :=
  ∀ (J : Type w) (K : Discrete J ⥤ C),
    PreservesColimit K (coyoneda.obj (Opposite.op X))

end TypeValuedCompactness

section CompactObjects

open RelativeWeakApprox

variable {C D : Type u₁} [Category.{v₁} C] [Category.{v₁} D] [Preadditive C] [Preadditive D]

/-- The object property of compact objects (GL26 §2.1, `T^c`): objects `X` whose additive
Hom functor `Hom(X, -) : C ⥤ AddCommGrpCat` preserves `Type v₁`-small coproducts
(`RelativeWeakApprox.IsCompactAb`), i.e. `⊕ᵢ Hom(X, Eᵢ) ≅ Hom(X, ∐ᵢ Eᵢ)`. -/
def compactObjects : ObjectProperty C := fun X => IsCompactAb X

instance : (compactObjects (C := C)).IsClosedUnderIsomorphisms where
  of_iso e hX := isCompactAb_of_iso e hX

namespace Adjunction

/-- A left adjoint preserves compact objects when its right adjoint preserves small
coproducts: Neeman, *The Grothendieck duality theorem via Bousfield's techniques and
Brown representability* (1996), Theorem 5.1, compactness part, as used in the paper's
proof of **Lemma 2.5** (`lem:equivalence_or_fully_faithful_via_compacts`).  With
additive compactness this is the computation
`Hom(FX, ∐ Y) ≅ Hom(X, G ∐ Y) ≅ Hom(X, ∐ GY) ≅ ⊕ Hom(X, GY) ≅ ⊕ Hom(FX, Y)`; it is
`RelativeWeakApprox.isCompactAb_leftAdjoint_obj'`
(`FourierMukai/WeakApproximability/CompactAb.lean`), which composes the additive adjunction
isomorphism `preadditiveCompCoyonedaIso` with the coproduct preservation of `G` and of `Hom(X, -)`.
-/
theorem isCompactAb_leftAdjoint_obj {F : C ⥤ D} {G : D ⥤ C} [F.Additive] (adj : F ⊣ G)
    [∀ (J : Type v₁), PreservesColimitsOfShape (Discrete J) G]
    {X : C} (hX : IsCompactAb X) : IsCompactAb (F.obj X) :=
  isCompactAb_leftAdjoint_obj' adj hX (fun _ => inferInstance)

end Adjunction

instance [HasShift C ℤ] [∀ (n : ℤ), (shiftFunctor C n).Additive] :
    (compactObjects (C := C)).IsStableUnderShift ℤ where
  isStableUnderShiftBy n := ⟨fun X hX => isCompactAb_shift X n hX⟩

lemma isCompactAb_obj_of_isEquivalence {X : C} (F : C ⥤ D) [F.IsEquivalence] [F.Additive]
    (hX : IsCompactAb X) : IsCompactAb (F.obj X) :=
  have : F.asEquivalence.functor.Additive := ‹F.Additive›
  Adjunction.isCompactAb_leftAdjoint_obj F.asEquivalence.toAdjunction hX

lemma isCompactAb_obj_iff_of_isEquivalence (F : C ⥤ D) [F.IsEquivalence] [F.Additive]
    (X : C) : IsCompactAb (F.obj X) ↔ IsCompactAb X := by
  constructor
  · intro hX
    have : F.asEquivalence.functor.Additive := ‹F.Additive›
    have : F.inv.Additive := Equivalence.inverse_additive F.asEquivalence
    have h := isCompactAb_obj_of_isEquivalence F.inv hX
    exact isCompactAb_of_iso (F.asEquivalence.unitIso.symm.app X) h
  · exact isCompactAb_obj_of_isEquivalence F

lemma compactObjects_inverseImage_eq_of_isEquivalence (F : C ⥤ D) [F.IsEquivalence]
    [F.Additive] :
    (compactObjects (C := D)).inverseImage F = compactObjects (C := C) := by
  ext X
  exact isCompactAb_obj_iff_of_isEquivalence F X

/-- The forward implication in **Lemma 2.5**
(`lem:equivalence_or_fully_faithful_via_compacts`): an (additive) equivalence induces an
equivalence between the full subcategories of compact objects. -/
noncomputable def compactRestrictionEquivalence (F : C ⥤ D) [F.IsEquivalence] [F.Additive] :
    (compactObjects (C := C)).FullSubcategory ≌ (compactObjects (C := D)).FullSubcategory :=
  F.asEquivalence.congrFullSubcategory (compactObjects_inverseImage_eq_of_isEquivalence F)

/-- The functor between the full subcategories of compact objects induced by a functor `F` that
preserves compact objects. -/
def mapCompactObjects (F : C ⥤ D) (hF : ∀ X : C, IsCompactAb X → IsCompactAb (F.obj X)) :
    (compactObjects (C := C)).FullSubcategory ⥤ (compactObjects (C := D)).FullSubcategory :=
  (compactObjects (C := D)).lift ((compactObjects (C := C)).ι ⋙ F) fun X ↦ hF X.obj X.property

/-- The restriction of `F` to compact objects, seen in the ambient category, is `F`. -/
def mapCompactObjectsCompι (F : C ⥤ D) (hF : ∀ X : C, IsCompactAb X → IsCompactAb (F.obj X)) :
    (compactObjects (C := C)).ι ⋙ F ≅ mapCompactObjects F hF ⋙ (compactObjects (C := D)).ι :=
  Iso.refl _

namespace Adjunction

variable {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)

/-- The functor between the full subcategories of compact objects induced by an additive
left adjoint whose right adjoint preserves small coproducts. -/
def compactRestriction [F.Additive] [∀ (J : Type v₁), PreservesColimitsOfShape (Discrete J) G] :
    (compactObjects (C := C)).FullSubcategory ⥤ (compactObjects (C := D)).FullSubcategory :=
  mapCompactObjects F fun _ hX ↦ isCompactAb_leftAdjoint_obj adj hX

variable (hF : ∀ X : C, IsCompactAb X → IsCompactAb (F.obj X))
  (hG : ∀ Y : D, IsCompactAb Y → IsCompactAb (G.obj Y))

/-- If `F` and `G` preserve compact objects, the adjunction `F ⊣ G` restricts to compact
objects. -/
noncomputable def mapCompactObjectsAdjunction :
    mapCompactObjects F hF ⊣ mapCompactObjects G hG :=
  adj.restrictFullyFaithful (compactObjects (C := C)).fullyFaithfulι
    (compactObjects (C := D)).fullyFaithfulι (mapCompactObjectsCompι F hF)
    (mapCompactObjectsCompι G hG)

include hG in
/-- If `F` restricts to an equivalence of compact objects and `G` preserves compact objects, the
unit of `F ⊣ G` is an isomorphism at every compact object: up to isomorphism it is the unit of the
adjunction on compact objects. -/
theorem isIso_unit_app_of_isCompactAb [(mapCompactObjects F hF).IsEquivalence]
    {X : C} (hX : IsCompactAb X) : IsIso (adj.unit.app X) := by
  let X' : (compactObjects (C := C)).FullSubcategory := ⟨X, hX⟩
  have h := Functor.map_isIso (compactObjects (C := C)).ι
    ((mapCompactObjectsAdjunction adj hF hG).unit.app X')
  have e : (compactObjects (C := C)).ι.map
      ((mapCompactObjectsAdjunction adj hF hG).unit.app X') = _ :=
    adj.map_restrictFullyFaithful_unit_app (compactObjects (C := C)).fullyFaithfulι
      (compactObjects (C := D)).fullyFaithfulι (mapCompactObjectsCompι F hF)
      (mapCompactObjectsCompι G hG) X'
  rw [e] at h
  exact (isIso_comp_right_iff _ _).1 h

include hG in
/-- If `F` restricts to an equivalence of compact objects and `G` preserves compact objects, the
counit of `F ⊣ G` is an isomorphism at every compact object: up to isomorphism it is the counit of
the adjunction on compact objects. -/
theorem isIso_counit_app_of_isCompactAb [(mapCompactObjects F hF).IsEquivalence]
    {Y : D} (hY : IsCompactAb Y) : IsIso (adj.counit.app Y) := by
  have := (mapCompactObjectsAdjunction adj hF hG).isEquivalence_right_of_isEquivalence_left
  let Y' : (compactObjects (C := D)).FullSubcategory := ⟨Y, hY⟩
  have h := Functor.map_isIso (compactObjects (C := D)).ι
    ((mapCompactObjectsAdjunction adj hF hG).counit.app Y')
  have e : (compactObjects (C := D)).ι.map
      ((mapCompactObjectsAdjunction adj hF hG).counit.app Y') = _ :=
    adj.map_restrictFullyFaithful_counit_app (compactObjects (C := C)).fullyFaithfulι
      (compactObjects (C := D)).fullyFaithfulι (mapCompactObjectsCompι F hF)
      (mapCompactObjectsCompι G hG) Y'
  rw [e, ← Category.assoc] at h
  exact (isIso_comp_left_iff _ _).1 h

end Adjunction

end CompactObjects

section Lemma25

open RelativeWeakApprox

variable {C D : Type u₁} [Category.{v₁} C] [Category.{v₁} D]
  [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [Preadditive C] [Preadditive D]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]

/-- "`C` is compactly generated by the single object `G`" (GL26 §2.1, the hypothesis of
**Lemma 2.5**, `lem:equivalence_or_fully_faithful_via_compacts`): `G` is compact in the
additive sense (`RelativeWeakApprox.IsCompactAb`) and `⟨G⟩‾ = C`, i.e. every
triangulated, isomorphism-closed property closed under small (`Type v₁`-indexed)
coproducts and containing `G` holds everywhere.

The paper's definition is "`G` is compact and `Hom(G⟦n⟧, E) = 0` for all `n` implies
`E ≅ 0`".  Under Stacks 09SN the two agree:
`RelativeFM.singlyCompactlyGenerated_iff`
(`FourierMukai/CategoricalPreliminaries/CompactGeneration.lean`), and
`RelativeFM.isEquivalence_iff_compactRestriction_isEquivalence_of_tag09SN` states Lemma 2.5 with the
paper's definition. -/
def SinglyCompactlyGenerated (C : Type u₁) [Category.{v₁} C]
    [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C] (G : C) : Prop :=
  IsCompactAb G ∧ ObjectProperty.IsLocalizingGenerator.{v₁} (ObjectProperty.singleton G)

lemma compactObjects_isLocalizingGenerator {G : C} (hG : SinglyCompactlyGenerated C G) :
    ObjectProperty.IsLocalizingGenerator.{v₁} (compactObjects (C := C)) := by
  apply hG.2.mono
  intro X hX
  have hGX : G = X := by simpa [ObjectProperty.singleton_iff] using hX
  rw [← hGX]
  exact hG.1

namespace Adjunction

variable {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)

include adj in
omit [HasZeroObject D] [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D]
  [HasShift D ℤ] in
/-- **[BDS16, Lemma 2.6 (a)]**: let `F ⊣ G` be an adjunction between triangulated categories, let
`C` be generated by its compact objects, and let `F` preserve compact objects.  If the restriction
of `F` to compact objects has a right adjoint `G₀`, then `G` preserves compact objects, and its
restriction to them is isomorphic to `G₀`.  For `Y` compact,
`Hom(A, G₀Y) ≅ Hom(FA, Y) ≅ Hom(A, GY)` for every compact `A`, so `G₀Y ≅ GY`. -/
@[paper BDS16 "2.6" "(a)"]
theorem exists_mapCompactObjects_iso_of_adjunction
    (hP : ObjectProperty.IsLocalizingGenerator.{v₁} (compactObjects (C := C)))
    (hF : ∀ X : C, IsCompactAb X → IsCompactAb (F.obj X))
    {G₀ : (compactObjects (C := D)).FullSubcategory ⥤ (compactObjects (C := C)).FullSubcategory}
    (a : mapCompactObjects F hF ⊣ G₀) :
    ∃ hG : ∀ Y : D, IsCompactAb Y → IsCompactAb (G.obj Y),
      Nonempty (mapCompactObjects G hG ≅ G₀) := by
  have hG : ∀ Y : D, IsCompactAb Y → IsCompactAb (G.obj Y) := by
    intro Y hY
    let Y' : (compactObjects (C := D)).FullSubcategory := ⟨Y, hY⟩
    let φ : (G₀.obj Y').obj ⟶ G.obj Y := adj.homEquiv _ Y (a.counit.app Y').hom
    have hφ : IsIso φ := by
      apply ObjectProperty.isIso_of_localizingGenerator_postcomp_bijective hP
      intro A hA
      let A' : (compactObjects (C := C)).FullSubcategory := ⟨A, hA⟩
      let e : (A ⟶ (G₀.obj Y').obj) ≃ (A ⟶ G.obj Y) :=
        (compactObjects.fullyFaithfulι.homEquiv (X := A') (Y := G₀.obj Y')).symm.trans <|
          (a.homEquiv A' Y').symm.trans <|
            (compactObjects.fullyFaithfulι.homEquiv (Y := Y')).trans (adj.homEquiv A Y)
      convert e.bijective using 1
      funext f
      exact (adj.homEquiv_naturality_left f (a.counit.app Y').hom).symm
    exact isCompactAb_of_iso (asIso φ) (G₀.obj Y').property
  exact ⟨hG, ⟨(mapCompactObjectsAdjunction adj hF hG).rightAdjointUniq a⟩⟩

/-- The converse implication in **Lemma 2.5**, using the localizing-envelope
formulation of compact generation: `F` preserves compact objects because `G` preserves small
coproducts (Neeman 1996, Theorem 5.1), and `G` preserves them by [BDS16, Lemma 2.6 (a)]. -/
theorem isEquivalence_of_compactRestriction [F.Additive]
    [∀ (J : Type v₁), PreservesColimitsOfShape (Discrete J) G]
    [h : (compactRestriction adj).IsEquivalence]
    (hP : ObjectProperty.IsLocalizingGenerator.{v₁} (compactObjects (C := C)))
    (hQ : ObjectProperty.IsLocalizingGenerator.{v₁} (compactObjects (C := D)))
    [F.CommShift ℤ] [F.IsTriangulated] : F.IsEquivalence := by
  have hF : ∀ X : C, IsCompactAb X → IsCompactAb (F.obj X) := fun _ hX ↦
    isCompactAb_leftAdjoint_obj adj hX
  have : (mapCompactObjects F hF).IsEquivalence := h
  obtain ⟨hG, -⟩ := exists_mapCompactObjects_iso_of_adjunction adj hP hF
    (CategoryTheory.Adjunction.ofIsLeftAdjoint _)
  exact isEquivalence_of_unit_counit_on_localizingGenerators adj hP hQ
    (fun _ hX ↦ isIso_unit_app_of_isCompactAb adj hF hG hX)
    fun _ hY ↦ isIso_counit_app_of_isCompactAb adj hF hG hY

end Adjunction

/-- **Lemma 2.5** (`lem:equivalence_or_fully_faithful_via_compacts`).  Let `F ⊣ G` be an
adjunction between triangulated categories `C`, `D`, each compactly generated by a single
object (`SinglyCompactlyGenerated`), with `F` exact and `G` preserving small coproducts.
Then `F` is an equivalence if and only if its restriction `C^c ⥤ D^c` to compact objects
is an equivalence.

Compactness is the paper's additive one (`RelativeWeakApprox.IsCompactAb`), with
`Type v₁`-small coproducts.  "Compactly generated by `G`" is rendered as `G` compact and
`⟨G⟩‾ = C` (`SinglyCompactlyGenerated`); the paper's zero-detection form is equivalent to
it under Stacks 09SN (`RelativeFM.singlyCompactlyGenerated_iff`), and
`RelativeFM.isEquivalence_iff_compactRestriction_isEquivalence_of_tag09SN`
(`FourierMukai/CategoricalPreliminaries/CompactGeneration.lean`) states the lemma in that form.
The paper's restriction to compacts lands in `D^c` by Neeman's Theorem 5.1
(`Adjunction.isCompactAb_leftAdjoint_obj`), which is how `compactRestriction` is built.

Source statement: Suppose $F\colon \mathcal{T} \to \mathcal{S}$ is an exact functor between
triangulated categories which are compactly generated by a single object. Assume $F$ has a right
adjoint $G$ that preserves small coproducts. Then $F$ is an equivalence if, and only if, $F$
restricts to an equivalence $\mathcal{T}^c \to \mathcal{S}^c$. -/
@[paper GL26 "lem:equivalence_or_fully_faithful_via_compacts"]
theorem isEquivalence_iff_compactRestriction_isEquivalence {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
    (GT : C) (hT : SinglyCompactlyGenerated C GT)
    (GS : D) (hS : SinglyCompactlyGenerated D GS)
    [∀ (J : Type v₁), PreservesColimitsOfShape (Discrete J) G]
    [F.CommShift ℤ] [F.IsTriangulated] :
    F.IsEquivalence ↔ (Adjunction.compactRestriction adj).IsEquivalence := by
  let hP := compactObjects_isLocalizingGenerator hT
  let hQ := compactObjects_isLocalizingGenerator hS
  constructor
  · intro hF
    let : F.IsEquivalence := hF
    exact (compactRestrictionEquivalence F).isEquivalence_functor
  · intro h
    let : (Adjunction.compactRestriction adj).IsEquivalence := h
    exact Adjunction.isEquivalence_of_compactRestriction (adj := adj) hP hQ

end Lemma25

end RelativeFM

namespace RelativeFM

open CategoryTheory CategoryTheory.Limits
open RelativeWeakApprox

universe w v v' u u'

noncomputable section

section General

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The morphisms `H ⟶ c.pt` that factor through a single leg of a cofan. -/
def legMaps (H : C) {J : Type w} {X : J → C} (c : Cofan X) : Set (H ⟶ c.pt) :=
  {p | ∃ (j : J) (x : H ⟶ X j), p = x ≫ c.inj j}

/-- Every morphism `H ⟶ c.pt` is a finite sum of morphisms through single legs.
This is the surjectivity half of `⊕ⱼ Hom(H, Xⱼ) → Hom(H, ∐ Xⱼ)`; it makes sense
for an index type in any universe. -/
def FactorsFinitely (H : C) {J : Type w} {X : J → C} (c : Cofan X) : Prop :=
  ∀ q : H ⟶ c.pt, q ∈ AddSubgroup.closure (legMaps H c)

/-- `H` factors finitely through every colimit cofan indexed by `Type w`. -/
def FactorsFinitelyOfSize (H : C) : Prop :=
  ∀ (J : Type w) (X : J → C) (c : Cofan X), IsColimit c → FactorsFinitely H c

/-- Compactness gives finite factorization through coproducts indexed in the
Hom universe. -/
theorem factorsFinitelyOfSize_of_isCompactAb (H : C) [IsCompactAb H] :
    FactorsFinitelyOfSize.{v} H := by
  classical
  intro J X c hc q
  have : PreservesColimitsOfShape (Discrete J) (abCoyoneda H) :=
    preservesColimitsOfShape_of_natIso (abCoyonedaIsoPreadditive H).symm
  let c' : Cofan (fun j => (abCoyoneda H).obj (X j)) :=
    Cofan.mk ((abCoyoneda H).obj c.pt) (fun j => (abCoyoneda H).map (c.inj j))
  have hc' : IsColimit c' :=
    (Cofan.isColimitMapCoconeEquiv (abCoyoneda H) X c)
      (isColimitOfPreserves (abCoyoneda H) hc)
  obtain ⟨z, rfl⟩ := (bijective_abCofanSum_of_isColimit hc').2 q
  induction z using DFinsupp.induction with
  | h0 => simp [(AddSubgroup.closure (legMaps H c)).zero_mem]
  | ha j x z _ _ ih =>
    rw [map_add]
    refine AddSubgroup.add_mem _ (AddSubgroup.subset_closure ?_) ih
    exact ⟨j, x, by rw [abCofanSum_single]; rfl⟩

/-- Conversely, finite factorization through all `Type v` coproducts gives
compactness; injectivity of the comparison map is automatic (coproduct
projections). -/
theorem isCompactAb_of_factorsFinitelyOfSize (H : C) (h : FactorsFinitelyOfSize.{v} H) :
    IsCompactAb H := by
  constructor
  intro J
  classical
  have : PreservesColimitsOfShape (Discrete J) (abCoyoneda H) := by
    have : ∀ (f : J → C), PreservesColimit (Discrete.functor f) (abCoyoneda H) :=
      fun f =>
        { preserves := fun {c} hc => ⟨by
            let g : ∀ j, f j ⟶ c.pt := fun j => c.ι.app (Discrete.mk j)
            let c0 : Cofan f := Cofan.mk c.pt g
            let e : c0 ≅ c := Cocone.ext (Iso.refl _) (by
              intro j
              cases j
              simp [c0, g])
            have hc0 : IsColimit c0 := hc.ofIsoColimit e.symm
            let d : Cofan (fun j => (abCoyoneda H).obj (f j)) :=
              Cofan.mk ((abCoyoneda H).obj c.pt) (fun j => (abCoyoneda H).map (g j))
            have hd : IsColimit d := by
              apply isColimitCofanOfBijectiveAbCofanSum d
              constructor
              · intro x y hxy
                ext j
                let p : c.pt ⟶ f j := coproductProjection g hc0 j
                let post : (H ⟶ c.pt) →+ (H ⟶ f j) := ((abCoyoneda H).map p).hom
                have eval (z : DFinsupp (fun k => H ⟶ f k)) :
                    (abCofanSum d z) ≫ p = z j := by
                  have hz := post.map_dfinsuppSumAddHom z (fun k => (d.inj k).hom)
                  calc
                    (abCofanSum d z) ≫ p =
                        post ((DFinsupp.sumAddHom fun k => (d.inj k).hom) z) := rfl
                    _ = (DFinsupp.sumAddHom fun k => post.comp (d.inj k).hom) z := hz
                    _ = z j := by
                      have hfun : (fun k => post.comp (d.inj k).hom) =
                          Pi.single j (AddMonoidHom.id (H ⟶ f j)) := by
                        funext k
                        by_cases hk : k = j
                        · subst k
                          ext q
                          simp [post, p, d]
                        · ext q
                          simp [post, p, d, hk]
                      rw [hfun, DFinsupp.sumAddHom_piSingle]
                      rfl
                have hz := congrArg (fun q : H ⟶ c.pt => q ≫ p) hxy
                rwa [eval x, eval y] at hz
              · intro q
                have hq : q ∈ (abCofanSum d).hom.range := by
                  refine (AddSubgroup.closure_le _).2 ?_ (h J f c0 hc0 q)
                  rintro _ ⟨j, x, rfl⟩
                  exact ⟨DFinsupp.single j x, by rw [abCofanSum_single]; rfl⟩
                exact hq
            exact (Cofan.isColimitMapCoconeEquiv (abCoyoneda H) f c).symm hd⟩ }
    exact preservesColimitsOfShape_of_discrete _
  exact preservesColimitsOfShape_of_natIso (abCoyonedaIsoPreadditive H)

end General

section Transport

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- Finite factorization is invariant under isomorphism of the source. -/
theorem factorsFinitely_of_iso {H H' : C} (e : H ≅ H') {J : Type w} {X : J → C}
    {c : Cofan X} (h : FactorsFinitely H c) : FactorsFinitely H' c := by
  intro q
  let φ : (H ⟶ c.pt) →+ (H' ⟶ c.pt) :=
    { toFun := fun p => e.inv ≫ p
      map_zero' := comp_zero
      map_add' := fun _ _ => Preadditive.comp_add _ _ _ _ _ _ }
  have hq : q = φ (e.hom ≫ q) := by simp [φ]
  rw [hq, ← AddSubgroup.mem_comap]
  refine (AddSubgroup.closure_le _).2 ?_ (h (e.hom ≫ q))
  rintro _ ⟨j, x, rfl⟩
  refine AddSubgroup.subset_closure ⟨j, e.inv ≫ x, ?_⟩
  simp [φ]

variable {D : Type u'} [Category.{v'} D] [Preadditive D]

/-- Finite factorization through coproducts of a fixed index size is reflected
along an equivalence, even when the two categories have different Hom
universes. -/
theorem factorsFinitelyOfSize_of_equivalence (E : C ≌ D) [E.functor.Additive] (H : C) (H' : D)
    (i : E.functor.obj H ≅ H') (h : FactorsFinitelyOfSize.{w} H') :
    FactorsFinitelyOfSize.{w} H := by
  intro J X c hc q
  let F := E.functor
  let d : Cofan (fun j => F.obj (X j)) := Cofan.mk (F.obj c.pt) (fun j => F.map (c.inj j))
  have hd : IsColimit d :=
    (Cofan.isColimitMapCoconeEquiv F X c) (isColimitOfPreserves F hc)
  have hF : FactorsFinitely (F.obj H) d :=
    factorsFinitely_of_iso i.symm (h J _ d hd)
  let ψ : (F.obj H ⟶ F.obj c.pt) →+ (H ⟶ c.pt) :=
    { toFun := fun p => F.preimage p
      map_zero' := by
        apply F.map_injective
        simp
      map_add' := fun a b => by
        apply F.map_injective
        simp }
  have hq : q = ψ (F.map q) := by simp [ψ]
  rw [hq, ← AddSubgroup.mem_comap]
  refine (AddSubgroup.closure_le _).2 ?_ (hF (F.map q))
  rintro _ ⟨j, x, rfl⟩
  refine AddSubgroup.subset_closure ⟨j, F.preimage x, ?_⟩
  apply F.map_injective
  simp [ψ, d]

end Transport

section Enlarge

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- In a category with `w`-small Hom sets, the nonzero summands of an existing coproduct indexed by
a type in the morphism universe form a `w`-small set. -/
theorem small_nonzeroSupport [LocallySmall.{w} C] {J : Type v} {X : J → C}
    (c : Cofan X) (hc : IsColimit c) :
    Small.{w} {j : J // ¬ IsZero (X j)} := by
  classical
  let T := {j : J // ¬ IsZero (X j)}
  let e : Set T → (c.pt ⟶ c.pt) := fun S =>
    Cofan.IsColimit.desc hc fun j =>
      if h : ¬ IsZero (X j) then (if (⟨j, h⟩ : T) ∈ S then c.inj j else 0) else 0
  have hc' : IsColimit (Cofan.mk c.pt c.inj) :=
    hc.ofIsoColimit (Cocone.ext (Iso.refl _) (by rintro ⟨j⟩; simp; rfl))
  have he : Function.Injective e := by
    intro S S' hSS'
    ext ⟨j, hj⟩
    let p := coproductProjection c.inj hc' j
    have key : ∀ S : Set T, c.inj j ≫ e S ≫ p =
        if (⟨j, hj⟩ : T) ∈ S then 𝟙 _ else 0 := by
      intro S
      rw [← Category.assoc]
      simp only [e, Cofan.IsColimit.fac]
      by_cases hS : (⟨j, hj⟩ : T) ∈ S
      · simp [hS, hj, p]
      · simp [hS, hj]
    have h := (key S).symm.trans
      ((congrArg (fun m => c.inj j ≫ m ≫ p) hSS').trans (key S'))
    have hid : (𝟙 (X j)) ≠ 0 := fun h0 => hj ((IsZero.iff_id_eq_zero _).2 h0)
    by_cases hS : (⟨j, hj⟩ : T) ∈ S <;> by_cases hS' : (⟨j, hj⟩ : T) ∈ S'
    · exact iff_of_true hS hS'
    · rw [ite_eq_left hS, ite_eq_right hS'] at h
      exact absurd h hid
    · rw [ite_eq_right hS, ite_eq_left hS'] at h
      exact absurd h.symm hid
    · exact iff_of_false hS hS'
  have : Small.{w} (Set T) := small_of_injective he
  exact small_of_injective (f := fun t : T => ({t} : Set T)) Set.singleton_injective

omit [Preadditive C] in
/-- Composing a leg with an `eqToHom` along an equality of indices. -/
lemma eqToHom_comp_inj {J : Type v} {X : J → C} (c : Cofan X) {a b : J} (hab : a = b) :
    eqToHom (congrArg X hab) ≫ c.inj b = c.inj a := by
  subst hab
  simp

/-- **Universe enlargement.**  If Hom sets are `w`-small and `Type w`-indexed
coproducts exist, finite factorization through all `Type w` coproducts implies
finite factorization through every coproduct indexed in the Hom universe `v`
that exists: such a coproduct is a retract of the coproduct over its `w`-small
nonzero support (`small_nonzeroSupport`). -/
theorem factorsFinitelyOfSize_enlarge [LocallySmall.{w} C] [HasCoproducts.{w} C]
    (H : C) (h : FactorsFinitelyOfSize.{w} H) : FactorsFinitelyOfSize.{v} H := by
  classical
  intro J X c hc q
  let T := {j : J // ¬ IsZero (X j)}
  have : Small.{w} T := small_nonzeroSupport c hc
  let g : Shrink.{w} T → J := fun k => ((equivShrink T).symm k).1
  let Y : Shrink.{w} T → C := fun k => X (g k)
  let φ : ∐ Y ⟶ c.pt := Sigma.desc fun k => c.inj (g k)
  have hg : ∀ (j : J) (hj : ¬ IsZero (X j)), g (equivShrink T ⟨j, hj⟩) = j := by
    intro j hj
    simp [g]
  let ψ : c.pt ⟶ ∐ Y := Cofan.IsColimit.desc hc fun j =>
    if hj : ¬ IsZero (X j) then
      eqToHom (congrArg X (hg j hj).symm) ≫ Sigma.ι Y (equivShrink T ⟨j, hj⟩)
    else 0
  have hψφ : ψ ≫ φ = 𝟙 c.pt := by
    apply Cofan.IsColimit.hom_ext hc
    intro j
    rw [← Category.assoc, Cofan.IsColimit.fac, Category.comp_id]
    by_cases hj : ¬ IsZero (X j)
    · rw [dite_eq_left hj, Category.assoc, Sigma.ι_comp_desc]
      exact eqToHom_comp_inj c (hg j hj).symm
    · exact (not_not.1 hj).eq_of_src _ _
  let d : Cofan Y := Cofan.mk (∐ Y) (Sigma.ι Y)
  have hd : IsColimit d := coproductIsCoproduct Y
  let post : (H ⟶ ∐ Y) →+ (H ⟶ c.pt) :=
    { toFun := fun p => p ≫ φ
      map_zero' := zero_comp
      map_add' := fun _ _ => Preadditive.add_comp _ _ _ _ _ _ }
  have hq : q = post (q ≫ ψ) := by simp [post, hψφ]
  rw [hq, ← AddSubgroup.mem_comap]
  refine (AddSubgroup.closure_le _).2 ?_ (h _ Y d hd (q ≫ ψ))
  rintro _ ⟨k, x, rfl⟩
  refine AddSubgroup.subset_closure ⟨g k, x, ?_⟩
  simp [post, d, φ]

end Enlarge

end

end RelativeFM
