/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.ObjectProperty.OrthogonalLimits
public import Mathlib.CategoryTheory.Triangulated.Adjunction
public import Mathlib.CategoryTheory.Triangulated.Generators
public import Mathlib.CategoryTheory.Triangulated.Orthogonal
public import TriangulatedCategories.Triangulated
public import TriangulatedCategories.WeakApproximability.CompactAb
import TriangulatedCategories.Basic

/-!
# Lemma 2.5: equivalences of triangulated categories and their compact objects

Lemma 2.5 of

  E. Guisado Villalgordo, P. Lank, *Relative Fourier--Mukai theory for algebraic spaces*:
for an exact functor `F : T ⥤ S` between singly compactly generated
triangulated categories whose right adjoint preserves small coproducts, `F` is an
equivalence if and only if it restricts to an equivalence of compact objects.

**Compactness** is GL26's additive notion, `DCAG.WeakApproximability.IsCompactAb`: the
`AddCommGrpCat`-valued `Hom(X, -)` preserves `Type v₁`-small coproducts.  (The `Type`-valued
`IsCompact` is satisfied by no object of a category with a zero object, so a lemma stated with it is
vacuous; see `library/TriangulatedCategories/Generation/CompactnessRefutation.lean`.  `IsCompact` is
kept only as the refuted notion.)

**Rendering of the hypothesis.** `SinglyCompactlyGenerated C G` is: `G` is compact and `⟨G⟩‾ = C`,
the latter by the universal property of generation under shifts, cones and small coproducts
(`ObjectProperty.IsLocalizingGenerator`).  GL26's definition ("`G` compact and detects zero through
its shifts") is equivalent to it by Stacks 09SN
(`DCAG.CategoricalPreliminaries.singlyCompactlyGenerated_iff`), and
`DCAG.Equivalence.isEquivalence_iff_isEquivalenceOn_compactObjectProperty`
(`library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/Equivalence/Generation.lean`)
states the lemma with GL26's definition; every other
hypothesis is GL26's.

The proof uses [Nee96, Theorem 5.1] and [BDS16, Lemma 2.6 (a)].

Besides the main theorem: `Trinatural.ofNatTrans` and the criterion
`ObjectProperty.isIso_of_localizingGenerator_postcomp_bijective`.

**Compactness and the size of the index type.**  `FactorsFinitely H c` says that every map from `H`
to the point of a cofan `c` is a finite sum of maps through single legs, and
`FactorsFinitelyOfSize.{w} H` that this holds for every colimit cofan indexed by `Type w`.  At the
morphism universe `v` the condition `FactorsFinitelyOfSize.{v} H` implies `IsCompactAb H`
(`isCompactAb_of_factorsFinitelyOfSize`), and in a locally `w`-small category with `w`-small
coproducts it passes from index types in `Type w` to index types in the morphism universe
(`small_nonzeroSupport`, `factorsFinitelyOfSize_enlarge`).

## References

* [GL26, §2.1, Lemma 2.5]
* [BDS16, Lemma 2.6 (a)]
* [Nee96, Theorem 5.1]
* [Stacks, Tag 09SN]
-/

@[expose] public section

namespace DCAG.CategoricalPreliminaries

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

omit [HasZeroObject D] [Preadditive D] [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [Pretriangulated D] [F.IsTriangulated] [G.IsTriangulated] in
/-- The natural transformation underlying the trinatural transformation given by `η` is `η`. -/
@[simp]
theorem toNatTrans_ofNatTrans (η : F ⟶ G) [NatTrans.CommShift η ℤ] :
    (ofNatTrans η).toNatTrans = η := rfl

end Trinatural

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

/-- `P` generates by shifts, cones and coproducts if and only if every localizing property which
contains `P` holds for every object. -/
lemma isLocalizingGenerator_iff {P : ObjectProperty C} :
    IsLocalizingGenerator.{w} P ↔
      ∀ Q : ObjectProperty C, Q.IsTriangulated → Q.IsClosedUnderIsomorphisms →
        (∀ J : Type w, Q.IsClosedUnderColimitsOfShape (Discrete J)) → P ≤ Q → ∀ X, Q X :=
  Iff.rfl

/-- If `P` generates by shifts, cones and small coproducts, then so does every class of objects
which contains `P`. -/
lemma IsLocalizingGenerator.mono {P Q : ObjectProperty C}
    (hP : IsLocalizingGenerator.{w} P) (hPQ : P ≤ Q) :
    IsLocalizingGenerator.{w} Q := by
  intro R hR hRiso hRcolim hQR X
  exact hP R hR hRiso hRcolim (hPQ.trans hQR) X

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
    (fun _ ↦ inferInstance) hle Y (𝟙 Y)
  exact ⟨Y, 0, (shiftFunctorZero C ℤ).symm.app Y, by simp⟩

omit [HasZeroObject C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
  [Preadditive C] in
private lemma bijective_postcomp_shift {P : ObjectProperty C} [P.IsStableUnderShift ℤ]
    {X Y : C} (f : X ⟶ Y)
    (hf : ∀ (A : C), P A → Function.Bijective (fun (a : A ⟶ X) ↦ a ≫ f))
    (A : C) (hA : P A) (n : ℤ) :
    Function.Bijective (fun (a : A ⟶ X⟦n⟧) ↦ a ≫ f⟦n⟧') := by
  let eX : (A⟦-n⟧ ⟶ X) ≃ (A ⟶ X⟦n⟧) :=
    (shiftEquiv C n).symm.toAdjunction.homEquiv A X
  let eY : (A⟦-n⟧ ⟶ Y) ≃ (A ⟶ Y⟦n⟧) :=
    (shiftEquiv C n).symm.toAdjunction.homEquiv A Y
  let φ := fun (a : A ⟶ X⟦n⟧) ↦ a ≫ f⟦n⟧'
  apply (Function.Bijective.of_comp_iff φ eX.bijective).mp
  have hA' : P (A⟦-n⟧) := ObjectProperty.le_shift P (-n) A hA
  have hb : Function.Bijective (fun (a : A⟦-n⟧ ⟶ X) ↦ eY (a ≫ f)) :=
    eY.bijective.comp (hf _ hA')
  have hs (a : A⟦-n⟧ ⟶ X) : eY (a ≫ f) = eX a ≫ f⟦n⟧' :=
    CategoryTheory.Adjunction.homEquiv_naturality_right
      (shiftEquiv C n).symm.toAdjunction a f
  convert hb using 1
  funext a
  simpa [φ] using (hs a).symm

/-- In a pretriangulated category, let `P` be stable under shifts and detect zero objects
(`Hom(A, Y) = 0` for all `A ∈ P` implies `Y ≅ 0`).  Then a morphism `f` is an isomorphism as
soon as postcomposition with `f` is bijective on maps out of every object of `P`: the cone of `f`
receives only zero maps from `P`. -/
theorem isIso_of_postcomp_bijective_of_detectsZero
    {P : ObjectProperty C} [P.IsStableUnderShift ℤ]
    (hP : ∀ Y : C, P.rightOrthogonal Y → IsZero Y) {X Y : C} (f : X ⟶ Y)
    (hf : ∀ (A : C), P A → Function.Bijective (fun (a : A ⟶ X) ↦ a ≫ f)) :
    IsIso f := by
  obtain ⟨Z, g, h, hT⟩ := distinguished_cocone_triangle f
  apply (Triangle.isZero₃_iff_isIso₁ _ hT).1
  apply hP
  intro A a hA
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

/-- If `P` localizing generates, a morphism is an isomorphism whenever
postcomposition with it is bijective on maps out of every object of `P`. -/
theorem isIso_of_localizingGenerator_postcomp_bijective
    {P : ObjectProperty C} [P.IsStableUnderShift ℤ]
    (hP : IsLocalizingGenerator.{w} P) {X Y : C} (f : X ⟶ Y)
    (hf : ∀ (A : C), P A → Function.Bijective (fun (a : A ⟶ X) ↦ a ≫ f)) :
    IsIso f :=
  isIso_of_postcomp_bijective_of_detectsZero (fun _ hY ↦ hP.isZero_of_rightOrthogonal hY) f hf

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
  have : IsIso (Functor.whiskerLeft K η.toNatTrans) := (NatTrans.isIso_iff_isIso_app _).2 hK
  exact isIso_app_coconePt_of_preservesColimit K η.toNatTrans _ (colimit.isColimit K)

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

Here `P` and `Q` may be arbitrary localizing generating classes; their objects need not be
compact. -/
private theorem isEquivalence_of_unit_counit_on_localizingGenerators
    (hP : ObjectProperty.IsLocalizingGenerator.{w} P)
    (hQ : ObjectProperty.IsLocalizingGenerator.{w} Q)
    [∀ (J : Type w), PreservesColimitsOfShape (Discrete J) G]
    (hunit : ∀ X, P X → IsIso (adj.unit.app X))
    (hcounit : ∀ Y, Q Y → IsIso (adj.counit.app Y)) : F.IsEquivalence := by
  let := adj.rightAdjointCommShift ℤ
  let := adj.commShift_of_leftAdjoint ℤ
  let : adj.IsTriangulated := Adjunction.IsTriangulated.mk' adj
  let := adj.isLeftAdjoint
  let η := Trinatural.ofNatTrans adj.unit
  let ε := Trinatural.ofNatTrans adj.counit
  have hη : ∀ X, IsIso (adj.unit.app X) := by
    intro X
    refine (Trinatural.isoLocus_def η X).1 <| hP η.isoLocus inferInstance inferInstance
      (fun J ↦ Trinatural.isoLocus_isClosedUnderColimitsOfShape η (Discrete J))
      (fun X hX ↦ (Trinatural.isoLocus_def η X).2 (hunit X hX)) X
  have hε : ∀ Y, IsIso (adj.counit.app Y) := by
    intro Y
    refine (Trinatural.isoLocus_def ε Y).1 <| hQ ε.isoLocus inferInstance inferInstance
      (fun J ↦ Trinatural.isoLocus_isClosedUnderColimitsOfShape ε (Discrete J))
      (fun Y hY ↦ (Trinatural.isoLocus_def ε Y).2 (hcounit Y hY)) Y
  let : ∀ Y, IsIso (adj.counit.app Y) := hε
  exact adj.toEquivalence.isEquivalence_functor

end Adjunction

/-! ### Restriction of an adjunction to full subcategories -/

section Restriction

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  {P : ObjectProperty C} {Q : ObjectProperty D}

/-- The functor `P ⥤ Q` between full subcategories induced by a functor `F` that sends `P` into
`Q`. -/
def ObjectProperty.restrictFunctor (F : C ⥤ D) (hF : ∀ X, P X → Q (F.obj X)) :
    P.FullSubcategory ⥤ Q.FullSubcategory :=
  Q.lift (P.ι ⋙ F) fun X ↦ hF X.obj X.property

/-- `F` restricts to an equivalence of `P` with `Q` if and only if it sends `P` into `Q` and the
restricted functor is an equivalence. -/
theorem isEquivalenceOn_iff_exists_restrictFunctor (F : C ⥤ D) :
    IsEquivalenceOn P Q F ↔
      ∃ hF : ∀ X, P X → Q (F.obj X), (ObjectProperty.restrictFunctor F hF).IsEquivalence :=
  isEquivalenceOn_iff_exists

/-- The restriction of `F` to full subcategories, seen in the ambient category, is `F`. -/
def ObjectProperty.restrictFunctorCompι (F : C ⥤ D) (hF : ∀ X, P X → Q (F.obj X)) :
    P.ι ⋙ F ≅ ObjectProperty.restrictFunctor F hF ⋙ Q.ι :=
  Iso.refl _

namespace Adjunction

variable {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
  (hF : ∀ X, P X → Q (F.obj X)) (hG : ∀ Y, Q Y → P (G.obj Y))

/-- If `F` sends `P` into `Q` and `G` sends `Q` into `P`, the adjunction `F ⊣ G` restricts to the
full subcategories. -/
noncomputable def restrict :
    ObjectProperty.restrictFunctor F hF ⊣ ObjectProperty.restrictFunctor G hG :=
  adj.restrictFullyFaithful P.fullyFaithfulι Q.fullyFaithfulι
    (ObjectProperty.restrictFunctorCompι F hF) (ObjectProperty.restrictFunctorCompι G hG)

include hG in
/-- If `F` restricts to an equivalence `P ⥤ Q` and `G` sends `Q` into `P`, the unit of `F ⊣ G` is an
isomorphism at every object of `P`: up to isomorphism it is the unit of the restricted
adjunction. -/
theorem isIso_unit_app_of_restrict [(ObjectProperty.restrictFunctor F hF).IsEquivalence]
    {X : C} (hX : P X) : IsIso (adj.unit.app X) := by
  let X' : P.FullSubcategory := ⟨X, hX⟩
  have h := Functor.map_isIso P.ι ((restrict adj hF hG).unit.app X')
  have e : P.ι.map ((restrict adj hF hG).unit.app X') = _ :=
    adj.map_restrictFullyFaithful_unit_app P.fullyFaithfulι Q.fullyFaithfulι
      (ObjectProperty.restrictFunctorCompι F hF) (ObjectProperty.restrictFunctorCompι G hG) X'
  rw [e] at h
  exact (isIso_comp_right_iff _ _).1 h

include hG in
/-- If `F` restricts to an equivalence `P ⥤ Q` and `G` sends `Q` into `P`, the counit of `F ⊣ G` is
an isomorphism at every object of `Q`: up to isomorphism it is the counit of the restricted
adjunction. -/
theorem isIso_counit_app_of_restrict [(ObjectProperty.restrictFunctor F hF).IsEquivalence]
    {Y : D} (hY : Q Y) : IsIso (adj.counit.app Y) := by
  have := (restrict adj hF hG).isEquivalence_right_of_isEquivalence_left
  let Y' : Q.FullSubcategory := ⟨Y, hY⟩
  have h := Functor.map_isIso Q.ι ((restrict adj hF hG).counit.app Y')
  have e : Q.ι.map ((restrict adj hF hG).counit.app Y') = _ :=
    adj.map_restrictFullyFaithful_counit_app P.fullyFaithfulι Q.fullyFaithfulι
      (ObjectProperty.restrictFunctorCompι F hF) (ObjectProperty.restrictFunctorCompι G hG) Y'
  rw [e, ← Category.assoc] at h
  exact (isIso_comp_left_iff _ _).1 h

variable [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

include adj in
/-- **[BDS16, Lemma 2.6 (a)]**: let `F ⊣ G` be an adjunction with `C` triangulated, let `P` be a
shift-stable class of objects of `C` that detects zero objects, and let `F` send `P` into `Q`.  If
the restriction `P ⥤ Q` of `F` has a right adjoint `G₀`, then `G` sends `Q` into `P`, and its
restriction is isomorphic to `G₀`.  For `Y` in `Q`, `Hom(A, G₀Y) ≅ Hom(FA, Y) ≅ Hom(A, GY)` for
every `A` in `P`, so `G₀Y ≅ GY`.  In the source `P` and `Q` are the compact objects, and `C` is
generated by its compact objects. -/
@[paper BDS16 "2.6" "(a)"]
theorem exists_restrictFunctor_iso_of_adjunction [P.IsStableUnderShift ℤ]
    [P.IsClosedUnderIsomorphisms] (hP : ∀ Y : C, P.rightOrthogonal Y → IsZero Y)
    {G₀ : Q.FullSubcategory ⥤ P.FullSubcategory}
    (a : ObjectProperty.restrictFunctor F hF ⊣ G₀) :
    ∃ hG : ∀ Y, Q Y → P (G.obj Y), Nonempty (ObjectProperty.restrictFunctor G hG ≅ G₀) := by
  have hG : ∀ Y, Q Y → P (G.obj Y) := by
    intro Y hY
    let Y' : Q.FullSubcategory := ⟨Y, hY⟩
    let φ : (G₀.obj Y').obj ⟶ G.obj Y := adj.homEquiv _ Y (a.counit.app Y').hom
    have hφ : IsIso φ := by
      apply ObjectProperty.isIso_of_postcomp_bijective_of_detectsZero hP
      intro A hA
      let A' : P.FullSubcategory := ⟨A, hA⟩
      let e : (A ⟶ (G₀.obj Y').obj) ≃ (A ⟶ G.obj Y) :=
        (P.fullyFaithfulι.homEquiv (X := A') (Y := G₀.obj Y')).symm.trans <|
          (a.homEquiv A' Y').symm.trans <|
            (Q.fullyFaithfulι.homEquiv (Y := Y')).trans (adj.homEquiv A Y)
      convert e.bijective using 1
      funext f
      exact (adj.homEquiv_naturality_left f (a.counit.app Y').hom).symm
    exact P.prop_of_iso (asIso φ) (G₀.obj Y').property
  exact ⟨hG, ⟨(restrict adj hF hG).rightAdjointUniq a⟩⟩

end Adjunction

end Restriction

section TypeValuedCompactness

variable {C : Type u₁} [Category.{v₁} C]

/-- The `Type`-valued compactness: the covariant Hom functor `Hom(X, -) : C ⥤ Type v₁`
preserves coproducts indexed by types in universe `w`.

A coproduct in `Type` is a disjoint union, so in any category with a zero object no object
satisfies it (`DCAG.CategoricalPreliminaries.not_isCompact_of_hasZeroObject`,
`library/TriangulatedCategories/Generation/CompactnessRefutation.lean`). The definition is kept only
for
that refutation.  Compactness in [GL26] and [LP26] is
the additive notion `DCAG.WeakApproximability.IsCompactAb`
(`library/TriangulatedCategories/WeakApproximability/Defs.lean`), used in Lemmas 2.4 and 2.5 below.
-/
def IsCompact (X : C) : Prop :=
  ∀ (J : Type w) (K : Discrete J ⥤ C),
    PreservesColimit K (coyoneda.obj (Opposite.op X))

/-- `X` is compact in the sense of `Type`-valued functors if and only if `Hom(X, -)` preserves the
colimit of every functor from a discrete category. -/
theorem isCompact_iff {X : C} :
    IsCompact.{w} X ↔ ∀ (J : Type w) (K : Discrete J ⥤ C),
      PreservesColimit K (coyoneda.obj (Opposite.op X)) :=
  Iff.rfl

end TypeValuedCompactness

section CompactObjects

open DCAG.WeakApproximability

variable {C D : Type u₁} [Category.{v₁} C] [Category.{v₁} D] [Preadditive C] [Preadditive D]

/-- The object property of compact objects (GL26 §2.1, `T^c`): objects `X` whose additive
Hom functor `Hom(X, -) : C ⥤ AddCommGrpCat` preserves `Type v₁`-small coproducts
(`DCAG.WeakApproximability.IsCompactAb`), i.e. `⊕ᵢ Hom(X, Eᵢ) ≅ Hom(X, ∐ᵢ Eᵢ)`. -/
def compactObjects : ObjectProperty C := fun X ↦ IsCompactAb.{v₁} X

/-- `X` is in the class of compact objects if and only if it is compact. -/
theorem compactObjects_iff {X : C} : compactObjects X ↔ IsCompactAb.{v₁} X :=
  Iff.rfl

instance : (compactObjects (C := C)).IsClosedUnderIsomorphisms where
  of_iso e hX := isCompactAb_of_iso e hX

instance [HasShift C ℤ] [∀ (n : ℤ), (shiftFunctor C n).Additive] :
    (compactObjects (C := C)).IsStableUnderShift ℤ where
  isStableUnderShiftBy n := ⟨fun X hX ↦ isCompactAb_shift X n hX⟩

/-- An additive equivalence sends compact objects to compact objects. -/
lemma isCompactAb_obj_of_isEquivalence {X : C} (F : C ⥤ D) [F.IsEquivalence] [F.Additive]
    (hX : IsCompactAb.{v₁} X) : IsCompactAb.{v₁} (F.obj X) :=
  have : F.asEquivalence.functor.Additive := ‹F.Additive›
  (isCompactAb_functor_obj_iff F.asEquivalence X).2 hX

/-- For an additive equivalence `F`, the object `F(X)` is compact if and only if `X` is. -/
lemma isCompactAb_obj_iff_of_isEquivalence (F : C ⥤ D) [F.IsEquivalence] [F.Additive]
    (X : C) : IsCompactAb.{v₁} (F.obj X) ↔ IsCompactAb.{v₁} X :=
  have : F.asEquivalence.functor.Additive := ‹F.Additive›
  isCompactAb_functor_obj_iff F.asEquivalence X

/-- For an additive equivalence `F : C ⥤ D`, the objects of `C` whose image under `F` is compact are
the compact objects of `C`. -/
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

namespace Adjunction

/-- The functor between the full subcategories of compact objects induced by an additive
left adjoint whose right adjoint preserves small coproducts. -/
def compactRestriction {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [F.Additive]
    [∀ (J : Type v₁), PreservesColimitsOfShape (Discrete J) G] :
    (compactObjects (C := C)).FullSubcategory ⥤ (compactObjects (C := D)).FullSubcategory :=
  have : G.Additive := adj.right_adjoint_additive
  ObjectProperty.restrictFunctor F fun _ hX ↦ isCompactAb_leftAdjoint_obj adj hX

end Adjunction

end CompactObjects

section Lemma25

open DCAG.WeakApproximability

variable {C D : Type u₁} [Category.{v₁} C] [Category.{v₁} D]
  [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [Preadditive C] [Preadditive D]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]

/-- "`C` is compactly generated by the single object `G`" (GL26 §2.1, the hypothesis of
**Lemma 2.5**, `lem:equivalence_or_fully_faithful_via_compacts`): `G` is compact in the
additive sense (`DCAG.WeakApproximability.IsCompactAb`) and `⟨G⟩‾ = C`, i.e. every
triangulated, isomorphism-closed property closed under small (`Type v₁`-indexed)
coproducts and containing `G` holds everywhere.

GL26's definition is "`G` is compact and `Hom(G⟦n⟧, E) = 0` for all `n` implies `E ≅ 0`".  By Stacks
09SN the two agree (`DCAG.CategoricalPreliminaries.singlyCompactlyGenerated_iff`), and
`DCAG.Equivalence.isEquivalence_iff_isEquivalenceOn_compactObjectProperty`
states Lemma 2.5 with GL26's definition. -/
def SinglyCompactlyGenerated (C : Type u₁) [Category.{v₁} C]
    [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C] (G : C) : Prop :=
  IsCompactAb.{v₁} G ∧ ObjectProperty.IsLocalizingGenerator.{v₁} (ObjectProperty.singleton G)

/-- If `C` is compactly generated by a single object, then the compact objects of `C` generate it by
shifts, cones and small coproducts. -/
lemma compactObjects_isLocalizingGenerator {G : C} (hG : SinglyCompactlyGenerated C G) :
    ObjectProperty.IsLocalizingGenerator.{v₁} (compactObjects (C := C)) := by
  apply hG.2.mono
  intro X hX
  have hGX : G = X := by simpa [ObjectProperty.singleton_iff] using hX
  rw [← hGX]
  exact hG.1

namespace Adjunction

variable {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)

/-- The converse implication in **Lemma 2.5**, using the localizing-envelope
formulation of compact generation: `F` preserves compact objects because `G` preserves small
coproducts (Neeman 1996, Theorem 5.1), and `G` preserves them by [BDS16, Lemma 2.6 (a)]. -/
theorem isEquivalence_of_compactRestriction [F.Additive]
    [∀ (J : Type v₁), PreservesColimitsOfShape (Discrete J) G]
    [h : (compactRestriction adj).IsEquivalence]
    (hP : ObjectProperty.IsLocalizingGenerator.{v₁} (compactObjects (C := C)))
    (hQ : ObjectProperty.IsLocalizingGenerator.{v₁} (compactObjects (C := D)))
    [F.CommShift ℤ] [F.IsTriangulated] : F.IsEquivalence := by
  have : G.Additive := adj.right_adjoint_additive
  have hF : ∀ X : C, compactObjects X → compactObjects (F.obj X) := fun _ hX ↦
    isCompactAb_leftAdjoint_obj adj hX
  have : (ObjectProperty.restrictFunctor F hF).IsEquivalence := h
  obtain ⟨hG, -⟩ := exists_restrictFunctor_iso_of_adjunction adj hF
    (fun _ hY ↦ hP.isZero_of_rightOrthogonal hY) (CategoryTheory.Adjunction.ofIsLeftAdjoint _)
  exact isEquivalence_of_unit_counit_on_localizingGenerators adj hP hQ
    (fun _ hX ↦ isIso_unit_app_of_restrict adj hF hG hX)
    fun _ hY ↦ isIso_counit_app_of_restrict adj hF hG hY

end Adjunction

/-- **Lemma 2.5** (`lem:equivalence_or_fully_faithful_via_compacts`), for generation as a localizing
subcategory and direct sums indexed by the Hom universe.  Let `F ⊣ G` be an adjunction between
triangulated categories `C`, `D`, each compactly generated by a single object
(`SinglyCompactlyGenerated`), with `F` exact and `G` preserving small coproducts.  Then `F` is an
equivalence if and only if its restriction `C^c ⥤ D^c` to compact objects is an equivalence.

Compactness is GL26's additive one (`DCAG.WeakApproximability.IsCompactAb`), with
`Type v₁`-small coproducts.  "Compactly generated by `G`" is rendered as `G` compact and `⟨G⟩‾ = C`
(`SinglyCompactlyGenerated`); GL26's zero-detection form is equivalent to it by Stacks 09SN
(`DCAG.CategoricalPreliminaries.singlyCompactlyGenerated_iff`), and
`DCAG.Equivalence.isEquivalence_iff_isEquivalenceOn_compactObjectProperty`
states the lemma in that form.
GL26's restriction to compacts lands in `D^c` by Neeman's Theorem 5.1
(`DCAG.WeakApproximability.isCompactAb_leftAdjoint_obj`), which is how `compactRestriction`
is built.

Source statement: Suppose $F\colon \mathcal{T} \to \mathcal{S}$ is an exact functor between
triangulated categories which are compactly generated by a single object. Assume $F$ has a right
adjoint $G$ that preserves small coproducts. Then $F$ is an equivalence if, and only if, $F$
restricts to an equivalence $\mathcal{T}^c \to \mathcal{S}^c$. -/
@[paper GL26 "lem:equivalence_or_fully_faithful_via_compacts"
  "generation as a localizing subcategory"]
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
    exact (compactRestrictionEquivalence F).isEquivalence_functor
  · intro h
    exact Adjunction.isEquivalence_of_compactRestriction (adj := adj) hP hQ

end Lemma25

end DCAG.CategoricalPreliminaries

namespace DCAG.CategoricalPreliminaries

open CategoryTheory CategoryTheory.Limits
open DCAG.WeakApproximability

universe w v u

noncomputable section

section General

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The morphisms `H ⟶ c.pt` that factor through a single leg of a cofan. -/
def legMaps (H : C) {J : Type w} {X : J → C} (c : Cofan X) : Set (H ⟶ c.pt) :=
  {p | ∃ (j : J) (x : H ⟶ X j), p = x ≫ c.inj j}

omit [Preadditive C] in
/-- A morphism is in `legMaps H c` if and only if it factors through a leg of `c`. -/
theorem mem_legMaps_iff {H : C} {J : Type w} {X : J → C} {c : Cofan X} {p : H ⟶ c.pt} :
    p ∈ legMaps H c ↔ ∃ (j : J) (x : H ⟶ X j), p = x ≫ c.inj j :=
  .rfl

/-- Every morphism `H ⟶ c.pt` is a finite sum of morphisms through single legs.
This is the surjectivity half of `⊕ⱼ Hom(H, Xⱼ) → Hom(H, ∐ Xⱼ)`; it makes sense
for an index type in any universe. -/
def FactorsFinitely (H : C) {J : Type w} {X : J → C} (c : Cofan X) : Prop :=
  ∀ q : H ⟶ c.pt, q ∈ AddSubgroup.closure (legMaps H c)

/-- `H` factors finitely through every colimit cofan indexed by `Type w`. -/
def FactorsFinitelyOfSize (H : C) : Prop :=
  ∀ (J : Type w) (X : J → C) (c : Cofan X), IsColimit c → FactorsFinitely H c

/-- `H` factors finitely through every colimit cofan indexed by `Type w` if and only if every
morphism from `H` to the point of such a cofan is a finite sum of morphisms through single legs. -/
theorem factorsFinitelyOfSize_iff {H : C} :
    FactorsFinitelyOfSize.{w} H ↔ ∀ (J : Type w) (X : J → C) (c : Cofan X), IsColimit c →
      ∀ q : H ⟶ c.pt, q ∈ AddSubgroup.closure (legMaps H c) :=
  .rfl

/-- If every morphism from `H` to a coproduct of the family `f` factors finitely, then the
`Ab`-valued functor `Hom(H, -)` preserves the coproducts of `f`. -/
private theorem preservesColimit_abCoyoneda_of_factorsFinitely (H : C) {J : Type v} {f : J → C}
    (h : ∀ c : Cofan f, IsColimit c → FactorsFinitely H c) :
    PreservesColimit (Discrete.functor f) (abCoyoneda H) where
  preserves {c} hc := by
    classical
    let g : ∀ j, f j ⟶ c.pt := fun j ↦ c.ι.app (Discrete.mk j)
    have hc₀ : IsColimit (Cofan.mk c.pt g) :=
      hc.ofIsoColimit (Cocone.ext (Iso.refl _) (by rintro ⟨j⟩; simp [g]))
    let d : Cofan (fun j ↦ (abCoyoneda H).obj (f j)) :=
      Cofan.mk ((abCoyoneda H).obj c.pt) (fun j ↦ (abCoyoneda H).map (g j))
    have hd : IsColimit d := by
      refine isColimitCofanOfBijectiveAbCofanSum d
        ⟨injective_abCofanSum_of_isColimit H g hc₀, fun q ↦ ?_⟩
      have hq : q ∈ (abCofanSum d).hom.range := by
        refine (AddSubgroup.closure_le _).2 ?_ (h _ hc₀ q)
        rintro _ ⟨j, x, rfl⟩
        exact ⟨DFinsupp.single j x, abCofanSum_single d j x⟩
      exact hq
    exact ⟨(Cofan.isColimitMapCoconeEquiv (abCoyoneda H) f c).symm hd⟩

/-- Finite factorization through all `Type v` coproducts gives
compactness; injectivity of the comparison map is automatic (coproduct
projections). -/
theorem isCompactAb_of_factorsFinitelyOfSize (H : C) (h : FactorsFinitelyOfSize.{v} H) :
    IsCompactAb.{v} H := by
  refine (isCompactAb_iff_preservesColimitsOfShape H).2 fun J ↦ ?_
  have (f : J → C) : PreservesColimit (Discrete.functor f) (abCoyoneda H) :=
    preservesColimit_abCoyoneda_of_factorsFinitely H (h J f)
  have : PreservesColimitsOfShape (Discrete J) (abCoyoneda H) :=
    preservesColimitsOfShape_of_discrete _
  exact preservesColimitsOfShape_of_natIso (abCoyonedaIsoPreadditive H)

end General

section Enlarge

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- In a category with `w`-small Hom sets, the nonzero summands of an existing coproduct indexed by
a type in the morphism universe form a `w`-small set. -/
theorem small_nonzeroSupport [LocallySmall.{w} C] {J : Type v} {X : J → C}
    (c : Cofan X) (hc : IsColimit c) :
    Small.{w} {j : J // ¬ IsZero (X j)} := by
  classical
  let T := {j : J // ¬ IsZero (X j)}
  let e : Set T → (c.pt ⟶ c.pt) := fun S ↦
    Cofan.IsColimit.desc hc fun j ↦
      if h : ¬ IsZero (X j) then (if (⟨j, h⟩ : T) ∈ S then c.inj j else 0) else 0
  have hc' : IsColimit (Cofan.mk c.pt c.inj) :=
    hc.ofIsoColimit (Cocone.ext (Iso.refl _) (fun _ ↦ Category.comp_id _))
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
      ((congrArg (fun m ↦ c.inj j ≫ m ≫ p) hSS').trans (key S'))
    have hid : (𝟙 (X j)) ≠ 0 := fun h0 ↦ hj ((IsZero.iff_id_eq_zero _).2 h0)
    refine ⟨fun hS ↦ by_contra fun hS' ↦ hid ?_, fun hS' ↦ by_contra fun hS ↦ hid ?_⟩
    · simpa [hS, hS'] using h
    · simpa [hS, hS'] using h.symm
  have : Small.{w} (Set T) := small_of_injective he
  exact small_of_injective (f := fun t : T ↦ ({t} : Set T)) Set.singleton_injective

omit [Preadditive C] in
/-- Composing a leg with an `eqToHom` along an equality of indices. -/
private lemma eqToHom_comp_inj {J : Type v} {X : J → C} (c : Cofan X) {a b : J} (hab : a = b) :
    eqToHom (congrArg X hab) ≫ c.inj b = c.inj a := by
  subst hab
  simp

/-- A coproduct is a retract of the coproduct over its nonzero support, indexed by any type `K` in
bijection with it: the morphism from the coproduct of the nonzero summands has a section. -/
private theorem exists_comp_desc_nonzeroSupport_eq_id {J : Type v} {X : J → C} {c : Cofan X}
    (hc : IsColimit c) {K : Type w} (e : {j : J // ¬ IsZero (X j)} ≃ K)
    [HasCoproduct fun k ↦ X (e.symm k)] :
    ∃ ψ : c.pt ⟶ ∐ fun k ↦ X (e.symm k),
      ψ ≫ Sigma.desc (fun k ↦ c.inj (e.symm k).1) = 𝟙 c.pt := by
  classical
  have hg (j : J) (hj : ¬ IsZero (X j)) : (e.symm (e ⟨j, hj⟩)).1 = j := by simp
  refine ⟨Cofan.IsColimit.desc hc fun j ↦
    if hj : ¬ IsZero (X j) then
      eqToHom (congrArg X (hg j hj).symm) ≫ Sigma.ι (fun k ↦ X (e.symm k)) (e ⟨j, hj⟩)
    else 0, Cofan.IsColimit.hom_ext hc _ _ fun j ↦ ?_⟩
  rw [← Category.assoc, Cofan.IsColimit.fac, Category.comp_id]
  by_cases hj : ¬ IsZero (X j)
  · rw [dite_eq_left hj, Category.assoc, Sigma.ι_comp_desc]
    exact eqToHom_comp_inj c (hg j hj).symm
  · exact (not_not.1 hj).eq_of_src _ _

/-- **Universe enlargement.**  If Hom sets are `w`-small and `Type w`-indexed
coproducts exist, finite factorization through all `Type w` coproducts implies
finite factorization through every coproduct indexed in the Hom universe `v`
that exists: such a coproduct is a retract of the coproduct over its `w`-small
nonzero support (`small_nonzeroSupport`). -/
theorem factorsFinitelyOfSize_enlarge [LocallySmall.{w} C] [HasCoproducts.{w} C]
    (H : C) (h : FactorsFinitelyOfSize.{w} H) : FactorsFinitelyOfSize.{v} H := by
  classical
  intro J X c hc q
  have : Small.{w} {j : J // ¬ IsZero (X j)} := small_nonzeroSupport c hc
  let g : Shrink.{w} {j : J // ¬ IsZero (X j)} → J := fun k ↦ ((equivShrink _).symm k).1
  let Y : Shrink.{w} {j : J // ¬ IsZero (X j)} → C := fun k ↦ X (g k)
  let φ : ∐ Y ⟶ c.pt := Sigma.desc fun k ↦ c.inj (g k)
  obtain ⟨ψ, hψφ⟩ : ∃ ψ : c.pt ⟶ ∐ Y, ψ ≫ φ = 𝟙 c.pt :=
    exists_comp_desc_nonzeroSupport_eq_id hc (equivShrink _)
  let d : Cofan Y := Cofan.mk (∐ Y) (Sigma.ι Y)
  have hd : IsColimit d := coproductIsCoproduct Y
  let post : (H ⟶ ∐ Y) →+ (H ⟶ c.pt) :=
    { toFun := fun p ↦ p ≫ φ
      map_zero' := zero_comp
      map_add' := fun _ _ ↦ Preadditive.add_comp _ _ _ _ _ _ }
  have hq : q = post (q ≫ ψ) := by simp [post, hψφ]
  rw [hq, ← AddSubgroup.mem_comap]
  refine (AddSubgroup.closure_le _).2 ?_ (h _ Y d hd (q ≫ ψ))
  rintro _ ⟨k, x, rfl⟩
  refine AddSubgroup.subset_closure ⟨g k, x, ?_⟩
  simp [post, d, φ]

end Enlarge

end

end DCAG.CategoricalPreliminaries
