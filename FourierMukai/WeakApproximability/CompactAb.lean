/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.WeakApproximability.Compactness
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.Data.DFinsupp.BigOperators
public import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
public import Mathlib.Algebra.Category.Grp.Biproducts

/-!
# `Ab`-valued compactness

LP26's compactness of an object `H` of a preadditive category is that the covariant Hom functor
`Hom(H, -)`, taken with values in abelian groups (`CategoryTheory.preadditiveCoyoneda`), preserves
small coproducts.  This file develops that notion, `IsCompactAb`.

## Why the `Ab` rendering

The *`Type`-valued* `coyoneda` preserves the same coproducts for no object of a category with a zero
object (`FourierMukai.CategoricalPreliminaries.not_isCompact_of_hasZeroObject`): a `Type`-valued
coproduct is a disjoint union, so every morphism `H ⟶ ∐ X_j` would factor through exactly one
summand, whereas the `Ab`-valued coproduct is the direct sum.  `IsCompactAb` is closed under binary
biproducts, since finite biproducts commute with small coproducts in `AddCommGrpCat`.  This is what
allows `G = G'⟦m⟧ ⊞ j_!G_U` to be compact without an extra hypothesis, i.e. it is the rendering used
in Lemma 4.3(2).

## Main results

* `IsCompactAb` and its invariance under isomorphisms and shifts;
* `isCompactAb_biprod`: compactness of a binary biproduct from its summands;
* `preservesColimitsOfShape_abPair`: the pointwise product of two coproduct-preserving
  `AddCommGrpCat`-valued functors preserves coproducts;
* `isCompactAb_of_fullyFaithful`: compactness descends along a fully faithful additive functor
  that preserves coproducts.

## References

* [LP26, §2.1.2]
-/

@[expose] public section

namespace FourierMukai.WeakApproximability

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated

universe w v u u'

/-- The canonical additive map from the finite-support direct sum to the point of a
cocone in `AddCommGrpCat`. -/
noncomputable def abCofanSum {J : Type v} [DecidableEq J] {f : J → AddCommGrpCat.{v}}
    (c : Cofan f) :
    AddCommGrpCat.of (DFinsupp (fun j ↦ f j)) ⟶ c.pt :=
  AddCommGrpCat.ofHom (DFinsupp.sumAddHom fun j ↦ (c.inj j).hom)

/-- The map from the direct sum to the point of a cofan of abelian groups sends an element `x` of
the summand `j` to its image under the leg of the cofan at `j`. -/
@[simp]
lemma abCofanSum_single {J : Type v} [DecidableEq J] {f : J → AddCommGrpCat.{v}} (c : Cofan f)
    (j : J) (x : f j) : abCofanSum c (DFinsupp.single j x) = c.inj j x := by
  classical
  exact DFinsupp.sumAddHom_single _ _ _

/-- A discrete cocone of abelian groups is a colimit as soon as its canonical
map from the finite-support direct sum is bijective. -/
noncomputable def isColimitCofanOfBijectiveAbCofanSum {J : Type v} [DecidableEq J]
    {f : J → AddCommGrpCat.{v}} (c : Cofan f)
    (h : Function.Bijective (abCofanSum c)) : IsColimit c := by
  let e : DFinsupp (fun j ↦ f j) ≃+ c.pt := AddEquiv.ofBijective _ h
  refine Cofan.IsColimit.mk c
    (fun s ↦ AddCommGrpCat.ofHom
      ((DFinsupp.sumAddHom fun j ↦ (s.inj j).hom).comp e.symm.toAddMonoidHom)) ?_ ?_
  · intro s j
    ext x
    simp only [ConcreteCategory.comp_apply, AddCommGrpCat.hom_ofHom,
      AddMonoidHom.comp_apply]
    rw [← abCofanSum_single c j x]
    change (DFinsupp.sumAddHom fun k ↦ (s.inj k).hom)
      (e.symm (abCofanSum c (DFinsupp.single j x))) = s.inj j x
    rw [show abCofanSum c (DFinsupp.single j x) = e (DFinsupp.single j x) from rfl,
      e.symm_apply_apply]
    exact DFinsupp.sumAddHom_single _ _ _
  · intro s m hm
    ext y
    obtain ⟨x, rfl⟩ := h.2 y
    have hm' : m.hom.comp (DFinsupp.sumAddHom fun j ↦ (c.inj j).hom) =
        DFinsupp.sumAddHom fun j ↦ (s.inj j).hom := by
      apply DFinsupp.addHom_ext
      intro j x
      simp only [AddMonoidHom.comp_apply, DFinsupp.sumAddHom_single]
      simpa only [ConcreteCategory.comp_apply] using ConcreteCategory.congr_hom (hm j) x
    change m (abCofanSum c x) = (DFinsupp.sumAddHom fun j ↦ (s.inj j).hom)
      (e.symm (abCofanSum c x))
    rw [show abCofanSum c x = e x from rfl, e.symm_apply_apply]
    change m (DFinsupp.sumAddHom (fun j ↦ (c.inj j).hom) x) = _
    simpa only [AddMonoidHom.comp_apply] using DFunLike.congr_fun hm' x

section Cofan

/-- The finite-support direct sum, viewed as a cofan of abelian groups. -/
noncomputable def dfinsuppCofan {J : Type v} [DecidableEq J]
    (f : J → AddCommGrpCat.{v}) : Cofan f :=
  Cofan.mk (AddCommGrpCat.of (DFinsupp (fun j ↦ f j)))
    (fun j ↦ AddCommGrpCat.ofHom (DFinsupp.singleAddHom (fun j ↦ f j) j))

/-- The direct-sum comparison map of a colimit cocone is bijective. -/
lemma bijective_abCofanSum_of_isColimit {J : Type v} [DecidableEq J]
    {f : J → AddCommGrpCat.{v}} {c : Cofan f} (hc : IsColimit c) :
    Function.Bijective (abCofanSum c) := by
  let d := dfinsuppCofan f
  have hd : IsColimit d := by
    apply isColimitCofanOfBijectiveAbCofanSum d
    change Function.Bijective (DFinsupp.sumAddHom
      (fun j ↦ DFinsupp.singleAddHom (fun j ↦ f j) j))
    rw [DFinsupp.sumAddHom_singleAddHom]
    exact Function.bijective_id
  let e : d.pt ≅ c.pt := IsColimit.coconePointUniqueUpToIso hd hc
  have he : e.hom = abCofanSum c := by
    apply Cofan.IsColimit.hom_ext hd
    intro j
    ext x
    simpa [e, d, abCofanSum, dfinsuppCofan, Cofan.inj] using DFunLike.congr_fun
      (congrArg AddCommGrpCat.Hom.hom
        (IsColimit.comp_coconePointUniqueUpToIso_hom hd hc (Discrete.mk j))) x
  have : IsIso (abCofanSum c) := by
    rw [← he]
    change IsIso e.hom
    infer_instance
  exact (ConcreteCategory.isIso_iff_bijective _).1 inferInstance

end Cofan

section CompactAb

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {D : Type u'} [Category.{v} D] [Preadditive D]

/-- Shifts preserve compactness. -/
lemma isCompactAb_shift [HasShift C ℤ] [∀ (n : ℤ), (shiftFunctor C n).Additive] (X : C) (n : ℤ)
    (hX : IsCompactAb.{w} X) : IsCompactAb.{w} (X⟦n⟧) :=
  have : (shiftEquiv C n).functor.Additive := inferInstanceAs (shiftFunctor C n).Additive
  (isCompactAb_functor_obj_iff (shiftEquiv C n) X).2 hX

/-- The image `Hom(K, -)` of a cofan, as a cofan of abelian groups. -/
noncomputable def homCofan (K : C) {J : Type v} {f : J → C} (c : Cofan f) :
    Cofan fun j ↦ (preadditiveCoyoneda.obj (Opposite.op K)).obj (f j) :=
  Cofan.mk ((preadditiveCoyoneda.obj (Opposite.op K)).obj c.pt)
    fun j ↦ (preadditiveCoyoneda.obj (Opposite.op K)).map (c.inj j)

/-- The finite-support comparison map of `homCofan K c` is `sumMap K c`. -/
lemma abCofanSum_homCofan_hom (K : C) {J : Type v} [DecidableEq J] {f : J → C}
    (c : Cofan f) : (abCofanSum (homCofan K c)).hom = sumMap K c := by
  apply DirectSum.addHom_ext
  intro j y
  exact (abCofanSum_single (homCofan K c) j y).trans
    (DirectSum.toAddMonoid_of (fun j ↦ Preadditive.rightComp K (c.inj j)) j y).symm

/-- **Compactness by the functor `Hom(K, -)`.**  For direct sums indexed by the universe `v` of the
morphisms, `K` is compact if and only if `Hom(K, -)`, with values in abelian groups, preserves small
coproducts.  This is the compactness of [LP26, §2.1.2]. -/
theorem isCompactAb_iff_preservesColimitsOfShape (K : C) :
    IsCompactAb.{v} K ↔ ∀ J : Type v,
      PreservesColimitsOfShape (Discrete J) (preadditiveCoyoneda.obj (.op K)) := by
  constructor
  · intro hK J
    classical
    have : ∀ f : J → C,
        PreservesColimit (Discrete.functor f) (preadditiveCoyoneda.obj (Opposite.op K)) := by
      intro f
      refine ⟨fun {c} hc ↦ ⟨?_⟩⟩
      let c' : Cofan f := c
      have hc' : IsColimit c' := hc
      refine (Cofan.isColimitMapCoconeEquiv _ f c').symm ?_
      refine isColimitCofanOfBijectiveAbCofanSum (homCofan K c') ?_
      change Function.Bijective (abCofanSum (homCofan K c')).hom
      rw [abCofanSum_homCofan_hom]
      exact bijective_sumMap_of_isColimit hK hc'
    exact preservesColimitsOfShape_of_discrete _
  · intro hK
    refine (isCompactAb_iff_bijective_of_isColimit K).2 fun I _ E c hc ↦ ?_
    have h := (Cofan.isColimitMapCoconeEquiv (preadditiveCoyoneda.obj (Opposite.op K)) E c)
      (isColimitOfPreserves (preadditiveCoyoneda.obj (Opposite.op K)) hc)
    have hb : Function.Bijective (abCofanSum (homCofan K c)).hom :=
      bijective_abCofanSum_of_isColimit h
    rwa [abCofanSum_homCofan_hom] at hb

/-- A direct, elementary presentation of the additive covariant Hom functor.  An abbreviation, so
that its value at `X` is the group of morphisms `H ⟶ X` as it stands. -/
abbrev abCoyoneda {C : Type u} [Category.{v} C] [Preadditive C] (H : C) :
    C ⥤ AddCommGrpCat.{v} where
  obj X := AddCommGrpCat.of (H ⟶ X)
  map f := AddCommGrpCat.ofHom
    { toFun := fun q ↦ q ≫ f
      map_zero' := zero_comp
      map_add' := fun _ _ ↦ Preadditive.add_comp _ _ _ _ _ _ }

/-- The elementary additive Hom functor is definitionally identified with
Mathlib's `preadditiveCoyoneda` at every object. -/
def abCoyonedaIsoPreadditive {C : Type u} [Category.{v} C] [Preadditive C] (H : C) :
    abCoyoneda H ≅ preadditiveCoyoneda.obj (.op H) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun f ↦ by ext q; rfl)

/-- The projection onto one component of a colimit cofan in a preadditive
category.  The other components are sent to zero. -/
noncomputable def coproductProjection {J : Type v} [DecidableEq J] {C : Type u}
    [Category.{v} C] [Preadditive C] {f : J → C} {P : C} (g : ∀ j, f j ⟶ P)
    (hc : IsColimit (Cofan.mk P g)) (j : J) : P ⟶ f j :=
  Cofan.IsColimit.desc hc fun k ↦ if h : k = j then eqToHom (congrArg f h) else 0

/-- The coprojection of the summand `k` followed by the projection onto the summand `j` is the
identity if `k = j` and zero otherwise. -/
@[simp]
lemma coproductProjection_comp {J : Type v} [DecidableEq J] {C : Type u}
    [Category.{v} C] [Preadditive C] {f : J → C} {P : C} (g : ∀ j, f j ⟶ P)
    (hc : IsColimit (Cofan.mk P g)) (j k : J) :
    g k ≫ coproductProjection g hc j =
      if h : k = j then eqToHom (congrArg f h) else 0 :=
  Cofan.IsColimit.fac hc _ k

/-- For a coproduct `P` of the `f j` with coprojections `g j`, the composite of the canonical map
`⨁ Hom(H, f j) → Hom(H, P)` with the projection `P ⟶ f j` is the `j`-th component. -/
lemma abCofanSum_comp_coproductProjection {J : Type v} [DecidableEq J] {C : Type u}
    [Category.{v} C] [Preadditive C] (H : C) {f : J → C} {P : C} (g : ∀ j, f j ⟶ P)
    (hc : IsColimit (Cofan.mk P g)) (z : DFinsupp fun k ↦ H ⟶ f k) (j : J) :
    (show H ⟶ P from abCofanSum (Cofan.mk ((abCoyoneda H).obj P) fun k ↦ (abCoyoneda H).map (g k) :
      Cofan fun k ↦ (abCoyoneda H).obj (f k)) z) ≫ coproductProjection g hc j = z j := by
  let c : Cofan (fun k ↦ (abCoyoneda H).obj (f k)) :=
    Cofan.mk _ (fun k ↦ (abCoyoneda H).map (g k))
  let post : (H ⟶ P) →+ (H ⟶ f j) := ((abCoyoneda H).map (coproductProjection g hc j)).hom
  have hfun : (fun k ↦ post.comp (c.inj k).hom) = Pi.single j (AddMonoidHom.id (H ⟶ f j)) := by
    funext k
    by_cases h : k = j
    · subst k
      ext q
      simp [post, c]
    · ext q
      simp [post, c, h]
  refine (post.map_dfinsuppSumAddHom z fun k ↦ (c.inj k).hom).trans ?_
  rw [hfun]
  exact DFunLike.congr_fun (DFinsupp.sumAddHom_piSingle j (AddMonoidHom.id (H ⟶ f j))) z

/-- For a coproduct `P` of the `f j`, the canonical map `⨁ Hom(H, f j) → Hom(H, P)` is
injective. -/
lemma injective_abCofanSum_of_isColimit {J : Type v} [DecidableEq J] {C : Type u}
    [Category.{v} C] [Preadditive C] (H : C) {f : J → C} {P : C} (g : ∀ j, f j ⟶ P)
    (hc : IsColimit (Cofan.mk P g)) :
    Function.Injective (abCofanSum (Cofan.mk ((abCoyoneda H).obj P)
      fun j ↦ (abCoyoneda H).map (g j) : Cofan fun j ↦ (abCoyoneda H).obj (f j))) := by
  intro x y hxy
  ext j
  have h := congrArg (fun q : H ⟶ P ↦ q ≫ coproductProjection g hc j) hxy
  exact (abCofanSum_comp_coproductProjection H g hc x j).symm.trans
    (h.trans (abCofanSum_comp_coproductProjection H g hc y j))

/-- Finite-support functions into a product are the product of the two
families of finite-support functions. -/
noncomputable def dfinsuppProdAddEquiv {J : Type v}
    (A B : J → Type v) [∀ j, AddCommGroup (A j)] [∀ j, AddCommGroup (B j)] :
    (DFinsupp (fun j ↦ A j × B j)) ≃+
      (DFinsupp A) × (DFinsupp B) where
  toFun z :=
    (DFinsupp.mapRange (fun _ p ↦ p.1) (by simp) z,
      DFinsupp.mapRange (fun _ p ↦ p.2) (by simp) z)
  invFun z := DFinsupp.zipWith (fun _ a b ↦ (a, b)) (by simp) z.1 z.2
  left_inv z := by
    ext j <;> rfl
  right_inv z := by
    rcases z with ⟨x, y⟩
    ext <;> rfl
  map_add' x y := by
    ext <;> rfl

/-- The explicit pointwise product of two `AddCommGrpCat`-valued functors.  An abbreviation, so that
its value at `X` is the product of the two groups as it stands. -/
abbrev abPair {C : Type u} [Category.{v} C] (F G : C ⥤ AddCommGrpCat.{v}) :
    C ⥤ AddCommGrpCat.{v} where
  obj X := AddCommGrpCat.of (F.obj X × G.obj X)
  map f := AddCommGrpCat.ofHom ((F.map f).hom.prodMap (G.map f).hom)

/-- A binary product of colimit cofans in `AddCommGrpCat`, over the same
discrete shape, is again a colimit cofan. -/
noncomputable def isColimitCofanAbPair {J : Type v} [DecidableEq J] {C : Type u}
    [Category.{v} C] {F G : C ⥤ AddCommGrpCat.{v}} {f : J → C} {P : C}
    (g : ∀ j, f j ⟶ P)
    (hF : IsColimit (Cofan.mk (F.obj P) (fun j ↦ F.map (g j)) :
      Cofan fun j ↦ F.obj (f j)))
    (hG : IsColimit (Cofan.mk (G.obj P) (fun j ↦ G.map (g j)) :
      Cofan fun j ↦ G.obj (f j))) :
    IsColimit (Cofan.mk ((abPair F G).obj P) (fun j ↦ (abPair F G).map (g j)) :
      Cofan fun j ↦ (abPair F G).obj (f j)) := by
  let cP : Cofan (fun j ↦ (abPair F G).obj (f j)) :=
    Cofan.mk _ (fun j ↦ (abPair F G).map (g j))
  let eD := dfinsuppProdAddEquiv (fun j ↦ F.obj (f j)) (fun j ↦ G.obj (f j))
  let eFG : (DFinsupp (fun j ↦ F.obj (f j))) × (DFinsupp (fun j ↦ G.obj (f j))) ≃+
      F.obj P × G.obj P :=
    AddEquiv.prodCongr
      (AddEquiv.ofBijective _ (bijective_abCofanSum_of_isColimit hF))
      (AddEquiv.ofBijective _ (bijective_abCofanSum_of_isColimit hG))
  let e := eD.trans eFG
  apply isColimitCofanOfBijectiveAbCofanSum cP
  have he : (abCofanSum cP).hom = e.toAddMonoidHom := by
    apply DFinsupp.addHom_ext
    intro j p
    rcases p with ⟨x, y⟩
    change abCofanSum cP (DFinsupp.single j (x, y)) = e (DFinsupp.single j (x, y))
    rw [abCofanSum_single]
    simp only [Cofan.mk_pt, cofan_mk_inj, ConcreteCategory.hom_ofHom, AddMonoidHom.coe_prodMap,
      Prod.map_apply, dfinsuppProdAddEquiv, AddEquiv.prodCongr, AddEquiv.ofBijective,
      Equiv.ofBijective, AddEquiv.toEquiv_eq_coe, AddEquiv.trans_apply, AddEquiv.coe_mk,
      Equiv.coe_fn_mk, DFinsupp.mapRange_single, Equiv.prodCongr_apply, EquivLike.coe_coe,
      Prod.mk.injEq, cP, e, eD, eFG]
    exact ⟨(abCofanSum_single (Cofan.mk (F.obj P) (fun j ↦ F.map (g j)) :
        Cofan fun j ↦ F.obj (f j)) j x).symm,
      (abCofanSum_single (Cofan.mk (G.obj P) (fun j ↦ G.map (g j)) :
        Cofan fun j ↦ G.obj (f j)) j y).symm⟩
  change Function.Bijective (abCofanSum cP).hom
  rw [he]
  exact e.bijective

/-- Binary products of coproduct-preserving `AddCommGrpCat`-valued functors
preserve coproducts: finite-support direct sums commute with binary products. -/
lemma preservesColimitsOfShape_abPair {C : Type u} [Category.{v} C]
    (F G : C ⥤ AddCommGrpCat.{v}) (J : Type v)
    [PreservesColimitsOfShape (Discrete J) F]
    [PreservesColimitsOfShape (Discrete J) G] :
    PreservesColimitsOfShape (Discrete J) (abPair F G) := by
  classical
  let : ∀ (f : J → C), PreservesColimit (Discrete.functor f) (abPair F G) :=
    fun f ↦
      { preserves := fun {c} hc ↦ ⟨by
          have hF := (Cofan.isColimitMapCoconeEquiv F f c) (isColimitOfPreserves F hc)
          have hG := (Cofan.isColimitMapCoconeEquiv G f c) (isColimitOfPreserves G hc)
          have hP := isColimitCofanAbPair (F := F) (G := G)
            (fun j ↦ c.ι.app (Discrete.mk j)) hF hG
          exact (Cofan.isColimitMapCoconeEquiv (abPair F G) f c).symm hP⟩ }
  exact preservesColimitsOfShape_of_discrete _

/-- Maps out of a binary biproduct are, additively, pairs of maps out of its
summands. -/
noncomputable def biprodHomAddEquiv {C : Type u} [Category.{v} C] [Preadditive C]
    (X Y Z : C) [HasBinaryBiproduct X Y] :
    (X ⊞ Y ⟶ Z) ≃+ (X ⟶ Z) × (Y ⟶ Z) where
  toFun f := (biprod.inl ≫ f, biprod.inr ≫ f)
  invFun p := biprod.desc p.1 p.2
  left_inv f := by
    apply biprod.hom_ext' <;> simp
  right_inv p := by
    rcases p with ⟨a, b⟩
    simp
  map_add' f g := by
    ext <;> simp

/-- Covariant additive Hom turns a binary biproduct into the explicit binary
product of abelian-group-valued functors. -/
noncomputable def abCoyonedaBiprodIso {C : Type u} [Category.{v} C] [Preadditive C]
    (X Y : C) [HasBinaryBiproduct X Y] :
    abCoyoneda (X ⊞ Y) ≅ abPair (abCoyoneda X) (abCoyoneda Y) :=
  NatIso.ofComponents
    (fun Z ↦ (biprodHomAddEquiv X Y Z).toAddCommGrpIso)
    (fun f ↦ by
      ext q <;> simp [biprodHomAddEquiv, Category.assoc])

/-- **Compactness is closed under binary biproducts**, for the compactness `IsCompactAb` with values
in abelian groups. -/
lemma isCompactAb_biprod {C : Type u} [Category.{v} C] [Preadditive C]
    {X Y : C} [HasBinaryBiproduct X Y]
    (hX : IsCompactAb.{v} X) (hY : IsCompactAb.{v} Y) : IsCompactAb.{v} (X ⊞ Y) := by
  rw [isCompactAb_iff_preservesColimitsOfShape] at hX hY ⊢
  intro J
  let : PreservesColimitsOfShape (Discrete J) (abCoyoneda X) :=
    preservesColimitsOfShape_of_natIso (abCoyonedaIsoPreadditive X).symm
  let : PreservesColimitsOfShape (Discrete J) (abCoyoneda Y) :=
    preservesColimitsOfShape_of_natIso (abCoyonedaIsoPreadditive Y).symm
  let : PreservesColimitsOfShape (Discrete J)
      (abPair (abCoyoneda X) (abCoyoneda Y)) := preservesColimitsOfShape_abPair _ _ J
  let : PreservesColimitsOfShape (Discrete J) (abCoyoneda (X ⊞ Y)) :=
    preservesColimitsOfShape_of_natIso (abCoyonedaBiprodIso X Y).symm
  exact preservesColimitsOfShape_of_natIso (abCoyonedaIsoPreadditive (X ⊞ Y))

end CompactAb

section CompactDescent

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {D : Type u'} [Category.{v} D] [Preadditive D]

/-- The additive Hom-groups of a fully faithful additive functor are naturally
isomorphic to the ambient Hom-groups. -/
noncomputable def fullyFaithfulCoyonedaIso (F : C ⥤ D) [F.Full] [F.Faithful]
    [F.Additive] (X : C) :
    preadditiveCoyoneda.obj (.op X) ≅
      F ⋙ preadditiveCoyoneda.obj (.op (F.obj X)) := by
  let hF := Functor.FullyFaithful.ofFullyFaithful F
  exact NatIso.ofComponents
    (fun Y ↦
      let e : (X ⟶ Y) ≃+ (F.obj X ⟶ F.obj Y) :=
        { toEquiv := hF.homEquiv
          map_add' := fun f g ↦ F.map_add }
      e.toAddCommGrpIso)
    (fun f ↦ by
      ext g
      exact F.map_comp g f)

/-- Compactness descends along a fully faithful additive functor that preserves coproducts: an
object `X` is compact when `F.obj X` is. -/
theorem isCompactAb_of_fullyFaithful (F : C ⥤ D) [F.Full] [F.Faithful]
    [F.Additive] (X : C) (hX : IsCompactAb.{v} (F.obj X))
    (hF : ∀ J : Type v, PreservesColimitsOfShape (Discrete J) F) :
    IsCompactAb.{v} X := by
  rw [isCompactAb_iff_preservesColimitsOfShape] at hX ⊢
  intro J
  exact preservesColimitsOfShape_of_natIso (fullyFaithfulCoyonedaIso F X).symm

end CompactDescent

end FourierMukai.WeakApproximability
