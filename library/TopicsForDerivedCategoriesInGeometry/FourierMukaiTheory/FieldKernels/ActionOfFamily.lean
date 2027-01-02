/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ExtensionZeroCoherent.BoundedCoherentTriangulated
public import Preliminaries.Categories.ObjectProperty.FullyFaithful
public import SchemeTheory.GroupoidSchemes.ActionOfPoints
public import SchemeTheory.GroupoidSchemes.SmoothGroupVariety
public import SchemeTheory.MorphismsOfSchemes.FiniteFibreLocus
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.TranslationFamily
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.SkyscraperCriterion
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.SkyscraperIso

/-!
# Actions given by families of autoequivalences

Let $G$ be a smooth connected group scheme of finite type and $Y$ a proper scheme over an
algebraically closed field $k$. A family of autoequivalences $\Theta_l$ of
$D^b_{\mathrm{coh}}(Y)$, indexed by the rational points $l$ of $G$ and compatible with the
multiplication, induces an action of $G$ on $Y$ if the transforms of the closed points of $Y$ are
the fibres of one complex.

## Main definitions

* `DCAG.FieldKernels.SendsPoint`: $\Theta_l(\mathcal{O}_y)$ is a shift of a skyscraper
  sheaf.

## Main results

* `DCAG.FieldKernels.exists_iso_shift_iff_finite`: the image of a point under an equivalence
  is a shift of a point if and only if its support is finite.
* `DCAG.FieldKernels.exists_modObj_of_family`: the action.

## Tags

group action, autoequivalence, skyscraper sheaf
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Over
open DCAG.CategoricalPreliminaries DCAG.CompleteIntersection

universe u

namespace DCAG.FieldKernels

attribute [local instance 100000] HasDerivedCategory.standard

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- The base change of the inclusion of a rational point $z$. -/
theorem fibreInclusion_imagePoint {Z : Over (Spec (.of k))} [LocallyOfFiniteType Z.hom]
    (z : 𝟙_ (Over (Spec (.of k))) ⟶ Z) {Y : Scheme.{u}} (b : Y ⟶ Spec (.of k))
    (hz : IsClosed ({imagePoint z} : Set Z.left)) :
    fibreInclusion Z.hom b hz = pointInclusion z b := by
  have hp : pointOfClosedPoint Z.hom (imagePoint z) hz = z.left :=
    ext_of_apply_closedPoint_eq Z.hom (pointOfClosedPoint_comp _ _ hz) (Over.w z)
      (pointOfClosedPoint_apply _ _ hz _)
  simp only [fibreInclusion, pointInclusion, hp]

/-- The restriction of a complex to the fibre over a rational point $z$ has finite support if and
only if the support of the complex has finitely many points over $z$. -/
theorem finite_derivedSupp_pullback_iff {Z : Over (Spec (.of k))} [LocallyOfFiniteType Z.hom]
    (z : 𝟙_ (Over (Spec (.of k))) ⟶ Z) {Y : Scheme.{u}} (b : Y ⟶ Spec (.of k))
    [AlgebraicGeometry.IsNoetherian Y] [AlgebraicGeometry.IsNoetherian (pullback Z.hom b)]
    {A : DerivedCategory (pullback Z.hom b).Modules} (hA : boundedCoherentDerived _ A) :
    (derivedSupp ((derivedPullback (pointInclusion z b)).obj A)).Finite ↔
      (derivedSupp A ∩ pullback.fst Z.hom b ⁻¹' {imagePoint z}).Finite := by
  have hz := isClosed_imagePoint z
  have h := derivedSupp_derivedPullback_of_boundedCoherentDerived (pointInclusion z b) hA
  refine (iff_of_eq (congrArg Set.Finite h)).trans ?_
  rw [← fibreInclusion_imagePoint z b hz, ← range_fibreInclusion Z.hom b hz,
    ← Set.image_preimage_eq_inter_range,
    Set.finite_image_iff (fibreInclusion Z.hom b hz).isClosedEmbedding.injective.injOn]

omit [IsAlgClosed k] in
/-- An equivalence between the bounded complexes with coherent cohomology maps the skyscraper sheaf
of a closed point to a shift of a skyscraper sheaf if and only if the image has finite support. -/
theorem exists_iso_shift_iff_finite {X Y : Scheme.{u}}
    (g : Y ⟶ Spec (.of k)) [LocallyOfFiniteType g]
    [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]
    (F : DerivedCategory X.Modules ⥤ DerivedCategory Y.Modules)
    [F.CommShift ℤ] [F.PreservesZeroMorphisms]
    (hF : IsEquivalenceOn (boundedCoherentDerived X) (boundedCoherentDerived Y) F)
    {x : X} (hx : IsClosed ({x} : Set X)) :
    (derivedSupp (F.obj (skyscraperObj X x))).Finite ↔ ∃ y : Y, IsClosed ({y} : Set Y) ∧
      ∃ m : ℤ, Nonempty (F.obj (skyscraperObj X x) ≅ (skyscraperObj Y y)⟦m⟧) := by
  constructor
  · intro hfin
    obtain ⟨h, h1⟩ := hF
    let F' := (boundedCoherentDerived Y).lift ((boundedCoherentDerived X).ι ⋙ F)
      fun M ↦ h M.obj M.property
    have h2 : ((boundedCoherentDerived X).ι ⋙ F).Full :=
      inferInstanceAs (F' ⋙ (boundedCoherentDerived Y).ι).Full
    have h3 : ((boundedCoherentDerived X).ι ⋙ F).Faithful :=
      inferInstanceAs (F' ⋙ (boundedCoherentDerived Y).ι).Faithful
    have hs := derivedCategoryBBounded_isCoherent_skyscraperObj x hx
    have hc := h _ hs
    have := LocallyOfFiniteType.jacobsonSpace g
    have hfield := (boundedCoherentDerived X).isField_end_obj F hs (isField_end_skyscraperObj hx)
    refine exists_iso_skyscraperObj_shift _ hc (fun h0 ↦ ?_) hfin
      (fun z hz ↦ (isClosed_derivedSupp hc).isClosed_singleton_of_finite hfin hz)
      (fun i hi ↦ (boundedCoherentDerived X).hom_shift_eq_zero F hs ?_ fun t ↦
        eq_zero_of_hom_skyscraperObj_shift hx hi t) hfield
    · obtain ⟨a, b, hab⟩ := hfield.exists_pair_ne
      exact hab (End.ext (h0.eq_of_src _ _))
    · exact (boundedCoherentDerived X).le_shift i _ hs
  · rintro ⟨y, hy, m, ⟨e⟩⟩
    rw [derivedSupp_eq_of_iso e, derivedSupp_shift,
      CompleteIntersection.derivedSupp_skyscraperObj hy]
    exact Set.finite_singleton y

section Family

variable {G Y : Over (Spec (.of k))} [GrpObj G] [Smooth G.hom] [QuasiCompact G.hom]
  [ConnectedSpace G.left] [IsProper Y.hom] [AlgebraicGeometry.IsNoetherian Y.left]
  (Θ : (𝟙_ (Over (Spec (.of k))) ⟶ G) →
    DerivedCategory Y.left.Modules ⥤ DerivedCategory Y.left.Modules)

/-- The functor $\Theta_l$ maps the skyscraper sheaf of $y$ to a shift of a skyscraper sheaf. -/
def SendsPoint (l : 𝟙_ (Over (Spec (.of k))) ⟶ G) (y : 𝟙_ (Over (Spec (.of k))) ⟶ Y) : Prop :=
  ∃ (y' : 𝟙_ (Over (Spec (.of k))) ⟶ Y) (m : ℤ), Nonempty ((Θ l).obj
    (skyscraperObj Y.left (imagePoint y)) ≅ (skyscraperObj Y.left (imagePoint y'))⟦m⟧)

variable [∀ l, (Θ l).CommShift ℤ]

omit [Smooth G.hom] [QuasiCompact G.hom] [ConnectedSpace G.left] in
/-- The images of points under $\Theta_{l'}$ and $\Theta_l$ give the image under $\Theta_{ll'}$. -/
theorem SendsPoint.mul (hmul : ∀ l l', Nonempty ((boundedCoherentDerived Y.left).ι ⋙ Θ (l * l') ≅
      (boundedCoherentDerived Y.left).ι ⋙ Θ l' ⋙ Θ l)) {l l' : 𝟙_ (Over (Spec (.of k))) ⟶ G}
    {y y' y'' : 𝟙_ (Over (Spec (.of k))) ⟶ Y} {m m' : ℤ}
    (e : (Θ l').obj (skyscraperObj Y.left (imagePoint y)) ≅
      (skyscraperObj Y.left (imagePoint y'))⟦m⟧)
    (e' : (Θ l).obj (skyscraperObj Y.left (imagePoint y')) ≅
      (skyscraperObj Y.left (imagePoint y''))⟦m'⟧) :
    Nonempty ((Θ (l * l')).obj (skyscraperObj Y.left (imagePoint y)) ≅
      (skyscraperObj Y.left (imagePoint y''))⟦m' + m⟧) := by
  obtain ⟨t⟩ := hmul l l'
  have hs := derivedCategoryBBounded_isCoherent_skyscraperObj (imagePoint y)
    (isClosed_imagePoint y)
  exact ⟨t.app ⟨_, hs⟩ ≪≫ (Θ l).mapIso e ≪≫ ((Θ l).commShiftIso m).app _ ≪≫
    (shiftFunctor _ m).mapIso e' ≪≫ ((shiftFunctorAdd _ m' m).app _).symm⟩

variable [∀ l, (Θ l).PreservesZeroMorphisms]
  (hΘ : ∀ l, IsEquivalenceOn (boundedCoherentDerived Y.left) (boundedCoherentDerived Y.left) (Θ l))
  (h1 : Nonempty ((boundedCoherentDerived Y.left).ι ⋙ Θ 1 ≅ (boundedCoherentDerived Y.left).ι))
  (hmul : ∀ l l', Nonempty ((boundedCoherentDerived Y.left).ι ⋙ Θ (l * l') ≅
      (boundedCoherentDerived Y.left).ι ⋙ Θ l' ⋙ Θ l))
  (A : DerivedCategory (pullback (G ⊗ Y).hom Y.hom).Modules) (hA : boundedCoherentDerived _ A)
  (hAΘ : ∀ (l : 𝟙_ (Over (Spec (.of k))) ⟶ G) (y : 𝟙_ (Over (Spec (.of k))) ⟶ Y),
    Nonempty ((derivedPullback (pointInclusion (lift l y) Y.hom)).obj A ≅
      (Θ l).obj (skyscraperObj Y.left (imagePoint y))))
include hΘ hA hAΘ

omit [GrpObj G] [QuasiCompact G.hom] [ConnectedSpace G.left] in
/-- $\Theta_l$ maps the skyscraper sheaf of $y$ to a shift of a skyscraper sheaf if and only if the
support of $A$ has finitely many points over $(l, y)$. -/
theorem sendsPoint_iff [AlgebraicGeometry.IsNoetherian (pullback (G ⊗ Y).hom Y.hom)]
    (l : 𝟙_ (Over (Spec (.of k))) ⟶ G) (y : 𝟙_ (Over (Spec (.of k))) ⟶ Y) :
    SendsPoint Θ l y ↔
      (derivedSupp A ∩ pullback.fst (G ⊗ Y).hom Y.hom ⁻¹' {imagePoint (lift l y)}).Finite := by
  have : LocallyOfFiniteType (G ⊗ Y).hom :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.fst G.hom Y.hom ≫ G.hom))
  obtain ⟨e⟩ := hAΘ l y
  rw [← finite_derivedSupp_pullback_iff _ _ hA, derivedSupp_eq_of_iso e,
    exists_iso_shift_iff_finite Y.hom (Θ l) (hΘ l) (isClosed_imagePoint y)]
  constructor
  · rintro ⟨y', m, h⟩
    exact ⟨_, isClosed_imagePoint y', m, h⟩
  · rintro ⟨y', hy', m, h⟩
    obtain ⟨y', rfl⟩ := exists_imagePoint_eq hy'
    exact ⟨y', m, h⟩

include h1 in
omit [QuasiCompact G.hom] [ConnectedSpace G.left] in
/-- The support of $A$ has finitely many points over every point of $\{1\} \times Y$. -/
theorem imagePoint_one_mem [AlgebraicGeometry.IsNoetherian (pullback (G ⊗ Y).hom Y.hom)] :
    imagePoint (1 : 𝟙_ (Over (Spec (.of k))) ⟶ G) ∈ {g : G.left | (fst G Y).left ⁻¹' {g} ⊆
      (pullback.fst (G ⊗ Y).hom Y.hom).finiteFibreLocus (derivedSupp A)} := by
  have hlf : LocallyOfFiniteType (G ⊗ Y).hom :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.fst G.hom Y.hom ≫ G.hom))
  have hU : IsOpen ((pullback.fst (G ⊗ Y).hom Y.hom).finiteFibreLocus (derivedSupp A)) :=
    Scheme.Hom.isOpen_finiteFibreLocus _ (isClosed_derivedSupp hA)
  have : JacobsonSpace (G ⊗ Y).left := LocallyOfFiniteType.jacobsonSpace (G ⊗ Y).hom
  by_contra hne
  obtain ⟨z, hz, hzc⟩ := nonempty_inter_closedPoints (Set.sdiff_nonempty.2 hne)
    (((isClosed_imagePoint _).preimage (fst G Y).left.continuous).sdiff hU).isLocallyClosed
  obtain ⟨w, rfl⟩ := exists_imagePoint_eq hzc
  have hw : w ≫ fst G Y = 1 := imagePoint_injective hz.1
  obtain ⟨t⟩ := h1
  refine hz.2 ?_
  have hs := derivedCategoryBBounded_isCoherent_skyscraperObj (imagePoint (w ≫ snd G Y))
    (isClosed_imagePoint _)
  have h2 := (sendsPoint_iff Θ hΘ A hA hAΘ 1 (w ≫ snd G Y)).1
    ⟨w ≫ snd G Y, 0, ⟨t.app ⟨_, hs⟩ ≪≫ ((shiftFunctorZero _ ℤ).app _).symm⟩⟩
  rw [← hw, ← comp_lift, lift_fst_snd, Category.comp_id] at h2
  exact h2

include h1 hmul in
/-- Every $\Theta_l$ maps the skyscraper sheaf of every point to a shift of a skyscraper sheaf: this
holds for the points $l$ of a neighbourhood of $1$, and these generate the connected group $G$. -/
theorem sendsPoint [AlgebraicGeometry.IsNoetherian (pullback (G ⊗ Y).hom Y.hom)]
    (l : 𝟙_ (Over (Spec (.of k))) ⟶ G) (y : 𝟙_ (Over (Spec (.of k))) ⟶ Y) :
    SendsPoint Θ l y := by
  have hG := isVariety_of_smooth_of_grpObj G
  have h1' := imagePoint_one_mem Θ hΘ h1 A hA hAΘ
  have hU : IsOpen ((pullback.fst (G ⊗ Y).hom Y.hom).finiteFibreLocus (derivedSupp A)) :=
    Scheme.Hom.isOpen_finiteFibreLocus _ (isClosed_derivedSupp hA)
  obtain ⟨a, b, ha, hb, rfl⟩ := exists_mul_eq_of_isOpen (isOpen_setOf_fibre_subset hU) ⟨_, h1'⟩ l
  have key (c : 𝟙_ (Over (Spec (.of k))) ⟶ G)
      (hc : imagePoint c ∈ {g : G.left | (fst G Y).left ⁻¹' {g} ⊆
        (pullback.fst (G ⊗ Y).hom Y.hom).finiteFibreLocus (derivedSupp A)})
      (y : 𝟙_ (Over (Spec (.of k))) ⟶ Y) : SendsPoint Θ c y := by
    refine (sendsPoint_iff Θ hΘ A hA hAΘ c y).2 (hc ?_)
    change (fst G Y).left (imagePoint (lift c y)) = imagePoint c
    rw [← imagePoint_comp, lift_fst]
  obtain ⟨y', m, ⟨e⟩⟩ := key b hb y
  obtain ⟨y'', m', ⟨e'⟩⟩ := key a ha y'
  exact ⟨y'', _, SendsPoint.mul Θ hmul e e'⟩

include h1 hmul in
/-- The points of the skyscraper sheaves $\Theta_l(\mathcal{O}_y)$ and the shifts are given by a
morphism $G \times_k Y \to Y$ and a locally constant function. -/
theorem exists_hom_forall_iso_shift [AlgebraicGeometry.IsNoetherian (pullback (G ⊗ Y).hom Y.hom)] :
    ∃ (m₂ : G ⊗ Y ⟶ Y) (s : LocallyConstant (G ⊗ Y).left ℤ),
      ∀ (l : 𝟙_ (Over (Spec (.of k))) ⟶ G) (y : 𝟙_ (Over (Spec (.of k))) ⟶ Y),
        Nonempty ((Θ l).obj (skyscraperObj Y.left (imagePoint y)) ≅
          (skyscraperObj Y.left (imagePoint (lift l y ≫ m₂)))⟦s (imagePoint (lift l y))⟧) := by
  have hlf : LocallyOfFiniteType (G ⊗ Y).hom :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.fst G.hom Y.hom ≫ G.hom))
  have hqc : QuasiCompact (G ⊗ Y).hom :=
    inferInstanceAs (QuasiCompact (Limits.pullback.fst G.hom Y.hom ≫ G.hom))
  have key (z : {z : (G ⊗ Y).left // IsClosed ({z} : Set (G ⊗ Y).left)}) :
      ∃ (y : Y.left) (m : ℤ), IsClosed ({y} : Set Y.left) ∧ Nonempty
        ((derivedPullback (fibreInclusion (G ⊗ Y).hom Y.hom z.2)).obj A ≅
          (skyscraperObj Y.left y)⟦m⟧) := by
    obtain ⟨z, hz⟩ := z
    obtain ⟨w, rfl⟩ := exists_imagePoint_eq hz
    obtain ⟨y', m, ⟨e⟩⟩ := sendsPoint Θ hΘ h1 hmul A hA hAΘ (w ≫ fst G Y) (w ≫ snd G Y)
    obtain ⟨e'⟩ := hAΘ (w ≫ fst G Y) (w ≫ snd G Y)
    have hw : lift (w ≫ fst G Y) (w ≫ snd G Y) = w := by
      rw [← comp_lift, lift_fst_snd, Category.comp_id]
    rw [hw] at e'
    rw [fibreInclusion_imagePoint]
    exact ⟨_, m, isClosed_imagePoint y', ⟨e' ≪≫ e⟩⟩
  choose y m hy h using key
  obtain ⟨g, w, L, s, -, hs, -⟩ := exists_iso_pushforward_graph (G ⊗ Y).hom Y.hom hA y hy m h
  refine ⟨Over.homMk g w, s, fun l q ↦ ?_⟩
  obtain ⟨h2, h3⟩ := hs ⟨_, isClosed_imagePoint (lift l q)⟩
  obtain ⟨e⟩ := h ⟨_, isClosed_imagePoint (lift l q)⟩
  obtain ⟨e'⟩ := hAΘ l q
  rw [fibreInclusion_imagePoint, ← h2, ← h3] at e
  exact ⟨e'.symm ≪≫ e⟩

include h1 hmul in
/-- The shifts are zero, since $G$ is connected and $\Theta_1$ is the identity. -/
theorem exists_hom_forall_iso [AlgebraicGeometry.IsNoetherian (pullback (G ⊗ Y).hom Y.hom)] :
    ∃ m₂ : G ⊗ Y ⟶ Y, ∀ (l : 𝟙_ (Over (Spec (.of k))) ⟶ G) (y : 𝟙_ (Over (Spec (.of k))) ⟶ Y),
      Nonempty ((Θ l).obj (skyscraperObj Y.left (imagePoint y)) ≅
        skyscraperObj Y.left (imagePoint (lift l y ≫ m₂))) := by
  obtain ⟨m₂, s, h⟩ := exists_hom_forall_iso_shift Θ hΘ h1 hmul A hA hAΘ
  refine ⟨m₂, fun l y ↦ ?_⟩
  obtain ⟨e⟩ := h l y
  have hs (l : 𝟙_ (Over (Spec (.of k))) ⟶ G) : s (imagePoint (lift l y)) =
      s ((lift (𝟙 G) (toUnit G ≫ y)).left (imagePoint l)) := by
    rw [← imagePoint_comp, comp_lift, Category.comp_id, comp_toUnit_assoc, toUnit_unit,
      Category.id_comp]
  have h0 : s (imagePoint (lift l y)) = 0 := by
    have h2 := (s.isLocallyConstant.comp_continuous
      (lift (𝟙 G) (toUnit G ≫ y)).left.continuous).apply_eq_of_preconnectedSpace
        (imagePoint l) (imagePoint 1)
    refine ((hs l).trans h2).trans ((hs 1).symm.trans ?_)
    obtain ⟨e1⟩ := h 1 y
    obtain ⟨t⟩ := h1
    exact eq_zero_of_skyscraperObj_iso_shift (isClosed_imagePoint y) (isClosed_imagePoint _)
      ((t.app ⟨_, derivedCategoryBBounded_isCoherent_skyscraperObj _ (isClosed_imagePoint y)⟩).symm
        ≪≫ e1)
  rw [h0] at e
  exact ⟨e ≪≫ (shiftFunctorZero _ ℤ).app _⟩

include h1 hmul in
/-- **A family of autoequivalences gives an action.** Let $G$ be a smooth connected group scheme of
finite type and $Y$ a reduced proper scheme over an algebraically closed field. Let $\Theta_l$, for
the rational points $l$ of $G$, be equivalences on $D^b_{\mathrm{coh}}(Y)$ with
$\Theta_1 \cong \mathrm{id}$ and $\Theta_{ll'} \cong \Theta_l \circ \Theta_{l'}$, such that the
$\Theta_l(\mathcal{O}_y)$ are the fibres of one bounded complex with coherent cohomology on
$(G \times_k Y) \times_k Y$. Then $G$ acts on $Y$ with
$\Theta_l(\mathcal{O}_y) \cong \mathcal{O}_{ly}$. -/
theorem exists_modObj_of_family [IsReduced Y.left]
    [AlgebraicGeometry.IsNoetherian (pullback (G ⊗ Y).hom Y.hom)] :
    ∃ _ : ModObj G Y, ∀ (l : 𝟙_ (Over (Spec (.of k))) ⟶ G) (y : 𝟙_ (Over (Spec (.of k))) ⟶ Y),
      Nonempty ((Θ l).obj (skyscraperObj Y.left (imagePoint y)) ≅
        skyscraperObj Y.left (imagePoint (y ≫ ModObj.translate Y l))) := by
  have hG := isVariety_of_smooth_of_grpObj G
  obtain ⟨m₂, h⟩ := exists_hom_forall_iso Θ hΘ h1 hmul A hA hAΘ
  have hinj {y y' : 𝟙_ (Over (Spec (.of k))) ⟶ Y} (e : skyscraperObj Y.left (imagePoint y) ≅
      skyscraperObj Y.left (imagePoint y')) : y = y' :=
    imagePoint_injective (eq_of_skyscraperObj_iso (isClosed_imagePoint y)
      (isClosed_imagePoint y') e)
  let i := modObjOfPoints m₂ (fun y ↦ by
      obtain ⟨e⟩ := h 1 y
      obtain ⟨t⟩ := h1
      have h2 := hinj ((t.app ⟨_, derivedCategoryBBounded_isCoherent_skyscraperObj _
        (isClosed_imagePoint y)⟩).symm ≪≫ e)
      rw [Hom.one_def, toUnit_unit, Category.id_comp] at h2
      exact h2.symm)
    (fun a b y ↦ by
      obtain ⟨e⟩ := h (a * b) y
      obtain ⟨e1⟩ := h b y
      obtain ⟨e2⟩ := h a (lift b y ≫ m₂)
      obtain ⟨t⟩ := hmul a b
      exact hinj (e.symm ≪≫ t.app ⟨_, derivedCategoryBBounded_isCoherent_skyscraperObj _
        (isClosed_imagePoint y)⟩ ≪≫ (Θ a).mapIso e1 ≪≫ e2))
  refine ⟨i, fun l y ↦ ?_⟩
  have h2 : y ≫ ModObj.translate Y l = lift l y ≫ m₂ := by
    rw [ModObj.comp_translate, toUnit_unit, Category.id_comp]
    exact Hom.smul_def ..
  rw [h2]
  exact h l y

end Family

end DCAG.FieldKernels
