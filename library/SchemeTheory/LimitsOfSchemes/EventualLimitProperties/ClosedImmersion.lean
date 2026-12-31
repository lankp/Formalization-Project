/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EventualLimitProperties/ClosedImmersion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import SchemeTheory.LimitsOfSchemes.EventualLimitProperties.Basic

/-!
# Eventual closed immersions into a limit of schemes

Let `X = lim Xᵢ` be the limit of a directed inverse system of quasi-compact schemes over a base
scheme `S` whose transition morphisms are affine. A closed immersion `Y ⟶ X` whose source is locally
of finite type over `S` is already a closed immersion into `Xᵢ` for all sufficiently large `i`.

## Main results

* `AlgebraicGeometry.EventualLimit.exists_ι_app_eq`: every element of a filtered colimit of rings
  comes from one of the stages.
* `AlgebraicGeometry.EventualLimit.exists_surjective_comp_ι`: a surjection out of a filtered colimit
  of rings onto a ring of finite type over one stage is already surjective at all sufficiently late
  stages.
* `AlgebraicGeometry.EventualLimit.exists_isClosedImmersion_comp_π_app_of_isAffine`: the affine case
  of the eventual closed immersion.
* `AlgebraicGeometry.EventualLimit.isAffineHom_map`: in a directed inverse system indexed by the
  opposite of a preorder, affineness of the transition morphisms coming from the order relation
  gives affineness of every transition morphism.
* `AlgebraicGeometry.EventualLimit.eventually_isClosedImmersion_comp_π_app`: the eventual closed
  immersion.

## References

* [Stacks Project, Tag 081B](https://stacks.math.columbia.edu/tag/081B)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Filter Opposite

universe u v w

namespace AlgebraicGeometry

namespace EventualLimit

/-! ### Joint surjectivity in a filtered colimit of rings -/

section FilteredColimit

variable {J : Type w} [Category.{v} J] {F : J ⥤ CommRingCat.{u}}

/-- A structure map of a diagram of rings followed by the colimit map at its target is the colimit
map at its source. -/
private lemma ι_app_map_apply (d : Cocone F) {j k : J} (g : j ⟶ k) (x : F.obj j) :
    (d.ι.app k).hom ((F.map g).hom x) = (d.ι.app j).hom x := by
  rw [← ConcreteCategory.comp_apply, d.w g]

/-- `ι_app_map_apply` after composing with a further map `q` out of the vertex. -/
private lemma ι_app_map_comp_apply (d : Cocone F) {T : CommRingCat.{u}} (q : d.pt ⟶ T) {j k : J}
    (g : j ⟶ k) (x : F.obj j) :
    (d.ι.app k ≫ q).hom ((F.map g).hom x) = (d.ι.app j ≫ q).hom x := by
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply]
  rw [ι_app_map_apply]

variable [IsFiltered J]

/-- The subring of the vertex of a cocone on a filtered diagram of rings of the elements that come
from a stage. -/
private def jointRange (d : Cocone F) : Subring d.pt where
  carrier := {z | ∃ (j : J) (x : F.obj j), (d.ι.app j).hom x = z}
  one_mem' := ⟨Classical.choice IsFiltered.nonempty, 1, map_one _⟩
  zero_mem' := ⟨Classical.choice IsFiltered.nonempty, 0, map_zero _⟩
  mul_mem' := by
    rintro a b ⟨j, x, rfl⟩ ⟨k, y, rfl⟩
    refine ⟨IsFiltered.max j k, (F.map (IsFiltered.leftToMax j k)).hom x *
      (F.map (IsFiltered.rightToMax j k)).hom y, ?_⟩
    rw [map_mul, ι_app_map_apply, ι_app_map_apply]
  add_mem' := by
    rintro a b ⟨j, x, rfl⟩ ⟨k, y, rfl⟩
    refine ⟨IsFiltered.max j k, (F.map (IsFiltered.leftToMax j k)).hom x +
      (F.map (IsFiltered.rightToMax j k)).hom y, ?_⟩
    rw [map_add, ι_app_map_apply, ι_app_map_apply]
  neg_mem' := by
    rintro a ⟨j, x, rfl⟩
    exact ⟨j, -x, map_neg _ _⟩

/-- Every element of a filtered colimit of rings is the image of an element of one of the stages. -/
lemma exists_ι_app_eq {d : Cocone F} (hd : IsColimit d) (z : d.pt) :
    ∃ (j : J) (x : F.obj j), (d.ι.app j).hom x = z := by
  have hmem (j : J) (y : F.obj j) : (d.ι.app j).hom y ∈ jointRange d := ⟨j, y, rfl⟩
  let e : Cocone F :=
    { pt := CommRingCat.of (jointRange d)
      ι :=
      { app j := CommRingCat.ofHom ((d.ι.app j).hom.codRestrict (jointRange d) (hmem j))
        naturality := fun j k g ↦ by
          ext y
          refine Subtype.ext ?_
          change (d.ι.app k).hom ((F.map g).hom y) = (d.ι.app j).hom y
          exact ι_app_map_apply d g y } }
  have hcomp : hd.desc e ≫ CommRingCat.ofHom (jointRange d).subtype = 𝟙 d.pt := by
    refine hd.hom_ext fun j ↦ ?_
    rw [← Category.assoc, hd.fac e j, Category.comp_id]
    ext y
    rfl
  have h2 := congrArg (fun r : d.pt ⟶ d.pt ↦ r.hom z) hcomp
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, CommRingCat.hom_id,
    RingHom.id_apply, CommRingCat.hom_ofHom] at h2
  obtain ⟨j, x, hx⟩ := ((hd.desc e).hom z).2
  exact ⟨j, x, hx.trans h2⟩

/-- Let a cocone on a filtered diagram of rings be a colimit and `q` a surjection from its vertex
onto a ring `T` of finite type over the stage `j₀`. Then `q` composed with the colimit map is
surjective at all sufficiently late stages. -/
lemma exists_surjective_comp_ι {d : Cocone F} (hd : IsColimit d) (j₀ : J)
    {T : CommRingCat.{u}} (q : d.pt ⟶ T) (hq : Function.Surjective q.hom)
    (hft : RingHom.FiniteType (d.ι.app j₀ ≫ q).hom) :
    ∃ j₁ : J, ∀ (j : J) (_ : j₁ ⟶ j), Function.Surjective (d.ι.app j ≫ q).hom := by
  classical
  have hstage : ∀ b : T, ∃ (j : J) (x : F.obj j), q.hom ((d.ι.app j).hom x) = b := fun b ↦ by
    obtain ⟨a, ha⟩ := hq b
    obtain ⟨j, x, hx⟩ := exists_ι_app_eq hd a
    exact ⟨j, x, by rw [hx, ha]⟩
  choose jb xb hxb using hstage
  let : Algebra (F.obj j₀) T := (d.ι.app j₀ ≫ q).hom.toAlgebra
  obtain ⟨σ, hσ⟩ := (hft : Algebra.FiniteType (F.obj j₀) T).out
  obtain ⟨m, hm⟩ := IsFiltered.sup_objs_exists (insert j₀ (σ.image jb))
  obtain ⟨g₀⟩ := hm (Finset.mem_insert_self j₀ (σ.image jb))
  let : Algebra (F.obj j₀) (F.obj m) := (F.map g₀).hom.toAlgebra
  let : Algebra (F.obj m) T := (d.ι.app m ≫ q).hom.toAlgebra
  have : IsScalarTower (F.obj j₀) (F.obj m) T := IsScalarTower.of_algebraMap_eq fun y ↦ by
    exact (ι_app_map_comp_apply d q g₀ y).symm
  let ψ : F.obj m →ₐ[F.obj j₀] T := IsScalarTower.toAlgHom _ _ _
  have hψ (y : F.obj m) : ψ y = (d.ι.app m ≫ q).hom y := rfl
  have hgen : (σ : Set T) ⊆ (ψ.range : Set T) := by
    intro b hb
    obtain ⟨gb⟩ := hm (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem jb (Finset.mem_coe.mp hb)))
    exact ⟨(F.map gb).hom (xb b), (hψ _).trans ((ι_app_map_comp_apply d q gb _).trans (hxb b))⟩
  have hle : Algebra.adjoin (F.obj j₀) (σ : Set T) ≤ ψ.range := Algebra.adjoin_le hgen
  rw [hσ] at hle
  have hsurjψ : Function.Surjective ψ := (AlgHom.range_eq_top ψ).mp (top_le_iff.mp hle)
  have hsurjm : Function.Surjective (d.ι.app m ≫ q).hom := fun z ↦ by
    obtain ⟨y, hy⟩ := hsurjψ z
    exact ⟨y, (hψ y).symm.trans hy⟩
  refine ⟨m, fun j g z ↦ ?_⟩
  obtain ⟨y, hy⟩ := hsurjm z
  exact ⟨(F.map g).hom y, (ι_app_map_comp_apply d q g y).trans hy⟩

end FilteredColimit

/-! ### The affine case -/

/-- A closed immersion `Z ⟶ lim Eₖ` into a cofiltered limit of affine schemes, locally of finite
type over one stage, is a closed immersion into some stage. -/
lemma exists_isClosedImmersion_comp_π_app_of_isAffine {K : Type w} [Category.{v} K]
    [IsCofiltered K] (E : K ⥤ Scheme.{u}) [∀ k, IsAffine (E.obj k)]
    (e : Cone E) (he : IsLimit e) {Z : Scheme.{u}} (g : Z ⟶ e.pt)
    (hg : IsClosedImmersion g) (k₀ : K) (hgft : LocallyOfFiniteType (g ≫ e.π.app k₀)) :
    ∃ k₁ : K, ∀ (k : K) (_ : k ⟶ k₁), IsClosedImmersion (g ≫ e.π.app k) := by
  have := hg
  have := hgft
  have hpt : IsAffine e.pt := Scheme.isAffine_of_isLimit e he
  obtain ⟨hZaff, hsurj⟩ := IsClosedImmersion.isAffine_surjective_of_isAffine g
  have := hZaff
  have hft : RingHom.FiniteType ((g ≫ e.π.app k₀).appTop).hom := by
    simpa [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE] using
      (g ≫ e.π.app k₀).finiteType_appLE (isAffineOpen_top _) (isAffineOpen_top _) (by simp)
  have : ∀ k : Kᵒᵖ, IsAffine ((E.op.obj k).unop) := fun k ↦
    inferInstanceAs (IsAffine (E.obj k.unop))
  have : PreservesColimit E.op Scheme.Γ := preservesColimit_Γ E.op
  have hΓ : IsColimit (Scheme.Γ.mapCocone e.op) := isColimitOfPreserves Scheme.Γ he.op
  have hι : ∀ k : K, (Scheme.Γ.mapCocone e.op).ι.app (op k) ≫ g.appTop =
      (g ≫ e.π.app k).appTop := fun k ↦ (Scheme.Hom.comp_appTop _ _).symm
  have hftι : RingHom.FiniteType
      ((Scheme.Γ.mapCocone e.op).ι.app (op k₀) ≫ g.appTop).hom := by
    rwa [hι k₀]
  obtain ⟨j₁, hj₁⟩ := exists_surjective_comp_ι hΓ (op k₀) g.appTop hsurj hftι
  refine ⟨j₁.unop, fun k hk ↦ ?_⟩
  have hs := hj₁ (op k) hk.op
  rw [hι k] at hs
  exact IsClosedImmersion.of_surjective_of_isAffine _ hs

/-! ### The transition morphisms -/

variable {I : Type v} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
  {S Y : Scheme.{u}} (D : Iᵒᵖ ⥤ Scheme.{u}) (t : D ⟶ (Functor.const Iᵒᵖ).obj S)
  (c : Cone D) (hc : IsLimit c) (s : c.pt ⟶ S) (f : Y ⟶ c.pt)

omit [Nonempty I] [IsDirected I (· ≤ ·)] in
/-- In an inverse system of schemes indexed by the opposite of a preorder, every transition morphism
is affine if those of the relations `i ≤ j` are. -/
lemma isAffineHom_map [∀ ⦃i j : I⦄ (h : i ≤ j), IsAffineHom (D.map (homOfLE h).op)]
    {a b : Iᵒᵖ} (g : a ⟶ b) : IsAffineHom (D.map g) := by
  have h : b.unop ≤ a.unop := leOfHom g.unop
  have hg : g = (homOfLE h).op := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  rw [hg]
  infer_instance

/-! ### The affine-local step -/

/-- The restriction of `f` over the preimage of an open of a stage in the limit. -/
private noncomputable def preimageRestrict {K : Type w} [Category.{v} K] {E : K ⥤ Scheme.{u}}
    (e : Cone E) {Z : Scheme.{u}} (g : Z ⟶ e.pt) (k₀ : K) (V : (E.obj k₀).Opens) :
    (g ⁻¹ᵁ e.π.app k₀ ⁻¹ᵁ V).toScheme ⟶ (preimageCone E e k₀ V).pt :=
  g.resLE (e.π.app k₀ ⁻¹ᵁ V) (g ⁻¹ᵁ e.π.app k₀ ⁻¹ᵁ V) le_rfl

/-- `preimageRestrict` composed with the projection to a stage is the restriction of the
composite. -/
private lemma preimageRestrict_comp_π_app {K : Type w} [Category.{v} K] {E : K ⥤ Scheme.{u}}
    (e : Cone E) {Z : Scheme.{u}} (g : Z ⟶ e.pt) {k₀ : K} (V : (E.obj k₀).Opens) (k : Over k₀) :
    preimageRestrict e g k₀ V ≫ (preimageCone E e k₀ V).π.app k =
      (g ≫ e.π.app k.left).resLE (E.map k.hom ⁻¹ᵁ V) (g ⁻¹ᵁ e.π.app k₀ ⁻¹ᵁ V)
        (by rw [Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage (e.π.app k.left), e.w]) :=
  Scheme.Hom.resLE_comp_resLE _ _ _ _

/-- If `Z` is locally of finite type over `S`, then so is the restriction of `Z ⟶ Eₖ` over the
preimage of `V`. -/
private lemma locallyOfFiniteType_preimageRestrict_comp_π_app {K : Type w} [Category.{v} K]
    {E : K ⥤ Scheme.{u}} (e : Cone E) {S Z : Scheme.{u}} (t : E ⟶ (Functor.const K).obj S)
    (s : e.pt ⟶ S) (hs : e.π ≫ t = (Functor.const K).map s) (g : Z ⟶ e.pt)
    [LocallyOfFiniteType (g ≫ s)] {k₀ : K} (V : (E.obj k₀).Opens) (k : Over k₀) :
    LocallyOfFiniteType (preimageRestrict e g k₀ V ≫ (preimageCone E e k₀ V).π.app k) := by
  have h : (preimageRestrict e g k₀ V ≫ (preimageCone E e k₀ V).π.app k) ≫
      (E.map k.hom ⁻¹ᵁ V).ι ≫ t.app k.left = (g ⁻¹ᵁ e.π.app k₀ ⁻¹ᵁ V).ι ≫ g ≫ s := by
    have hs' : e.π.app k.left ≫ t.app k.left = s := NatTrans.congr_app hs k.left
    rw [preimageRestrict_comp_π_app, ← hs']
    refine (Scheme.Hom.resLE_comp_ι_assoc _ _ _).trans ?_
    rw [Category.assoc]
  have : LocallyOfFiniteType ((preimageRestrict e g k₀ V ≫ (preimageCone E e k₀ V).π.app k) ≫
      (E.map k.hom ⁻¹ᵁ V).ι ≫ t.app k.left) := h ▸ inferInstance
  exact locallyOfFiniteType_of_comp _ ((E.map k.hom ⁻¹ᵁ V).ι ≫ t.app k.left)

/-- If the restriction of `g` over the preimage of `V`, composed with the projection to the stage
`k`, is a closed immersion, then so is the restriction of `Z ⟶ Eₖ` over the preimage of `V`. -/
private lemma isClosedImmersion_morphismRestrict_of_preimageRestrict {K : Type w} [Category.{v} K]
    {E : K ⥤ Scheme.{u}} (e : Cone E) {Z : Scheme.{u}} (g : Z ⟶ e.pt) {k₀ : K}
    (V : (E.obj k₀).Opens) (k : Over k₀)
    (h : IsClosedImmersion (preimageRestrict e g k₀ V ≫ (preimageCone E e k₀ V).π.app k)) :
    IsClosedImmersion ((g ≫ e.π.app k.left) ∣_ (E.map k.hom ⁻¹ᵁ V)) := by
  have heq : (g ≫ e.π.app k.left) ⁻¹ᵁ (E.map k.hom ⁻¹ᵁ V) = g ⁻¹ᵁ e.π.app k₀ ⁻¹ᵁ V := by
    rw [Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage (e.π.app k.left), e.w]
  rw [← Scheme.Hom.resLE_eq_morphismRestrict,
    Scheme.Hom.resLE_congr (g ≫ e.π.app k.left) _ rfl heq (@IsClosedImmersion)]
  rwa [preimageRestrict_comp_π_app] at h

include hc in
/-- On an affine open `V` of a stage `i₀`, the restriction of `Y ⟶ Xⱼ` over the preimage of `V` is a
closed immersion for all sufficiently late stages `j`. -/
private lemma exists_isClosedImmersion_morphismRestrict
    [∀ ⦃i j : I⦄ (h : i ≤ j), IsAffineHom (D.map (homOfLE h).op)]
    (hcomm : c.π ≫ t = (Functor.const Iᵒᵖ).map s)
    [LocallyOfFiniteType (f ≫ s)] [IsClosedImmersion f]
    (i₀ : I) {V : (D.obj (op i₀)).Opens} (hV : IsAffineOpen V) :
    ∃ k₁ : Over (op i₀), ∀ (k : Over (op i₀)) (_ : k ⟶ k₁),
      IsClosedImmersion ((f ≫ c.π.app k.left) ∣_ (D.map k.hom ⁻¹ᵁ V)) := by
  have hah : ∀ {a b : Iᵒᵖ} (g : a ⟶ b), IsAffineHom (D.map g) := fun g ↦ isAffineHom_map D g
  have := isAffine_preimageDiagram_obj D (op i₀) hV
  have : IsClosedImmersion (preimageRestrict c f (op i₀) V) := by
    rw [preimageRestrict, Scheme.Hom.resLE_eq_morphismRestrict]
    exact IsZariskiLocalAtTarget.restrict (P := @IsClosedImmersion) inferInstance _
  let k₀ : Over (op i₀) := Over.mk (𝟙 (op i₀))
  have hft := locallyOfFiniteType_preimageRestrict_comp_π_app c t s hcomm f V k₀
  obtain ⟨k₁, hk₁⟩ := exists_isClosedImmersion_comp_π_app_of_isAffine _ _
    (isLimitPreimageCone D c hc (op i₀) V) _ this k₀ hft
  exact ⟨k₁, fun k hk ↦
    isClosedImmersion_morphismRestrict_of_preimageRestrict c f V k (hk₁ k hk)⟩

/-! ### The eventual closed immersion -/

include hc in
/-- Let `X = lim Xᵢ` be the limit of a directed inverse system of quasi-compact schemes over `S`
with affine transition morphisms. If `f : Y ⟶ X` is a closed immersion and `Y` is locally of finite
type over `S`, then `Y ⟶ Xᵢ` is a closed immersion for all sufficiently large `i`. -/
@[stacks 081B "part (1)"]
theorem eventually_isClosedImmersion_comp_π_app
    (hcomm : c.π ≫ t = (Functor.const Iᵒᵖ).map s)
    [∀ i : I, CompactSpace (D.obj (op i))]
    [∀ ⦃i j : I⦄ (h : i ≤ j), IsAffineHom (D.map (homOfLE h).op)]
    [LocallyOfFiniteType (f ≫ s)] [IsClosedImmersion f] :
    ∀ᶠ i in atTop, IsClosedImmersion (f ≫ c.π.app (op i)) := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  let C := (D.obj (op i₀)).affineCover.finiteSubcover
  have (x : C.I₀) : IsAffine (C.X x) := by
    dsimp [C, Scheme.OpenCover.finiteSubcover]
    infer_instance
  choose k₁ hk₁ using fun x : C.I₀ ↦ exists_isClosedImmersion_morphismRestrict D t c hc s f hcomm
    i₀ (isAffineOpen_opensRange (C.f x))
  filter_upwards [eventually_ge_atTop i₀,
    eventually_all.2 fun x ↦ eventually_ge_atTop (k₁ x).left.unop] with i hi₀ hi
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := @IsClosedImmersion)
    (fun x ↦ D.map (homOfLE hi₀).op ⁻¹ᵁ (C.f x).opensRange) ?_ fun x ↦
      hk₁ x (Over.mk (homOfLE hi₀).op) (Over.homMk (homOfLE (hi x)).op (Subsingleton.elim _ _))
  rw [← Scheme.Hom.preimage_iSup, C.isOpenCover_opensRange.iSup_eq_top]
  exact Scheme.Hom.preimage_top _

end EventualLimit

end AlgebraicGeometry
