/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EventualFiniteness/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# Eventual finiteness in an inverse limit of schemes

Let `S` be a quasi-compact and quasi-separated scheme and let `X = lim Xᵢ` be a directed inverse
limit of quasi-compact and quasi-separated schemes over `S` whose transition morphisms are finite
and whose structure morphisms are locally of finite type. If `X → S` is integral, then `Xᵢ → S` is
finite for all sufficiently large `i`.

## Main results

* `DCAG.RingTheory.EventualFiniteness.isIntegral_comp_of_isIntegralElem_image`: if `φ : A → B` is
  integral and the image of `A` in `B` is integral over `R`, then `B` is integral over `R`.
* `AlgebraicGeometry.EventualFiniteness.exists_isAffineOpen_and_isIntegral_app_of_isLimit`: over a
  fixed affine open of the base, the preimage is eventually affine and the ring map eventually
  integral.
* `AlgebraicGeometry.Scheme.exists_isFinite_app_of_isLimit`: some member of a cofiltered inverse
  system of qcqs schemes with finite transition morphisms, locally of finite type over a qcqs base,
  is finite over the base as soon as the limit is integral over the base.
* `AlgebraicGeometry.eventually_isFinite_of_isLimit_of_isIntegral`: the directed-preorder form of
  the previous statement, phrased with `Filter.atTop`.

## References

* [Stacks Project, Tag 09ZN](https://stacks.math.columbia.edu/tag/09ZN)
-/

@[expose] public section

universe w v u

open CategoryTheory Limits

namespace DCAG.RingTheory.EventualFiniteness

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]

/-- Let `ψ : R → A` and `φ : A → B` be ring maps with `φ` integral. If every element of the image of
`φ` is integral over `R`, then `B` is integral over `R`. -/
theorem isIntegral_comp_of_isIntegralElem_image (ψ : R →+* A) (φ : A →+* B) (hφ : φ.IsIntegral)
    (hint : ∀ a : A, (φ.comp ψ).IsIntegralElem (φ a)) :
    (φ.comp ψ).IsIntegral := by
  let _ : Algebra R B := (φ.comp ψ).toAlgebra
  set A' := Algebra.adjoin R (Set.range φ)
  have hmem : ∀ a : A, φ a ∈ A' := fun a ↦ Algebra.subset_adjoin ⟨a, rfl⟩
  have : Algebra.IsIntegral R A' :=
    Algebra.IsIntegral.adjoin (by rintro x ⟨a, rfl⟩; exact hint a)
  have : Algebra.IsIntegral A' B := by
    refine ⟨fun b ↦ ?_⟩
    obtain ⟨p, hp, hpb⟩ := hφ b
    refine ⟨p.map (φ.codRestrict A' hmem), hp.map _, ?_⟩
    rw [Polynomial.eval₂_map, show (algebraMap A' B).comp (φ.codRestrict A' hmem) = φ from
      RingHom.ext fun _ ↦ rfl]
    exact hpb
  exact fun b ↦ (Algebra.IsIntegral.trans (R := R) A' (B := B)).isIntegral b

/-- If a generating set of `A` as an `R`-algebra has integral image in `B`, then the whole image of
`A` in `B` is integral over `R`. -/
theorem isIntegralElem_image_of_gens (ψ : R →+* A) (φ : A →+* B) (s : Set A)
    (hgen : ∀ a : A, a ∈ Subring.closure (Set.range ψ ∪ s))
    (hint : ∀ x ∈ s, (φ.comp ψ).IsIntegralElem (φ x)) :
    ∀ a : A, (φ.comp ψ).IsIntegralElem (φ a) := by
  let _ : Algebra R B := (φ.comp ψ).toAlgebra
  have key : Subring.closure (Set.range ψ ∪ s) ≤ (integralClosure R B).toSubring.comap φ := by
    rw [Subring.closure_le]
    rintro x (⟨r, rfl⟩ | hx)
    · exact isIntegral_algebraMap
    · exact hint x hx
  exact fun a ↦ key (hgen a)

/-- A ring map of finite type admits a finite set of algebra generators. -/
theorem exists_finset_gens (ψ : R →+* A) (hψ : ψ.FiniteType) :
    ∃ s : Finset A, ∀ a : A, a ∈ Subring.closure (Set.range ψ ∪ (s : Set A)) := by
  let _ : Algebra R A := ψ.toAlgebra
  obtain ⟨s, hs⟩ := hψ.1
  refine ⟨s, fun a ↦ ?_⟩
  have h : (Algebra.adjoin R (s : Set A)).toSubring = Subring.closure
      (Set.range (algebraMap R A) ∪ (s : Set A)) := Algebra.adjoin_eq_ring_closure _
  rw [hs, RingHom.algebraMap_toAlgebra] at h
  rw [← h]
  trivial

end DCAG.RingTheory.EventualFiniteness

namespace AlgebraicGeometry

/-- The underlying-ring-map form of `AlgebraicGeometry.Scheme.Hom.comp_app`. -/
lemma Scheme.Hom.comp_app_hom {X Y Z : Scheme.{u}} (a : X ⟶ Y) (b : Y ⟶ Z) (U : Z.Opens) :
    ((a ≫ b).app U).hom = (a.app (b ⁻¹ᵁ U)).hom.comp ((b.app U).hom) := by
  conv_lhs => rw [Scheme.Hom.comp_app]
  exact CommRingCat.hom_comp _ _

/-- The underlying-ring-map form of `AlgebraicGeometry.morphismRestrict_app`. -/
lemma morphismRestrict_app_hom {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens)
    (W : U.toScheme.Opens) :
    ((f ∣_ U).app W).hom =
      (X.presheaf.map (eqToHom (image_morphismRestrict_preimage f U W)).op).hom.comp
        ((f.app (U.ι ''ᵁ W)).hom) := by
  conv_lhs => rw [morphismRestrict_app]
  exact CommRingCat.hom_comp _ _

/-- If the ring map of `f` over an open `U` is integral, so is the ring map of `f ∣_ U` over `⊤`. -/
lemma isIntegral_app_top_morphismRestrict {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens)
    (h : RingHom.IsIntegral ((f.app U).hom)) :
    RingHom.IsIntegral (((f ∣_ U).app ⊤).hom) := by
  rw [morphismRestrict_app_hom f U ⊤]
  refine (RingHom.isIntegral_respectsIso.cancel_right_isIso (f.app (U.ι ''ᵁ ⊤))
    (X.presheaf.map (eqToHom (image_morphismRestrict_preimage f U ⊤)).op)).mpr ?_
  rwa [Scheme.Opens.ι_image_top]

/-- A morphism of affine schemes whose ring map is integral is integral. -/
@[ega "II 6.1.2" "special case"]
lemma isIntegralHom_of_isAffine {X Y : Scheme.{u}} (f : X ⟶ Y) [IsAffine Y]
    (hX : IsAffine X) (hf : RingHom.IsIntegral (f.app ⊤).hom) : IsIntegralHom f :=
  (@HasAffineProperty.iff_of_isAffine _ _ IsIntegralHom.hasAffineProperty _ _ f _).mpr ⟨hX, hf⟩

/-- Integrality of morphisms of schemes is Zariski-local on the target. -/
lemma isIntegralHom_of_iSup_eq_top {X Y : Scheme.{u}} (f : X ⟶ Y) {ι : Type*}
    (U : ι → Y.Opens) (hU : iSup U = ⊤) (h : ∀ k, IsIntegralHom (f ∣_ U k)) :
    IsIntegralHom f :=
  @IsZariskiLocalAtTarget.of_iSup_eq_top _
    (@HasAffineProperty.instIsZariskiLocalAtTarget _ _ IsIntegralHom.hasAffineProperty)
    _ _ f _ U hU h

/-- A section killed by `b` over an open `U` is killed by `a ≫ b` over `U`. -/
lemma app_eq_zero_of_comp {X Y Z : Scheme.{u}} (a : X ⟶ Y) (b : Y ⟶ Z) (U : Z.Opens)
    (s : Γ(Z, U)) (hs : (b.app U).hom s = 0) : ((a ≫ b).app U).hom s = 0 := by
  rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.comp_appLE, CommRingCat.hom_comp, RingHom.comp_apply,
    hs, map_zero]

namespace EventualFiniteness

section FreeIndexUniverse

variable {I : Type w} [Category.{v} I] {S : Scheme.{u}} (D : I ⥤ Scheme.{u})
    (t : D ⟶ (Functor.const I).obj S)

/-- Naturality of a transformation to a constant diagram: the structure morphism at `j` is the
transition morphism followed by the structure morphism at `k`. -/
lemma map_comp_app {j k : I} (g : j ⟶ k) : D.map g ≫ t.app k = t.app j := by
  simp [t.naturality g]

/-- The preimage of `V` under the structure morphism at `j`, pulled back along a transition morphism
`g : k ⟶ j`, is the preimage of `V` under the structure morphism at `k`. -/
private lemma preimage_map_preimage_eq {j k : I} (g : k ⟶ j) (V : S.Opens) :
    D.map g ⁻¹ᵁ (t.app j ⁻¹ᵁ V) = t.app k ⁻¹ᵁ V := by
  rw [← Scheme.Hom.comp_preimage, map_comp_app]

/-- A section killed by one transition morphism is killed by any transition morphism factoring
through it. -/
lemma app_map_eq_zero_of_comp {j k l : I} (g : k ⟶ l) (h : j ⟶ k) (U : (D.obj l).Opens)
    (s : Γ(D.obj l, U)) (hs : ((D.map g).app U).hom s = 0) :
    ((D.map (h ≫ g)).app U).hom s = 0 := by
  rw [D.map_comp h g]
  exact app_eq_zero_of_comp _ _ _ _ hs

end FreeIndexUniverse

variable {I : Type u} [Category.{u} I] {S : Scheme.{u}} (D : I ⥤ Scheme.{u})
    (t : D ⟶ (Functor.const I).obj S) (c : Cone D)

variable [IsCofiltered I] [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]

omit [∀ i, CompactSpace (D.obj i)] in
include c in
/-- Let `{ Dᵢ }` be a cofiltered inverse system of qcqs schemes with affine transition morphisms and
let `U` be a quasi-compact open of `Dᵢ`. If the preimage of `U` in the limit is affine, then the
preimage of `U` at some later stage is affine. -/
lemma exists_isAffineOpen_map_preimage_of_isLimit (hc : IsLimit c)
    [∀ {i j : I} (g : i ⟶ j), IsAffineHom (D.map g)]
    {i : I} (U : (D.obj i).Opens) (hU : IsCompact (U : Set (D.obj i)))
    (h : IsAffineOpen (c.π.app i ⁻¹ᵁ U)) :
    ∃ (j : I) (g : j ⟶ i), IsAffineOpen (D.map g ⁻¹ᵁ U) := by
  have (j : Over i) : CompactSpace ((opensDiagram D i U).obj j) :=
    isCompact_iff_compactSpace.mp (QuasiCompact.isCompact_preimage _ U.2 hU)
  have (j : Over i) : QuasiSeparatedSpace ((opensDiagram D i U).obj j) :=
    (isQuasiSeparated_iff_quasiSeparatedSpace _ (D.map _ ⁻¹ᵁ _).2).mp (.of_quasiSeparatedSpace _)
  have : IsAffine (opensCone D c i U).pt := h
  obtain ⟨j, hj⟩ := Scheme.exists_isAffine_of_isLimit _ _ (isLimitOpensCone D c hc i U)
  exact ⟨j.left, j.hom, hj⟩

omit [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)] in
include c in
/-- Let `U` be an affine open of a stage. If an element of `Γ(Dⱼ, U)` becomes integral over a ring
`A` in the limit, it does so at a later stage. -/
private lemma exists_isIntegralElem_app_map (hc : IsLimit c)
    [∀ {i j : I} (g : i ⟶ j), IsAffineHom (D.map g)] {j : I} {U : (D.obj j).Opens}
    (hU : IsAffineOpen U) {A : Type*} [CommRing A] (φ : A →+* Γ(D.obj j, U)) (x : Γ(D.obj j, U))
    (hx : (((c.π.app j).app U).hom.comp φ).IsIntegralElem (((c.π.app j).app U).hom x)) :
    ∃ (k : I) (g : k ⟶ j) (P : Polynomial A), P.Monic ∧
      ((D.map g).app U).hom (P.eval₂ φ x) = 0 := by
  obtain ⟨P, hP, hPx⟩ := hx
  obtain ⟨k, g, hg⟩ := exists_app_map_eq_zero_of_isLimit D c hc (U := U) hU.isCompact
    (P.eval₂ φ x) (by rw [Polynomial.hom_eval₂]; exact hPx)
  exact ⟨k, g, P, hP, hg⟩

omit [∀ i, QuasiSeparatedSpace (D.obj i)] in
open DCAG.RingTheory.EventualFiniteness in
omit [∀ i, CompactSpace (D.obj i)] in
include c in
/-- Let `U` be an affine open of a stage. If a ring map of finite type to `Γ(Dⱼ, U)` becomes
integral in the limit, it does so at a later stage. -/
private lemma exists_isIntegral_app_map_comp [Quiver.IsThin I] (hc : IsLimit c)
    [∀ {i j : I} (g : i ⟶ j), IsFinite (D.map g)] {j : I} {U : (D.obj j).Opens}
    (hU : IsAffineOpen U) {A : Type*} [CommRing A] (φ : A →+* Γ(D.obj j, U)) (hφ : φ.FiniteType)
    (h : (((c.π.app j).app U).hom.comp φ).IsIntegral) :
    ∃ (k : I) (g : k ⟶ j), (((D.map g).app U).hom.comp φ).IsIntegral := by
  classical
  obtain ⟨s, hs⟩ := exists_finset_gens _ hφ
  choose l a P hP hPx using fun x ↦ exists_isIntegralElem_app_map D c hc hU φ x (h _)
  obtain ⟨k, T⟩ := IsCofiltered.inf_objs_exists (insert j (s.image l))
  obtain ⟨g⟩ := T (Finset.mem_insert_self _ _)
  refine ⟨k, g, isIntegral_comp_of_isIntegralElem_image _ _
    (IsFinite.finite_app (D.map g) U hU).to_isIntegral
    (isIntegralElem_image_of_gens φ _ _ hs fun x hx ↦ ⟨P x, hP x, ?_⟩)⟩
  refine (Polynomial.hom_eval₂ (P x) φ ((D.map g).app U).hom x).symm.trans ?_
  have hmem : l x ∈ insert j (s.image l) :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx)
  rw [show g = (T hmem).some ≫ a x from Subsingleton.elim _ _]
  exact app_map_eq_zero_of_comp D (a x) _ _ _ (hPx x)

include c in
/-- Over a fixed affine open `V` of the base, at some stage `j` below any prescribed index the
preimage of `V` is affine and the ring map `Γ(S, V) → Γ(Dⱼ, pⱼ⁻¹V)` is integral. -/
lemma exists_isAffineOpen_and_isIntegral_app_of_isLimit
    [Quiver.IsThin I] [QuasiSeparatedSpace S] (hc : IsLimit c) (f : c.pt ⟶ S) [IsIntegralHom f]
    (hf : ∀ i, f = c.π.app i ≫ t.app i)
    [∀ {i j : I} (g : i ⟶ j), IsFinite (D.map g)]
    [∀ i, LocallyOfFiniteType (t.app i)]
    (i : I) (V : S.Opens) (hV : IsAffineOpen V) :
    ∃ (j : I) (_ : j ⟶ i), IsAffineOpen (t.app j ⁻¹ᵁ V) ∧
      RingHom.IsIntegral (((t.app j).app V).hom) := by
  have : ∀ j : I, QuasiSeparatedSpace ↥(((Functor.const I).obj S).obj j) :=
    fun _ ↦ inferInstanceAs (QuasiSeparatedSpace ↥S)
  have hUcpt : IsCompact ((t.app i ⁻¹ᵁ V : (D.obj i).Opens) : Set (D.obj i)) :=
    QuasiCompact.isCompact_preimage (f := t.app i) _ V.2 hV.isCompact
  have hlim : IsAffineOpen (c.π.app i ⁻¹ᵁ (t.app i ⁻¹ᵁ V)) := by
    rw [← Scheme.Hom.comp_preimage, ← hf i]; exact hV.preimage f
  obtain ⟨j₀, g₀, haff₀⟩ :=
    exists_isAffineOpen_map_preimage_of_isLimit D c hc (t.app i ⁻¹ᵁ V) hUcpt hlim
  have haff : IsAffineOpen (t.app j₀ ⁻¹ᵁ V) := by
    rwa [← preimage_map_preimage_eq D t g₀]
  obtain rfl := hf j₀
  have hintlim : RingHom.IsIntegral ((((c.π.app j₀).app (t.app j₀ ⁻¹ᵁ V)).hom).comp
      (((t.app j₀).app V).hom)) := by
    rw [← Scheme.Hom.comp_app_hom]
    exact IsIntegralHom.isIntegral_app _ V hV
  have hftype : RingHom.FiniteType (((t.app j₀).app V).hom) := by
    have h := HasRingHomProperty.appLE @LocallyOfFiniteType (t.app j₀) inferInstance ⟨V, hV⟩
      ⟨t.app j₀ ⁻¹ᵁ V, haff⟩ le_rfl
    rwa [← Scheme.Hom.app_eq_appLE] at h
  obtain ⟨k, g₁, hg₁⟩ := exists_isIntegral_app_map_comp D c hc haff _ hftype hintlim
  refine ⟨k, g₁ ≫ g₀, ?_, ?_⟩
  · rw [← preimage_map_preimage_eq D t g₁]
    exact haff.preimage (D.map g₁)
  · rwa [← map_comp_app D t g₁, Scheme.Hom.comp_app_hom]

end EventualFiniteness

open EventualFiniteness in
/-- Let `{ Dᵢ }` be a cofiltered inverse system of quasi-compact and quasi-separated schemes over
such a scheme `S`, with finite transition morphisms and structure morphisms locally of finite type.
If the limit is integral over `S`, then some `Dᵢ → S` is finite. -/
lemma Scheme.exists_isFinite_app_of_isLimit {I : Type u} [Category.{u} I] [IsCofiltered I]
    [Quiver.IsThin I] {S : Scheme.{u}} [CompactSpace S] [QuasiSeparatedSpace S]
    (D : I ⥤ Scheme.{u}) (t : D ⟶ (Functor.const I).obj S) (c : Cone D) (hc : IsLimit c)
    (f : c.pt ⟶ S) [IsIntegralHom f] (hf : ∀ i, f = c.π.app i ≫ t.app i)
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    [∀ {i j : I} (g : i ⟶ j), IsFinite (D.map g)]
    [∀ i, LocallyOfFiniteType (t.app i)] :
    ∃ k : I, IsFinite (t.app k) := by
  classical
  obtain ⟨i₁⟩ := IsCofiltered.nonempty (C := I)
  obtain ⟨σ, hσ⟩ := isCompact_univ.elim_finite_subcover
    (fun U : S.affineOpens ↦ ((U : S.Opens) : Set S)) (fun U ↦ (U : S.Opens).2)
    (fun x hx ↦ by simpa using (iSup_affineOpens_eq_top S).ge hx)
  have key : ∀ U : S.affineOpens, ∃ (j : I) (_ : j ⟶ i₁),
      IsAffineOpen (t.app j ⁻¹ᵁ (U : S.Opens)) ∧
        RingHom.IsIntegral (((t.app j).app (U : S.Opens)).hom) :=
    fun U ↦ exists_isAffineOpen_and_isIntegral_app_of_isLimit D t c hc f hf i₁ U U.2
  choose jU _ hjU using key
  obtain ⟨k, T⟩ := IsCofiltered.inf_objs_exists (σ.image jU)
  refine ⟨k, (IsFinite.iff_isIntegralHom_and_locallyOfFiniteType _).mpr ⟨?_, inferInstance⟩⟩
  refine isIntegralHom_of_iSup_eq_top _ (fun U : {U // U ∈ σ} ↦ ((U.1 : S.Opens))) ?_ ?_
  · refine TopologicalSpace.Opens.ext ?_
    rw [TopologicalSpace.Opens.coe_iSup]
    refine Set.eq_univ_of_univ_subset (hσ.trans ?_)
    simp only [Set.iUnion_subset_iff]
    intro U hU
    exact Set.subset_iUnion_of_subset ⟨U, hU⟩ le_rfl
  · intro U
    obtain ⟨h⟩ := T (Finset.mem_image_of_mem _ U.2)
    have : IsAffine ((U.1 : S.Opens)).toScheme := U.1.2
    have hA : IsAffineOpen (t.app k ⁻¹ᵁ ((U.1 : S.Opens))) := by
      rw [← preimage_map_preimage_eq D t h]
      exact (hjU U.1).1.preimage (D.map h)
    have hI : RingHom.IsIntegral (((t.app k).app ((U.1 : S.Opens))).hom) := by
      rw [← map_comp_app D t h, Scheme.Hom.comp_app_hom]
      exact RingHom.isIntegral_stableUnderComposition _ _ (hjU U.1).2
        (IsFinite.finite_app (D.map h) _ (hjU U.1).1).to_isIntegral
    exact isIntegralHom_of_isAffine _ hA (isIntegral_app_top_morphismRestrict _ _ hI)

open EventualFiniteness in
/-- In a directed inverse system of quasi-compact and quasi-separated schemes over such a scheme,
with finite transition morphisms and stages locally of finite type over the base, the stages are
eventually finite over the base if the limit is integral over it. -/
@[stacks 09ZN]
theorem eventually_isFinite_of_isLimit_of_isIntegral
    {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    {S : Scheme.{u}} [CompactSpace S] [QuasiSeparatedSpace S]
    (F : Iᵒᵖ ⥤ Scheme.{u}) (p : F ⟶ (Functor.const Iᵒᵖ).obj S)
    (c : Cone F) (hc : IsLimit c) (f : c.pt ⟶ S)
    (hf : ∀ i, f = c.π.app (Opposite.op i) ≫ p.app (Opposite.op i))
    [IsIntegralHom f]
    [∀ i, CompactSpace (F.obj (Opposite.op i))]
    [∀ i, QuasiSeparatedSpace (F.obj (Opposite.op i))]
    (haffine : ∀ {i j : I} (h : i ≤ j),
      IsAffineHom (F.map (homOfLE h).op))
    (hfinite : ∀ {i j : I} (h : i ≤ j),
      IsFinite (F.map (homOfLE h).op))
    [∀ i, LocallyOfFiniteType (p.app (Opposite.op i))] :
    ∀ᶠ i in Filter.atTop, IsFinite (p.app (Opposite.op i)) := by
  have : ∀ k : Iᵒᵖ, CompactSpace (F.obj k) :=
    fun k ↦ inferInstanceAs (CompactSpace ↥(F.obj (Opposite.op k.unop)))
  have : ∀ k : Iᵒᵖ, QuasiSeparatedSpace (F.obj k) :=
    fun k ↦ inferInstanceAs (QuasiSeparatedSpace ↥(F.obj (Opposite.op k.unop)))
  have : ∀ k : Iᵒᵖ, LocallyOfFiniteType (p.app k) :=
    fun k ↦ inferInstanceAs (LocallyOfFiniteType (p.app (Opposite.op k.unop)))
  have : ∀ {k l : Iᵒᵖ} (g : k ⟶ l), IsAffineHom (F.map g) := by
    intro k l g
    exact haffine (leOfHom g.unop)
  have : ∀ {k l : Iᵒᵖ} (g : k ⟶ l), IsFinite (F.map g) := by
    intro k l g
    exact hfinite (leOfHom g.unop)
  obtain ⟨k, hk⟩ := Scheme.exists_isFinite_app_of_isLimit F p c hc f (fun k ↦ hf k.unop)
  rw [Filter.eventually_atTop]
  refine ⟨k.unop, fun j hj ↦ ?_⟩
  have := hk
  rw [← map_comp_app F p (homOfLE hj).op]
  infer_instance

end AlgebraicGeometry
