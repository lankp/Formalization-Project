/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/QuasiCompact/ObjectsAndColimits.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.CategoryTheory.Sites.Hypercover.One
public import Preliminaries.SitesAndSheaves.QuasiCompact
public import Preliminaries.SitesAndSheaves.Stackification.UniversalProperty
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Sections of a filtered colimit of sheaves of sets over an object

## Main definitions

* `CategoryTheory.GrothendieckTopology.HasFiniteQuasiCompactCoverings`: every covering of `U` has
  a refinement by a finite covering whose fibre products exist and are quasi-compact.

## Main results

* `CategoryTheory.Sheaf.injective_and_bijective_colimit_post_sheafSections`: the map from
  `colim F i (U)` to `(colim F i)(U)` is injective if the transition maps are monomorphisms or `U`
  is quasi-compact. It is bijective if both hold, and if `U` has finite quasi-compact coverings.

## References

* [Stacks Project, Tag 0738](https://stacks.math.columbia.edu/tag/0738)
-/

@[expose] public section

universe w₃ w₂ w₁ v u
open CategoryTheory Limits Opposite

namespace DCAG.Filtered

/-- Finitely many objects of a filtered category have a common upper bound. -/
lemma exists_hom_of_finite {I : Type w₁} [Category.{w₂} I] [IsFiltered I] {T : Type*}
    [Finite T] (k : T → I) : ∃ j : I, ∀ t, Nonempty (k t ⟶ j) := by
  classical
  cases nonempty_fintype T
  obtain ⟨j, hj⟩ := IsFiltered.sup_objs_exists (Finset.univ.image k)
  exact ⟨j, fun t ↦ hj (Finset.mem_image_of_mem k (Finset.mem_univ t))⟩

end DCAG.Filtered

namespace DCAG.Sites.FilteredColimitSections

section Filtered

variable {I : Type w₁} [Category.{w₂} I] [IsFiltered I]

/-- Finitely many morphisms from `i₀` in a filtered category have a common continuation: there are
`v t : k t ⟶ k'` such that `w t ≫ v t` does not depend on `t`. -/
lemma exists_comp_eq_of_finite {T : Type*} [Finite T] (i₀ : I) (k : T → I)
    (w : ∀ t, i₀ ⟶ k t) : ∃ (k' : I) (w' : i₀ ⟶ k') (v : ∀ t, k t ⟶ k'), ∀ t, w t ≫ v t = w' := by
  classical
  have : Fintype T := Fintype.ofFinite T
  let O : Finset I := insert i₀ (Finset.univ.image k)
  have hi₀ : i₀ ∈ O := Finset.mem_insert_self _ _
  have hk : ∀ t, k t ∈ O := fun t ↦
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem k (Finset.mem_univ t))
  let H : Finset (Σ' (X Y : I) (_ : X ∈ O) (_ : Y ∈ O), X ⟶ Y) :=
    Finset.univ.image (fun t : T ↦ ⟨i₀, k t, hi₀, hk t, w t⟩)
  exact
    ⟨IsFiltered.sup O H, IsFiltered.toSup O H hi₀, fun t ↦ IsFiltered.toSup O H (hk t), fun t ↦
      IsFiltered.toSup_commutes O H hi₀ (hk t) (Finset.mem_image_of_mem _ (Finset.mem_univ t))⟩

end Filtered

section Site

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- A monomorphism of sheaves of sets is injective on sections. -/
private lemma injective_app_of_mono {P Q : Sheaf J (Type max u v)} {f : P ⟶ Q} (hf : Mono f)
    (V : C) : Function.Injective (f.hom.app (op V)) := by
  have := hf
  exact
    (CategoryTheory.mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app f.hom).1 inferInstance _)

/-- Two sections of a sheaf of sets that agree on the members of a covering are equal. -/
private lemma sheaf_ext_of_cover {P : Cᵒᵖ ⥤ Type max u v} (hP : Presheaf.IsSheaf J P) {W : C}
    (𝒱 : PreZeroHypercover.{max u v} W) (h𝒱 : 𝒱.sieve₀ ∈ J W) {x y : P.obj (op W)}
    (h : ∀ b, P.map (𝒱.f b).op x = P.map (𝒱.f b).op y) : x = y :=
  𝒱.ext_of_isSeparatedFor
    (Presieve.isSeparatedFor_iff_generate.2
      (((isSheaf_iff_isSheaf_of_type J P).1 hP).isSeparated _ h𝒱))
    h

/-- A compatible family of sections on the members of a covering comes from a section. -/
private lemma exists_glue {P : Cᵒᵖ ⥤ Type max u v} (hP : Presheaf.IsSheaf J P) {W : C}
    (𝒱 : PreZeroHypercover.{max u v} W) (h𝒱 : 𝒱.sieve₀ ∈ J W) (x : ∀ b : 𝒱.I₀, P.obj (op (𝒱.X b)))
    (hx :
      ∀ (b b' : 𝒱.I₀) (Z : C) (p : Z ⟶ 𝒱.X b) (q : Z ⟶ 𝒱.X b'),
        p ≫ 𝒱.f b = q ≫ 𝒱.f b' → P.map p.op (x b) = P.map q.op (x b')) :
    ∃ t : P.obj (op W), ∀ b, P.map (𝒱.f b).op t = x b := by
  obtain ⟨t, ht, -⟩ :=
    (Presieve.isSheafFor_arrows_iff _ _).1
      (((isSheaf_iff_isSheaf_of_type J P).1 hP).isSheafFor _ h𝒱) x hx
  exact ⟨t, ht⟩

/-- If the restrictions of `x` and `y` to the fibre product of `f` and `g` agree, then so do the
restrictions along `p'` and `q'` whenever `p' ≫ f = q' ≫ g`. -/
lemma map_op_eq_of_comp_eq_of_isPullback {P : Cᵒᵖ ⥤ Type w₃} {A B X Y : C} {p : X ⟶ A}
    {q : X ⟶ B} {f : A ⟶ Y} {g : B ⟶ Y} (hpb : IsPullback p q f g) {x : P.obj (op A)}
    {y : P.obj (op B)} (h : P.map p.op x = P.map q.op y) {Z : C} (p' : Z ⟶ A) (q' : Z ⟶ B)
    (hpq : p' ≫ f = q' ≫ g) : P.map p'.op x = P.map q'.op y :=
  calc
    P.map p'.op x = P.map (hpb.lift p' q' hpq ≫ p).op x := by rw [hpb.lift_fst]
    _ = P.map (hpb.lift p' q' hpq).op (P.map p.op x) := by rw [op_comp, Functor.map_comp_apply]
    _ = P.map (hpb.lift p' q' hpq).op (P.map q.op y) := by rw [h]
    _ = P.map (hpb.lift p' q' hpq ≫ q).op y := by rw [op_comp, Functor.map_comp_apply]
    _ = P.map q'.op y := by rw [hpb.lift_snd]

/-- The members of a sieve generate it. -/
private lemma sieve₀_preZeroHypercover {U : C} (S : Sieve U) :
    S.arrows.preZeroHypercover.sieve₀ = S := by
  rw [PreZeroHypercover.sieve₀, Sieve.ofArrows, ← PreZeroHypercover.presieve₀,
    Presieve.presieve₀_preZeroHypercover, Sieve.generate_sieve]

/-- A covering sieve of a quasi-compact object contains a finite family that is refined by a
covering. -/
lemma exists_finite_family_of_isQuasiCompactObject {U : C} (hU : J.IsQuasiCompactObject U)
    {S : Sieve U} (hS : S ∈ J U) :
    ∃ (𝒲 : PreZeroHypercover.{max u v} U) (_ : Finite 𝒲.I₀) (_ : ∀ t, S (𝒲.f t)) (𝒱 :
      PreZeroHypercover.{max u v} U) (_ : 𝒱.Hom 𝒲), 𝒱.sieve₀ ∈ J U := by
  obtain ⟨𝒱, φ, h𝒱, hfin⟩ :=
    hU S.arrows.preZeroHypercover
      (by rwa [sieve₀_preZeroHypercover])
  exact
    ⟨S.arrows.preZeroHypercover.restrictIndex (fun r : Set.range φ.s₀ ↦ r.1), hfin.to_subtype,
      fun r ↦ r.1.2, 𝒱, { s₀ := fun c ↦ ⟨φ.s₀ c, c, rfl⟩, h₀ := φ.h₀, w₀ := φ.w₀ }, h𝒱⟩

end Site

section FiniteCoverings

/-- Every covering of `U` has a refinement by a finite covering whose fibre products over `U` exist
and are quasi-compact. -/
def _root_.CategoryTheory.GrothendieckTopology.HasFiniteQuasiCompactCoverings
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (U : C) : Prop :=
  ∀ S ∈ J U,
    ∃ 𝒱 : PreZeroHypercover.{max u v} U,
      Finite 𝒱.I₀ ∧
        𝒱.sieve₀ ∈ J U ∧
        𝒱.sieve₀ ≤ S ∧
        ∀ j j' : 𝒱.I₀,
          ∃ (W : C) (p : W ⟶ 𝒱.X j) (q : W ⟶ 𝒱.X j'),
            IsPullback p q (𝒱.f j) (𝒱.f j') ∧ J.IsQuasiCompactObject W

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- An object is quasi-compact if every covering sieve of it contains a finite covering. -/
private lemma isQuasiCompactObject_of_forall_exists_finite {U : C}
    (H :
      ∀ S ∈ J U,
        ∃ 𝒱 : PreZeroHypercover.{max u v} U, Finite 𝒱.I₀ ∧ 𝒱.sieve₀ ∈ J U ∧ 𝒱.sieve₀ ≤ S) :
    J.IsQuasiCompactObject U := by
  intro 𝒰 h𝒰
  obtain ⟨𝒱, hfin, h𝒱, hle⟩ := H 𝒰.sieve₀ h𝒰
  choose s α hα using fun c : 𝒱.I₀ ↦ (Sieve.mem_ofArrows_iff _ _ _).1 (hle _ (𝒱.sieve₀_f c))
  exact ⟨𝒱, ⟨s, α, fun c ↦ (hα c).symm⟩, h𝒱, Set.finite_range _⟩

/-- An object with finite quasi-compact coverings is quasi-compact. -/
private lemma isQuasiCompactObject_of_hasFiniteQuasiCompactCoverings {U : C}
    (H : J.HasFiniteQuasiCompactCoverings U) : J.IsQuasiCompactObject U :=
  isQuasiCompactObject_of_forall_exists_finite fun S hS ↦ by
    obtain ⟨𝒱, hfin, h𝒱, hle, -⟩ := H S hS
    exact ⟨𝒱, hfin, h𝒱, hle⟩

end FiniteCoverings

section Main

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {I : Type w₁} [Category.{w₂} I]
  [IsFiltered I] [HasColimitsOfShape I (Type max u v)] (F : I ⥤ Sheaf J (Type max u v))

/-- The sections over `W` of the colimit of the presheaves `F i` are the colimit of the sections
over `W`. -/
private noncomputable def isColimitSections (W : C) :
    IsColimit
      (((evaluation Cᵒᵖ (Type max u v)).obj (op W)).mapCocone
        (colimit.cocone (F ⋙ sheafToPresheaf J (Type max u v)))) :=
  isColimitOfPreserves _ (colimit.isColimit _)

/-- The sheafification of the colimit of the presheaves `F i` is the colimit of the sheaves `F i`.
-/
private noncomputable def sheafifyIso :
    CategoryTheory.sheafify J (colimit (F ⋙ sheafToPresheaf J (Type max u v))) ≅ (colimit F).obj :=
  (sheafToPresheaf J (Type max u v)).mapIso
    (IsColimit.coconePointUniqueUpToIso
      (Sheaf.isColimitSheafifyCocone (colimit.cocone (F ⋙ sheafToPresheaf J (Type max u v)))
        (colimit.isColimit _))
      (colimit.isColimit F))

omit [IsFiltered I] in
/-- Up to `sheafifyIso`, the map from the colimit of presheaves to the colimit of sheaves is the
sheafification map. -/
private lemma toSheafify_comp_eq :
    CategoryTheory.toSheafify J (colimit (F ⋙ sheafToPresheaf J (Type max u v))) ≫
        (sheafifyIso F).hom =
      colimit.post F (sheafToPresheaf J (Type max u v)) := by
  refine colimit.hom_ext fun i ↦ ?_
  have h :
    ((Sheaf.sheafifyCocone (colimit.cocone (F ⋙ sheafToPresheaf J (Type max u v)))).ι.app i).hom =
      colimit.ι (F ⋙ sheafToPresheaf J (Type max u v)) i ≫
        CategoryTheory.toSheafify J (colimit (F ⋙ sheafToPresheaf J (Type max u v))) :=
    Sheaf.sheafifyCocone_ι_app_val _ i
  rw [colimit.ι_post, ← Category.assoc, ← h]
  exact
    congrArg (fun f : F.obj i ⟶ colimit F ↦ f.hom)
      (IsColimit.comp_coconePointUniqueUpToIso_hom _ (colimit.isColimit F) i)

omit [IsFiltered I] in
/-- The map from the colimit of presheaves to the colimit of sheaves is locally surjective. -/
private lemma isLocallySurjective_post :
    Presheaf.IsLocallySurjective J (colimit.post F (sheafToPresheaf J (Type max u v))) := by
  rw [← toSheafify_comp_eq F]
  exact
    Presheaf.isLocallySurjective_comp J
      (CategoryTheory.toSheafify J (colimit (F ⋙ sheafToPresheaf J (Type max u v))))
      (sheafifyIso F).hom

omit [IsFiltered I] in
/-- The map from the colimit of presheaves to the colimit of sheaves is locally injective. -/
private lemma isLocallyInjective_post :
    Presheaf.IsLocallyInjective J (colimit.post F (sheafToPresheaf J (Type max u v))) := by
  rw [← toSheafify_comp_eq F]
  exact
    Presheaf.isLocallyInjective_comp J
      (CategoryTheory.toSheafify J (colimit (F ⋙ sheafToPresheaf J (Type max u v))))
      (sheafifyIso F).hom

omit [IsFiltered I] in
/-- The value of the map from the colimit of presheaves to the colimit of sheaves on a section of `F
i`. -/
private lemma post_app_ι (W : C) (i : I) (s : (F.obj i).obj.obj (op W)) :
    (colimit.post F (sheafToPresheaf J (Type max u v))).app (op W)
        ((colimit.ι (F ⋙ sheafToPresheaf J (Type max u v)) i).app (op W) s) =
      (colimit.ι F i).hom.app (op W) s :=
  ConcreteCategory.congr_hom
    (NatTrans.congr_app (colimit.ι_post F (sheafToPresheaf J (Type max u v)) i) (op W)) s

omit [IsFiltered I] in
/-- The value of the map from `colim F i (W)` to `(colim F i)(W)` on a section of `F i`. -/
private lemma post_sections_ι (W : C) (i : I) (s : (F.obj i).obj.obj (op W)) :
    colimit.post F ((sheafSections J (Type max u v)).obj (op W))
        (colimit.ι (F ⋙ (sheafSections J (Type max u v)).obj (op W)) i s) =
      (colimit.ι F i).hom.app (op W) s :=
  ConcreteCategory.congr_hom (colimit.ι_post F ((sheafSections J (Type max u v)).obj (op W)) i) s

omit [IsFiltered I] in
/-- The maps `F i ⟶ colimit F` are compatible with the transition maps, on sections. -/
private lemma ι_app_map {i k : I} (w : i ⟶ k) (W : C) (x : (F.obj i).obj.obj (op W)) :
    (colimit.ι F k).hom.app (op W) ((F.map w).hom.app (op W) x) =
      (colimit.ι F i).hom.app (op W) x :=
  ConcreteCategory.congr_hom (congrArg (fun φ : F.obj i ⟶ colimit F ↦ φ.hom.app (op W))
    (colimit.w F w)) x

omit [IsFiltered I] in
/-- The maps from the `F i (W)` to their colimit are compatible with the transition maps. -/
private lemma ι_sections_map {i k : I} (w : i ⟶ k) (W : C) (x : (F.obj i).obj.obj (op W)) :
    colimit.ι (F ⋙ (sheafSections J (Type max u v)).obj (op W)) k ((F.map w).hom.app (op W) x) =
      colimit.ι (F ⋙ (sheafSections J (Type max u v)).obj (op W)) i x :=
  ConcreteCategory.congr_hom (colimit.w (F ⋙ (sheafSections J (Type max u v)).obj (op W)) w) x

omit [IsFiltered I] [HasColimitsOfShape I (Type (max u v))] in
/-- The transition maps are compatible with restriction. -/
private lemma map_naturality_apply {i k : I} (w : i ⟶ k) {V W : C} (g : V ⟶ W)
    (x : (F.obj i).obj.obj (op W)) :
    (F.map w).hom.app (op V) ((F.obj i).obj.map g.op x) =
      (F.obj k).obj.map g.op ((F.map w).hom.app (op W) x) :=
  NatTrans.naturality_apply (F.map w).hom g.op x

omit [IsFiltered I] in
/-- The maps `F i ⟶ colimit F` are compatible with restriction. -/
private lemma ι_naturality_apply (k : I) {V W : C} (g : V ⟶ W) (x : (F.obj k).obj.obj (op W)) :
    (colimit.ι F k).hom.app (op V) ((F.obj k).obj.map g.op x) =
      (colimit F).obj.map g.op ((colimit.ι F k).hom.app (op W) x) :=
  NatTrans.naturality_apply (colimit.ι F k).hom g.op x

omit [IsFiltered I] in
/-- The maps to the colimit of the presheaves are compatible with restriction. -/
private lemma ι_pre_naturality_apply (i : I) {V W : C} (g : V ⟶ W) (x : (F.obj i).obj.obj (op W)) :
    (colimit.ι (F ⋙ sheafToPresheaf J (Type max u v)) i).app (op V) ((F.obj i).obj.map g.op x) =
      (colimit (F ⋙ sheafToPresheaf J (Type max u v))).map g.op
        ((colimit.ι (F ⋙ sheafToPresheaf J (Type max u v)) i).app (op W) x) :=
  NatTrans.naturality_apply (colimit.ι (F ⋙ sheafToPresheaf J (Type max u v)) i) g.op x

omit [IsFiltered I] in
/-- Every section of the colimit of the sheaves `F i` comes locally from a section of some `F i`. -/
lemma exists_local_section (W : C) (t : (colimit F).obj.obj (op W)) :
    ∃ S : Sieve W,
      S ∈ J W ∧
        ∀ ⦃V : C⦄ (g : V ⟶ W),
          S g →
            ∃ (i : I) (s : (F.obj i).obj.obj (op V)),
              (colimit.ι F i).hom.app (op V) s = (colimit F).obj.map g.op t := by
  have := isLocallySurjective_post F
  refine
    ⟨Presheaf.imageSieve (colimit.post F (sheafToPresheaf J (Type max u v))) t,
      Presheaf.imageSieve_mem J (colimit.post F (sheafToPresheaf J (Type max u v))) t,
      fun V g hg ↦ ?_⟩
  obtain ⟨x, hx⟩ := hg
  obtain ⟨i, s, hs⟩ := Types.jointly_surjective_of_isColimit (isColimitSections F V) x
  have hs' : (colimit.ι (F ⋙ sheafToPresheaf J (Type max u v)) i).app (op V) s = x := hs
  exact
    ⟨i, s, by
      rwa [← post_app_ι F V i s, hs']⟩

/-- Two sections of `F i` with the same image in the colimit agree locally after a transition map.
-/
lemma exists_local_transition (W : C) (i : I) (a b : (F.obj i).obj.obj (op W))
    (h : (colimit.ι F i).hom.app (op W) a = (colimit.ι F i).hom.app (op W) b) :
    ∃ S : Sieve W,
      S ∈ J W ∧
        ∀ ⦃V : C⦄ (g : V ⟶ W),
          S g →
            ∃ (k : I) (w : i ⟶ k),
              (F.map w).hom.app (op V) ((F.obj i).obj.map g.op a) =
                (F.map w).hom.app (op V) ((F.obj i).obj.map g.op b) := by
  have := isLocallyInjective_post F
  refine
    ⟨Presheaf.equalizerSieve ((colimit.ι (F ⋙ sheafToPresheaf J (Type max u v)) i).app (op W) a)
        ((colimit.ι (F ⋙ sheafToPresheaf J (Type max u v)) i).app (op W) b),
      Presheaf.equalizerSieve_mem J (colimit.post F (sheafToPresheaf J (Type max u v))) _ _
        (by rwa [post_app_ι, post_app_ι]),
      fun V g hg ↦ ?_⟩
  have key :
    (colimit.ι (F ⋙ sheafToPresheaf J (Type max u v)) i).app (op V) ((F.obj i).obj.map g.op a) =
      (colimit.ι (F ⋙ sheafToPresheaf J (Type max u v)) i).app (op V)
        ((F.obj i).obj.map g.op b) := by
    rwa [ι_pre_naturality_apply, ι_pre_naturality_apply]
  exact (Types.FilteredColimit.isColimit_eq_iff' (isColimitSections F V) _ _).1 key

/-- The map from `colim F i (W)` to `(colim F i)(W)` is injective if two sections of `F i` over `W`
with the same image in `colimit F` agree after a transition map. -/
private lemma injective_post_sections (W : C)
    (hcore :
      ∀ (i : I) (a b : (F.obj i).obj.obj (op W)),
        (colimit.ι F i).hom.app (op W) a = (colimit.ι F i).hom.app (op W) b →
          ∃ (k : I) (w : i ⟶ k), (F.map w).hom.app (op W) a = (F.map w).hom.app (op W) b) :
    Function.Injective (colimit.post F ((sheafSections J (Type max u v)).obj (op W))) := by
  intro x y hxy
  obtain ⟨i, a, b, ha, hb⟩ :=
    Types.FilteredColimit.jointly_surjective_of_isColimit₂
      (colimit.isColimit (F ⋙ (sheafSections J (Type max u v)).obj (op W))) x y
  have ha' : colimit.ι (F ⋙ (sheafSections J (Type max u v)).obj (op W)) i a = x := ha
  have hb' : colimit.ι (F ⋙ (sheafSections J (Type max u v)).obj (op W)) i b = y := hb
  subst ha'
  subst hb'
  rw [post_sections_ι, post_sections_ι] at hxy
  obtain ⟨k, w, hw⟩ := hcore i a b hxy
  rw [← ι_sections_map F w W a, ← ι_sections_map F w W b, hw]

omit [IsFiltered I] in
/-- The map from `colim F i (W)` to `(colim F i)(W)` is surjective if every section of `colimit F`
over `W` comes from some `F i`. -/
private lemma surjective_post_sections (W : C)
    (hcore :
      ∀ t : (colimit F).obj.obj (op W),
        ∃ (i : I) (s : (F.obj i).obj.obj (op W)), (colimit.ι F i).hom.app (op W) s = t) :
    Function.Surjective (colimit.post F ((sheafSections J (Type max u v)).obj (op W))) := by
  intro t
  obtain ⟨i, s, hs⟩ := hcore t
  exact
    ⟨colimit.ι (F ⋙ (sheafSections J (Type max u v)).obj (op W)) i s, by
      rwa [post_sections_ι]⟩

omit [IsFiltered I] [HasColimitsOfShape I (Type (max u v))] in
/-- If the restrictions of `x` and `y` agree after the transition map `w₀`, then they agree after
every transition map that factors through `w₀`. -/
private lemma map_op_map_app_eq_of_comp_eq {i k k' : I} {w₀ : i ⟶ k} {v : k ⟶ k'} {w : i ⟶ k'}
    (hw : w₀ ≫ v = w) {Y Y' Z : C} {x : (F.obj i).obj.obj (op Y)} {y : (F.obj i).obj.obj (op Y')}
    (g : Z ⟶ Y) (g' : Z ⟶ Y')
    (h :
      (F.map w₀).hom.app (op Z) ((F.obj i).obj.map g.op x) =
        (F.map w₀).hom.app (op Z) ((F.obj i).obj.map g'.op y)) :
    (F.obj k').obj.map g.op ((F.map w).hom.app (op Y) x) =
      (F.obj k').obj.map g'.op ((F.map w).hom.app (op Y') y) := by
  subst hw
  rw [← map_naturality_apply, ← map_naturality_apply, F.map_comp]
  exact congrArg ((F.map v).hom.app (op Z)) h

/-- If finitely many sections of `colimit F` come from some `F i`, then they come from one `F k`. -/
private lemma exists_sections_common_index {T : Type*} [Finite T] {Y : T → C}
    {t : ∀ b, (colimit F).obj.obj (op (Y b))}
    (h :
      ∀ b,
        ∃ (i : I) (s : (F.obj i).obj.obj (op (Y b))), (colimit.ι F i).hom.app (op (Y b)) s = t b) :
    ∃ (k : I) (σ : ∀ b, (F.obj k).obj.obj (op (Y b))),
      ∀ b, (colimit.ι F k).hom.app (op (Y b)) (σ b) = t b := by
  choose i s hs using h
  obtain ⟨k, u⟩ := DCAG.Filtered.exists_hom_of_finite i
  exact
    ⟨k, fun b ↦ (F.map (u b).some).hom.app (op (Y b)) (s b), fun b ↦ by
      rw [ι_app_map]; exact hs b⟩

omit [IsFiltered I] in
/-- Two sections of `F k` whose images in `colimit F` are restrictions of one section `t` have the
same image in `colimit F` after restriction along morphisms with equal composites. -/
private lemma ι_app_map_op_eq (k : I) {U A B Z : C} {t : (colimit F).obj.obj (op U)}
    {x : (F.obj k).obj.obj (op A)} {y : (F.obj k).obj.obj (op B)} {f : A ⟶ U} {g : B ⟶ U}
    (hx : (colimit.ι F k).hom.app (op A) x = (colimit F).obj.map f.op t)
    (hy : (colimit.ι F k).hom.app (op B) y = (colimit F).obj.map g.op t) (p : Z ⟶ A) (q : Z ⟶ B)
    (hpq : p ≫ f = q ≫ g) :
    (colimit.ι F k).hom.app (op Z) ((F.obj k).obj.map p.op x) =
      (colimit.ι F k).hom.app (op Z) ((F.obj k).obj.map q.op y) := by
  rw [ι_naturality_apply, ι_naturality_apply, hx, hy, ← Functor.map_comp_apply, ←
    Functor.map_comp_apply, ← op_comp, ← op_comp, hpq]

omit [IsFiltered I] in
/-- A section `t` of `colimit F` comes from `F k` if its restrictions to the members of a covering
come from a compatible family of sections of `F k`. -/
private lemma exists_section_of_glue {U : C} (t : (colimit F).obj.obj (op U))
    (𝒱 : PreZeroHypercover.{max u v} U) (h𝒱 : 𝒱.sieve₀ ∈ J U) (k : I)
    (τ : ∀ c, (F.obj k).obj.obj (op (𝒱.X c)))
    (hτ : ∀ c, (colimit.ι F k).hom.app (op (𝒱.X c)) (τ c) = (colimit F).obj.map (𝒱.f c).op t)
    (hcompat :
      ∀ (c c' : 𝒱.I₀) (Z : C) (p : Z ⟶ 𝒱.X c) (q : Z ⟶ 𝒱.X c'),
        p ≫ 𝒱.f c = q ≫ 𝒱.f c' → (F.obj k).obj.map p.op (τ c) = (F.obj k).obj.map q.op (τ c')) :
    ∃ (i : I) (s : (F.obj i).obj.obj (op U)), (colimit.ι F i).hom.app (op U) s = t := by
  obtain ⟨s, hs⟩ := exists_glue (F.obj k).property 𝒱 h𝒱 τ hcompat
  exact
    ⟨k, s,
      sheaf_ext_of_cover (colimit F).property 𝒱 h𝒱 fun c ↦ by rw [← ι_naturality_apply, hs, hτ]⟩

/-- If the transition maps are monomorphisms, then the maps to the colimit of the presheaves are
injective. -/
private lemma injective_ι_pre_app (hmono : ∀ (i j : I) (f : i ⟶ j), Mono (F.map f)) (V : C)
    (i : I) :
    Function.Injective ((colimit.ι (F ⋙ sheafToPresheaf J (Type max u v)) i).app (op V)) := by
  intro a b h
  obtain ⟨k, w, hw⟩ := (Types.FilteredColimit.isColimit_eq_iff' (isColimitSections F V) a b).1 h
  exact injective_app_of_mono (hmono _ _ w) V hw

/-- If the transition maps are monomorphisms, then the colimit of the presheaves is separated. -/
private lemma separated_colimit_presheaf (hmono : ∀ (i j : I) (f : i ⟶ j), Mono (F.map f)) {W : C}
    {S : Sieve W} (hS : S ∈ J W)
    {x y : (colimit (F ⋙ sheafToPresheaf J (Type max u v))).obj (op W)}
    (h :
      ∀ ⦃V : C⦄ (g : V ⟶ W),
        S g →
          (colimit (F ⋙ sheafToPresheaf J (Type max u v))).map g.op x =
            (colimit (F ⋙ sheafToPresheaf J (Type max u v))).map g.op y) :
    x = y := by
  obtain ⟨i, a, b, ha, hb⟩ :=
    Types.FilteredColimit.jointly_surjective_of_isColimit₂ (isColimitSections F W) x y
  have ha' : (colimit.ι (F ⋙ sheafToPresheaf J (Type max u v)) i).app (op W) a = x := ha
  have hb' : (colimit.ι (F ⋙ sheafToPresheaf J (Type max u v)) i).app (op W) b = y := hb
  subst ha'
  subst hb'
  refine
    congrArg (fun z ↦ (colimit.ι (F ⋙ sheafToPresheaf J (Type max u v)) i).app (op W) z)
      (Presheaf.eq_of_restrict_eq J (F.obj i).property hS fun V g hg ↦ ?_)
  refine injective_ι_pre_app F hmono V i ?_
  rw [ι_pre_naturality_apply, ι_pre_naturality_apply]
  exact h g hg

/-- If the transition maps are monomorphisms, then two sections of `F i` with the same image in
`colimit F` agree after a transition map. -/
private lemma exists_transition_of_mono (hmono : ∀ (i j : I) (f : i ⟶ j), Mono (F.map f)) (W : C)
    (i : I) (a b : (F.obj i).obj.obj (op W))
    (h : (colimit.ι F i).hom.app (op W) a = (colimit.ι F i).hom.app (op W) b) :
    ∃ (k : I) (w : i ⟶ k), (F.map w).hom.app (op W) a = (F.map w).hom.app (op W) b := by
  have := isLocallyInjective_post F
  refine
    (Types.FilteredColimit.isColimit_eq_iff' (isColimitSections F W) a b).1
      (separated_colimit_presheaf F hmono
        (Presheaf.equalizerSieve_mem J (colimit.post F (sheafToPresheaf J (Type max u v)))
          ((colimit.ι (F ⋙ sheafToPresheaf J (Type max u v)) i).app (op W) a)
          ((colimit.ι (F ⋙ sheafToPresheaf J (Type max u v)) i).app (op W) b)
          (by rwa [post_app_ι, post_app_ι]))
        ?_)
  exact fun _ _ hg ↦ hg

/-- If the transition maps are monomorphisms, then the maps `F i ⟶ colimit F` are injective on
sections. -/
lemma injective_ι_app_of_mono (hmono : ∀ (i j : I) (f : i ⟶ j), Mono (F.map f)) (W : C)
    (i : I) : Function.Injective ((colimit.ι F i).hom.app (op W)) := by
  intro a b h
  obtain ⟨k, w, hw⟩ := exists_transition_of_mono F hmono W i a b h
  exact injective_app_of_mono (hmono _ _ w) W hw

/-- Two sections of `F i` over a quasi-compact object with the same image in `colimit F` agree after
a transition map. -/
private lemma exists_transition_of_isQuasiCompactObject {W : C} (hW : J.IsQuasiCompactObject W)
    (i : I) (a b : (F.obj i).obj.obj (op W))
    (h : (colimit.ι F i).hom.app (op W) a = (colimit.ι F i).hom.app (op W) b) :
    ∃ (k : I) (w : i ⟶ k), (F.map w).hom.app (op W) a = (F.map w).hom.app (op W) b := by
  obtain ⟨S, hS, hSloc⟩ := exists_local_transition F W i a b h
  obtain ⟨𝒲, hfin, hS𝒲, 𝒱, φ, h𝒱⟩ := exists_finite_family_of_isQuasiCompactObject hW hS
  choose k₁ w₁ hw₁ using fun t : 𝒲.I₀ ↦ hSloc (𝒲.f t) (hS𝒲 t)
  obtain ⟨k, w, v, hv⟩ := exists_comp_eq_of_finite i k₁ w₁
  refine ⟨k, w, sheaf_ext_of_cover (F.obj k).property 𝒱 h𝒱 fun c ↦ ?_⟩
  rw [← φ.w₀ c, op_comp, Functor.map_comp_apply, Functor.map_comp_apply,
    map_op_map_app_eq_of_comp_eq F (hv (φ.s₀ c)) (𝒲.f (φ.s₀ c)) (𝒲.f (φ.s₀ c)) (hw₁ (φ.s₀ c))]

/-- If `U` is quasi-compact and the transition maps are monomorphisms, then every section of
`colimit F` over `U` comes from some `F i`. -/
private lemma exists_section_of_isQuasiCompactObject_of_mono
    (hmono : ∀ (i j : I) (f : i ⟶ j), Mono (F.map f)) {U : C} (hU : J.IsQuasiCompactObject U)
    (t : (colimit F).obj.obj (op U)) :
    ∃ (i : I) (s : (F.obj i).obj.obj (op U)), (colimit.ι F i).hom.app (op U) s = t := by
  obtain ⟨S, hS, hSloc⟩ := exists_local_section F U t
  obtain ⟨𝒲, hfin, hS𝒲, 𝒱, φ, h𝒱⟩ := exists_finite_family_of_isQuasiCompactObject hU hS
  obtain ⟨k, σ, hσ⟩ := exists_sections_common_index F fun b : 𝒲.I₀ ↦ hSloc (𝒲.f b) (hS𝒲 b)
  obtain ⟨τ, hτ⟩ :
    ∃ τ : ∀ c : 𝒱.I₀, (F.obj k).obj.obj (op (𝒱.X c)),
      ∀ c, (colimit.ι F k).hom.app (op (𝒱.X c)) (τ c) = (colimit F).obj.map (𝒱.f c).op t :=
    ⟨fun c ↦ (F.obj k).obj.map (φ.h₀ c).op (σ (φ.s₀ c)), fun c ↦ by
      rw [ι_naturality_apply, hσ, ← φ.w₀ c, op_comp, Functor.map_comp_apply]⟩
  exact
    exists_section_of_glue F t 𝒱 h𝒱 k τ hτ fun c c' Z p q hpq ↦
      injective_ι_app_of_mono F hmono Z k (ι_app_map_op_eq F k (hτ c) (hτ c') p q hpq)

/-- If `U` has finite quasi-compact coverings, then every section of `colimit F` over `U` comes from
some `F i`. -/
private lemma exists_section_of_hasFiniteQuasiCompactCoverings {U : C}
    (H : J.HasFiniteQuasiCompactCoverings U) (t : (colimit F).obj.obj (op U)) :
    ∃ (i : I) (s : (F.obj i).obj.obj (op U)), (colimit.ι F i).hom.app (op U) s = t := by
  obtain ⟨S, hS, hSloc⟩ := exists_local_section F U t
  obtain ⟨𝒱, hfin, h𝒱, hle, hsq⟩ := H S hS
  obtain ⟨k, σ, hσ⟩ :=
    exists_sections_common_index F fun c : 𝒱.I₀ ↦ hSloc (𝒱.f c) (hle _ (𝒱.sieve₀_f c))
  choose W p q hpb hWqc using fun z : 𝒱.I₀ × 𝒱.I₀ ↦ hsq z.1 z.2
  choose k₁ w₁ hw₁ using fun z : 𝒱.I₀ × 𝒱.I₀ ↦
    exists_transition_of_isQuasiCompactObject F (hWqc z) k ((F.obj k).obj.map (p z).op (σ z.1))
      ((F.obj k).obj.map (q z).op (σ z.2))
      (ι_app_map_op_eq F k (hσ z.1) (hσ z.2) (p z) (q z) (hpb z).w)
  obtain ⟨k', w, v, hv⟩ := exists_comp_eq_of_finite k k₁ w₁
  exact
    exists_section_of_glue F t 𝒱 h𝒱 k' (fun c ↦ (F.map w).hom.app (op (𝒱.X c)) (σ c))
      (fun c ↦ by
        rw [ι_app_map]; exact hσ c)
      fun c c' Z p' q' hpq' ↦
      map_op_eq_of_comp_eq_of_isPullback (hpb (c, c'))
        (map_op_map_app_eq_of_comp_eq F (hv (c, c')) (p (c, c')) (q (c, c')) (hw₁ (c, c'))) p' q'
        hpq'

end Main

end DCAG.Sites.FilteredColimitSections

namespace CategoryTheory.Sheaf

open DCAG.Sites.FilteredColimitSections in
/-- Let `F` be a filtered diagram of sheaves of sets on a site and let `U` be an object. The map
from `colim F i (U)` to `(colim F i)(U)` is (1) injective if the transition maps are monomorphisms,
(2) injective if `U` is quasi-compact, (3) bijective if `U` is quasi-compact and the transition maps
are monomorphisms, and (4) bijective if every covering of `U` has a refinement by a finite covering
`{U j ⟶ U}` such that the fibre products `U j ×_U U j'` exist and are quasi-compact. -/
@[stacks 0738 "Sections over U of a filtered colimit of sheaves of sets.",
  sga "4 VI 1.23" "(i) qc ⇒ inj"]
theorem injective_and_bijective_colimit_post_sheafSections {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) {I : Type w₁} [Category.{w₂} I] [IsFiltered I]
    [HasColimitsOfShape I (Type max u v)] (F : I ⥤ Sheaf J (Type max u v)) (U : C) :
    ((∀ (i j : I) (f : i ⟶ j), Mono (F.map f)) →
        Function.Injective (colimit.post F ((sheafSections J (Type max u v)).obj (op U)))) ∧
      (J.IsQuasiCompactObject U →
        Function.Injective (colimit.post F ((sheafSections J (Type max u v)).obj (op U)))) ∧
      (J.IsQuasiCompactObject U →
        (∀ (i j : I) (f : i ⟶ j), Mono (F.map f)) →
        Function.Bijective (colimit.post F ((sheafSections J (Type max u v)).obj (op U)))) ∧
      ((∀ S ∈ J U,
          ∃ 𝒱 : PreZeroHypercover.{max u v} U,
            Finite 𝒱.I₀ ∧
              𝒱.sieve₀ ∈ J U ∧
              𝒱.sieve₀ ≤ S ∧
              ∀ j j' : 𝒱.I₀,
                ∃ (W : C) (p : W ⟶ 𝒱.X j) (q : W ⟶ 𝒱.X j'),
                  IsPullback p q (𝒱.f j) (𝒱.f j') ∧ J.IsQuasiCompactObject W) →
        Function.Bijective (colimit.post F ((sheafSections J (Type max u v)).obj (op U)))) :=
  ⟨fun hmono ↦ injective_post_sections F U (exists_transition_of_mono F hmono U), fun hU ↦
    injective_post_sections F U (exists_transition_of_isQuasiCompactObject F hU), fun hU hmono ↦
    ⟨injective_post_sections F U (exists_transition_of_mono F hmono U),
      surjective_post_sections F U (exists_section_of_isQuasiCompactObject_of_mono F hmono hU)⟩,
    fun H ↦
    ⟨injective_post_sections F U
        (exists_transition_of_isQuasiCompactObject F
          (isQuasiCompactObject_of_hasFiniteQuasiCompactCoverings H)),
      surjective_post_sections F U (exists_section_of_hasFiniteQuasiCompactCoverings F H)⟩⟩

end CategoryTheory.Sheaf

