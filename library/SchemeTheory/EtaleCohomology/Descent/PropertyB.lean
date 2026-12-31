/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/Descent/PropertyB.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings, proofs.
-/
module

public import SchemeTheory.EtaleCohomology.BaseChangeContinuous
public import SchemeTheory.EtaleCohomology.Descent.Basic
import Mathlib.AlgebraicGeometry.Sites.AffineEtale

/-!
# Direct images along morphisms with property (B)

## Main results

* `DCAG.EtaleCohomology.smallEtalePushforward_preservesEpimorphisms_of_hasPropertyB`: the direct
  image of étale sheaves of sets along a morphism with property (B) preserves epimorphisms.

## References

* [Stacks Project, Tag 04DO](https://stacks.math.columbia.edu/tag/04DO)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme

universe u v w

namespace DCAG.EtaleCohomology

/-- An étale sheaf of sets has at most one section over the empty scheme. -/
lemma subsingleton_sections_of_isEmpty {X : Scheme.{u}}
    (F : Sheaf (smallEtaleTopology X) (Type w)) (Z : X.Etale) (hZ : IsEmpty Z.left) :
    Subsingleton (F.obj.obj (op Z)) := by
  classical
  let Z₀ : PEmpty.{1} → X.Etale := fun i ↦ PEmpty.elim i
  let g : ∀ i : PEmpty.{1}, Z₀ i ⟶ Z := fun i ↦ PEmpty.elim i
  have hbot : Sieve.ofArrows Z₀ g = ⊥ := by
    simp [Sieve.ofArrows, Presieve.ofArrows_of_isEmpty]
  have hpoints : (⋃ i : PEmpty.{1}, Set.range (g i).left) = Set.univ := by
    ext x
    simp [hZ.false x]
  have hcov := (Scheme.ofArrows_mem_smallEtaleTopology_iff g).2 hpoints
  have hbotcov : (⊥ : Sieve Z) ∈ smallEtaleTopology X Z := by
    simpa [hbot] using hcov
  have hterm : IsTerminal (F.obj.obj (op Z)) := Sheaf.isTerminalOfBotCover F Z hbotcov
  let : Unique (F.obj.obj (op Z)) := Types.isTerminalEquivUnique (F.obj.obj (op Z)) hterm
  exact inferInstance

/-- The inclusions of the components of a disjoint union are an étale covering. -/
private lemma ofArrows_mem_smallEtaleTopology_of_iso_sigma {X : Scheme.{u}} {I : Type u}
    {Z : X.Etale} (D : I → X.Etale) (k : ∀ i, D i ⟶ Z)
    (φ : ∐ (fun i ↦ (D i).left) ≅ Z.left)
    (hk : ∀ i, (k i).left = Sigma.ι (fun i ↦ (D i).left) i ≫ φ.hom) :
    Sieve.ofArrows D k ∈ smallEtaleTopology X Z := by
  refine (Scheme.ofArrows_mem_smallEtaleTopology_iff k).2 (Set.eq_univ_of_forall fun z ↦ ?_)
  let e := AlgebraicGeometry.sigmaMk (fun i ↦ (D i).left)
  rcases hpair : (e.toEquiv.symm (φ.inv z) : Σ i, (D i).left) with ⟨i, a⟩
  have hz := e.toEquiv.apply_symm_apply (φ.inv z)
  rw [hpair] at hz
  change AlgebraicGeometry.sigmaMk (fun i ↦ (D i).left) (.mk i a) = _ at hz
  rw [AlgebraicGeometry.sigmaMk_mk] at hz
  refine Set.mem_iUnion.2 ⟨i, a, ?_⟩
  rw [hk, Scheme.Hom.comp_apply, hz, ← Scheme.Hom.comp_apply]
  simp

/-- Sections of an étale sheaf over the components of a disjoint union glue. -/
private lemma exists_section_of_iso_sigma {X : Scheme.{u}}
    (F : Sheaf (smallEtaleTopology X) (Type w)) {I : Type u} {Z : X.Etale} (D : I → X.Etale)
    (k : ∀ i, D i ⟶ Z) (φ : ∐ (fun i ↦ (D i).left) ≅ Z.left)
    (hk : ∀ i, (k i).left = Sigma.ι (fun i ↦ (D i).left) i ≫ φ.hom)
    (s : ∀ i, F.obj.obj (op (D i))) :
    ∃ t : F.obj.obj (op Z), ∀ i, F.obj.map (k i).op t = s i := by
  have hsh : Presieve.IsSheafFor F.obj (Presieve.ofArrows D k) := by
    rw [Presieve.isSheafFor_iff_generate]
    exact (isSheaf_iff_isSheaf_of_type _ F.obj).1 F.property _
      (ofArrows_mem_smallEtaleTopology_of_iso_sigma D k φ hk)
  apply ((Presieve.isSheafFor_arrows_iff F.obj k).1 hsh s ?_).exists
  intro i j T a b hab
  have h : a.left ≫ (k i).left = b.left ≫ (k j).left := congrArg (fun t ↦ t.left) hab
  rw [hk, hk] at h
  have h' : a.left ≫ Sigma.ι (fun i ↦ (D i).left) i = b.left ≫ Sigma.ι (fun i ↦ (D i).left) j :=
    (cancel_mono φ.hom).1 (by simpa only [Category.assoc] using h)
  by_cases hij : i = j
  · subst j
    obtain rfl : a = b := MorphismProperty.Over.Hom.ext ((cancel_mono _).1 h')
    rfl
  · have : IsEmpty T.left := AlgebraicGeometry.isEmpty_of_commSq_sigmaι_of_ne ⟨h'⟩ hij
    have := subsingleton_sections_of_isEmpty F T inferInstance
    exact Subsingleton.elim _ _

/-- If a sheaf of sets in universe `v` has two sections over some étale scheme, then universe `v`
contains that of the scheme. -/
private lemma univLE_of_ne_sections {X : Scheme.{u}} (F : Sheaf (smallEtaleTopology X) (Type v))
    (U : X.Etale) (x y : F.obj.obj (op U)) (hxy : x ≠ y) : UnivLE.{u, v} := by
  classical
  refine ⟨fun I ↦ ?_⟩
  let W : I → Scheme.{u} := fun _ ↦ U.left
  let p : (∐ W) ⟶ X := Sigma.desc (fun _ : I ↦ U.hom)
  let : IsZariskiLocalAtSource (@Etale.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Etale)
  have hp : Etale p := IsZariskiLocalAtSource.sigmaDesc (P := @Etale) (fun _ ↦ U.prop)
  let Z : X.Etale := MorphismProperty.Over.mk _ p hp
  let k : ∀ i : I, U ⟶ Z := fun i ↦
    MorphismProperty.Over.homMk (Sigma.ι W i) (by change Sigma.ι W i ≫ p = U.hom; simp [p])
  have hglue (s : I → F.obj.obj (op U)) :
      ∃ t : F.obj.obj (op Z), ∀ i, F.obj.map (k i).op t = s i :=
    exists_section_of_iso_sigma F (fun _ : I ↦ U) k (Iso.refl _)
      (fun i ↦ (Category.comp_id _).symm) s
  let indicator (i j : I) : F.obj.obj (op U) := if j = i then x else y
  apply small_of_injective_of_exists (fun t i ↦ F.obj.map (k i).op t) (g := indicator) ?_ ?_
  · intro i j hij
    by_contra hne
    have heq := congrFun hij i
    exact hxy (by simpa [indicator, hne] using heq)
  · intro i
    obtain ⟨t, ht⟩ := hglue (indicator i)
    exact ⟨t, funext ht⟩

/-- A section of `G` lifts along `η : F ⟶ G` if its restrictions to the components of a disjoint
union do. -/
private lemma exists_lift_of_iso_sigma {X : Scheme.{u}}
    {F G : Sheaf (smallEtaleTopology X) (Type w)}
    (η : F ⟶ G) {I : Type u} {Z : X.Etale} {D : I → Scheme.{u}} (φ : (∐ D) ≅ Z.left)
    (s : G.obj.obj (op Z))
    (h : ∀ i {T : X.Etale} (k : T ⟶ Z) (a : T.left ⟶ D i), a ≫ Sigma.ι D i ≫ φ.hom = k.left →
      Presheaf.imageSieve η.hom s k) :
    ∃ t : F.obj.obj (op Z), η.hom.app (op Z) t = s := by
  have : Etale Z.hom := Z.prop
  let D' (i : I) : X.Etale := Scheme.Etale.mk ((Sigma.ι D i ≫ φ.hom) ≫ Z.hom)
  let k (i : I) : D' i ⟶ Z := MorphismProperty.Over.homMk (Sigma.ι D i ≫ φ.hom) rfl trivial
  choose t ht using fun i ↦ h i (k i) (𝟙 _) (Category.id_comp _)
  obtain ⟨t', ht'⟩ := exists_section_of_iso_sigma F D' k φ (fun _ ↦ rfl) t
  refine ⟨t', G.property.isSeparated Z _
    (ofArrows_mem_smallEtaleTopology_of_iso_sigma D' k φ fun _ ↦ rfl) _ _ fun T l hl ↦ ?_⟩
  obtain ⟨i, b, rfl⟩ := (Sieve.mem_ofArrows_iff D' k l).1 hl
  have hk : G.obj.map (k i).op (η.hom.app (op Z) t') = G.obj.map (k i).op s := by
    rw [← NatTrans.naturality_apply, ht', ht]
  rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply, hk]

/-- A covering sieve of `P` on the small étale site contains the morphisms that factor through the
members of some étale covering of the scheme `P`. -/
private lemma exists_cover_of_mem_smallEtaleTopology {X : Scheme.{u}} {P : X.Etale} {R : Sieve P}
    (hR : R ∈ smallEtaleTopology X P) :
    ∃ 𝒰 : P.left.Cover.{u} Scheme.etalePrecoverage, ∀ i {T : X.Etale} (k : T ⟶ P)
      (a : T.left ⟶ 𝒰.X i), a ≫ 𝒰.f i = k.left → R k := by
  obtain ⟨𝒰, hO, hEt, hle⟩ :=
    (Scheme.mem_smallGrothendieckTopology (P := @Etale.{u}) (S := X) P R).1 hR
  let : OverClass P.left X := ⟨P.hom⟩
  let (i : 𝒰.I₀) : OverClass (𝒰.X i) X := hO.over i
  have (i : 𝒰.I₀) : Hom.IsOver (𝒰.f i) X := hO.isOver_map i
  refine ⟨𝒰, fun i T k a h ↦ ?_⟩
  let : Category (MorphismProperty.Over (@Etale : MorphismProperty Scheme.{u}) ⊤ X) :=
    X.instCategoryEtale
  let A : X.Etale := (𝒰.X i).asOverProp X (hEt i)
  let l : T ⟶ A := MorphismProperty.Over.homMk a (by
    change a ≫ (𝒰.X i ↘ X) = T.hom
    rw [← comp_over (𝒰.f i) X, reassoc_of% h]
    exact MorphismProperty.Over.w k) trivial
  let m : A ⟶ P := (𝒰.f i).asOverProp X
  have hl : l ≫ m = k := MorphismProperty.Over.Hom.ext h
  exact hl ▸ R.downward_closed (hle _ _ ⟨i⟩) l

/-- Base change of a morphism `h : W ⟶ V` in `Y.Etale` along `f`, for the two orders of the factors.
-/
private lemma pullbackSymmetry_hom_comp_eq {X Y : Scheme.{u}} (f : X ⟶ Y)
    {W V : Y.Etale} (h : W ⟶ V)
    {q : pullback f W.hom ⟶ pullback f V.hom} (h₁ : q ≫ pullback.fst f V.hom = pullback.fst f W.hom)
    (h₂ : q ≫ pullback.snd f V.hom = pullback.snd f W.hom ≫ h.left) :
    (pullbackSymmetry W.hom f).hom ≫ q =
      ((smallEtaleBaseChange f).map h).left ≫ (pullbackSymmetry V.hom f).hom := by
  have e₁ : ((smallEtaleBaseChange f).map h).left ≫ pullback.snd V.hom f = pullback.snd W.hom f :=
    MorphismProperty.Over.w ((smallEtaleBaseChange f).map h)
  have e₂ : ((smallEtaleBaseChange f).map h).left ≫ pullback.fst V.hom f =
      pullback.fst W.hom f ≫ h.left := pullback.lift_fst _ _ _
  apply pullback.hom_ext
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans
      ((pullbackSymmetry_hom_comp_fst _ _).trans (e₁.symm.trans ?_)))
    exact (congrArg (((smallEtaleBaseChange f).map h).left ≫ ·)
      (pullbackSymmetry_hom_comp_fst _ _).symm).trans (Category.assoc _ _ _).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans
      ((pullbackSymmetry_hom_comp_snd_assoc _ _ _).trans (e₂.symm.trans ?_)))
    exact (congrArg (((smallEtaleBaseChange f).map h).left ≫ ·)
      (pullbackSymmetry_hom_comp_snd _ _).symm).trans (Category.assoc _ _ _).symm

/-- Property (B) for an étale covering of `V ×_Y X` in place of `X ×_Y V`. -/
private lemma exists_cover_of_hasPropertyB {X Y : Scheme.{u}} {f : X ⟶ Y} (hf : HasPropertyB f)
    (V : Y.Etale)
    (𝒰 : ((smallEtaleBaseChange f).obj V).left.Cover.{u} Scheme.etalePrecoverage) :
    ∃ 𝒱 : V.left.Cover.{u} Scheme.etalePrecoverage, ∀ j,
      ∃ q : pullback f (𝒱.f j ≫ V.hom) ⟶ pullback f V.hom,
        q ≫ pullback.fst f V.hom = pullback.fst f (𝒱.f j ≫ V.hom) ∧
        q ≫ pullback.snd f V.hom = pullback.snd f (𝒱.f j ≫ V.hom) ≫ 𝒱.f j ∧
        ∃ (D : 𝒰.I₀ → Scheme.{u}) (e : (∐ D) ≅ pullback f (𝒱.f j ≫ V.hom))
          (a : ∀ i, D i ⟶ 𝒰.X i),
          ∀ i, a i ≫ 𝒰.f i ≫ (pullbackSymmetry V.hom f).hom = Sigma.ι D i ≫ e.hom ≫ q := by
  have : Etale V.hom := V.prop
  have : MorphismProperty.RespectsIso (@Etale.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have h : MorphismProperty.IsMultiplicative (@Etale.{u}) := inferInstance
  have := h.toContainsIdentities
  have := h.toIsStableUnderComposition
  let σ : ((smallEtaleBaseChange f).obj V).left ⟶ pullback f V.hom :=
    (pullbackSymmetry V.hom f).hom
  have : IsIso σ := Iso.isIso_hom (pullbackSymmetry V.hom f)
  exact hf V.hom (𝒰.pushforwardIso σ)

/-- Let `F ⟶ G` be a surjection of étale sheaves of sets on `X`, and let `f : X ⟶ Y` have property
(B). Then a section of `f_*G` lifts to `f_*F` after an étale covering. -/
private lemma sectionLifting_of_hasPropertyB {X Y : Scheme.{u}} (f : X ⟶ Y) (hf : HasPropertyB f)
    {F G : Sheaf (smallEtaleTopology X) (Type v)} (η : F ⟶ G) [Sheaf.IsLocallySurjective η]
    (V : Y.Etale) (s : G.obj.obj (op ((smallEtaleBaseChange f).obj V))) :
    ∃ (I : Type u) (W : I → Y.Etale) (g : ∀ i, W i ⟶ V),
      Sieve.ofArrows W g ∈ smallEtaleTopology Y V ∧
      ∀ i, ∃ t : F.obj.obj (op ((smallEtaleBaseChange f).obj (W i))),
        η.hom.app (op ((smallEtaleBaseChange f).obj (W i))) t =
          G.obj.map ((smallEtaleBaseChange f).map (g i)).op s := by
  obtain ⟨𝒰, h𝒰⟩ := exists_cover_of_mem_smallEtaleTopology
    (P := (smallEtaleBaseChange f).obj V) (R := Presheaf.imageSieve η.hom s)
    (Presheaf.imageSieve_mem _ η.hom s)
  obtain ⟨𝒱, h𝒱⟩ := exists_cover_of_hasPropertyB hf V 𝒰
  have : Etale V.hom := V.prop
  have (j : 𝒱.I₀) : Etale (𝒱.f j) := 𝒱.map_prop j
  let W (j : 𝒱.I₀) : Y.Etale := Scheme.Etale.mk (𝒱.f j ≫ V.hom)
  let g (j : 𝒱.I₀) : W j ⟶ V := MorphismProperty.Over.homMk (𝒱.f j) rfl trivial
  refine ⟨𝒱.I₀, W, g, (Scheme.ofArrows_mem_smallEtaleTopology_iff g).2
    (Set.eq_univ_of_forall fun y ↦ Set.mem_iUnion.2 (𝒱.exists_eq y)), fun j ↦ ?_⟩
  obtain ⟨q, hq₁, hq₂, D, e, a, ha⟩ := h𝒱 j
  have hq := pullbackSymmetry_hom_comp_eq f (g j) hq₁ hq₂
  let ψ : pullback f (𝒱.f j ≫ V.hom) ≅ ((smallEtaleBaseChange f).obj (W j)).left :=
    (pullbackSymmetry (𝒱.f j ≫ V.hom) f).symm
  refine exists_lift_of_iso_sigma η (e ≪≫ ψ) _ fun i T k b hk ↦ ?_
  rw [← Presheaf.pullback_imageSieve]
  refine h𝒰 i _ (b ≫ a i) ((cancel_mono (pullbackSymmetry V.hom f).hom).1 ?_)
  have hψ : (e ≪≫ ψ).hom ≫ (pullbackSymmetry (𝒱.f j ≫ V.hom) f).hom ≫ q = e.hom ≫ q :=
    (Category.assoc _ _ _).trans (congrArg (e.hom ≫ ·) (Iso.inv_hom_id_assoc _ q))
  refine (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
    ((congrArg (b ≫ ·) (ha i)).trans ?_))
  refine Eq.trans ?_ ((congrArg (k.left ≫ ·) hq).trans (Category.assoc _ _ _).symm)
  rw [← hk]
  exact ((Category.assoc _ _ _).trans (congrArg (b ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (Sigma.ι D i ≫ ·) hψ)))).symm

/-- The direct image along a morphism with property (B) preserves locally surjective morphisms. -/
private lemma isLocallySurjective_pushforward_of_hasPropertyB {X Y : Scheme.{u}} (f : X ⟶ Y)
    (hf : HasPropertyB f) {F G : Sheaf (smallEtaleTopology X) (Type v)} (η : F ⟶ G)
    [Sheaf.IsLocallySurjective η] :
    Presheaf.IsLocallySurjective (smallEtaleTopology Y)
      (((smallEtaleBaseChange f).sheafPushforwardContinuous
        (Type v) (smallEtaleTopology Y) (smallEtaleTopology X)).map η).hom := by
  let b := smallEtaleBaseChange f
  refine ⟨fun {U} s ↦ ?_⟩
  change G.obj.obj (op (b.obj U)) at s
  obtain ⟨I, W, g, hWg, ht⟩ := sectionLifting_of_hasPropertyB f hf η U s
  refine (smallEtaleTopology Y).superset_covering ?_ hWg
  intro V k hk
  obtain ⟨i, a, rfl⟩ := (Sieve.mem_ofArrows_iff W g k).1 hk
  obtain ⟨t, hti⟩ := ht i
  refine ⟨F.obj.map (b.map a).op t, ?_⟩
  change η.hom.app (op (b.obj V)) (F.obj.map (b.map a).op t) =
    G.obj.map (b.map (a ≫ g i)).op s
  have hn := ConcreteCategory.congr_hom (η.hom.naturality (b.map a).op) t
  change η.hom.app (op (b.obj V)) (F.obj.map (b.map a).op t) =
    G.obj.map (b.map a).op (η.hom.app (op (b.obj (W i))) t) at hn
  rw [hn, hti, b.map_comp, op_comp, Functor.map_comp_apply]

/-- Presheaves of sets on the small étale site have a sheafification. -/
private lemma hasSheafify_smallEtaleTopology (X : Scheme.{u}) [UnivLE.{u, v}] :
    HasSheafify X.smallEtaleTopology (Type v) := by
  let : EssentiallySmall.{v} X.AffineEtale :=
    (essentiallySmall_congr (equivSmallModel.{u} X.AffineEtale)).2 inferInstance
  let : HasSheafify (AffineEtale.topology X) (Type v) := hasSheafifyEssentiallySmallSite _ _
  let : ((AffineEtale.Spec X).sheafPushforwardContinuous (Type v)
      (AffineEtale.topology X) X.smallEtaleTopology).IsEquivalence :=
    Functor.isEquivalence_of_isOneHypercoverDense _ _ _ _
  exact Functor.IsDenseSubsite.hasSheafify_of_isEquivalence
    (AffineEtale.topology X) X.smallEtaleTopology (AffineEtale.Spec X) (A := Type v)

/-- The direct image of étale sheaves of sets along a morphism with property (B) preserves
epimorphisms. -/
@[stacks 04DO]
theorem smallEtalePushforward_preservesEpimorphisms_of_hasPropertyB {X Y : Scheme.{u}}
    (f : X ⟶ Y) (hf : HasPropertyB f) :
    ((smallEtaleBaseChange f).sheafPushforwardContinuous
      (Type v) (smallEtaleTopology Y) (smallEtaleTopology X)).PreservesEpimorphisms := by
  classical
  by_cases huv : UnivLE.{u, v}
  · let := huv
    let : HasSheafify X.smallEtaleTopology (Type v) := hasSheafify_smallEtaleTopology X
    refine ⟨fun {F G} η hη ↦ ?_⟩
    have : Sheaf.IsLocallySurjective η := (Sheaf.isLocallySurjective_iff_epi η).2 hη
    have := isLocallySurjective_pushforward_of_hasPropertyB f hf η
    exact Sheaf.epi_of_isLocallySurjective _
  · refine ⟨fun {F G} η hη ↦ ⟨fun {H} α β h ↦ ?_⟩⟩
    ext U s
    by_contra hne
    exact huv (univLE_of_ne_sections H U.unop _ _ hne)

end DCAG.EtaleCohomology
