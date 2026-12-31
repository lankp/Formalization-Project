/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/QuasiCompact/ObjectsAndColimits.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Preliminaries.SitesAndSheaves.QuasiCompact.FilteredColimitSections
public import Preliminaries.SitesAndSheaves.QuasiCompact.LocallySurjectiveTransfer
public import Preliminaries.SitesAndSheaves.QuasiCompact.SheafifiedYoneda
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Global sections of a filtered colimit of sheaves of sets

## Main results

* `CategoryTheory.Sheaf.injective_and_bijective_colimit_post_globalSections`: the map from the
  colimit of the global sections to the global sections of the colimit is injective if the
  transition maps are monomorphisms or the topos is quasi-compact. It is bijective if both hold,
  and if finally surjective sheaves are dominated by sheaves `K` with `K ⨯ K` quasi-compact.

## Implementation notes

The coproduct over the index category need not exist among sheaves in the universe of the site. It
is replaced by a directed family of subsheaves of a quasi-compact sheaf.

## References

* [Stacks Project, Tag 0GMR](https://stacks.math.columbia.edu/tag/0GMR)
-/

@[expose] public section

universe w₂ w₁ v u
open CategoryTheory Limits Opposite

open DCAG.Sites.FilteredColimitSections (exists_comp_eq_of_finite injective_ι_app_of_mono)

namespace DCAG.Sites.ColimitGlobalSections

section Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- Two morphisms of sheaves of sets with the same values on sections are equal. -/
private lemma hom_ext_sections {X Y : Sheaf J (Type max u v)} {φ ψ : X ⟶ Y}
    (h : ∀ (W : Cᵒᵖ) (x : X.obj.obj W), φ.hom.app W x = ψ.hom.app W x) : φ = ψ :=
  Sheaf.hom_ext (NatTrans.ext (funext fun W ↦ ConcreteCategory.hom_ext _ _ (h W)))

/-- Equal morphisms of sheaves of sets have the same values on sections. -/
private lemma congr_app_apply {X Y : Sheaf J (Type max u v)} {φ ψ : X ⟶ Y} (h : φ = ψ) (W : Cᵒᵖ)
    (x : X.obj.obj W) : φ.hom.app W x = ψ.hom.app W x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (fun f : X ⟶ Y ↦ f.hom) h) W) x

/-- The value of a composite on a section. -/
private lemma comp_app_apply {X Y Z : Sheaf J (Type max u v)} (φ : X ⟶ Y) (ψ : Y ⟶ Z) (W : Cᵒᵖ)
    (x : X.obj.obj W) : (φ ≫ ψ).hom.app W x = ψ.hom.app W (φ.hom.app W x) :=
  rfl

/-- A compatible family of sections on a covering sieve comes from a section. -/
private lemma exists_glue {P : Cᵒᵖ ⥤ Type max u v} (hP : Presheaf.IsSheaf J P) {W : C}
    {S : Sieve W} (hS : S ∈ J W) (x : Presieve.FamilyOfElements P S.arrows) (hx : x.Compatible) :
    ∃ t : P.obj (op W), ∀ ⦃V : C⦄ (g : V ⟶ W) (hg : S g), P.map g.op t = x g hg :=
  ⟨(hP.isSheafFor S hS).amalgamate x hx, fun _ g hg ↦ (hP.isSheafFor S hS).valid_glue hx g hg⟩

/-- The image of the restriction of a local lift of `y` is the restriction of `y`. -/
private lemma app_map_localPreimage {P Q : Cᵒᵖ ⥤ Type max u v} (φ : P ⟶ Q) {W V Z : C}
    (y : Q.obj (op W)) (f : V ⟶ W) (hf : Presheaf.imageSieve φ y f) (k : Z ⟶ V) :
    φ.app (op Z) (P.map k.op (Presheaf.localPreimage φ y f hf)) = Q.map (k ≫ f).op y := by
  rw [NatTrans.naturality_apply φ k.op (Presheaf.localPreimage φ y f hf),
    Presheaf.app_localPreimage]
  exact (ConcreteCategory.congr_hom (Q.map_comp f.op k.op) y).symm

/-- Let `φ` be a morphism of sheaves of sets that is injective on sections. A section that is
locally in the image of `φ` is in the image of `φ`. -/
private lemma exists_preimage_of_injective {X Y : Sheaf J (Type max u v)} (φ : X ⟶ Y)
    (hinj : ∀ V : C, Function.Injective (φ.hom.app (op V))) {W : C} (y : Y.obj.obj (op W))
    (hy : Presheaf.imageSieve φ.hom y ∈ J W) : ∃ x : X.obj.obj (op W), φ.hom.app (op W) x = y := by
  have hglue :=
    exists_glue X.property hy (fun _ g hg ↦ Presheaf.localPreimage φ.hom y g hg)
      (by
        intro _ _ Z g₁ g₂ f₁ f₂ h₁ h₂ hcomm
        exact hinj Z (by rw [app_map_localPreimage, app_map_localPreimage, hcomm]))
  obtain ⟨t, ht⟩ := hglue
  refine ⟨t, Presheaf.eq_of_restrict_eq J Y.property hy fun V g hg ↦ ?_⟩
  rw [← NatTrans.naturality_apply φ.hom g.op t, ht g hg, Presheaf.app_localPreimage]

/-- A section that is in the image of `φ` along a covering sieve is locally in the image of `φ`. -/
private lemma imageSieve_mem_of_exists {P Q : Cᵒᵖ ⥤ Type max u v} (φ : P ⟶ Q) {W : C}
    (y : Q.obj (op W)) {S : Sieve W} (hS : S ∈ J W)
    (h : ∀ ⦃V : C⦄ (g : V ⟶ W), S g → ∃ t : P.obj (op V), φ.app (op V) t = Q.map g.op y) :
    Presheaf.imageSieve φ y ∈ J W :=
  J.superset_covering (fun _ g hg ↦ h g hg) hS

end Sheaf

section Terminal

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- The final sheaf of sets has exactly one section over every object. -/
@[instance_reducible,
  sga "4 VI 7.4.13.5" "special case"]
private noncomputable def uniqueTerminalObj (W : Cᵒᵖ) :
    Unique ((⊤_ (Sheaf J (Type max u v))).obj.obj W) := by
  refine Types.isTerminalEquivUnique _ ?_
  exact
    terminalIsTerminal.isTerminalObj
      (sheafToPresheaf J (Type max u v) ⋙ (evaluation Cᵒᵖ (Type max u v)).obj W) _

/-- The section of the final sheaf of sets over an object. -/
private noncomputable def terminalSection (W : Cᵒᵖ) : (⊤_ (Sheaf J (Type max u v))).obj.obj W := by
  letI := uniqueTerminalObj (J := J) W
  exact default

/-- Two sections of the final sheaf of sets over an object are equal. -/
private lemma terminal_eq {W : Cᵒᵖ} (x y : (⊤_ (Sheaf J (Type max u v))).obj.obj W) : x = y := by
  let := uniqueTerminalObj (J := J) W
  exact Subsingleton.elim _ _

/-- The morphism from the final sheaf given by a family of sections of `G` that is compatible with
restriction. -/
private noncomputable def homOfSections {G : Sheaf J (Type max u v)} (τ : ∀ W : Cᵒᵖ, G.obj.obj W)
    (hτ : ∀ (W W' : Cᵒᵖ) (f : W ⟶ W'), G.obj.map f (τ W) = τ W') :
    ⊤_ (Sheaf J (Type max u v)) ⟶ G :=
  ObjectProperty.homMk
    { app := fun W ↦ ↾fun _ ↦ τ W
      naturality := fun W W' f ↦ by
        refine ConcreteCategory.hom_ext _ _ fun _ ↦ ?_
        simp only [ConcreteCategory.comp_apply, TypeCat.ofHom_apply]
        exact (hτ W W' f).symm }

/-- The value of `homOfSections τ hτ` over `W` is `τ W`. -/
private lemma homOfSections_app {G : Sheaf J (Type max u v)} (τ : ∀ W : Cᵒᵖ, G.obj.obj W)
    (hτ : ∀ (W W' : Cᵒᵖ) (f : W ⟶ W'), G.obj.map f (τ W) = τ W') (W : Cᵒᵖ)
    (x : (⊤_ (Sheaf J (Type max u v))).obj.obj W) : (homOfSections τ hτ).hom.app W x = τ W :=
  rfl

/-- If a property of sections of `G` that is stable under restriction holds for exactly one section
over every object, then these sections form a morphism from the final sheaf. -/
private lemma exists_hom_terminal_of_existsUnique {G : Sheaf J (Type max u v)}
    {Q : ∀ W : Cᵒᵖ, G.obj.obj W → Prop} (hQ : ∀ W : Cᵒᵖ, ∃! t : G.obj.obj W, Q W t)
    (hres : ∀ ⦃W W' : Cᵒᵖ⦄ (f : W ⟶ W') {t : G.obj.obj W}, Q W t → Q W' (G.obj.map f t)) :
    ∃ σ : ⊤_ (Sheaf J (Type max u v)) ⟶ G,
      ∀ (W : Cᵒᵖ) (x : (⊤_ (Sheaf J (Type max u v))).obj.obj W), Q W (σ.hom.app W x) := by
  choose τ hτ huniq using hQ
  refine ⟨homOfSections τ fun W W' f ↦ huniq W' _ (hres f (hτ W)), fun W x ↦ ?_⟩
  rw [homOfSections_app]
  exact hτ W

/-- The constant sheaf on a set with one element is a final sheaf of sets. -/
private noncomputable def isTerminalConstantSheaf (X : Type max u v) [Unique X] :
    IsTerminal ((constantSheaf J (Type max u v)).obj X) :=
  let hX : IsTerminal X := (Types.isTerminalEquivUnique X).symm inferInstance
  (Sheaf.isTerminalTerminal J hX).ofIso
    ((fullyFaithfulSheafToPresheaf J (Type max u v)).preimageIso
      (isoSheafify J (Presheaf.isSheaf_of_isTerminal J hX)))

/-- The constant sheaf on a set with one element is isomorphic to the final sheaf of sets. -/
private noncomputable def constantSheafIsoTerminal (X : Type max u v) [Unique X] :
    (constantSheaf J (Type max u v)).obj X ≅ ⊤_ (Sheaf J (Type max u v)) :=
  (isTerminalConstantSheaf X).uniqueUpToIso terminalIsTerminal

end Terminal

section Prod

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- Sections of `X` and `Y` over `W` come from a section of `X ⨯ Y`. -/
lemma exists_prod_section (X Y : Sheaf J (Type max u v)) (W : Cᵒᵖ) (x : X.obj.obj W)
    (y : Y.obj.obj W) :
    ∃ z : (X ⨯ Y).obj.obj W,
      (Limits.prod.fst : X ⨯ Y ⟶ X).hom.app W z = x ∧
        (Limits.prod.snd : X ⨯ Y ⟶ Y).hom.app W z = y := by
  obtain ⟨l, h₁, h₂⟩ :=
    BinaryFan.IsLimit.lift'
      (isLimitOfHasBinaryProductOfPreservesLimit
        (sheafToPresheaf J (Type max u v) ⋙ (evaluation Cᵒᵖ (Type max u v)).obj W) X Y)
      (↾fun _ : PUnit.{max u v + 1} ↦ x) (↾fun _ : PUnit.{max u v + 1} ↦ y)
  refine ⟨l PUnit.unit, ?_, ?_⟩
  · simpa using ConcreteCategory.congr_hom h₁ PUnit.unit
  · simpa using ConcreteCategory.congr_hom h₂ PUnit.unit

/-- If the composites of `u : K ⟶ G` with the two projections of `K ⨯ K` agree, then `u` has the
same value on all sections of `K` over an object. -/
private lemma apply_eq_apply_of_prod_fst_comp_eq {K G : Sheaf J (Type max u v)} {u : K ⟶ G}
    (hu : (Limits.prod.fst : K ⨯ K ⟶ K) ≫ u = (Limits.prod.snd : K ⨯ K ⟶ K) ≫ u) (W : Cᵒᵖ)
    (x y : K.obj.obj W) : u.hom.app W x = u.hom.app W y := by
  obtain ⟨z, hz₁, hz₂⟩ := exists_prod_section K K W x y
  rw [← hz₁, ← hz₂, ← comp_app_apply Limits.prod.fst u, ← comp_app_apply Limits.prod.snd u, hu]

end Prod

section LocalSections

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- If `G ⟶ *` is a surjection, then so is `G ⨯ K ⟶ K`. -/
private lemma isLocallySurjective_prod_snd {G K : Sheaf J (Type max u v)}
    (hG : Sheaf.IsLocallySurjective (terminal.from G)) :
    Sheaf.IsLocallySurjective (Limits.prod.snd : G ⨯ K ⟶ K) := by
  constructor
  intro W x
  refine
    imageSieve_mem_of_exists (Limits.prod.snd : G ⨯ K ⟶ K).hom x
      (Presheaf.imageSieve_mem J (terminal.from G).hom (terminalSection (op W))) fun V g hg ↦ ?_
  obtain ⟨y, -⟩ := hg
  obtain ⟨z, -, hz⟩ := exists_prod_section G K (op V) y (K.obj.map g.op x)
  exact ⟨z, hz⟩

/-- Let `K ⟶ *` be a surjection. If the composites of `u : K ⟶ G` with the two projections of
`K ⨯ K` agree, then over every object there is exactly one section of `G` that restricts to the
values of `u`. -/
private lemma existsUnique_map_eq_of_prod_fst_comp_eq {K G : Sheaf J (Type max u v)}
    (hK : Sheaf.IsLocallySurjective (terminal.from K)) {u : K ⟶ G}
    (hu : (Limits.prod.fst : K ⨯ K ⟶ K) ≫ u = (Limits.prod.snd : K ⨯ K ⟶ K) ≫ u) (W : Cᵒᵖ) :
    ∃! t : G.obj.obj W, ∀ (V : C) (g : V ⟶ W.unop) (x : K.obj.obj (op V)),
      G.obj.map g.op t = u.hom.app (op V) x := by
  have hconst := apply_eq_apply_of_prod_fst_comp_eq hu
  obtain ⟨W⟩ := W
  have hcov := Presheaf.imageSieve_mem J (terminal.from K).hom (terminalSection (op W))
  let y {V : C} (g : V ⟶ W) (hg : Presheaf.imageSieve (terminal.from K).hom
      (terminalSection (op W)) g) : K.obj.obj (op V) :=
    Presheaf.localPreimage (terminal.from K).hom (terminalSection (op W)) g hg
  obtain ⟨t, ht⟩ := exists_glue G.property hcov (fun V g hg ↦ u.hom.app (op V) (y g hg)) (by
    intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ _
    rw [← NatTrans.naturality_apply u.hom g₁.op (y f₁ h₁),
      ← NatTrans.naturality_apply u.hom g₂.op (y f₂ h₂)]
    exact hconst (op Z) _ _)
  have htv (V : C) (g : V ⟶ W) (x : K.obj.obj (op V)) :
      G.obj.map g.op t = u.hom.app (op V) x :=
    (ht g ⟨x, terminal_eq _ _⟩).trans (hconst (op V) _ _)
  refine ⟨t, htv, fun t' ht' ↦ Presheaf.eq_of_restrict_eq J G.property hcov fun V g hg ↦ ?_⟩
  obtain ⟨x, -⟩ := hg
  rw [ht' V g x, htv V g x]

/-- Let `K ⟶ *` be a surjection. If the composites of `u : K ⟶ G` with the two projections of
`K ⨯ K` agree, then `u` factors through the final sheaf. -/
private lemma exists_hom_terminal_of_prod_fst_comp_eq {K G : Sheaf J (Type max u v)}
    (hK : Sheaf.IsLocallySurjective (terminal.from K)) {u : K ⟶ G}
    (hu : (Limits.prod.fst : K ⨯ K ⟶ K) ≫ u = (Limits.prod.snd : K ⨯ K ⟶ K) ≫ u) :
    ∃ σ : ⊤_ (Sheaf J (Type max u v)) ⟶ G, terminal.from K ≫ σ = u := by
  obtain ⟨σ, hσ⟩ := exists_hom_terminal_of_existsUnique
    (existsUnique_map_eq_of_prod_fst_comp_eq hK hu) fun W W' f t ht V g x ↦
      (ConcreteCategory.congr_hom (G.obj.map_comp f g.op) t).symm.trans (ht V (g ≫ f.unop) x)
  refine ⟨σ, hom_ext_sections fun W z ↦ ?_⟩
  simpa using hσ W ((terminal.from K).hom.app W z) W.unop (𝟙 W.unop) z

end LocalSections

section GlobalSections

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- The global sections of a sheaf of sets are the morphisms from the final sheaf. -/
private noncomputable def ΓEquivHom (G : Sheaf J (Type max u v)) :
    (Sheaf.Γ J (Type max u v)).obj G ≃ (⊤_ (Sheaf J (Type max u v)) ⟶ G) :=
  (G.ΓObjEquivHom J PUnit.{max u v + 1}).trans
    ((constantSheafIsoTerminal PUnit.{max u v + 1}).homCongr (Iso.refl G))

/-- The bijection `ΓEquivHom` is natural. -/
private lemma ΓEquivHom_naturality {G G' : Sheaf J (Type max u v)} (f : G ⟶ G')
    (t : (Sheaf.Γ J (Type max u v)).obj G) :
    ΓEquivHom G' ((Sheaf.Γ J (Type max u v)).map f t) = ΓEquivHom G t ≫ f := by
  simp [ΓEquivHom, Sheaf.ΓObjEquivHom_naturality]

end GlobalSections

section Subsheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- The sheafification of subfunctors is monotone. -/
private lemma sheafify_mono {P : Cᵒᵖ ⥤ Type max u v} {A B : Subfunctor P} (h : A ≤ B) :
    A.sheafify J ≤ B.sheafify J := fun _ _ hy ↦ J.superset_covering (fun _ _g hg ↦ h _ hg) hy

/-- A section lies in the sheafification of the range of `φ` if and only if it is locally in the
image of `φ`. -/
lemma mem_sheafify_range_iff {P Q : Cᵒᵖ ⥤ Type max u v} (φ : P ⟶ Q) {W : C}
    (y : Q.obj (op W)) :
    y ∈ ((Subfunctor.range φ).sheafify J).obj (op W) ↔ Presheaf.imageSieve φ y ∈ J W :=
  Iff.rfl

/-- The preimage of the sheafification of a subfunctor of a sheaf is a sheaf. -/
private lemma preimage_sheafify_isSheaf {X Y : Sheaf J (Type max u v)} (p : X ⟶ Y)
    (A : Subfunctor Y.obj) : Presheaf.IsSheaf J (((A.sheafify J).preimage p.hom)).toFunctor := by
  refine
    (isSheaf_iff_isSheaf_of_type J _).2
      ((Subfunctor.isSheaf_iff _ ((isSheaf_iff_isSheaf_of_type J X.obj).1 X.property)).2
        fun W x hx ↦ ?_)
  have hle :
    ((A.sheafify J).preimage p.hom).sieveOfSection x ≤
      (A.sheafify J).sieveOfSection (p.hom.app W x) :=
    fun V g hg ↦ by
    rw [Subfunctor.sieveOfSection_apply, ← NatTrans.naturality_apply p.hom g.op x]
    rw [Subfunctor.sieveOfSection_apply, Subfunctor.preimage_obj, Set.mem_preimage] at hg
    exact hg
  have h : p.hom.app W x ∈ ((A.sheafify J).sheafify J).obj W := J.superset_covering hle hx
  rw [A.sheafify_sheafify ((isSheaf_iff_isSheaf_of_type J Y.obj).1 Y.property)] at h
  exact h

/-- A subfunctor that is a sheaf, as a sheaf. -/
private def subsheaf {X : Sheaf J (Type max u v)} (A : Subfunctor X.obj)
    (hA : Presheaf.IsSheaf J A.toFunctor) : Sheaf J (Type max u v) :=
  ⟨A.toFunctor, hA⟩

/-- The inclusion of a subsheaf. -/
private def subsheafι {X : Sheaf J (Type max u v)} (A : Subfunctor X.obj)
    (hA : Presheaf.IsSheaf J A.toFunctor) : subsheaf A hA ⟶ X :=
  ObjectProperty.homMk A.ι

private lemma subsheafι_app_mem {X : Sheaf J (Type max u v)} (A : Subfunctor X.obj)
    (hA : Presheaf.IsSheaf J A.toFunctor) {W : Cᵒᵖ} (σ : (subsheaf A hA).obj.obj W) :
    (subsheafι A hA).hom.app W σ ∈ A.obj W :=
  σ.2

end Subsheaf

section PreimageRange

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {X Y Z : Sheaf J (Type max u v)} (p : X ⟶ Y) (φ : Z ⟶ Y)

/-- The subsheaf of the sections of `X` whose image under `p` lies locally in the image of `φ`. -/
private def preimageRange : Subfunctor X.obj :=
  ((Subfunctor.range φ.hom).sheafify J).preimage p.hom

private lemma mem_preimageRange_iff {W : C} (x : X.obj.obj (op W)) :
    x ∈ (preimageRange p φ).obj (op W) ↔ Presheaf.imageSieve φ.hom (p.hom.app (op W) x) ∈ J W :=
  mem_sheafify_range_iff φ.hom (p.hom.app (op W) x)

/-- A section whose image under `p` is in the image of `φ` lies in `preimageRange p φ`. -/
private lemma mem_preimageRange_of_apply_eq {W : C} (x : X.obj.obj (op W)) (t : Z.obj.obj (op W))
    (h : φ.hom.app (op W) t = p.hom.app (op W) x) : x ∈ (preimageRange p φ).obj (op W) := by
  rw [mem_preimageRange_iff, ← h, Presheaf.imageSieve_app]
  exact J.top_mem _

private lemma preimageRange_isSheaf : Presheaf.IsSheaf J (preimageRange p φ).toFunctor :=
  preimage_sheafify_isSheaf p _

/-- If `φ` factors through `φ'`, then `preimageRange p φ` is contained in `preimageRange p φ'`. -/
private lemma preimageRange_mono {Z' : Sheaf J (Type max u v)} (φ' : Z' ⟶ Y) (ψ : Z ⟶ Z')
    (hψ : ψ ≫ φ' = φ) : preimageRange p φ ≤ preimageRange p φ' := by
  have hle : Subfunctor.range φ.hom ≤ Subfunctor.range φ'.hom := by
    rintro U y ⟨t, ht⟩
    exact ⟨ψ.hom.app U t, (comp_app_apply ψ φ' U t).symm.trans ((congr_app_apply hψ U t).trans ht)⟩
  intro W x hx
  rw [preimageRange, Subfunctor.preimage_obj, Set.mem_preimage] at hx ⊢
  exact Set.mem_of_subset_of_mem (sheafify_mono hle W) hx

end PreimageRange

section QuasiCompactTransfer

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- Let `S` be a set of sheaves of sets such that every `G` with `G ⟶ *` surjective receives a
morphism from some `K` in `S` with `K ⟶ *` surjective, and `K ⨯ K` is quasi-compact for every `K` in
`S`. Then the final sheaf is quasi-compact. -/
private lemma isQuasiCompact_terminal_of_covering_set {S : Set (Sheaf J (Type max u v))}
    (hSa :
      ∀ G : Sheaf J (Type max u v),
        Sheaf.IsLocallySurjective (terminal.from G) →
          ∃ K ∈ S, Nonempty (K ⟶ G) ∧ Sheaf.IsLocallySurjective (terminal.from K))
    (hSb : ∀ K ∈ S, Sheaf.IsQuasiCompact (K ⨯ K)) :
    Sheaf.IsQuasiCompact (⊤_ (Sheaf J (Type max u v))) := by
  obtain ⟨K₀, hK₀S, -, hK₀surj⟩ :=
    hSa _
      (by
        rw [terminal.hom_ext (terminal.from (⊤_ (Sheaf J (Type max u v)))) (𝟙 _)]
        infer_instance)
  have := isLocallySurjective_prod_snd (K := K₀) hK₀surj
  exact
    Sheaf.isQuasiCompact_of_isLocallySurjective (terminal.from K₀) hK₀surj
      (Sheaf.isQuasiCompact_of_isLocallySurjective (Limits.prod.snd : K₀ ⨯ K₀ ⟶ K₀) this
        (hSb K₀ hK₀S))

end QuasiCompactTransfer

section Engine

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- A subsheaf with locally surjective inclusion contains every section. -/
private lemma mem_of_isLocallySurjective_subsheafι {X : Sheaf J (Type max u v)}
    (A : Subfunctor X.obj) (hA : Presheaf.IsSheaf J A.toFunctor)
    [Presheaf.IsLocallySurjective J (subsheafι A hA).hom] (W : Cᵒᵖ) (x : X.obj.obj W) :
    x ∈ A.obj W := by
  refine
    (A.isSheaf_iff ((isSheaf_iff_isSheaf_of_type J X.obj).1 X.property)).1
      ((isSheaf_iff_isSheaf_of_type J _).1 hA) W x
      (J.superset_covering ?_ (Presheaf.imageSieve_mem J (subsheafι A hA).hom x))
  rintro V g ⟨σ, hσ⟩
  have hmem := subsheafι_app_mem A hA σ
  rw [hσ] at hmem
  exact hmem

/-- Let the subsheaves `A c` be contained in the subsheaf `B`. If the coproduct of the `A c` maps
onto `X`, then so does `B`. -/
private lemma isLocallySurjective_subsheafι_of_le {X : Sheaf J (Type max u v)} {γ : Type max u v}
    (A : γ → Subfunctor X.obj) (hsheaf : ∀ c, Presheaf.IsSheaf J (A c).toFunctor)
    {B : Subfunctor X.obj} (hB : Presheaf.IsSheaf J B.toFunctor) (hle : ∀ c, A c ≤ B)
    (h : Sheaf.IsLocallySurjective (Limits.Sigma.desc fun c ↦ subsheafι (A c) (hsheaf c))) :
    Presheaf.IsLocallySurjective J (subsheafι B hB).hom := by
  have := h
  have hfacS :
    (Limits.Sigma.desc fun c ↦
          (ObjectProperty.homMk (Subfunctor.homOfLe (hle c)) :
            subsheaf (A c) (hsheaf c) ⟶ subsheaf B hB)) ≫
        subsheafι B hB =
      Limits.Sigma.desc fun c ↦ subsheafι (A c) (hsheaf c) := by
    refine Limits.Sigma.hom_ext _ _ fun c ↦ ?_
    rw [← Category.assoc, Sigma.ι_comp_desc, Sigma.ι_comp_desc]
    exact Sheaf.hom_ext (Subfunctor.homOfLe_ι (hle c))
  exact
    Presheaf.isLocallySurjective_of_isLocallySurjective_fac J
      (congrArg (fun ff : (∐ fun c ↦ subsheaf (A c) (hsheaf c)) ⟶ X ↦ ff.hom) hfacS)

/-- This is `exists_mem_of_isQuasiCompact` for an index set in `Type max u v`. -/
private lemma exists_mem_of_isQuasiCompact' {X : Sheaf J (Type max u v)}
    (hX : Sheaf.IsQuasiCompact X) {β : Type max u v} (A : β → Subfunctor X.obj)
    (hsheaf : ∀ b, Presheaf.IsSheaf J (A b).toFunctor)
    (hdir : ∀ T : Set β, T.Finite → ∃ b, ∀ c ∈ T, A c ≤ A b)
    (hcov :
      ∀ (W : C) (x : X.obj.obj (op W)),
        ∃ S ∈ J W, ∀ ⦃V : C⦄ (g : V ⟶ W), S g → ∃ b, X.obj.map g.op x ∈ (A b).obj (op V)) :
    ∃ b, ∀ (W : Cᵒᵖ) (x : X.obj.obj W), x ∈ (A b).obj W := by
  classical
  have hsurj :
    Sheaf.IsLocallySurjective (Limits.Sigma.desc fun b : β ↦ subsheafι (A b) (hsheaf b)) := by
    refine (Sheaf.isLocallySurjective_sigmaDesc_iff _).2 fun W x ↦ ?_
    obtain ⟨S, hS, hloc⟩ := hcov W x
    refine ⟨S, hS, fun V g hg ↦ ?_⟩
    obtain ⟨b, hb⟩ := hloc g hg
    exact ⟨b, ⟨X.obj.map g.op x, hb⟩, rfl⟩
  obtain ⟨T, hTfin, hT⟩ :=
    hX β (fun b ↦ subsheaf (A b) (hsheaf b)) (fun b ↦ subsheafι (A b) (hsheaf b)) hsurj
  obtain ⟨b, hb⟩ := hdir T hTfin
  have :=
    isLocallySurjective_subsheafι_of_le (fun c : T ↦ A c.1) (fun c ↦ hsheaf c.1) (hsheaf b)
      (fun c ↦ hb c.1 c.2) hT
  exact ⟨b, mem_of_isLocallySurjective_subsheafι (A b) (hsheaf b)⟩

/-- If a directed family of subsheaves of a quasi-compact sheaf of sets covers it locally, then one
of them is the whole sheaf. -/
private lemma exists_mem_of_isQuasiCompact {X : Sheaf J (Type max u v)}
    (hX : Sheaf.IsQuasiCompact X) {β : Type*} (A : β → Subfunctor X.obj)
    (hsheaf : ∀ b, Presheaf.IsSheaf J (A b).toFunctor)
    (hdir : ∀ T : Set β, T.Finite → ∃ b, ∀ c ∈ T, A c ≤ A b)
    (hcov :
      ∀ (W : C) (x : X.obj.obj (op W)),
        ∃ S ∈ J W, ∀ ⦃V : C⦄ (g : V ⟶ W), S g → ∃ b, X.obj.map g.op x ∈ (A b).obj (op V)) :
    ∃ b, ∀ (W : Cᵒᵖ) (x : X.obj.obj W), x ∈ (A b).obj W := by
  classical
  suffices h :
    ∃ B : ↥(Set.range A), ∀ (W : Cᵒᵖ) (x : X.obj.obj W), x ∈ (B : Subfunctor X.obj).obj W
    by
    obtain ⟨⟨B, b, rfl⟩, hB⟩ := h
    exact ⟨b, hB⟩
  refine
    exists_mem_of_isQuasiCompact' hX (fun B : ↥(Set.range A) ↦ (B : Subfunctor X.obj)) ?_ ?_ ?_
  · rintro ⟨B, b, rfl⟩
    exact hsheaf b
  · intro T hT
    choose bb hbb using fun c : ↥(Set.range A) ↦ c.2
    obtain ⟨b, hb⟩ := hdir (bb '' T) (hT.image bb)
    refine ⟨⟨A b, b, rfl⟩, fun c hc ↦ ?_⟩
    rw [← hbb c]
    exact hb _ ⟨c, hc, rfl⟩
  · intro W x
    obtain ⟨S, hS, hloc⟩ := hcov W x
    refine ⟨S, hS, fun V g hg ↦ ?_⟩
    obtain ⟨b, hb⟩ := hloc g hg
    exact ⟨⟨A b, b, rfl⟩, hb⟩

/-- The subfunctor of the sections on which `φ` and `ψ` agree. -/
private def eqSub {X : Sheaf J (Type max u v)} {P : Cᵒᵖ ⥤ Type max u v} (φ ψ : X.obj ⟶ P) :
    Subfunctor X.obj
    where
  obj W := {x | φ.app W x = ψ.app W x}
  map i x hx := by
    rw [Set.mem_ofPred_eq] at hx
    rw [Set.mem_preimage, Set.mem_ofPred_eq]
    rw [NatTrans.naturality_apply φ i x, NatTrans.naturality_apply ψ i x]
    exact congrArg (P.map i) hx

/-- A section lies in `eqSub φ ψ` if and only if `φ` and `ψ` agree on it. -/
private lemma mem_eqSub {X : Sheaf J (Type max u v)} {P : Cᵒᵖ ⥤ Type max u v} (φ ψ : X.obj ⟶ P)
    {W : Cᵒᵖ} (x : X.obj.obj W) : x ∈ (eqSub φ ψ).obj W ↔ φ.app W x = ψ.app W x :=
  Iff.rfl

/-- Where `φ` and `ψ` agree, so do `φ ≫ χ` and `ψ ≫ χ`. -/
private lemma eqSub_le_comp {X : Sheaf J (Type max u v)} {P Q : Cᵒᵖ ⥤ Type max u v}
    (φ ψ : X.obj ⟶ P) (χ : P ⟶ Q) : eqSub φ ψ ≤ eqSub (φ ≫ χ) (ψ ≫ χ) := fun W _ hx ↦
  congrArg (χ.app W) hx

/-- The sections on which two morphisms of sheaves agree form a subsheaf. -/
private lemma eqSub_isSheaf {X Y : Sheaf J (Type max u v)} (φ ψ : X.obj ⟶ Y.obj) :
    Presheaf.IsSheaf J (eqSub φ ψ).toFunctor := by
  refine
    (isSheaf_iff_isSheaf_of_type J _).2
      ((Subfunctor.isSheaf_iff _ ((isSheaf_iff_isSheaf_of_type J X.obj).1 X.property)).2
        fun W x hx ↦ ?_)
  rw [mem_eqSub]
  refine Presheaf.eq_of_restrict_eq J Y.property hx fun V g hg ↦ ?_
  rw [← NatTrans.naturality_apply φ g.op x, ← NatTrans.naturality_apply ψ g.op x]
  exact hg

end Engine

section Main

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {I : Type w₁} [Category.{w₂} I]
  [IsFiltered I] [HasColimitsOfShape I (Type max u v)] (F : I ⥤ Sheaf J (Type max u v))

omit [IsFiltered I] in
/-- The value of the map from the colimit of global sections to the global sections of the colimit
on a global section of `F i`. -/
private lemma post_Γ_ι (i : I) (t : (Sheaf.Γ J (Type max u v)).obj (F.obj i)) :
    colimit.post F (Sheaf.Γ J (Type max u v)) (colimit.ι (F ⋙ Sheaf.Γ J (Type max u v)) i t) =
      (Sheaf.Γ J (Type max u v)).map (colimit.ι F i) t :=
  ConcreteCategory.congr_hom (colimit.ι_post F (Sheaf.Γ J (Type max u v)) i) t

omit [IsFiltered I] in
/-- The maps from the global sections of the `F i` to their colimit are compatible with the
transition maps. -/
private lemma ι_Γ_map {i k : I} (w : i ⟶ k) (t : (Sheaf.Γ J (Type max u v)).obj (F.obj i)) :
    colimit.ι (F ⋙ Sheaf.Γ J (Type max u v)) k ((Sheaf.Γ J (Type max u v)).map (F.map w) t) =
      colimit.ι (F ⋙ Sheaf.Γ J (Type max u v)) i t :=
  ConcreteCategory.congr_hom (colimit.w (F ⋙ Sheaf.Γ J (Type max u v)) w) t

/-- The map on global sections is injective if two morphisms from the final sheaf to `F i` that
agree in `colimit F` agree after a transition map. -/
private lemma injective_post_Γ_of_exists
    (hcore :
      ∀ (i : I) (φ ψ : ⊤_ (Sheaf J (Type max u v)) ⟶ F.obj i),
        φ ≫ colimit.ι F i = ψ ≫ colimit.ι F i → ∃ (k : I) (w : i ⟶ k), φ ≫ F.map w = ψ ≫ F.map w) :
    Function.Injective (colimit.post F (Sheaf.Γ J (Type max u v))) := by
  intro x y hxy
  obtain ⟨i, a, b, ha, hb⟩ :=
    Types.FilteredColimit.jointly_surjective_of_isColimit₂
      (colimit.isColimit (F ⋙ Sheaf.Γ J (Type max u v))) x y
  have ha' : colimit.ι (F ⋙ Sheaf.Γ J (Type max u v)) i a = x := ha
  have hb' : colimit.ι (F ⋙ Sheaf.Γ J (Type max u v)) i b = y := hb
  subst ha'
  subst hb'
  have key :
    (Sheaf.Γ J (Type max u v)).map (colimit.ι F i) a =
      (Sheaf.Γ J (Type max u v)).map (colimit.ι F i) b :=
    (post_Γ_ι F i a).symm.trans (hxy.trans (post_Γ_ι F i b))
  obtain ⟨k, w, hw⟩ :=
    hcore i (ΓEquivHom (F.obj i) a) (ΓEquivHom (F.obj i) b)
      (by rw [← ΓEquivHom_naturality, ← ΓEquivHom_naturality, key])
  have hab :
    (Sheaf.Γ J (Type max u v)).map (F.map w) a = (Sheaf.Γ J (Type max u v)).map (F.map w) b :=
    (ΓEquivHom (F.obj k)).injective
      (by rwa [ΓEquivHom_naturality, ΓEquivHom_naturality])
  rw [← ι_Γ_map F w a, ← ι_Γ_map F w b, hab]

omit [IsFiltered I] in
/-- The map on global sections is surjective if every morphism from the final sheaf to `colimit F`
factors through some `F i`. -/
private lemma surjective_post_Γ_of_exists
    (hcore :
      ∀ s : ⊤_ (Sheaf J (Type max u v)) ⟶ colimit F,
        ∃ (i : I) (σ : ⊤_ (Sheaf J (Type max u v)) ⟶ F.obj i), σ ≫ colimit.ι F i = s) :
    Function.Surjective (colimit.post F (Sheaf.Γ J (Type max u v))) := by
  intro t
  obtain ⟨i, σ, hσ⟩ := hcore (ΓEquivHom (colimit F) t)
  refine
    ⟨colimit.ι (F ⋙ Sheaf.Γ J (Type max u v)) i ((ΓEquivHom (F.obj i)).symm σ),
      (post_Γ_ι F i _).trans ((ΓEquivHom (colimit F)).injective ?_)⟩
  rw [ΓEquivHom_naturality, Equiv.apply_symm_apply, hσ]

/-- If the transition maps are monomorphisms, then the map on global sections is injective. -/
private lemma injective_post_Γ_of_mono (hmono : ∀ (i j : I) (f : i ⟶ j), Mono (F.map f)) :
    Function.Injective (colimit.post F (Sheaf.Γ J (Type max u v))) := by
  refine injective_post_Γ_of_exists F fun i φ ψ h ↦ ⟨i, 𝟙 i, ?_⟩
  rw [hom_ext_sections fun W z ↦ injective_ι_app_of_mono F hmono W.unop i (congr_app_apply h W z)]

omit [IsFiltered I] [HasColimitsOfShape I (Type (max u v))] in
/-- The subsheaf on which `φ` and `ψ` agree after a transition map grows with the transition map. -/
private lemma eqSub_mono {X : Sheaf J (Type max u v)} {i k k' : I} (φ ψ : X ⟶ F.obj i) (w : i ⟶ k)
    (v : k ⟶ k') :
    eqSub (φ ≫ F.map w).hom (ψ ≫ F.map w).hom ≤
      eqSub (φ ≫ F.map (w ≫ v)).hom (ψ ≫ F.map (w ≫ v)).hom := by
  rw [F.map_comp, ← Category.assoc, ← Category.assoc]
  exact eqSub_le_comp (φ ≫ F.map w).hom (ψ ≫ F.map w).hom (F.map v).hom

/-- Two morphisms from a quasi-compact sheaf of sets to `F i` that agree in `colimit F` agree after
a transition map. -/
private lemma exists_transition_comp_eq {X : Sheaf J (Type max u v)} (hX : Sheaf.IsQuasiCompact X)
    (i : I) (φ ψ : X ⟶ F.obj i) (h : φ ≫ colimit.ι F i = ψ ≫ colimit.ι F i) :
    ∃ (k : I) (w : i ⟶ k), φ ≫ F.map w = ψ ≫ F.map w := by
  classical
  obtain ⟨⟨k, w⟩, hkw⟩ :
    ∃ kw : Σ k : I, i ⟶ k,
      ∀ (W : Cᵒᵖ) (x : X.obj.obj W),
        x ∈ (eqSub (φ ≫ F.map kw.2).hom (ψ ≫ F.map kw.2).hom).obj W := by
    refine
      exists_mem_of_isQuasiCompact hX
        (fun kw : Σ k : I, i ⟶ k ↦ eqSub (φ ≫ F.map kw.2).hom (ψ ≫ F.map kw.2).hom)
        (fun _ ↦ eqSub_isSheaf _ _) (fun T hT ↦ ?_) (fun W x ↦ ?_)
    · have : Finite ↥T := hT.to_subtype
      obtain ⟨k', w', v, hv⟩ :=
        exists_comp_eq_of_finite (I := I) i (fun c : ↥T ↦ (c : Σ k : I, i ⟶ k).1)
          (fun c ↦ (c : Σ k : I, i ⟶ k).2)
      refine ⟨⟨k', w'⟩, fun c hc ↦ ?_⟩
      have h1 := eqSub_mono F φ ψ ((⟨c, hc⟩ : ↥T) : Σ k : I, i ⟶ k).2 (v ⟨c, hc⟩)
      rw [hv ⟨c, hc⟩] at h1
      exact h1
    · obtain ⟨S, hS, hloc⟩ :=
        DCAG.Sites.FilteredColimitSections.exists_local_transition F W i (φ.hom.app (op W) x)
          (ψ.hom.app (op W) x) (congr_app_apply h (op W) x)
      refine ⟨S, hS, fun V g hg ↦ ?_⟩
      obtain ⟨k, w, hw⟩ := hloc g hg
      refine ⟨⟨k, w⟩, ?_⟩
      rw [mem_eqSub, ObjectProperty.FullSubcategory.comp_hom,
        ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app_apply, NatTrans.comp_app_apply,
        NatTrans.naturality_apply φ.hom g.op x, NatTrans.naturality_apply ψ.hom g.op x]
      exact hw
  exact ⟨k, w, hom_ext_sections fun W x ↦ hkw W x⟩

/-- If the final sheaf is quasi-compact, then the map on global sections is injective. -/
private lemma injective_post_Γ_of_isQuasiCompact
    (hT : Sheaf.IsQuasiCompact (⊤_ (Sheaf J (Type max u v)))) :
    Function.Injective (colimit.post F (Sheaf.Γ J (Type max u v))) :=
  injective_post_Γ_of_exists F fun i φ ψ h ↦ exists_transition_comp_eq F hT i φ ψ h

/-- The image of a morphism from a quasi-compact sheaf of sets to `colimit F` lies locally in the
image of one `F i`. -/
private lemma exists_forall_mem_preimageRange {X : Sheaf J (Type max u v)}
    (hX : Sheaf.IsQuasiCompact X) (s : X ⟶ colimit F) :
    ∃ i : I, ∀ (W : Cᵒᵖ) (x : X.obj.obj W), x ∈ (preimageRange s (colimit.ι F i)).obj W := by
  classical
  refine
    exists_mem_of_isQuasiCompact hX (fun i ↦ preimageRange s (colimit.ι F i))
      (fun _ ↦ preimageRange_isSheaf _ _) (fun T hT ↦ ?_) (fun W x ↦ ?_)
  · obtain ⟨k, hk⟩ := IsFiltered.sup_objs_exists hT.toFinset
    refine ⟨k, fun c hc ↦ ?_⟩
    obtain ⟨w⟩ := hk (hT.mem_toFinset.2 hc)
    exact preimageRange_mono s (colimit.ι F c) (colimit.ι F k) (F.map w) (colimit.w F w)
  · obtain ⟨S₀, hS₀, hloc⟩ :=
      DCAG.Sites.FilteredColimitSections.exists_local_section F W (s.hom.app (op W) x)
    refine ⟨S₀, hS₀, fun V g hg ↦ ?_⟩
    obtain ⟨l, t, ht⟩ := hloc g hg
    exact
      ⟨l,
        mem_preimageRange_of_apply_eq s (colimit.ι F l) _ t
          (ht.trans (NatTrans.naturality_apply s.hom g.op x).symm)⟩

/-- If the topos is quasi-compact and the transition maps are monomorphisms, then every morphism
from the final sheaf to `colimit F` factors through some `F i`. -/
private lemma exists_factor_of_isQuasiCompactTopos_of_mono (hQC : J.IsQuasiCompactTopos)
    (hmono : ∀ (i j : I) (f : i ⟶ j), Mono (F.map f))
    (s : ⊤_ (Sheaf J (Type max u v)) ⟶ colimit F) :
    ∃ (i : I) (σ : ⊤_ (Sheaf J (Type max u v)) ⟶ F.obj i), σ ≫ colimit.ι F i = s := by
  obtain ⟨i, hi⟩ := exists_forall_mem_preimageRange F hQC s
  have hinj : ∀ W : Cᵒᵖ, Function.Injective ((colimit.ι F i).hom.app W) := by
    rintro ⟨W⟩
    exact injective_ι_app_of_mono F hmono W i
  have key :
    ∀ W : Cᵒᵖ,
      ∃! x : (F.obj i).obj.obj W,
        (colimit.ι F i).hom.app W x = s.hom.app W (terminalSection W) := by
    rintro ⟨W⟩
    obtain ⟨x, hx⟩ :=
      exists_preimage_of_injective (colimit.ι F i) (fun V ↦ hinj (op V)) _
        ((mem_preimageRange_iff s (colimit.ι F i) (terminalSection (op W))).1 (hi (op W) _))
    exact ⟨x, hx, fun y hy ↦ hinj (op W) (hy.trans hx.symm)⟩
  obtain ⟨σ, hσ⟩ :=
    exists_hom_terminal_of_existsUnique key
      (by
        intro W W' f x hx
        rw [NatTrans.naturality_apply (colimit.ι F i).hom f x, hx, ←
          NatTrans.naturality_apply s.hom f (terminalSection W)]
        exact congrArg (s.hom.app W') (terminal_eq _ _))
  exact
    ⟨i, σ, hom_ext_sections fun W z ↦ (hσ W z).trans (congrArg (s.hom.app W) (terminal_eq _ z))⟩

/-- The fibre product of a global section `s` of `colimit F` with `F i`, as a subfunctor of `F i`.
-/
private noncomputable def fibSub (s : ⊤_ (Sheaf J (Type max u v)) ⟶ colimit F) (i : I) :
    Subfunctor (F.obj i).obj :=
  eqSub (colimit.ι F i).hom ((terminal.from (F.obj i) ≫ s).hom)

omit [IsFiltered I] in
private lemma fibSub_isSheaf (s : ⊤_ (Sheaf J (Type max u v)) ⟶ colimit F) (i : I) :
    Presheaf.IsSheaf J (fibSub F s i).toFunctor :=
  eqSub_isSheaf _ _

omit [IsFiltered I] in
private lemma mem_fibSub_iff (s : ⊤_ (Sheaf J (Type max u v)) ⟶ colimit F) (i : I) {W : Cᵒᵖ}
    (t : (F.obj i).obj.obj W) :
    t ∈ (fibSub F s i).obj W ↔ (colimit.ι F i).hom.app W t = s.hom.app W (terminalSection W) := by
  have e : ((terminal.from (F.obj i) ≫ s).hom).app W t = s.hom.app W (terminalSection W) :=
    congrArg (s.hom.app W) (terminal_eq _ _)
  rw [fibSub, mem_eqSub, e]

/-- The subfunctor `fibSub F s i` as a sheaf. -/
private noncomputable def fibSheaf (s : ⊤_ (Sheaf J (Type max u v)) ⟶ colimit F) (i : I) :
    Sheaf J (Type max u v) :=
  subsheaf (fibSub F s i) (fibSub_isSheaf F s i)

/-- The inclusion of `fibSheaf F s i` into `F i`. -/
private noncomputable def fibι (s : ⊤_ (Sheaf J (Type max u v)) ⟶ colimit F) (i : I) :
    fibSheaf F s i ⟶ F.obj i :=
  subsheafι (fibSub F s i) (fibSub_isSheaf F s i)

omit [IsFiltered I] in
/-- The composite of `fibι F s i` with `F i ⟶ colimit F` factors through `s`. -/
private lemma fibι_comp_ι (s : ⊤_ (Sheaf J (Type max u v)) ⟶ colimit F) (i : I) :
    fibι F s i ≫ colimit.ι F i = terminal.from (fibSheaf F s i) ≫ s := by
  refine hom_ext_sections fun W z ↦ ?_
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    NatTrans.comp_app_apply, NatTrans.comp_app_apply]
  have hmem : (fibι F s i).hom.app W z ∈ (fibSub F s i).obj W :=
    subsheafι_app_mem (fibSub F s i) (fibSub_isSheaf F s i) z
  rw [mem_fibSub_iff] at hmem
  rw [hmem]
  exact congrArg (s.hom.app W) (terminal_eq _ _)

omit [IsFiltered I] in
/-- If `s` lies locally in the image of `F i`, then the morphism from `fibSheaf F s i` to the final
sheaf is a surjection. -/
private lemma isLocallySurjective_terminal_from_fibSheaf
    (s : ⊤_ (Sheaf J (Type max u v)) ⟶ colimit F) (i : I)
    (hi :
      ∀ (W : Cᵒᵖ) (x : (⊤_ (Sheaf J (Type max u v))).obj.obj W),
        x ∈ (preimageRange s (colimit.ι F i)).obj W) :
    Sheaf.IsLocallySurjective (terminal.from (fibSheaf F s i)) := by
  constructor
  intro W x
  have hx := hi (op W) x
  rw [mem_preimageRange_iff] at hx
  refine imageSieve_mem_of_exists (terminal.from (fibSheaf F s i)).hom x hx fun V g hg ↦ ?_
  obtain ⟨t, ht⟩ := hg
  have hmem : t ∈ (fibSub F s i).obj (op V) := by
    rw [mem_fibSub_iff, ht, ← NatTrans.naturality_apply s.hom g.op x]
    exact congrArg (s.hom.app (op V)) (terminal_eq _ _)
  exact ⟨⟨t, hmem⟩, terminal_eq _ _⟩

/-- Let `S` be a set of sheaves of sets such that every `G` with `G ⟶ *` surjective receives a
morphism from some `K` in `S` with `K ⟶ *` surjective, and `K ⨯ K` is quasi-compact for every `K` in
`S`. Then the map on global sections is bijective. -/
private lemma bijective_post_Γ_of_covering_set
    (hS :
      ∃ S : Set (Sheaf J (Type max u v)),
        (∀ G : Sheaf J (Type max u v),
            Sheaf.IsLocallySurjective (terminal.from G) →
              ∃ K ∈ S, Nonempty (K ⟶ G) ∧ Sheaf.IsLocallySurjective (terminal.from K)) ∧
          ∀ K ∈ S, Sheaf.IsQuasiCompact (K ⨯ K)) :
    Function.Bijective (colimit.post F (Sheaf.Γ J (Type max u v))) := by
  obtain ⟨S, hSa, hSb⟩ := hS
  have hTop := isQuasiCompact_terminal_of_covering_set hSa hSb
  refine ⟨injective_post_Γ_of_isQuasiCompact F hTop, surjective_post_Γ_of_exists F fun s ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ := exists_forall_mem_preimageRange F hTop s
  obtain ⟨K, hKS, ⟨u₀⟩, hKsurj⟩ := hSa _ (isLocallySurjective_terminal_from_fibSheaf F s i₀ hi₀)
  obtain ⟨u, hu⟩ : ∃ u : K ⟶ F.obj i₀, u ≫ colimit.ι F i₀ = terminal.from K ≫ s :=
    ⟨u₀ ≫ fibι F s i₀, by
      rw [Category.assoc, fibι_comp_ι, ← Category.assoc,
        terminal.hom_ext (u₀ ≫ terminal.from (fibSheaf F s i₀)) (terminal.from K)]⟩
  have hab : (Limits.prod.fst ≫ u) ≫ colimit.ι F i₀ = (Limits.prod.snd ≫ u) ≫ colimit.ι F i₀ := by
    have h1 :
      (Limits.prod.fst : K ⨯ K ⟶ K) ≫ terminal.from K =
        (Limits.prod.snd : K ⨯ K ⟶ K) ≫ terminal.from K :=
      terminal.hom_ext _ _
    rw [Category.assoc, Category.assoc, hu, ← Category.assoc, ← Category.assoc, h1]
  obtain ⟨k, w, hw⟩ :=
    exists_transition_comp_eq F (hSb K hKS) i₀ (Limits.prod.fst ≫ u) (Limits.prod.snd ≫ u) hab
  obtain ⟨σ, hσ⟩ :=
    exists_hom_terminal_of_prod_fst_comp_eq hKsurj (u := u ≫ F.map w)
      (by rwa [← Category.assoc, ← Category.assoc])
  have := hKsurj
  refine ⟨k, σ, (cancel_epi (terminal.from K)).1 ?_⟩
  rw [← Category.assoc, hσ, Category.assoc, colimit.w F w, hu]

end Main

end DCAG.Sites.ColimitGlobalSections

namespace CategoryTheory.Sheaf

open DCAG.Sites.ColimitGlobalSections in
/-- Let `F` be a filtered diagram of sheaves of sets on a site. The map from the colimit of the
global sections of the `F i` to the global sections of `colimit F` is (1) injective if the
transition maps are monomorphisms, (2) injective if the topos is quasi-compact, (3) bijective if the
topos is quasi-compact and the transition maps are monomorphisms, and (4) bijective if there is a
set `S` of sheaves such that every `G` with `G ⟶ *` surjective receives a morphism from some `K` in
`S` with `K ⟶ *` surjective, and `K ⨯ K` is quasi-compact for every `K` in `S`. -/
@[stacks 0GMR "Global sections of a filtered colimit of sheaves of sets.",
  sga "4 VI 1.23" "(i) qc⇒inj, X terminal"]
theorem injective_and_bijective_colimit_post_globalSections {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) {I : Type w₁} [Category.{w₂} I] [IsFiltered I]
    [HasColimitsOfShape I (Type max u v)] (F : I ⥤ Sheaf J (Type max u v)) :
    ((∀ (i j : I) (f : i ⟶ j), Mono (F.map f)) →
        Function.Injective (colimit.post F (Γ J (Type max u v)))) ∧
      (J.IsQuasiCompactTopos → Function.Injective (colimit.post F (Γ J (Type max u v)))) ∧
      (J.IsQuasiCompactTopos →
        (∀ (i j : I) (f : i ⟶ j), Mono (F.map f)) →
        Function.Bijective (colimit.post F (Γ J (Type max u v)))) ∧
      ((∃ S : Set (Sheaf J (Type max u v)),
          (∀ G : Sheaf J (Type max u v),
              IsLocallySurjective (terminal.from G) →
                ∃ K ∈ S, Nonempty (K ⟶ G) ∧ IsLocallySurjective (terminal.from K)) ∧
            ∀ K ∈ S, IsQuasiCompact (K ⨯ K)) →
        Function.Bijective (colimit.post F (Γ J (Type max u v)))) :=
  ⟨injective_post_Γ_of_mono F, injective_post_Γ_of_isQuasiCompact F, fun hQC hmono ↦
    ⟨injective_post_Γ_of_isQuasiCompact F hQC,
      surjective_post_Γ_of_exists F (exists_factor_of_isQuasiCompactTopos_of_mono F hQC hmono)⟩,
    bijective_post_Γ_of_covering_set F⟩

end CategoryTheory.Sheaf
