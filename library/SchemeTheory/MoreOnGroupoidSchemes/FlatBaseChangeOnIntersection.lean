/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/Slicing/FlatBaseChangeOnIntersection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings,
proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Preliminaries.Categories.Limits.ColimitOfPushouts
public import SchemeTheory.MoreOnGroupoidSchemes.FunctionsOnIntersection
public import SchemeTheory.MorphismsOfSchemes.Descent.QuasiAffineFlatBaseChange

/-!
# Flat base change for functions on an intersection of quasi-compact opens

For a subset `E` of a scheme `X`, `Γ(E, 𝒪_X)` is the ring of global sections of the inverse image of
`𝒪_X` on `E`.

## Main definitions

* `AlgebraicGeometry.Scheme.topToSubset`: the restriction `Γ(X, 𝒪_X) ⟶ Γ(E, 𝒪_X)`.

## Main results

* `AlgebraicGeometry.isPushout_sectionsRingOnSubset_of_flat`: for `X = Y ×_{Spec A} Spec R` with `A
  ⟶ R` flat and `Y` quasi-separated, and `E` an intersection of quasi-compact opens of `Y`,
  `Γ(p⁻¹(E), 𝒪_X) = Γ(E, 𝒪_Y) ⊗_A R`.

## References

* [Stacks Project, Tag 02KH](https://stacks.math.columbia.edu/tag/02KH)
* [Stacks Project, Tag 0APJ](https://stacks.math.columbia.edu/tag/0APJ)
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- Restriction of global functions to a subset. -/
def Scheme.topToSubset (X : Scheme.{u}) (E : Set X) : Γ(X, ⊤) ⟶ X.sectionsRingOnSubset E :=
  (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u}
        (DCAG.subsetInclusion (TopCat.of X) E)).unit.app X.toSheafedSpace.sheaf).hom.app
      (op ⊤)) ≫
    ((TopCat.Sheaf.pullback CommRingCat.{u} (DCAG.subsetInclusion (TopCat.of X) E)).obj
      X.toSheafedSpace.sheaf).obj.map
        (homOfLE (by intro x _; trivial : (⊤ : TopologicalSpace.Opens E) ≤
          (TopologicalSpace.Opens.map (DCAG.subsetInclusion (TopCat.of X) E)).obj ⊤)).op

/-- Restriction of global functions to an open and then to a subset is `topToSubset`. -/
lemma Scheme.presheaf_map_stageToSubset (X : Scheme.{u}) {I : Type u} (U : I → X.Opens)
    (E : Set X) (hE : ∀ i, E ⊆ U i) (i : intersectionIndex U) (h : U i.val ≤ (⊤ : X.Opens)) :
    X.presheaf.map (homOfLE h).op ≫ X.stageToSubset U E hE i = X.topToSubset E := by
  let incl := DCAG.subsetInclusion (TopCat.of X) E
  let P := ((TopCat.Sheaf.pullback CommRingCat.{u} incl).obj X.toSheafedSpace.sheaf).obj
  let η := ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} incl).unit.app
    X.toSheafedSpace.sheaf).hom
  let Om := TopologicalSpace.Opens.map incl
  let a : (op (⊤ : X.Opens) : (TopologicalSpace.Opens X)ᵒᵖ) ⟶ op (U i.val) := (homOfLE h).op
  let a' : (op (Om.obj ⊤) : (TopologicalSpace.Opens E)ᵒᵖ) ⟶ op (Om.obj (U i.val)) :=
    (Om.map a.unop).op
  let bi : (op (Om.obj (U i.val)) : (TopologicalSpace.Opens E)ᵒᵖ) ⟶ op ⊤ :=
    (homOfLE (by intro x hx; exact hE i.val x.2)).op
  let bt : (op (Om.obj (⊤ : X.Opens)) : (TopologicalSpace.Opens E)ᵒᵖ) ⟶ op ⊤ :=
    (homOfLE (by intro x _; trivial)).op
  change X.toSheafedSpace.sheaf.obj.map a ≫ η.app (op (U i.val)) ≫ P.map bi =
    η.app (op ⊤) ≫ P.map bt
  have step1 : X.toSheafedSpace.sheaf.obj.map a ≫ η.app (op (U i.val)) =
      η.app (op ⊤) ≫ P.map a' := η.naturality a
  have step2 : P.map a' ≫ P.map bi = P.map bt := by
    rw [← P.map_comp, Subsingleton.elim (a' ≫ bi) bt]
  calc X.toSheafedSpace.sheaf.obj.map a ≫ η.app (op (U i.val)) ≫ P.map bi
      = (X.toSheafedSpace.sheaf.obj.map a ≫ η.app (op (U i.val))) ≫ P.map bi :=
        (Category.assoc _ _ _).symm
    _ = (η.app (op ⊤) ≫ P.map a') ≫ P.map bi := congrArg (· ≫ P.map bi) step1
    _ = η.app (op ⊤) ≫ P.map a' ≫ P.map bi := Category.assoc _ _ _
    _ = η.app (op ⊤) ≫ P.map bt := congrArg (η.app (op ⊤) ≫ ·) step2

/-- Pullback of global functions along `f`, then restriction to an open and to a subset, is pullback
and `topToSubset`. -/
lemma Scheme.appTop_presheaf_map_stageToSubset {X Z : Scheme.{u}} (f : X ⟶ Z) {I : Type u}
    (U : I → X.Opens) (E : Set X) (hE : ∀ i, E ⊆ U i) (i : intersectionIndex U)
    (h : U i.val ≤ (⊤ : X.Opens)) :
    (f.appTop ≫ X.presheaf.map (homOfLE h).op) ≫ X.stageToSubset U E hE i =
      f.appTop ≫ X.topToSubset E :=
  (Category.assoc _ _ _).trans
    (congrArg (f.appTop ≫ ·) (X.presheaf_map_stageToSubset U E hE i h))

/-- The restriction `V ⟶ U` of `f` is `f.appLE U V` on global functions. -/
lemma resLE_appTop_topIso {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) (V : X.Opens)
    (e : V ≤ f ⁻¹ᵁ U) :
    (f.resLE U V e).appTop ≫ V.topIso.hom = U.topIso.hom ≫ f.appLE U V e :=
  (arrowResLEAppIso f U V e).hom.w.symm

/-- Let `X = Y ×_S T` with `S` and `T` affine, `T ⟶ S` flat and `Y` quasi-separated, and `U ⊆ Y` a
quasi-compact open. Then `Γ(p⁻¹(U), 𝒪_X) = Γ(U, 𝒪_Y) ⊗_{Γ(S, 𝒪_S)} Γ(T, 𝒪_T)`. -/
theorem isPushout_appLE_of_flat {S T Y X : Scheme.{u}} [IsAffine S] [IsAffine T]
    {πY : Y ⟶ S} {g : T ⟶ S} {p : X ⟶ Y} {k : X ⟶ T} (H : IsPullback p k πY g) [Flat g]
    [QuasiSeparatedSpace Y] (U : Y.Opens) (hU : IsCompact (U : Set Y)) :
    IsPushout (πY.appTop ≫ Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op) g.appTop
      (p.appLE U (p ⁻¹ᵁ U) le_rfl)
      (k.appTop ≫ X.presheaf.map (homOfLE (le_top : p ⁻¹ᵁ U ≤ ⊤)).op) := by
  have eT : (⊤ : T.Opens) ≤ g ⁻¹ᵁ (⊤ : S.Opens) := le_of_eq (g.preimage_top).symm
  have eU : U ≤ πY ⁻¹ᵁ (⊤ : S.Opens) := le_top.trans (le_of_eq (πY.preimage_top).symm)
  have eV : p ⁻¹ᵁ U ≤ k ⁻¹ᵁ (⊤ : T.Opens) := le_top.trans (le_of_eq (k.preimage_top).symm)
  have hUY : p ⁻¹ᵁ U = p ⁻¹ᵁ U ⊓ k ⁻¹ᵁ (⊤ : T.Opens) := by
    simp only [Scheme.Hom.preimage_top, inf_top_eq]
  have HR := Scheme.Hom.isPullback_resLE H (US := (⊤ : S.Opens)) (UT := (⊤ : T.Opens))
    (UX := U) eT eU hUY
  have : IsAffine (⊤ : S.Opens).toScheme := isAffineOpen_top S
  have : IsAffine (⊤ : T.Opens).toScheme := isAffineOpen_top T
  have : Flat (g.resLE (⊤ : S.Opens) (⊤ : T.Opens) eT) := inferInstance
  have : CompactSpace U.toScheme := isCompact_iff_compactSpace.mp hU
  have : QuasiSeparatedSpace U.toScheme := QuasiSeparatedSpace.of_isOpenEmbedding U.isOpenEmbedding
  refine (isPushout_appTop_of_flat HR).of_iso (⊤ : S.Opens).topIso U.topIso
    (⊤ : T.Opens).topIso (p ⁻¹ᵁ U).topIso (resLE_appTop_topIso πY ⊤ U eU) ?_
    (resLE_appTop_topIso p U (p ⁻¹ᵁ U) _) (resLE_appTop_topIso k ⊤ (p ⁻¹ᵁ U) eV)
  exact (resLE_appTop_topIso g ⊤ ⊤ eT).trans
    (congrArg ((⊤ : S.Opens).topIso.hom ≫ ·) (DCAG.AffineAlgebraEquivalence.appLE_top_top g eT))

/-- The functor `i ↦ i` from the indices of a family of opens to those of the family of inverse
images. -/
def preimageIntersectionIndex {X Y : Scheme.{u}} (p : X ⟶ Y) {I : Type u} (V : I → Y.Opens) :
    intersectionIndex V ⥤ intersectionIndex (fun i ↦ p ⁻¹ᵁ V i) where
  obj i := ⟨i.val⟩
  map {i j} f := homOfLE (show p ⁻¹ᵁ V j.val ≤ p ⁻¹ᵁ V i.val from p.preimage_mono f.le)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- For a nonempty directed family, `preimageIntersectionIndex` is final. -/
lemma final_preimageIntersectionIndex {X Y : Scheme.{u}} (p : X ⟶ Y) {I : Type u} [Nonempty I]
    (V : I → Y.Opens) (hdir : ∀ i j, ∃ l, (V l : Set Y) ⊆ V i ∩ V j) :
    (preimageIntersectionIndex p V).Final := by
  have : IsFiltered (intersectionIndex V) := filtered_intersectionIndex V hdir
  exact Functor.final_of_exists_of_isFiltered _ (fun d ↦ ⟨⟨d.val⟩, ⟨𝟙 _⟩⟩)
    fun {_ c} _ _ ↦ ⟨c, 𝟙 c, Subsingleton.elim _ _⟩

/-- Let `X = Y ×_{Spec A} Spec R` with `A ⟶ R` flat and `Y` quasi-separated, and `E` the
intersection of a nonempty directed family of quasi-compact opens of `Y`. Then `Γ(p⁻¹(E), 𝒪_X) =
Γ(E, 𝒪_Y) ⊗_A R`. -/
theorem isPushout_sectionsRingOnSubset_of_flat_of_directed {A R : CommRingCat.{u}}
    {Y X : Scheme.{u}} {πY : Y ⟶ Spec A} {g : Spec R ⟶ Spec A} {p : X ⟶ Y} {k : X ⟶ Spec R}
    (H : IsPullback p k πY g) [Flat g] [QuasiSeparatedSpace Y] {I : Type u} [Nonempty I]
    (V : I → Y.Opens) (hV : ∀ i, IsCompact (V i : Set Y))
    (hdir : ∀ i j, ∃ l, (V l : Set Y) ⊆ V i ∩ V j)
    (E : Set Y) (hE : E = ⋂ i, (V i : Set Y)) :
    ∃ w : Y.sectionsRingOnSubset E ⟶ X.sectionsRingOnSubset (p.base ⁻¹' E),
      IsPushout (πY.appTop ≫ Y.topToSubset E) g.appTop w
          (k.appTop ≫ X.topToSubset (p.base ⁻¹' E)) ∧
        ∀ i : I,
          Y.stageToSubset V E (fun j ↦ hE ▸ Set.iInter_subset _ j) ⟨i⟩ ≫ w =
            p.appLE (V i) (p ⁻¹ᵁ V i) le_rfl ≫
              X.stageToSubset (fun j ↦ p ⁻¹ᵁ V j) (p.base ⁻¹' E)
                (fun j ↦ hE ▸ Set.preimage_mono (Set.iInter_subset _ j)) ⟨i⟩ := by
  have hEY (j : I) : E ⊆ V j := hE ▸ Set.iInter_subset _ j
  have hEX (j : I) : p.base ⁻¹' E ⊆ (p ⁻¹ᵁ V j : X.Opens) := Set.preimage_mono (hEY j)
  have : IsAffineHom p := MorphismProperty.of_isPullback H.flip inferInstance
  have : QuasiSeparatedSpace X := (quasiSeparated_iff_quasiSeparatedSpace p).mp inferInstance
  obtain ⟨hcY⟩ := Y.nonempty_isColimit_sectionsRingCocone V hV hdir E hE hEY
  obtain ⟨hcX⟩ := X.nonempty_isColimit_sectionsRingCocone (fun i ↦ p ⁻¹ᵁ V i)
    (fun i ↦ QuasiCompact.isCompact_preimage (f := p) _ (V i).isOpen (hV i))
    (fun i j ↦ (hdir i j).imp fun _ hl _ hx ↦ hl hx) (p.base ⁻¹' E)
    (by rw [hE, Set.preimage_iInter]; rfl) hEX
  let F := preimageIntersectionIndex p V
  have : F.Final := final_preimageIntersectionIndex p V hdir
  let DX := F ⋙ Scheme.sectionsRingDiagram X (fun i ↦ p ⁻¹ᵁ V i)
  let cX := (X.sectionsRingCocone (fun i ↦ p ⁻¹ᵁ V i) (p.base ⁻¹' E) hEX).whisker F
  let τ (j : intersectionIndex V) : (Scheme.sectionsRingDiagram Y V).obj j ⟶ DX.obj j :=
    p.appLE (V j.val) (p ⁻¹ᵁ V j.val) le_rfl
  have hτ {i j : intersectionIndex V} (f : i ⟶ j) :
      τ i ≫ DX.map f = (Scheme.sectionsRingDiagram Y V).map f ≫ τ j :=
    (Scheme.Hom.appLE_map p _ _).trans (Scheme.Hom.map_appLE p _ _).symm
  let c : Cocone (Scheme.sectionsRingDiagram Y V) := ⟨_, ⟨fun j ↦ τ j ≫ cX.ι.app j, fun i j f ↦ by
    rw [← Category.assoc, ← hτ, Category.assoc, cX.w]
    exact (Category.comp_id _).symm⟩⟩
  refine ⟨hcY.desc c, ?_, fun i ↦ hcY.fac c ⟨i⟩⟩
  exact .of_colimit_of_isPushout g.appTop _ _ τ
    (fun _ ↦ Scheme.Hom.appLE_map k _ _) hτ (fun j ↦ isPushout_appLE_of_flat H (V j.val) (hV _))
    hcY ((Functor.Final.isColimitWhiskerEquiv F _).symm hcX)
    (fun j ↦ Y.appTop_presheaf_map_stageToSubset πY V E hEY j le_top)
    (fun j ↦ X.appTop_presheaf_map_stageToSubset k _ (p.base ⁻¹' E) hEX ⟨j.val⟩ le_top)
    (hcY.fac c)

/-- Let `X = Y ×_{Spec A} Spec R` with `A ⟶ R` flat and `Y` quasi-separated, and `E` the
intersection of a nonempty family of quasi-compact opens of `Y`. Then `Γ(p⁻¹(E), 𝒪_X) = Γ(E, 𝒪_Y)
⊗_A R`. -/
@[stacks 0APJ]
theorem isPushout_sectionsRingOnSubset_of_flat {A R : CommRingCat.{u}} {Y X : Scheme.{u}}
    {πY : Y ⟶ Spec A} {g : Spec R ⟶ Spec A} {p : X ⟶ Y} {k : X ⟶ Spec R}
    (H : IsPullback p k πY g) [Flat g] [QuasiSeparatedSpace Y] {I : Type u} [Nonempty I]
    (V : I → Y.Opens) (hV : ∀ i, IsCompact (V i : Set Y))
    (E : Set Y) (hE : E = ⋂ i, (V i : Set Y)) :
    ∃ w : Y.sectionsRingOnSubset E ⟶ X.sectionsRingOnSubset (p.base ⁻¹' E),
      IsPushout (πY.appTop ≫ Y.topToSubset E) g.appTop w
          (k.appTop ≫ X.topToSubset (p.base ⁻¹' E)) ∧
        ∀ i : I,
          Y.stageToSubset V E (fun j ↦ hE ▸ Set.iInter_subset _ j) ⟨i⟩ ≫ w =
            p.appLE (V i) (p ⁻¹ᵁ V i) le_rfl ≫
              X.stageToSubset (fun j ↦ p ⁻¹ᵁ V j) (p.base ⁻¹' E)
                (fun j ↦ hE ▸ Set.preimage_mono (Set.iInter_subset _ j)) ⟨i⟩ := by
  classical
  have hEY : ∀ j, E ⊆ (V j : Set Y) := fun j ↦ hE ▸ Set.iInter_subset _ j
  let J : Type u := { U : Y.Opens // IsCompact (U : Set Y) ∧ E ⊆ (U : Set Y) }
  have : Nonempty J := ⟨⟨V (Classical.arbitrary I), hV _, hEY _⟩⟩
  have hJV : ∀ j : J, IsCompact ((j.1 : Y.Opens) : Set Y) := fun j ↦ j.2.1
  have hJdir : ∀ i j : J, ∃ l : J, ((l.1 : Y.Opens) : Set Y) ⊆
      ((i.1 : Y.Opens) : Set Y) ∩ ((j.1 : Y.Opens) : Set Y) := fun i j ↦
    ⟨⟨i.1 ⊓ j.1, i.2.1.inter_of_isOpen j.2.1 i.1.isOpen j.1.isOpen,
      Set.subset_inter i.2.2 j.2.2⟩, le_rfl⟩
  have hJE : E = ⋂ j : J, ((j.1 : Y.Opens) : Set Y) := by
    refine (Set.subset_iInter fun j ↦ j.2.2).antisymm fun x hx ↦ ?_
    rw [hE]
    exact Set.mem_iInter.mpr fun i ↦ Set.mem_iInter.mp hx ⟨V i, hV i, hEY i⟩
  obtain ⟨w, hpush, hstage⟩ :=
    isPushout_sectionsRingOnSubset_of_flat_of_directed H (fun j : J ↦ j.1) hJV hJdir E hJE
  exact ⟨w, hpush, fun i ↦ hstage ⟨V i, hV i, hEY i⟩⟩

end AlgebraicGeometry

end
