/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Limits/GermPullbackComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SheavesOnSpaces.Functors.Pullback.SheafStalk
public import Preliminaries.SheavesOnSpaces.Limits.GermPullback

/-!
# The inverse image of a sheaf of sets as a sheaf of germs

Let `g : Z ⟶ Y` be a continuous map and `F` a sheaf of sets on `Y`.

## Main definitions

* `DCAG.GermPullbackComparison.pullbackToGerm`: the morphism from `g⁻¹F` to the sheaf of families
  of germs of `F` along `g` that are locally given by sections.

## Main results

* `DCAG.GermPullbackComparison.pullbackToGerm_isIso`: it is an isomorphism.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace TopCat Opposite

universe u

noncomputable section

namespace DCAG.GermPullbackComparison

/-- The morphism that sends a section of `F` to the family of its germs. -/
noncomputable def germPullbackUnit {Y Z : TopCat.{u}} (g : Z ⟶ Y)
    (F : Y.Sheaf (Type u)) :
    F.obj ⟶ (TopCat.Presheaf.pushforward (Type u) g).obj
      (GermPullback.sheaf (ConcreteCategory.hom g) F.obj).obj where
  app V := ↾fun s ↦ GermPullback.ofSection (fun z ↦ z.2) s
  naturality := by
    intro V W f
    ext s
    refine GermPullback.ext fun z ↦ ?_
    change (⟨(ConcreteCategory.hom g) z.1,
      F.presheaf.germ (unop W) ((ConcreteCategory.hom g) z.1) z.2 (F.obj.map f s)⟩ :
        GermPullback.Germs F.presheaf) =
      ⟨(ConcreteCategory.hom g) z.1,
        F.presheaf.germ (unop V) ((ConcreteCategory.hom g) z.1) (f.unop.le z.2) s⟩
    exact congrArg (fun ξ ↦ (⟨(ConcreteCategory.hom g) z.1, ξ⟩ :
      GermPullback.Germs F.presheaf)) (F.presheaf.germ_res_apply' f _ z.2 s)

/-- The morphism from `g⁻¹F` to the sheaf of germs of `F` along `g`. -/
@[no_expose] noncomputable def pullbackToGerm {Y Z : TopCat.{u}} (g : Z ⟶ Y)
    (F : Y.Sheaf (Type u)) :
    (TopCat.Sheaf.pullback (Type u) g).obj F ⟶
      GermPullback.sheaf (ConcreteCategory.hom g) F.presheaf := by
  let G := GermPullback.sheaf (ConcreteCategory.hom g) F.presheaf
  exact ((TopCat.Sheaf.pullbackPushforwardAdjunction (Type u) g).homEquiv F G).symm
    ⟨germPullbackUnit g F⟩

/-- The morphism `pullbackToGerm` sends the image of a section `s` of `F` to the family of the germs
of `s`. -/
lemma pullbackToGerm_unit {Y Z : TopCat.{u}} (g : Z ⟶ Y)
    (F : Y.Sheaf (Type u)) (V : Opens Y) (s : F.obj.obj (op V)) :
    (pullbackToGerm g F).hom.app (op ((Opens.map g).obj V))
      (((TopCat.Sheaf.pullbackPushforwardAdjunction (Type u) g).unit.app F).hom.app
        (op V) s) =
      GermPullback.ofSection (g := ConcreteCategory.hom g) (fun z ↦ z.2) s := by
  let G := GermPullback.sheaf (ConcreteCategory.hom g) F.presheaf
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction (Type u) g
  have h : adj.homEquiv F G (pullbackToGerm g F) =
      (⟨germPullbackUnit g F⟩ : F ⟶ (TopCat.Sheaf.pushforward (Type u) g).obj G) :=
    (adj.homEquiv F G).apply_symm_apply _
  rw [adj.homEquiv_unit] at h
  exact congrArg (fun m : F ⟶ (TopCat.Sheaf.pushforward (Type u) g).obj G ↦
    m.hom.app (op V) s) h

/-- The value at `z` of a section of the sheaf of germs of `F` along `g` lies in the stalk of `F` at
`g(z)`. -/
lemma germPullback_first {Y Z : TopCat.{u}} (g : Z → Y)
    (F : Y.Presheaf (Type u)) {W : Opens Z}
    (σ : (GermPullback.sheaf g F).presheaf.obj (op W)) (z : W) :
    (σ.1 z).1 = g z.1 := by
  obtain ⟨W₀, hz₀, i, V, hV, s, hs⟩ := GermPullback.exists_repr σ z.2
  exact congrArg Sigma.fst (hs ⟨z.1, hz₀⟩)

/-- The value at `z` of a section of the sheaf of germs of `F` along `g`, as an element of
`F_{g(z)}`. -/
noncomputable def germPullbackEval {Y Z : TopCat.{u}} (g : Z → Y)
    (F : Y.Presheaf (Type u)) {W : Opens Z}
    (σ : (GermPullback.sheaf g F).presheaf.obj (op W)) (z : W) :
    F.stalk (g z.1) :=
  (germPullback_first g F σ z) ▸ (σ.1 z).2

/-- The value at `z` of the family of germs of `s` is the germ of `s` at `g(z)`. -/
lemma germPullbackEval_ofSection {Y Z : TopCat.{u}} (g : Z → Y)
    (F : Y.Presheaf (Type u)) {W : Opens Z} {V : Opens Y}
    (hV : ∀ z : W, g z.1 ∈ V) (s : F.obj (op V)) (z : W) :
    germPullbackEval g F (GermPullback.ofSection hV s) z =
      F.germOfSize V (g z.1) (hV z) s := rfl

/-- The value at a point does not change under restriction. -/
lemma germPullbackEval_restrict {Y Z : TopCat.{u}} (g : Z → Y)
    (F : Y.Presheaf (Type u)) {W W' : Opens Z} (i : W' ⟶ W)
    (σ : (GermPullback.sheaf g F).presheaf.obj (op W)) (z : W') :
    germPullbackEval g F ((GermPullback.sheaf g F).presheaf.map i.op σ) z =
      germPullbackEval g F σ (i z) := by
  simp [germPullbackEval, GermPullback.val_map_apply]

/-- The map from the stalk at `z` of the sheaf of germs of `F` along `g` to `F_{g(z)}`. -/
noncomputable def germPullbackStalkEval {Y Z : TopCat.{u}} (g : Z → Y)
    (F : Y.Presheaf (Type u)) (z : Z) :
    (GermPullback.sheaf g F).presheaf.stalk z ⟶ F.stalk (g z) :=
  colimit.desc ((OpenNhds.inclusion z).op ⋙ (GermPullback.sheaf g F).presheaf)
    { pt := F.stalk (g z)
      ι :=
        { app := fun U ↦ ↾fun σ ↦ germPullbackEval g F σ
            ⟨z, (unop U).2⟩
          naturality := by
            intro U V f
            ext σ
            exact germPullbackEval_restrict g F f.unop σ
              ⟨z, (unop V).2⟩ } }

/-- The map on stalks sends the germ of a section to its value. -/
lemma germPullbackStalkEval_germ {Y Z : TopCat.{u}} (g : Z → Y)
    (F : Y.Presheaf (Type u)) {W : Opens Z} (z : Z) (hz : z ∈ W)
    (σ : (GermPullback.sheaf g F).presheaf.obj (op W)) :
    germPullbackStalkEval g F z
      ((GermPullback.sheaf g F).presheaf.germ W z hz σ) =
      germPullbackEval g F σ ⟨z, hz⟩ := by
  dsimp [germPullbackStalkEval, TopCat.Presheaf.germ]
  exact colimit.ι_desc_apply _ _ _

/-- The map from the stalk at `z` of the sheaf of germs of `F` along `g` to `F_{g(z)}` is
surjective. -/
lemma germPullbackStalkEval_surjective {Y Z : TopCat.{u}} (g : Z → Y)
    (hg : Continuous g) (F : Y.Presheaf (Type u)) (z : Z) :
    Function.Surjective (germPullbackStalkEval g F z) := by
  intro ξ
  obtain ⟨V, hzV, s, hs⟩ := F.exists_germ_eq ξ
  let W : Opens Z := ⟨g ⁻¹' (V : Set Y), V.isOpen.preimage hg⟩
  have hzW : z ∈ W := hzV
  let σ := GermPullback.ofSection (g := g) (𝒢 := F)
    (W := W) (V := V) (fun w : W ↦ w.2) s
  refine ⟨(GermPullback.sheaf g F).presheaf.germ W z hzW σ, ?_⟩
  rw [germPullbackStalkEval_germ, germPullbackEval_ofSection]
  exact hs

/-- Two sections of the sheaf of germs of `F` along `g` that have the same value in `F_{g(z)}` are
equal at `z`. -/
lemma germPullback_value_eq_of_eval_eq {Y Z : TopCat.{u}} (g : Z → Y)
    (F : Y.Presheaf (Type u)) {W W' : Opens Z}
    (σ : (GermPullback.sheaf g F).presheaf.obj (op W))
    (τ : (GermPullback.sheaf g F).presheaf.obj (op W'))
    (z : Z) (hz : z ∈ W) (hz' : z ∈ W')
    (he : germPullbackEval g F σ ⟨z, hz⟩ =
      germPullbackEval g F τ ⟨z, hz'⟩) :
    σ.1 ⟨z, hz⟩ = τ.1 ⟨z, hz'⟩ := by
  let hσ := germPullback_first g F σ ⟨z, hz⟩
  let hτ := germPullback_first g F τ ⟨z, hz'⟩
  refine Sigma.ext (hσ.trans hτ.symm) ?_
  exact (eqRec_heq hσ _).symm.trans ((heq_of_eq he).trans (eqRec_heq hτ _))

/-- The map from the stalk at `z` of the sheaf of germs of `F` along `g` to `F_{g(z)}` is injective.
-/
lemma germPullbackStalkEval_injective {Y Z : TopCat.{u}} (g : Z → Y)
    (hg : Continuous g) (F : Y.Presheaf (Type u)) (z : Z) :
    Function.Injective (germPullbackStalkEval g F z) := by
  let G := GermPullback.sheaf g F
  intro a b h
  obtain ⟨U, hzU, σ, rfl⟩ := G.presheaf.exists_germ_eq a
  obtain ⟨V, hzV, τ, rfl⟩ := G.presheaf.exists_germ_eq b
  rw [germPullbackStalkEval_germ, germPullbackStalkEval_germ] at h
  have he := germPullback_value_eq_of_eval_eq g F σ τ z hzU hzV h
  obtain ⟨W, hzW, iU, iV, hw⟩ :=
    GermPullback.eventually_eq_of_apply_eq hg σ.2 τ.2 hzU hzV he
  have hrestr : G.presheaf.map iU.op σ = G.presheaf.map iV.op τ := GermPullback.ext hw
  exact (G.presheaf.germ_res_apply iU z hzW σ).symm.trans
    ((congrArg (G.presheaf.germ W z hzW) hrestr).trans (G.presheaf.germ_res_apply iV z hzW τ))

/-- The map from the stalk at `z` of the sheaf of germs of `F` along `g` to `F_{g(z)}` is bijective.
-/
lemma germPullbackStalkEval_bijective {Y Z : TopCat.{u}} (g : Z → Y)
    (hg : Continuous g) (F : Y.Presheaf (Type u)) (z : Z) :
    Function.Bijective (germPullbackStalkEval g F z) :=
  ⟨germPullbackStalkEval_injective g hg F z,
    germPullbackStalkEval_surjective g hg F z⟩

/-- The composition `(g⁻¹F)_z ⟶ F_{g(z)}` through the sheaf of germs of `F` along `g` sends the germ
of the image of `s` to the germ of `s`. -/
lemma pullbackToGerm_stalkEval_unit {Y Z : TopCat.{u}} (g : Z ⟶ Y)
    (F : Y.Sheaf (Type u)) (z : Z) (V : Opens Y) (hz : g z ∈ V)
    (s : F.obj.obj (op V)) :
    germPullbackStalkEval (ConcreteCategory.hom g) F.presheaf z
      ((TopCat.Presheaf.stalkFunctor (Type u) z).map (pullbackToGerm g F).hom
        (((TopCat.Sheaf.pullback (Type u) g).obj F).presheaf.germ
          ((Opens.map g).obj V) z hz
          (((TopCat.Sheaf.pullbackPushforwardAdjunction (Type u) g).unit.app F).hom.app
            (op V) s))) = F.presheaf.germ V (g z) hz s := by
  let t := ((TopCat.Sheaf.pullbackPushforwardAdjunction (Type u) g).unit.app F).hom.app
    (op V) s
  have hmap := TopCat.Presheaf.stalkFunctor_map_germ_apply
    ((Opens.map g).obj V) z hz (pullbackToGerm g F).hom t
  calc
    _ = germPullbackStalkEval (ConcreteCategory.hom g) F.presheaf z
          (((GermPullback.sheaf (ConcreteCategory.hom g) F.presheaf).presheaf.germ
            ((Opens.map g).obj V) z hz)
            ((pullbackToGerm g F).hom.app (op ((Opens.map g).obj V)) t)) :=
      congrArg (germPullbackStalkEval (ConcreteCategory.hom g) F.presheaf z) hmap
    _ = F.presheaf.germ V (g z) hz s := by
      rw [show (pullbackToGerm g F).hom.app (op ((Opens.map g).obj V)) t =
        GermPullback.ofSection (g := ConcreteCategory.hom g) (fun w ↦ w.2) s from
        pullbackToGerm_unit g F V s]
      have hzW : z ∈ (Opens.map g).obj V := hz
      exact (germPullbackStalkEval_germ (ConcreteCategory.hom g) F.presheaf
        z hzW (GermPullback.ofSection (g := ConcreteCategory.hom g)
          (fun w : (Opens.map g).obj V ↦ w.2) s)).trans
        (germPullbackEval_ofSection (ConcreteCategory.hom g) F.presheaf
          (fun w : (Opens.map g).obj V ↦ w.2) s ⟨z, hzW⟩)

/-- The composition `(g⁻¹F)_z ⟶ F_{g(z)}` through the sheaf of germs of `F` along `g` is the
isomorphism `stalkPullbackSheafIso`. -/
lemma pullbackToGerm_stalkEval {Y Z : TopCat.{u}} (g : Z ⟶ Y)
    (F : Y.Sheaf (Type u)) (z : Z)
    (a : ((TopCat.Sheaf.pullback (Type u) g).obj F).presheaf.stalk z) :
    germPullbackStalkEval (ConcreteCategory.hom g) F.presheaf z
      ((TopCat.Presheaf.stalkFunctor (Type u) z).map (pullbackToGerm g F).hom a) =
      (stalkPullbackSheafIso g F z).hom a := by
  let e := stalkPullbackSheafIso g F z
  obtain ⟨V, hz, s, hs⟩ := F.presheaf.exists_germ_eq (e.hom a)
  have ha : e.inv (F.presheaf.germ V (g z) hz s) = a := by
    rw [hs, Iso.hom_inv_id_apply]
  calc
    _ = germPullbackStalkEval (ConcreteCategory.hom g) F.presheaf z
        ((TopCat.Presheaf.stalkFunctor (Type u) z).map (pullbackToGerm g F).hom
          (e.inv (F.presheaf.germ V (g z) hz s))) :=
      congrArg _ (congrArg _ ha.symm)
    _ = germPullbackStalkEval (ConcreteCategory.hom g) F.presheaf z
        ((TopCat.Presheaf.stalkFunctor (Type u) z).map (pullbackToGerm g F).hom
          (((TopCat.Sheaf.pullback (Type u) g).obj F).presheaf.germ
            ((Opens.map g).obj V) z hz
            (((TopCat.Sheaf.pullbackPushforwardAdjunction (Type u) g).unit.app F).hom.app
              (op V) s))) :=
      congrArg _ (congrArg _ (stalkPullbackSheafIso_inv_germ g F z V hz s))
    _ = F.presheaf.germ V (g z) hz s := pullbackToGerm_stalkEval_unit g F z V hz s
    _ = (stalkPullbackSheafIso g F z).hom a := hs

/-- The inverse image `g⁻¹F` is isomorphic to the sheaf of germs of `F` along `g`. -/
theorem pullbackToGerm_isIso {Y Z : TopCat.{u}} (g : Z ⟶ Y)
    (F : Y.Sheaf (Type u)) : IsIso (pullbackToGerm g F) := by
  let : ∀ z : Z, IsIso ((TopCat.Presheaf.stalkFunctor (Type u) z).map
      (pullbackToGerm g F).hom) := by
    intro z
    apply (bijective_iff_isIso_ofHom _).mp
    have h := germPullbackStalkEval_bijective (ConcreteCategory.hom g)
      g.hom.continuous F.presheaf z
    have h₀ : Function.Bijective (stalkPullbackSheafIso g F z).hom :=
      (stalkPullbackSheafIso g F z).toEquiv.bijective
    apply (Function.Bijective.of_comp_iff' h _).mp
    change Function.Bijective
      (fun a : ((TopCat.Sheaf.pullback (Type u) g).obj F).presheaf.stalk z ↦
        germPullbackStalkEval (ConcreteCategory.hom g) F.presheaf z
          ((TopCat.Presheaf.stalkFunctor (Type u) z).map (pullbackToGerm g F).hom a))
    convert h₀ using 1
    funext a
    exact pullbackToGerm_stalkEval g F z a
  exact TopCat.Presheaf.isIso_of_stalkFunctor_map_iso _

end DCAG.GermPullbackComparison

end
