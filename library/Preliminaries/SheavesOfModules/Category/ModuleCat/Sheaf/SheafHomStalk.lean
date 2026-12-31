/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SheafHomStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHomLeftExact
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHomSlice

/-!
# Stalks of the sheaf of homomorphisms

## Main definitions

* `DCAG.SheafOfModules.LocalGenerators`: finitely many sections that generate `M` near `x`.
* `DCAG.SheafOfModules.SheafHomStalk.stalkLinearMap`: the linear map `F_x → G_x` of a morphism `F|_U
  ⟶ G|_U`.
* `DCAG.SheafOfModules.SheafHomStalk.sheafHomStalkLinearMap`: the linear map `Hom(F, G)_x → Hom(F_x,
  G_x)`.
* `DCAG.SheafOfModules.SheafHomStalk.SheafHomStalkLinearEquiv`: an isomorphism `Hom(F, G)_x ≅
  Hom(F_x, G_x)` that agrees with the homomorphism on germs.
* `DCAG.SheafOfModules.SheafHomStalk.sheafHomStalkLinearEquivOfFinitePresentation`: if `F` is of
  finite presentation, then `Hom(F, G)_x ≅ Hom(F_x, G_x)`.

## Main results

* `DCAG.SheafOfModules.nonempty_localGenerators`: a module of finite type has finitely many
  generators near every point.
* `DCAG.SheafOfModules.SheafHomStalk.sheafHomStalkLinearMap_germ`: the linear map `Hom(F, G)_x →
  Hom(F_x, G_x)` on germs.
* `DCAG.SheafOfModules.SheafHomStalk.injective_sheafHomStalkLinearMap`: if `F` is of finite type,
  then `Hom(F, G)_x → Hom(F_x, G_x)` is injective.
* `DCAG.SheafOfModules.SheafHomStalk.surjective_sheafHomStalkLinearMap`: if `F` is of finite
  presentation, then `Hom(F, G)_x → Hom(F_x, G_x)` is surjective.

## References

* [Stacks Project, Tag 01CP](https://stacks.math.columbia.edu/tag/01CP)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe v u'

namespace DCAG.SheafOfModules

open _root_.SheafOfModules

variable {X : TopCat.{v}} {R : Sheaf (Opens.grothendieckTopology (X : Type v)) RingCat.{v}}

/-- Finitely many sections that generate `M` near `x`. -/
structure LocalGenerators (M : SheafOfModules.{v} R) (x : X) where
  /-- the neighbourhood on which the generating sections live -/
  nhd : Opens X
  mem_nhd : x ∈ nhd
  /-- index type of the generators -/
  Gen : Type v
  fintypeGen : Fintype Gen
  /-- the generating sections -/
  gens : Gen → ToType (M.val.obj (op nhd))
  /-- the generators generate locally -/
  generates : ∀ ⦃V : Opens X⦄ (f : V ⟶ nhd) (t : ToType (M.val.obj (op V))) (y : X), y ∈ V →
    ∃ (W : Opens X) (g : W ⟶ V), y ∈ W ∧ ∃ c : Gen → ToType (R.obj.obj (op W)),
      res M g t = ∑ k : Gen, c k • res M (g ≫ f) (gens k)

attribute [instance] LocalGenerators.fintypeGen

section GeneratingSections

variable (M : SheafOfModules.{v} R) {U : Opens X} (σ : (M.over U).GeneratingSections)

/-- Generating sections of the restriction of `M` to `U`, as sections of `M` over `U`. -/
noncomputable def genGens (k : σ.I) : ToType (M.val.obj (op U)) :=
  (σ.s k).eval (op (Over.mk (𝟙 U)))

/-- The morphism from the free module of generating sections is that of `genGens`. -/
lemma genGens_π : σ.π = freeToOver M (genGens M σ) :=
  freeHomEquiv_symm_eq_freeToOver M _

/-- The morphism from the free module that `genGens` gives is an epimorphism. -/
lemma epi_freeToOver_genGens : Epi (freeToOver M (genGens M σ)) := by
  rw [← genGens_π]; exact σ.epi

end GeneratingSections

/-- A module of finite type has finitely many generators near every point. -/
theorem nonempty_localGenerators (M : SheafOfModules.{v} R) [M.IsFiniteType] (x : X) :
    Nonempty (LocalGenerators M x) := by
  classical
  obtain ⟨q, hq⟩ := SheafOfModules.IsFiniteType.exists_localGeneratorsData M
  obtain ⟨i₀, hi₀⟩ : ∃ i, x ∈ q.X i := by
    have h : IsOpenCover q.X := (Opens.coversTop_iff (X : Type v) q.X).1 q.coversTop
    have hx : x ∈ (⨆ i, q.X i) := by rw [h.iSup_eq_top]; exact Opens.mem_top x
    simpa using hx
  have := hq.isFiniteType i₀
  have : Fintype (q.generators i₀).I := Fintype.ofFinite _
  have := epi_freeToOver_genGens M (q.generators i₀)
  exact ⟨{ nhd := q.X i₀
           mem_nhd := hi₀
           Gen := (q.generators i₀).I
           fintypeGen := inferInstance
           gens := genGens M (q.generators i₀)
           generates := generates_of_epi M (genGens M (q.generators i₀)) }⟩

end DCAG.SheafOfModules

namespace DCAG.SheafOfModules.SheafHomStalk

variable {X : TopCat.{v}} {Rc : TopCat.Sheaf CommRingCat.{v} X}

/-- A sheaf of modules as a presheaf of modules over the presheaf of commutative rings. -/
noncomputable abbrev commVal (M : SheafOfModules.{v} (structureSheaf Rc)) :
    PresheafOfModules.{v} (Rc.obj ⋙ forget₂ CommRingCat RingCat) := M.val

/-- The stalk `𝒪_{X, x}`. -/
noncomputable abbrev ringStalk (Rc : TopCat.Sheaf CommRingCat.{v} X) (x : X) : CommRingCat.{v} :=
  TopCat.Presheaf.stalk (C := CommRingCat.{v}) Rc.obj x

/-- The stalk `M_x`. -/
noncomputable abbrev modStalk (M : SheafOfModules.{v} (structureSheaf Rc)) (x : X) : Ab.{v} :=
  TopCat.Presheaf.stalk (C := Ab.{v}) (commVal M).presheaf x

/-- The restriction of a section to a smaller open set. -/
noncomputable abbrev resLE (M : SheafOfModules.{v} (structureSheaf Rc)) {W W' : Opens X}
    (h : W' ≤ W) (t : (commVal M).obj (op W)) : (commVal M).obj (op W') :=
  (commVal M).map (homOfLE h).op t

/-- The germ of a section at `x`. -/
noncomputable abbrev germAt (M : SheafOfModules.{v} (structureSheaf Rc)) (W : Opens X) (x : X)
    (hx : x ∈ W) (t : (commVal M).obj (op W)) : modStalk M x :=
  TopCat.Presheaf.germ (C := Ab.{v}) (commVal M).presheaf W x hx t

variable {F G : SheafOfModules.{v} (structureSheaf Rc)}

section Basic

/-- A point of `W` and `U` lies in the intersection. -/
lemma mem_inf {x : X} {W U : Opens X} (hxW : x ∈ W) (hxU : x ∈ U) : x ∈ W ⊓ U := ⟨hxW, hxU⟩

/-- Two restrictions are the restriction to the smaller open set. -/
lemma resLE_resLE (M : SheafOfModules.{v} (structureSheaf Rc)) {W W' W'' : Opens X}
    (h : W' ≤ W) (h' : W'' ≤ W') (t : (commVal M).obj (op W)) :
    resLE M h' (resLE M h t) = resLE M (h'.trans h) t :=
  (PresheafOfModules.map_comp_apply (commVal M) (homOfLE h).op (homOfLE h').op t).symm.trans
    (PresheafOfModules.congr_map_apply (commVal M) (Subsingleton.elim _ _) t)

/-- The germ of a sum is the sum of the germs. -/
lemma germAt_add (M : SheafOfModules.{v} (structureSheaf Rc)) {W : Opens X} {x : X}
    (hx : x ∈ W) (t t' : (commVal M).obj (op W)) :
    germAt M W x hx (t + t') = germAt M W x hx t + germAt M W x hx t' :=
  map_add _ _ _

/-- The germ of zero is zero. -/
lemma germAt_zero (M : SheafOfModules.{v} (structureSheaf Rc)) {W : Opens X} {x : X}
    (hx : x ∈ W) : germAt M W x hx 0 = 0 :=
  map_zero _

/-- The germ of a restriction is that of the section. -/
@[simp]
lemma germAt_resLE (M : SheafOfModules.{v} (structureSheaf Rc)) {W W' : Opens X} {x : X}
    (h : W' ≤ W) (hx : x ∈ W') (t : (commVal M).obj (op W)) :
    germAt M W' x hx (resLE M h t) = germAt M W x (h hx) t :=
  TopCat.Presheaf.germ_res_apply (commVal M).presheaf (homOfLE h) x hx t

/-- The germ of `r • t` is the product of the germs. -/
lemma germAt_smul (M : SheafOfModules.{v} (structureSheaf Rc)) {W : Opens X} {x : X}
    (hx : x ∈ W) (r : Rc.obj.obj (op W)) (t : (commVal M).obj (op W)) :
    germAt M W x hx (r • t) = TopCat.Presheaf.germ Rc.obj W x hx r • germAt M W x hx t :=
  PresheafOfModules.germ_smul (commVal M) x W hx r t

/-- Every element of a stalk is a germ. -/
lemma exists_germ_eq (M : SheafOfModules.{v} (structureSheaf Rc)) {x : X} (m : modStalk M x) :
    ∃ (W : Opens X) (hx : x ∈ W) (t : (commVal M).obj (op W)), germAt M W x hx t = m :=
  TopCat.Presheaf.exists_germ_eq (commVal M).presheaf m

end Basic

section Components

/-- The value over `W ⊆ U` of a morphism `F|_U ⟶ G|_U`. -/
noncomputable def appAt {U W : Opens X} (hWU : W ≤ U) (φ : F.over U ⟶ G.over U)
    (t : (commVal (Rc := Rc) F).obj (op W)) : (commVal (Rc := Rc) G).obj (op W) :=
  φ.val.app (op (Over.mk (homOfLE hWU))) t

/-- The map `appAt` is linear. -/
lemma appAt_smul {U W : Opens X} (hWU : W ≤ U) (φ : F.over U ⟶ G.over U)
    (r : Rc.obj.obj (op W)) (t : (commVal (Rc := Rc) F).obj (op W)) :
    appAt hWU φ (r • t) = r • appAt hWU φ t :=
  (φ.val.app (op (Over.mk (homOfLE hWU)))).hom.map_smul r t

/-- The map `appAt` of a sum of morphisms is the sum of the maps. -/
lemma appAt_add_hom {U W : Opens X} (hWU : W ≤ U) (φ ψ : F.over U ⟶ G.over U)
    (t : (commVal (Rc := Rc) F).obj (op W)) :
    appAt hWU (φ + ψ) t = appAt hWU φ t + appAt hWU ψ t := rfl

/-- The map `appAt` commutes with restriction. -/
lemma appAt_res {U W W' : Opens X} (hWU : W ≤ U) (hW'W : W' ≤ W)
    (φ : F.over U ⟶ G.over U) (t : (commVal (Rc := Rc) F).obj (op W)) :
    appAt (hW'W.trans hWU) φ (resLE F hW'W t) = resLE G hW'W (appAt hWU φ t) :=
  PresheafOfModules.naturality_apply φ.val
    (Y := op (Over.mk (homOfLE (hW'W.trans hWU)) : Over U))
    (X := op (Over.mk (homOfLE hWU) : Over U))
    (op (Over.homMk (homOfLE hW'W))) t

/-- The germ of the value of a morphism does not depend on the open set. -/
lemma germ_appAt {x : X} {U W W' : Opens X} (hWU : W ≤ U) (hW'W : W' ≤ W)
    (hxW' : x ∈ W') (φ : F.over U ⟶ G.over U) (t : (commVal (Rc := Rc) F).obj (op W)) :
    germAt G W' x hxW' (appAt (hW'W.trans hWU) φ (resLE F hW'W t))
      = germAt G W x (hW'W hxW') (appAt hWU φ t) := by
  rw [appAt_res hWU hW'W φ t, germAt_resLE]

/-- The germ of the value of a morphism on a restriction to `W' ∩ U` does not depend on `W'`. -/
lemma germ_appAt_res_inf {x : X} {U W W' : Opens X} (hle : W' ≤ W) (hxW' : x ∈ W')
    (hxU : x ∈ U) (φ : F.over U ⟶ G.over U) (t : (commVal (Rc := Rc) F).obj (op W)) :
    germAt G (W' ⊓ U) x (mem_inf hxW' hxU)
        (appAt (inf_le_right : W' ⊓ U ≤ U) φ (resLE F (inf_le_left : W' ⊓ U ≤ W') (resLE F hle t)))
      = germAt G (W ⊓ U) x (mem_inf (hle hxW') hxU)
          (appAt (inf_le_right : W ⊓ U ≤ U) φ (resLE F (inf_le_left : W ⊓ U ≤ W) t)) := by
  have h1 : W' ⊓ U ≤ W ⊓ U := inf_le_inf_right U hle
  rw [resLE_resLE, ← resLE_resLE F (inf_le_left : W ⊓ U ≤ W) h1 t]
  exact germ_appAt inf_le_right h1 (mem_inf hxW' hxU) φ _

end Components

section StalkMap

/-- The map `F(W) → G_x` that sends `t` to the germ of `φ(t)`. -/
noncomputable def stalkCoconeApp {U : Opens X} (φ : F.over U ⟶ G.over U) {x : X} (hxU : x ∈ U)
    (W : (OpenNhds x)ᵒᵖ) :
    ((OpenNhds.inclusion x).op ⋙ (commVal (Rc := Rc) F).presheaf).obj W ⟶ modStalk G x :=
  (commVal (Rc := Rc) F).presheaf.map (homOfLE (inf_le_left (b := U))).op ≫
    (forget₂ (ModuleCat _) Ab).map (φ.val.app (op (Over.mk (homOfLE (inf_le_right
      (a := W.unop.1) (b := U)))))) ≫
    TopCat.Presheaf.germ (commVal (Rc := Rc) G).presheaf (W.unop.1 ⊓ U) x (mem_inf W.unop.2 hxU)

/-- The maps `stalkCoconeApp`, as a cocone. -/
noncomputable def stalkCocone {U : Opens X} (φ : F.over U ⟶ G.over U) {x : X} (hxU : x ∈ U) :
    Cocone ((OpenNhds.inclusion x).op ⋙ (commVal (Rc := Rc) F).presheaf) where
  pt := modStalk G x
  ι :=
    { app := stalkCoconeApp φ hxU
      naturality := by
        intro W W' f
        ext t
        exact germ_appAt_res_inf f.unop.le W'.unop.2 hxU φ t }

/-- The homomorphism of groups `F_x → G_x` of a morphism `F|_U ⟶ G|_U`. -/
noncomputable def stalkMap {U : Opens X} (φ : F.over U ⟶ G.over U) {x : X} (hxU : x ∈ U) :
    modStalk F x ⟶ modStalk G x :=
  colimit.desc _ (stalkCocone φ hxU)

/-- The homomorphism `stalkMap` on the germ of a section over any neighbourhood. -/
lemma stalkMap_germ_inf {U : Opens X} (φ : F.over U ⟶ G.over U) {x : X} (hxU : x ∈ U)
    (W : Opens X) (hxW : x ∈ W) (t : (commVal (Rc := Rc) F).obj (op W)) :
    stalkMap φ hxU (germAt F W x hxW t) =
      germAt G (W ⊓ U) x (mem_inf hxW hxU)
        (appAt (inf_le_right : W ⊓ U ≤ U) φ (resLE F (inf_le_left : W ⊓ U ≤ W) t)) :=
  ConcreteCategory.congr_hom (colimit.ι_desc (stalkCocone φ hxU) (op (⟨W, hxW⟩ : OpenNhds x))) t

/-- The homomorphism `stalkMap` sends the germ of `t` to that of `φ(t)`. -/
lemma stalkMap_germ {U : Opens X} (φ : F.over U ⟶ G.over U) {x : X} (hxU : x ∈ U)
    {W : Opens X} (hWU : W ≤ U) (hxW : x ∈ W) (t : (commVal (Rc := Rc) F).obj (op W)) :
    stalkMap φ hxU (germAt F W x hxW t) = germAt G W x hxW (appAt hWU φ t) := by
  rw [stalkMap_germ_inf]
  exact germ_appAt hWU (inf_le_left : W ⊓ U ≤ W) (mem_inf hxW hxU) φ t

/-- Two linear maps out of `F_x` are equal if they agree on germs. -/
lemma linearMap_ext {x : X} {ψ₁ ψ₂ : modStalk F x →ₗ[ringStalk Rc x] modStalk G x}
    (h : ∀ (W : Opens X) (hxW : x ∈ W) (t : (commVal (Rc := Rc) F).obj (op W)),
      ψ₁ (germAt F W x hxW t) = ψ₂ (germAt F W x hxW t)) :
    ψ₁ = ψ₂ := by
  refine LinearMap.ext fun m ↦ ?_
  obtain ⟨W, hxW, t, rfl⟩ := exists_germ_eq F m
  exact h W hxW t

/-- The homomorphism `stalkMap` is linear. -/
lemma stalkMap_smul {U : Opens X} (φ : F.over U ⟶ G.over U) {x : X} (hxU : x ∈ U)
    (r : ringStalk Rc x) (m : modStalk F x) :
    stalkMap φ hxU (r • m) = r • stalkMap φ hxU m := by
  obtain ⟨V, hxV, r₀, rfl⟩ := TopCat.Presheaf.exists_germ_eq Rc.obj r
  obtain ⟨W, hxW, t, rfl⟩ := exists_germ_eq F m
  have hZV : V ⊓ W ⊓ U ≤ V := le_trans inf_le_left inf_le_left
  have hZW : V ⊓ W ⊓ U ≤ W := le_trans inf_le_left inf_le_right
  have hZU : V ⊓ W ⊓ U ≤ U := inf_le_right
  have hxZ : x ∈ V ⊓ W ⊓ U := ⟨⟨hxV, hxW⟩, hxU⟩
  rw [← TopCat.Presheaf.germ_res_apply Rc.obj (homOfLE hZV) x hxZ r₀,
    ← germAt_resLE F hZW hxZ t, stalkMap_germ φ hxU hZU hxZ (resLE F hZW t),
    ← germAt_smul F hxZ (Rc.obj.map (homOfLE hZV).op r₀) (resLE F hZW t),
    stalkMap_germ φ hxU hZU hxZ, appAt_smul, germAt_smul]

/-- The linear map `F_x → G_x` of a morphism `F|_U ⟶ G|_U`. -/
noncomputable def stalkLinearMap {U : Opens X} (φ : F.over U ⟶ G.over U) {x : X} (hxU : x ∈ U) :
    modStalk F x →ₗ[ringStalk Rc x] modStalk G x where
  toFun := stalkMap φ hxU
  map_add' := map_add _
  map_smul' := stalkMap_smul φ hxU

/-- The linear map `stalkLinearMap` is `stalkMap`. -/
@[simp]
lemma stalkLinearMap_apply {U : Opens X} (φ : F.over U ⟶ G.over U) {x : X} (hxU : x ∈ U)
    (m : modStalk F x) : stalkLinearMap φ hxU m = stalkMap φ hxU m := rfl

/-- The linear map `stalkLinearMap` of a sum of morphisms is the sum. -/
lemma stalkLinearMap_add {U : Opens X} (φ ψ : F.over U ⟶ G.over U) {x : X} (hxU : x ∈ U) :
    stalkLinearMap (φ + ψ) hxU = stalkLinearMap φ hxU + stalkLinearMap ψ hxU := by
  refine linearMap_ext fun W hxW t ↦ ?_
  rw [stalkLinearMap_apply, LinearMap.add_apply, stalkLinearMap_apply, stalkLinearMap_apply,
    stalkMap_germ_inf, stalkMap_germ_inf, stalkMap_germ_inf, appAt_add_hom, germAt_add]

/-- The linear map on stalks of the restriction of a morphism is that of the morphism. -/
lemma stalkLinearMap_restrict (H : SheafHom Rc F G) {x : X} {U V : Opens X} (hVU : V ≤ U)
    (hxV : x ∈ V) (s : H.obj.val.obj (op U)) :
    stalkLinearMap (H.sectionsEquiv V (H.obj.val.map (homOfLE hVU).op s)) hxV
      = stalkLinearMap (H.sectionsEquiv U s) (hVU hxV) := by
  refine linearMap_ext fun W hxW t ↦ ?_
  rw [stalkLinearMap_apply, stalkLinearMap_apply, stalkMap_germ_inf, stalkMap_germ_inf]
  have key : appAt (inf_le_right : W ⊓ V ≤ V)
        (H.sectionsEquiv V (H.obj.val.map (homOfLE hVU).op s)) (resLE F inf_le_left t)
      = appAt ((inf_le_right : W ⊓ V ≤ V).trans hVU) (H.sectionsEquiv U s)
          (resLE F inf_le_left t) :=
    (H.restrict_natural hVU s (inf_le_right : W ⊓ V ≤ V) (resLE F inf_le_left t)).symm
  rw [key]
  have h1 : W ⊓ V ≤ W ⊓ U := inf_le_inf_left W hVU
  rw [show resLE F (inf_le_left : W ⊓ V ≤ W) t
      = resLE F h1 (resLE F (inf_le_left : W ⊓ U ≤ W) t) from (resLE_resLE F _ h1 t).symm]
  exact germ_appAt (inf_le_right : W ⊓ U ≤ U) h1 (mem_inf hxW hxV) (H.sectionsEquiv U s) _

end StalkMap

section SheafHomStalk

/-- The map from the sections of `Hom(F, G)` over `U` to `Hom(F_x, G_x)`. -/
noncomputable def sheafHomCoconeApp (H : SheafHom Rc F G) {x : X} (U : (OpenNhds x)ᵒᵖ) :
    ((OpenNhds.inclusion x).op ⋙ (commVal (Rc := Rc) H.obj).presheaf).obj U ⟶
      AddCommGrpCat.of (modStalk F x →ₗ[ringStalk Rc x] modStalk G x) :=
  AddCommGrpCat.ofHom (AddMonoidHom.mk'
    (fun s ↦ stalkLinearMap (H.sectionsEquiv U.unop.1 s) U.unop.2)
    (fun s s' ↦ (congrArg (fun φ ↦ stalkLinearMap φ U.unop.2)
      ((H.sectionsEquiv U.unop.1).map_add s s')).trans (stalkLinearMap_add _ _ U.unop.2)))

/-- The maps `sheafHomCoconeApp`, as a cocone. -/
noncomputable def sheafHomCocone (H : SheafHom Rc F G) (x : X) :
    Cocone ((OpenNhds.inclusion x).op ⋙ (commVal (Rc := Rc) H.obj).presheaf) where
  pt := AddCommGrpCat.of (modStalk F x →ₗ[ringStalk Rc x] modStalk G x)
  ι :=
    { app := sheafHomCoconeApp H
      naturality := by
        intro U V f
        ext s
        exact stalkLinearMap_restrict H f.unop.le V.unop.2 s }

/-- The homomorphism of groups `Hom(F, G)_x → Hom(F_x, G_x)`. -/
noncomputable def sheafHomStalkMap (H : SheafHom Rc F G) (x : X) :
    modStalk H.obj x ⟶ AddCommGrpCat.of (modStalk F x →ₗ[ringStalk Rc x] modStalk G x) :=
  colimit.desc _ (sheafHomCocone H x)

/-- The homomorphism `sheafHomStalkMap` sends the germ of a morphism to the linear map on stalks. -/
lemma sheafHomStalkMap_germ (H : SheafHom Rc F G) {x : X} (U : Opens X) (hxU : x ∈ U)
    (s : H.obj.val.obj (op U)) :
    sheafHomStalkMap H x (germAt H.obj U x hxU s) = stalkLinearMap (H.sectionsEquiv U s) hxU :=
  ConcreteCategory.congr_hom
    (colimit.ι_desc (sheafHomCocone H x) (op (⟨U, hxU⟩ : OpenNhds x))) s

/-- The homomorphism `sheafHomStalkMap` is linear. -/
lemma sheafHomStalkMap_smul (H : SheafHom Rc F G) (x : X) (r : ringStalk Rc x)
    (σ : modStalk H.obj x) :
    sheafHomStalkMap H x (r • σ) = r • sheafHomStalkMap H x σ := by
  obtain ⟨V, hxV, r₀, rfl⟩ := TopCat.Presheaf.exists_germ_eq Rc.obj r
  obtain ⟨U, hxU, s, rfl⟩ := exists_germ_eq H.obj σ
  have hZV : V ⊓ U ≤ V := inf_le_left
  have hZU : V ⊓ U ≤ U := inf_le_right
  have hxZ : x ∈ V ⊓ U := ⟨hxV, hxU⟩
  rw [← TopCat.Presheaf.germ_res_apply Rc.obj (homOfLE hZV) x hxZ r₀,
    ← germAt_resLE H.obj hZU hxZ s, sheafHomStalkMap_germ H (V ⊓ U) hxZ (resLE H.obj hZU s),
    ← germAt_smul H.obj hxZ (Rc.obj.map (homOfLE hZV).op r₀) (resLE H.obj hZU s),
    sheafHomStalkMap_germ H (V ⊓ U) hxZ]
  refine linearMap_ext fun W hxW t ↦ ?_
  rw [stalkLinearMap_apply, LinearMap.smul_apply, stalkLinearMap_apply,
    stalkMap_germ_inf, stalkMap_germ_inf]
  have key := H.smul_natural (V ⊓ U) (Rc.obj.map (homOfLE hZV).op r₀) (resLE H.obj hZU s)
    (inf_le_right : W ⊓ (V ⊓ U) ≤ V ⊓ U) (resLE F inf_le_left t)
  rw [show appAt (inf_le_right : W ⊓ (V ⊓ U) ≤ V ⊓ U)
        (H.sectionsEquiv (V ⊓ U) (Rc.obj.map (homOfLE hZV).op r₀ • resLE H.obj hZU s))
        (resLE F inf_le_left t)
      = Rc.obj.map (homOfLE (inf_le_right : W ⊓ (V ⊓ U) ≤ V ⊓ U)).op
          (Rc.obj.map (homOfLE hZV).op r₀) •
        appAt (inf_le_right : W ⊓ (V ⊓ U) ≤ V ⊓ U) (H.sectionsEquiv (V ⊓ U) (resLE H.obj hZU s))
          (resLE F inf_le_left t) from key,
    germAt_smul, ← TopCat.Presheaf.germ_res_apply Rc.obj
      (homOfLE (inf_le_right : W ⊓ (V ⊓ U) ≤ V ⊓ U)) x (mem_inf hxW hxZ)]

/-- The linear map `Hom(F, G)_x → Hom(F_x, G_x)`. -/
noncomputable def sheafHomStalkLinearMap (H : SheafHom Rc F G) (x : X) :
    modStalk H.obj x →ₗ[ringStalk Rc x]
      (modStalk F x →ₗ[ringStalk Rc x] modStalk G x) where
  toFun := sheafHomStalkMap H x
  map_add' := map_add _
  map_smul' := sheafHomStalkMap_smul H x

/-- The linear map `Hom(F, G)_x → Hom(F_x, G_x)` on germs. -/
lemma sheafHomStalkLinearMap_germ (H : SheafHom Rc F G) {x : X} (U : Opens X) (hxU : x ∈ U)
    (s : H.obj.val.obj (op U)) (t : (commVal (Rc := Rc) F).obj (op U)) :
    sheafHomStalkLinearMap H x (germAt H.obj U x hxU s) (germAt F U x hxU t)
      = germAt G U x hxU (appAt le_rfl (H.sectionsEquiv U s) t) := by
  change sheafHomStalkMap H x (germAt H.obj U x hxU s) (germAt F U x hxU t) = _
  rw [sheafHomStalkMap_germ H U hxU s, stalkLinearMap_apply,
    stalkMap_germ (H.sectionsEquiv U s) hxU le_rfl hxU t]

/-- The value over `U` of a morphism `F|_U ⟶ G|_U`. -/
lemma app_id {U : Opens X} (φ : F.over U ⟶ G.over U) (t : (commVal (Rc := Rc) F).obj (op U)) :
    φ.val.app (op (Over.mk (𝟙 U))) t = appAt le_rfl φ t := rfl

end SheafHomStalk

section Equiv

/-- An isomorphism `Hom(F, G)_x ≅ Hom(F_x, G_x)` that agrees with the homomorphism on germs. -/
structure SheafHomStalkLinearEquiv (Rc : TopCat.Sheaf CommRingCat.{v} X)
    (F G : SheafOfModules.{v} (structureSheaf Rc)) (H : SheafHom Rc F G) (x : X) where
  /-- The isomorphism from the stalk of the internal hom to the module of linear maps between
  the stalks. -/
  equiv : modStalk H.obj x ≃ₗ[ringStalk Rc x]
    (modStalk F x →ₗ[ringStalk Rc x] modStalk G x)
  /-- On germs, the equivalence is evaluation of the represented local homomorphism on the
  represented local section. -/
  germ_apply (U : Opens X) (hxU : x ∈ U) (s : H.obj.val.obj (op U))
      (m : (commVal F).obj (op U)) :
    equiv (germAt H.obj U x hxU s) (germAt F U x hxU m)
      = germAt G U x hxU ((H.sectionsEquiv U s).val.app (op (Over.mk (𝟙 U))) m)

namespace SheafHomStalkLinearEquiv

variable {H : SheafHom Rc F G} {x : X}

/-- The isomorphism `Hom(F, G)_x ≅ Hom(F_x, G_x)` if the linear map is bijective. -/
noncomputable def ofBijective (H : SheafHom Rc F G) (x : X)
    (hb : Function.Bijective (sheafHomStalkLinearMap H x)) :
    SheafHomStalkLinearEquiv Rc F G H x where
  equiv := LinearEquiv.ofBijective (sheafHomStalkLinearMap H x) hb
  germ_apply U hxU s m := by
    change sheafHomStalkLinearMap H x (germAt H.obj U x hxU s) (germAt F U x hxU m) = _
    rw [sheafHomStalkLinearMap_germ H U hxU s m, app_id]

end SheafHomStalkLinearEquiv

end Equiv

section FinitePresentation

/-!
### Bijectivity of the canonical map for a finitely presented module

The section-level finite-presentation data is `DCAG.SheafOfModules.LocalPresentation`, obtained
from `SheafOfModules.IsFinitePresentation` by `DCAG.SheafOfModules.nonempty_localPresentation`.
Its vocabulary (`DCAG.SheafOfModules.res`, `resR`, `germ`) spells scalars in
`(structureSheaf Rc).obj`, i.e. in `RingCat`, whereas the module structure on `modStalk` needs
them in `Rc.obj`, i.e. in `CommRingCat`. The two carriers are identical and the two `Module`
instances are literally the same term, so the crossing is definitional; `germAt_smul_ring` is the
one bridge where it is performed, and `resLE_eq_res`/`germAt_eq_germ` are the (`rfl`) translations
between the two spellings of restriction and germ.
-/

open DCAG.SheafOfModules in
/-- The restrictions `resLE` and `res` agree. -/
lemma resLE_eq_res (M : SheafOfModules.{v} (structureSheaf Rc)) {W W' : Opens X}
    (h : W' ≤ W) (t : (commVal M).obj (op W)) :
    resLE M h t = res M (homOfLE h) t := rfl

open DCAG.SheafOfModules in
/-- The germs `germAt` and `germ` agree. -/
lemma germAt_eq_germ (M : SheafOfModules.{v} (structureSheaf Rc)) (W : Opens X) (x : X)
    (hx : x ∈ W) (t : (commVal M).obj (op W)) :
    germAt M W x hx t = germ M x hx t := rfl

/-- The statement of `germAt_smul` for the structure sheaf as a sheaf of rings. -/
lemma germAt_smul_ring (M : SheafOfModules.{v} (structureSheaf Rc)) {W : Opens X} {x : X}
    (hx : x ∈ W) (a : (structureSheaf Rc).obj.obj (op W)) (t : M.val.obj (op W)) :
    germAt M W x hx (a • t)
      = TopCat.Presheaf.germ (C := CommRingCat.{v}) Rc.obj W x hx a • germAt M W x hx t :=
  PresheafOfModules.germ_smul (commVal M) x W hx a t

/-- The germ of a finite sum is the sum of the germs. -/
lemma germAt_sum (M : SheafOfModules.{v} (structureSheaf Rc)) {W : Opens X} {x : X}
    (hx : x ∈ W) {ι : Type*} (u : Finset ι) (m : ι → (commVal M).obj (op W)) :
    germAt M W x hx (∑ i ∈ u, m i) = ∑ i ∈ u, germAt M W x hx (m i) :=
  map_sum (TopCat.Presheaf.germ (C := Ab.{v}) (commVal M).presheaf W x hx).hom m u

open DCAG.SheafOfModules in
/-- A section of a module that is locally zero is zero. -/
lemma eq_zero_of_locally_zero_mod (M : SheafOfModules.{v} (structureSheaf Rc)) {V : Opens X}
    (m : M.val.obj (op V))
    (hm : ∀ y ∈ V, ∃ (W : Opens X) (h : W ⟶ V), y ∈ W ∧ res M h m = 0) : m = 0 := by
  refine TopCat.Presheaf.section_ext
    ((SheafOfModules.toSheaf (structureSheaf Rc)).obj M) V m 0 fun y hy ↦ ?_
  obtain ⟨W, h, hyW, h0⟩ := hm y hy
  calc TopCat.Presheaf.germ (C := Ab.{v}) (commVal M).presheaf V y hy m
      = germAt M W y hyW (resLE M h.le m) := (germAt_resLE M h.le hyW m).symm
    _ = germAt M W y hyW 0 := by rw [resLE_eq_res]; exact congrArg _ h0
    _ = 0 := germAt_zero M hyW
    _ = TopCat.Presheaf.germ (C := Ab.{v}) (commVal M).presheaf V y hy 0 :=
        (germAt_zero M hy).symm

/-- A morphism that is zero on sections is zero. -/
lemma hom_eq_zero_of_app_eq_zero {C' : Type u'} [Category.{v} C']
    {J' : GrothendieckTopology C'} {S : CategoryTheory.Sheaf J' RingCat.{v}}
    {A B : SheafOfModules.{v} S} (ψ : A ⟶ B)
    (h : ∀ (Z : C'ᵒᵖ) (t : A.val.obj Z), ψ.val.app Z t = 0) : ψ = 0 := by
  ext Z t
  rw [h Z t]
  exact (DCAG.SheafOfModules.zero_app_apply Z t).symm

section LocalPresentationStalk

open DCAG.SheafOfModules

/-- The restrictions `res` and `resLE` agree. -/
lemma res_eq_resLE (M : SheafOfModules.{v} (structureSheaf Rc)) {W W' : Opens X}
    (f : W' ⟶ W) (t : (commVal M).obj (op W)) : res M f t = resLE M f.le t :=
  M.val.congr_map_apply (Subsingleton.elim _ _) t

/-- The restriction depends only on the open sets. -/
lemma res_eq_res (M : SheafOfModules.{v} (structureSheaf Rc)) {W W' : Opens X}
    (f f' : W' ⟶ W) (m : (commVal M).obj (op W)) : res M f m = res M f' m :=
  (res_eq_resLE M f m).trans (res_eq_resLE M f' m).symm

/-- The restriction of sections of the structure sheaf depends only on the open sets. -/
lemma resR_eq_resRLE {W W' : Opens X} (f f' : W' ⟶ W)
    (a : (structureSheaf Rc).obj.obj (op W)) :
    resR (structureSheaf Rc) f a = resR (structureSheaf Rc) f' a :=
  congrArg (fun h ↦ (structureSheaf Rc).obj.map h a) (Subsingleton.elim _ _)

/-- The map `appAt` on the sections of the sheaves. -/
noncomputable def appAtR {U W : Opens X} (hWU : W ≤ U) (φ : F.over U ⟶ G.over U)
    (t : F.val.obj (op W)) : G.val.obj (op W) :=
  φ.val.app (op (Over.mk (homOfLE hWU))) t

/-- The maps `appAtR` and `appAt` agree. -/
lemma appAtR_eq_appAt {U W : Opens X} (hWU : W ≤ U) (φ : F.over U ⟶ G.over U)
    (t : F.val.obj (op W)) : appAtR hWU φ t = appAt hWU φ t := rfl

/-- The map `appAtR` is linear. -/
lemma appAtR_smul {U W : Opens X} (hWU : W ≤ U) (φ : F.over U ⟶ G.over U)
    (r : (structureSheaf Rc).obj.obj (op W)) (t : F.val.obj (op W)) :
    appAtR hWU φ (r • t) = r • appAtR hWU φ t :=
  appAt_smul hWU φ r t

/-- The map `appAtR` commutes with finite sums. -/
lemma appAtR_sum {U W : Opens X} (hWU : W ≤ U) (φ : F.over U ⟶ G.over U) {ι : Type*}
    (u : Finset ι) (m : ι → F.val.obj (op W)) :
    appAtR hWU φ (∑ i ∈ u, m i) = ∑ i ∈ u, appAtR hWU φ (m i) :=
  map_sum (φ.val.app (op (Over.mk (homOfLE hWU)))).hom m u

variable {x : X}

/-- The germs of generators near `x` generate the stalk. -/
lemma exists_coeffs_germAt (LP : LocalPresentation F x) (m : modStalk F x) :
    ∃ c : LP.Gen → ringStalk Rc x,
      m = ∑ k : LP.Gen, c k • germAt F LP.nhd x LP.mem_nhd (LP.gens k) := by
  classical
  obtain ⟨W, hxW, t, rfl⟩ := exists_germ_eq F m
  obtain ⟨W', g, hxW', c, hc⟩ :=
    LP.generates (homOfLE (inf_le_right : W ⊓ LP.nhd ≤ LP.nhd))
      (resLE F inf_le_left t) x (mem_inf hxW LP.mem_nhd)
  refine ⟨fun k ↦ TopCat.Presheaf.germ (C := CommRingCat.{v}) Rc.obj W' x hxW' (c k), ?_⟩
  rw [res_eq_resLE] at hc
  calc germAt F W x hxW t
      = germAt F W' x hxW'
          (resLE F g.le (resLE F (inf_le_left : W ⊓ LP.nhd ≤ W) t)) := by
        rw [germAt_resLE, germAt_resLE]
    _ = germAt F W' x hxW'
          (∑ k : LP.Gen, c k • res F (g ≫ homOfLE inf_le_right) (LP.gens k)) := by rw [hc]
    _ = ∑ k : LP.Gen, TopCat.Presheaf.germ (C := CommRingCat.{v}) Rc.obj W' x hxW' (c k)
          • germAt F LP.nhd x LP.mem_nhd (LP.gens k) := by
        rw [germAt_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [res_eq_resLE, germAt_smul_ring, germAt_resLE]

/-- Two linear maps out of `F_x` are equal if they agree on the germs of generators. -/
lemma linearMap_ext_gens (LP : LocalPresentation F x)
    {ψ₁ ψ₂ : modStalk F x →ₗ[ringStalk Rc x] modStalk G x}
    (h : ∀ k : LP.Gen, ψ₁ (germAt F LP.nhd x LP.mem_nhd (LP.gens k))
      = ψ₂ (germAt F LP.nhd x LP.mem_nhd (LP.gens k))) : ψ₁ = ψ₂ := by
  refine LinearMap.ext fun m ↦ ?_
  obtain ⟨c, rfl⟩ := exists_coeffs_germAt LP m
  simp only [map_sum, map_smul, h]

/-- The map `appAtR` commutes with restriction. -/
lemma appAtR_res {U W W' : Opens X} (hWU : W ≤ U) (hW'W : W' ≤ W)
    (φ : F.over U ⟶ G.over U) (t : F.val.obj (op W)) :
    appAtR (hW'W.trans hWU) φ (res F (homOfLE hW'W) t)
      = res G (homOfLE hW'W) (appAtR hWU φ t) :=
  appAt_res hWU hW'W φ t

/-- A morphism that is zero on generators is zero. -/
lemma appAtR_eq_zero_of_gens (LP : LocalGenerators F x) {V₀ : Opens X} (hV₀U : V₀ ≤ LP.nhd)
    (φ : F.over V₀ ⟶ G.over V₀) {V₁ : Opens X} (hV₁ : V₁ ≤ V₀)
    (hgens : ∀ k : LP.Gen,
      res G (homOfLE hV₁) (appAtR le_rfl φ (res F (homOfLE hV₀U) (LP.gens k))) = 0)
    {W : Opens X} (hWV₁ : W ≤ V₁) (t : F.val.obj (op W)) :
    appAtR (hWV₁.trans hV₁) φ t = 0 := by
  classical
  have hzero : ∀ (k : LP.Gen) {W' : Opens X} (hW' : W' ≤ V₁),
      appAtR (hW'.trans hV₁) φ (res F (homOfLE (hW'.trans (hV₁.trans hV₀U))) (LP.gens k)) = 0 := by
    intro k W' hW'
    have e1 : res F (homOfLE (hW'.trans (hV₁.trans hV₀U))) (LP.gens k)
        = res F (homOfLE hW') (res F (homOfLE hV₁) (res F (homOfLE hV₀U) (LP.gens k))) := by
      rw [res_res, res_res]
      exact res_eq_res F _ _ _
    rw [e1, appAtR_res hV₁ hW' φ _, appAtR_res le_rfl hV₁ φ _, hgens k, res_zero]
  refine eq_zero_of_locally_zero_mod G _ fun y hy ↦ ?_
  obtain ⟨W', g, hyW', c, hc⟩ :=
    LP.generates (homOfLE ((hWV₁.trans hV₁).trans hV₀U)) t y hy
  refine ⟨W', g, hyW', ?_⟩
  rw [res_eq_resLE, resLE_eq_res] at hc ⊢
  rw [← appAtR_res (hWV₁.trans hV₁) g.le φ t, hc, appAtR_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have h0 : appAtR (g.le.trans (hWV₁.trans hV₁)) φ
      (res F (g ≫ homOfLE ((hWV₁.trans hV₁).trans hV₀U)) (LP.gens k)) = 0 := by
    rw [res_eq_resLE, resLE_eq_res]
    exact hzero k (g.le.trans hWV₁)
  rw [appAtR_smul, h0, smul_zero]

/-- If a morphism is zero on the stalk at `x`, then it is zero on the generators over a
neighbourhood of `x`. -/
private lemma exists_res_gens_eq_zero (LP : LocalGenerators F x) {V₀ : Opens X}
    (hV₀U : V₀ ≤ LP.nhd) (hxV₀ : x ∈ V₀) (φ : F.over V₀ ⟶ G.over V₀)
    (hφ : stalkLinearMap φ hxV₀ = 0) :
    ∃ (V₁ : Opens X) (f : V₁ ⟶ V₀), x ∈ V₁ ∧ ∀ k : LP.Gen,
      res G (homOfLE f.le) (appAtR le_rfl φ (res F (homOfLE hV₀U) (LP.gens k))) = 0 := by
  classical
  have hk : ∀ k : LP.Gen, ∃ (W : Opens X) (h : W ⟶ V₀), x ∈ W ∧
      res G h (appAtR le_rfl φ (res F (homOfLE hV₀U) (LP.gens k))) = 0 := by
    intro k
    have h1 : germ G x hxV₀ (appAtR le_rfl φ (res F (homOfLE hV₀U) (LP.gens k)))
        = germ G x hxV₀ (0 : G.val.obj (op (V₀))) := by
      have h2 := LinearMap.congr_fun hφ
        (germAt F (V₀) x hxV₀ (res F (homOfLE hV₀U) (LP.gens k)))
      rw [stalkLinearMap_apply, LinearMap.zero_apply,
        stalkMap_germ φ hxV₀ le_rfl hxV₀ (res F (homOfLE hV₀U) (LP.gens k))] at h2
      rw [← germAt_eq_germ, ← germAt_eq_germ, appAtR_eq_appAt, germAt_zero]
      exact h2
    obtain ⟨W, h, hxW, hres⟩ := exists_res_eq x hxV₀ _ _ h1
    exact ⟨W, h, hxW, by rw [hres, res_zero]⟩
  choose W hW hxW hres using hk
  obtain ⟨V₁, f, hxV₁, hV₁W⟩ := exists_nbhd_le' x V₀ hxV₀ W hxW
  refine ⟨V₁, f, hxV₁, fun k ↦ ?_⟩
  rw [res_eq_res G _ (homOfLE (hV₁W k) ≫ hW k), ← res_res, hres k, res_zero]

/-- If `F` has finitely many generators near `x`, then `Hom(F, G)_x → Hom(F_x, G_x)` is injective.
-/
theorem injective_sheafHomStalkLinearMap_of_localGenerators (H : SheafHom Rc F G) (x : X)
    (LP : LocalGenerators F x) : Function.Injective (sheafHomStalkLinearMap H x) := by
  refine (injective_iff_map_eq_zero (sheafHomStalkLinearMap H x)).mpr fun σ hσ ↦ ?_
  obtain ⟨V, hxV, s, rfl⟩ := exists_germ_eq H.obj σ
  have hV₀V : V ⊓ LP.nhd ≤ V := inf_le_left
  have hV₀U : V ⊓ LP.nhd ≤ LP.nhd := inf_le_right
  have hxV₀ : x ∈ V ⊓ LP.nhd := mem_inf hxV LP.mem_nhd
  have hgerm : germAt H.obj (V ⊓ LP.nhd) x hxV₀ (resLE H.obj hV₀V s)
      = germAt H.obj V x hxV s := germAt_resLE _ _ _ _
  set φ := H.sectionsEquiv (V ⊓ LP.nhd) (resLE H.obj hV₀V s)
  have hzeroφ : stalkLinearMap φ hxV₀ = 0 := by
    rw [← sheafHomStalkMap_germ H (V ⊓ LP.nhd) hxV₀ (resLE H.obj hV₀V s)]
    change sheafHomStalkLinearMap H x
      (germAt H.obj (V ⊓ LP.nhd) x hxV₀ (resLE H.obj hV₀V s)) = 0
    rw [hgerm]
    exact hσ
  obtain ⟨V₁, fV₁, hxV₁, hgens⟩ := exists_res_gens_eq_zero LP hV₀U hxV₀ φ hzeroφ
  have hmorph : H.sectionsEquiv V₁
      (H.obj.val.map (homOfLE fV₁.le).op (resLE H.obj hV₀V s)) = 0 := by
    refine hom_eq_zero_of_app_eq_zero _ fun Z t ↦ ?_
    obtain ⟨⟨Wz, _rz, fz⟩⟩ := Z
    change (H.sectionsEquiv V₁
      (H.obj.val.map (homOfLE fV₁.le).op (resLE H.obj hV₀V s))).val.app
      (op (Over.mk (homOfLE fz.le))) t = 0
    rw [← H.restrict_natural fV₁.le (resLE H.obj hV₀V s) fz.le t]
    exact appAtR_eq_zero_of_gens LP hV₀U _ fV₁.le hgens fz.le t
  have hs0 : resLE H.obj fV₁.le (resLE H.obj hV₀V s) = 0 :=
    (H.sectionsEquiv V₁).injective (hmorph.trans (map_zero _).symm)
  rw [← hgerm, ← germAt_resLE H.obj fV₁.le hxV₁, hs0]
  exact germAt_zero _ _

/-- If `F` is of finite type, then `Hom(F, G)_x → Hom(F_x, G_x)` is injective. -/
@[stacks 01CP "finite_type_injective"]
theorem injective_sheafHomStalkLinearMap (H : SheafHom Rc F G) (x : X)
    [F.IsFiniteType] : Function.Injective (sheafHomStalkLinearMap H x) :=
  (nonempty_localGenerators F x).elim
    (injective_sheafHomStalkLinearMap_of_localGenerators H x)

/-- The germ of the restriction of a section of the structure sheaf is that of the section. -/
lemma germR_resR {U V : Opens X} (f : V ⟶ U) {x : X} (hx : x ∈ V)
    (a : (structureSheaf Rc).obj.obj (op U)) :
    TopCat.Presheaf.germ (C := CommRingCat.{v}) Rc.obj V x hx (resR (structureSheaf Rc) f a)
      = TopCat.Presheaf.germ (C := CommRingCat.{v}) Rc.obj U x (f.le hx) a :=
  TopCat.Presheaf.germ_res_apply Rc.obj (homOfLE f.le) x hx a

/-- The images of the germs of the generators satisfy the relations. -/
private lemma germ_sum_rel_smul_eq_zero (LP : LocalPresentation F x)
    (ψ : modStalk F x →ₗ[ringStalk Rc x] modStalk G x) {V : Opens X} (fV : V ⟶ LP.nhd)
    (hxV : x ∈ V) (g : LP.Gen → G.val.obj (op V))
    (hg : ∀ k, germAt G V x hxV (g k) = ψ (germAt F LP.nhd x LP.mem_nhd (LP.gens k)))
    (l : LP.Rel) :
    germ G x hxV (∑ k : LP.Gen, resR (structureSheaf Rc) fV (LP.rel l k) • g k) =
      germ G x hxV (0 : G.val.obj (op V)) := by
  rw [← germAt_eq_germ, ← germAt_eq_germ, germAt_zero, germAt_sum]
  calc ∑ k : LP.Gen, germAt G V x hxV (resR (structureSheaf Rc) fV (LP.rel l k) • g k)
      = ∑ k : LP.Gen, TopCat.Presheaf.germ (C := CommRingCat.{v}) Rc.obj LP.nhd x LP.mem_nhd
          (LP.rel l k) • ψ (germAt F LP.nhd x LP.mem_nhd (LP.gens k)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [germAt_smul_ring, germR_resR, hg k]
    _ = ψ (germAt F LP.nhd x LP.mem_nhd (∑ k : LP.Gen, LP.rel l k • LP.gens k)) := by
        rw [germAt_sum, map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [germAt_smul_ring, map_smul]
    _ = 0 := by rw [LP.rel_apply l, germAt_zero, map_zero]

/-- For a linear map `ψ : F_x → G_x`, the images of the germs of the generators are the germs of
sections of `G` that satisfy the relations. -/
lemma exists_gens_images (LP : LocalPresentation F x)
    (ψ : modStalk F x →ₗ[ringStalk Rc x] modStalk G x) :
    ∃ (V : Opens X) (fV : V ⟶ LP.nhd) (hxV : x ∈ V) (g : LP.Gen → G.val.obj (op V)),
      (∀ k, germAt G V x hxV (g k) = ψ (germAt F LP.nhd x LP.mem_nhd (LP.gens k))) ∧
      (∀ l, ∑ k : LP.Gen, resR (structureSheaf Rc) fV (LP.rel l k) • g k = 0) := by
  classical
  choose W hxW g hg using fun k : LP.Gen ↦
    exists_germ_eq G (ψ (germAt F LP.nhd x LP.mem_nhd (LP.gens k)))
  obtain ⟨V, fV, hxV, hVW⟩ := exists_nbhd_le' x LP.nhd LP.mem_nhd W hxW
  have hg' (k : LP.Gen) : germAt G V x hxV (res G (homOfLE (hVW k)) (g k)) =
      ψ (germAt F LP.nhd x LP.mem_nhd (LP.gens k)) := by
    rw [← resLE_eq_res, germAt_resLE]
    exact hg k
  choose W' hW' hxW' hzero using fun l ↦
    exists_res_eq x hxV _ _ (germ_sum_rel_smul_eq_zero LP ψ fV hxV _ hg' l)
  obtain ⟨V', fV', hxV', hV'W'⟩ := exists_nbhd_le' x V hxV W' hxW'
  refine ⟨V', fV' ≫ fV, hxV', fun k ↦ res G fV' (res G (homOfLE (hVW k)) (g k)),
    fun k ↦ ?_, fun l ↦ ?_⟩
  · dsimp only
    rw [res_eq_resLE, germAt_resLE]
    exact hg' k
  · have e : res G fV' (∑ k : LP.Gen, resR (structureSheaf Rc) fV (LP.rel l k)
        • res G (homOfLE (hVW k)) (g k)) = 0 := by
      rw [res_eq_res G fV' (homOfLE (hV'W' l) ≫ hW' l), ← res_res, hzero l, res_zero,
        res_zero]
    rw [res_sum_smul] at e
    simp only [resR_resR] at e
    exact e

/-- Sections of `G` that satisfy the relations of a presentation of `F` are the images of the
generators under a morphism. -/
lemma exists_hom_of_rel_zero (LP : LocalPresentation F x) {V : Opens X} (fV : V ⟶ LP.nhd)
    (g : LP.Gen → G.val.obj (op V))
    (hrel : ∀ l : LP.Rel,
      ∑ k : LP.Gen, resR (structureSheaf Rc) fV (LP.rel l k) • g k = 0) :
    ∃ φ : F.over V ⟶ G.over V, ∀ k, appAtR le_rfl φ (res F fV (LP.gens k)) = g k := by
  have : Epi (freeToOver F (fun k ↦ res F fV (LP.gens k))) := by
    refine epi_freeToOver F _ fun {W} f t y hy ↦ ?_
    obtain ⟨W', h, hyW', c, hc⟩ := LP.generates (f ≫ fV) t y hy
    refine ⟨W', h, hyW', c, hc.trans (Finset.sum_congr rfl fun k _ ↦ ?_)⟩
    rw [res_res]
    exact congrArg (fun a ↦ c k • a) (res_eq_res F _ _ _)
  obtain ⟨φ, hφ⟩ := exists_homCoords_eq F G fV LP.gens g
    (kernelι_comp_freeToOver_eq_zero F G fV LP.gens LP.rel LP.relations g hrel)
  exact ⟨φ, fun k ↦ congrFun hφ k⟩

/-- If `F` has a finite presentation near `x`, then `Hom(F, G)_x → Hom(F_x, G_x)` is surjective. -/
theorem surjective_sheafHomStalkLinearMap_of_localPresentation (H : SheafHom Rc F G) (x : X)
    (LP : LocalPresentation F x) : Function.Surjective (sheafHomStalkLinearMap H x) := by
  classical
  intro ψ
  obtain ⟨V, fV, hxV, g, hgerm, hrel⟩ := exists_gens_images LP ψ
  obtain ⟨φ, hφ⟩ := exists_hom_of_rel_zero LP fV g hrel
  refine ⟨germAt H.obj V x hxV ((H.sectionsEquiv V).symm φ), ?_⟩
  change sheafHomStalkMap H x (germAt H.obj V x hxV ((H.sectionsEquiv V).symm φ)) = ψ
  rw [sheafHomStalkMap_germ H V hxV, AddEquiv.apply_symm_apply]
  refine linearMap_ext_gens LP fun k ↦ ?_
  rw [← hgerm k, stalkLinearMap_apply, ← germAt_resLE F fV.le hxV (LP.gens k),
    stalkMap_germ φ hxV le_rfl hxV]
  refine congrArg (germAt G V x hxV) ?_
  rw [← appAtR_eq_appAt, ← res_eq_resLE]
  exact hφ k

/-- If `F` is of finite presentation, then `Hom(F, G)_x → Hom(F_x, G_x)` is surjective. -/
theorem surjective_sheafHomStalkLinearMap (H : SheafHom Rc F G) (x : X)
    [F.IsFinitePresentation] : Function.Surjective (sheafHomStalkLinearMap H x) :=
  (nonempty_localPresentation F x).elim
    (surjective_sheafHomStalkLinearMap_of_localPresentation H x)

end LocalPresentationStalk

/-- If `F` is of finite presentation, then `Hom(F, G)_x ≅ Hom(F_x, G_x)`. -/
@[stacks 01CP "finite_presentation_isomorphism"]
noncomputable def sheafHomStalkLinearEquivOfFinitePresentation
    (H : SheafHom Rc F G) (x : X) [F.IsFinitePresentation] :
    SheafHomStalkLinearEquiv Rc F G H x :=
  SheafHomStalkLinearEquiv.ofBijective H x
    ⟨injective_sheafHomStalkLinearMap H x, surjective_sheafHomStalkLinearMap H x⟩

end FinitePresentation

end DCAG.SheafOfModules.SheafHomStalk

end
