/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ModuleLimits/CanonicalDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Descent.SectionUniverseLiftColimits
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Quasicoherence
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.RightFactorTriangulated
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.LeftFactorTriangulated
public import Preliminaries.Categories.Functor.Bifunctor
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import SchemeTheory.LimitsOfSchemes.AffineHom
public import SchemeTheory.LimitsOfSchemes.CanonicalAffine

/-!
# Descent of a morphism of finitely presented modules, affine case

For a cofiltered diagram of affine schemes, a morphism between the pullbacks to the limit of two
modules of finite presentation on a stage is the pullback of a morphism on a later stage: part (2)
of [Stacks, Tag 01ZR] in the affine case.

## Main results

* `DCAG.AlgebraicGeometry.ModuleLimits.exists_map_of_pullback_canonical_of_isAffine`: the statement
  above, with the canonical isomorphisms of iterated pullbacks.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open scoped TensorProduct ChangeOfRings

universe v u

namespace DCAG.AlgebraicGeometry.ModuleLimits

open DCAG.ModuleCat DCAG.AlgebraicGeometry.SectionsBaseChange

/-! ### Global sections of a finitely presented module -/

/-- The global sections of a sheaf of modules of finite presentation on an affine scheme form a
finitely presented module over the ring of global sections. -/
theorem finitePresentation_sectionsTop {X : Scheme.{u}} [IsAffine X] (F : X.Modules)
    [F.IsFinitePresentation] : Module.FinitePresentation Γ(X, ⊤) ↑Γ(F, ⊤) := by
  set β := (isAffineOpen_top X).fromSpec with hβ
  have hqF : F.IsQuasicoherent := _root_.SheafOfModules.isQuasicoherent_of_isFinitePresentation F
  have hfp : (F.restrict β).IsFinitePresentation := isFinitePresentation_restrict β F
  have hqc : (F.restrict β).IsQuasicoherent := Scheme.Modules.isQuasicoherent_restrictFunctor β F
  have hii : IsIso (Scheme.Modules.fromTildeΓ (F.restrict β)) :=
    @Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent _ (F.restrict β) hqc
  have hiso : tilde (moduleSpecΓFunctor.obj (F.restrict β)) ≅ F.restrict β :=
    @asIso _ _ _ _ (Scheme.Modules.fromTildeΓ (F.restrict β)) hii
  have h0 : (tilde (moduleSpecΓFunctor.obj (F.restrict β))).IsFinitePresentation :=
    (SheafOfModules.isFinitePresentation (Spec Γ(X, ⊤)).ringCatSheaf).prop_of_iso hiso.symm hfp
  have h1 : Module.FinitePresentation Γ(X, ⊤) ↑(moduleSpecΓFunctor.obj (F.restrict β)) :=
    (tilde_isFinitePresentation_iff _).mp h0
  exact (LinearEquiv.finitePresentation_iff
    (affineSectionsLinearEquiv F (isAffineOpen_top X))).mp h1

/-! ### The comparison and the pullback of a morphism -/

section Xi

variable {W Z X : Scheme.{u}} [IsAffine W] [IsAffine Z] [IsAffine X]
  (q : W ⟶ Z) (g : Z ⟶ X) (F G : X.Modules) [F.IsQuasicoherent] [G.IsQuasicoherent]
  [((Scheme.Modules.pullback g).obj F).IsQuasicoherent]
  [((Scheme.Modules.pullback g).obj G).IsQuasicoherent]

/-- The comparison `xiTop` carries `1 ⊗ w` to the pullback along `q` of the pullback of `w`. -/
private theorem xiTop_hom_apply
    (w : (ModuleCat.extendScalars (Scheme.Hom.appTop g).hom).obj (ModuleCat.of Γ(X, ⊤) ↑Γ(F, ⊤)))
    (x : (ModuleCat.extendScalars (Scheme.Hom.appTop q).hom).obj
      ((ModuleCat.extendScalars (Scheme.Hom.appTop g).hom).obj (ModuleCat.of Γ(X, ⊤) ↑Γ(F, ⊤))))
    (hx : x = (1 : Γ(W, ⊤)) ⊗ₜ[Γ(Z, ⊤),(Scheme.Hom.appTop q).hom] w) :
    (xiTop q g F).hom x = Scheme.Modules.pullbackSection q ((Scheme.Modules.pullback g).obj F) ⊤ ⊤
      (le_preimage_top q ⊤) ((bcTop g F).hom w) := by
  obtain ⟨v, hv⟩ : ∃ v : (ModuleCat.extendScalars (Scheme.Hom.appTop q).hom).obj
        (ModuleCat.of Γ(Z, ⊤) ↑Γ((Scheme.Modules.pullback g).obj F, ⊤)),
      v = (1 : Γ(W, ⊤)) ⊗ₜ[Γ(Z, ⊤),(Scheme.Hom.appTop q).hom] ((bcTop g F).hom w) := ⟨_, rfl⟩
  rw [xiTop_hom]
  refine (ConcreteCategory.comp_apply _ _ _).trans ?_
  rw [extendScalars_map_eq _ (bcTop g F).hom w x hx v hv]
  exact extendScalars_iso_hom_eq (bcTop q ((Scheme.Modules.pullback g).obj F))
    (bcTop_hom_one_tmul q ((Scheme.Modules.pullback g).obj F) ((bcTop g F).hom w)) hv

/-- The comparison `xiTop` carries the pullback along `q` of a morphism at the intermediate stage to
the base change along `q` of the corresponding map of modules. -/
theorem xiTop_comp_map
    (φj : (Scheme.Modules.pullback g).obj F ⟶ (Scheme.Modules.pullback g).obj G)
    (ul : (ModuleCat.extendScalars (Scheme.Hom.appTop g).hom).obj
          (ModuleCat.of Γ(X, ⊤) ↑Γ(F, ⊤)) ⟶
        (ModuleCat.extendScalars (Scheme.Hom.appTop g).hom).obj
          (ModuleCat.of Γ(X, ⊤) ↑Γ(G, ⊤)))
    (hφj : (bcTop g F).hom ≫ appTopHom φj = ul ≫ (bcTop g G).hom) :
    (xiTop q g F).hom ≫ appTopHom ((Scheme.Modules.pullback q).map φj)
      = (ModuleCat.extendScalars (Scheme.Hom.appTop q).hom).map ul ≫ (xiTop q g G).hom := by
  refine extendScalars_hom_ext' _ (fun w x hx ↦ ?_)
  have happ : appTopHom φj ((bcTop g F).hom w) = (bcTop g G).hom (ul w) :=
    (ConcreteCategory.comp_apply (bcTop g F).hom (appTopHom φj) w).symm.trans
      ((congrArg (fun k ↦ (ConcreteCategory.hom k) w) hφj).trans
        (ConcreteCategory.comp_apply ul (bcTop g G).hom w))
  refine (ConcreteCategory.comp_apply _ _ _).trans
    (Eq.trans ?_ (ConcreteCategory.comp_apply _ _ _).symm)
  obtain ⟨x', hx'⟩ : ∃ x' : (ModuleCat.extendScalars (Scheme.Hom.appTop q).hom).obj
        ((ModuleCat.extendScalars (Scheme.Hom.appTop g).hom).obj
          (ModuleCat.of Γ(X, ⊤) ↑Γ(G, ⊤))),
      x' = (1 : Γ(W, ⊤)) ⊗ₜ[Γ(Z, ⊤),(Scheme.Hom.appTop q).hom] (ul w) := ⟨_, rfl⟩
  rw [xiTop_hom_apply q g F w x hx, extendScalars_map_eq _ ul w x hx x' hx',
    xiTop_hom_apply q g G (ul w) x' hx']
  exact (Scheme.Modules.pullbackSection_naturality q φj ⊤ ⊤ (le_preimage_top q ⊤)
    ((bcTop g F).hom w)).trans (congrArg (Scheme.Modules.pullbackSection q
      ((Scheme.Modules.pullback g).obj G) ⊤ ⊤ (le_preimage_top q ⊤)) happ)

end Xi

/-! ### The canonical equation -/

section Assemble

variable {W Z X : Scheme.{u}} [IsAffine W] [IsAffine Z] [IsAffine X]
  (q : W ⟶ Z) (g : Z ⟶ X) (pi : W ⟶ X) (hpi : q ≫ g = pi)
  (F G : X.Modules) [F.IsFinitePresentation] [G.IsFinitePresentation]
  [F.IsQuasicoherent] [G.IsQuasicoherent]
  [((Scheme.Modules.pullback g).obj F).IsQuasicoherent]
  [((Scheme.Modules.pullback g).obj G).IsQuasicoherent]

include hpi in
/-- A morphism at an intermediate stage pulls back to `φ` if its map of global sections is the base
change of a map of modules whose base change along `q` corresponds to `φ`. -/
theorem canonical_eq_of_descend
    (φ : (Scheme.Modules.pullback pi).obj F ⟶ (Scheme.Modules.pullback pi).obj G)
    (φj : (Scheme.Modules.pullback g).obj F ⟶ (Scheme.Modules.pullback g).obj G)
    (ul : (ModuleCat.extendScalars (Scheme.Hom.appTop g).hom).obj
          (ModuleCat.of Γ(X, ⊤) ↑Γ(F, ⊤)) ⟶
        (ModuleCat.extendScalars (Scheme.Hom.appTop g).hom).obj
          (ModuleCat.of Γ(X, ⊤) ↑Γ(G, ⊤)))
    (hφj : (bcTop g F).hom ≫ appTopHom φj = ul ≫ (bcTop g G).hom)
    (hu : (ModuleCat.extendScalars (Scheme.Hom.appTop q).hom).map ul ≫
          (cancelIsoApp (Scheme.Hom.appTop g).hom (Scheme.Hom.appTop q).hom
              (Scheme.Hom.appTop pi).hom (hp_triangle q g pi hpi)
              (ModuleCat.of Γ(X, ⊤) ↑Γ(G, ⊤))).hom ≫ (bcTop pi G).hom
        = (cancelIsoApp (Scheme.Hom.appTop g).hom (Scheme.Hom.appTop q).hom
              (Scheme.Hom.appTop pi).hom (hp_triangle q g pi hpi)
              (ModuleCat.of Γ(X, ⊤) ↑Γ(F, ⊤))).hom ≫ (bcTop pi F).hom ≫ appTopHom φ) :
    (Scheme.Modules.pullback q).map φj ≫ canHom q g pi hpi G
      = canHom q g pi hpi F ≫ φ := by
  have hfpgF : ((Scheme.Modules.pullback g).obj F).IsFinitePresentation :=
    isFinitePresentation_pullback g F
  have hfpsrc : ((Scheme.Modules.pullback q).obj
      ((Scheme.Modules.pullback g).obj F)).IsFinitePresentation :=
    isFinitePresentation_pullback q _
  have hqcsrc : ((Scheme.Modules.pullback q).obj
      ((Scheme.Modules.pullback g).obj F)).IsQuasicoherent :=
    _root_.SheafOfModules.isQuasicoherent_of_isFinitePresentation _
  have hfptgt : ((Scheme.Modules.pullback pi).obj G).IsFinitePresentation :=
    isFinitePresentation_pullback pi G
  have hqctgt : ((Scheme.Modules.pullback pi).obj G).IsQuasicoherent :=
    _root_.SheafOfModules.isQuasicoherent_of_isFinitePresentation _
  have key : (xiTop q g F).hom ≫
        appTopHom ((Scheme.Modules.pullback q).map φj ≫ canHom q g pi hpi G)
      = (xiTop q g F).hom ≫ appTopHom (canHom q g pi hpi F ≫ φ) := by
    rw [appTopHom_comp, appTopHom_comp,
      reassoc_of% (xiTop_comp_map q g F G φj ul hφj),
      xiTop_comp_canHom q g pi hpi G, hu,
      reassoc_of% (xiTop_comp_canHom q g pi hpi F)]
  have h2 : appTopHom ((Scheme.Modules.pullback q).map φj ≫ canHom q g pi hpi G)
      = appTopHom (canHom q g pi hpi F ≫ φ) := (cancel_epi (xiTop q g F).hom).mp key
  exact hom_ext_of_app_top (fun z ↦ congrArg (fun k ↦ (ConcreteCategory.hom k) z) h2)

end Assemble

/-! ### Cofiltered diagrams of affine schemes -/

section Limit

variable {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
  (c : Cone D) (hc : IsLimit c) [∀ i, IsAffine (D.obj i)]

/-- Let `R` be the filtered colimit of `A`-algebras `B_l`. A linear map between the base changes to
`R` of two `A`-modules, the first of finite presentation, comes from the base changes to some
`B_l`. -/
private theorem exists_extendScalars_map_comp_cancelIsoApp {K : Type u} [Category.{u} K]
    [IsFiltered K] {A : CommRingCat.{u}} {E : K ⥤ CommRingCat.{u}} {d : Cocone E}
    (hd : IsColimit d) (α : ∀ l, A ⟶ E.obj l)
    (hα : ∀ {l m : K} (e : l ⟶ m), α l ≫ E.map e = α m) (β : A ⟶ d.pt)
    (hβ : ∀ l, ∀ x, β.hom x = (d.ι.app l).hom ((α l).hom x))
    (M N : ModuleCat.{u} A) [Module.FinitePresentation A M]
    (v : (ModuleCat.extendScalars β.hom).obj M ⟶ (ModuleCat.extendScalars β.hom).obj N) :
    ∃ (l : K) (w : (ModuleCat.extendScalars (α l).hom).obj M ⟶
        (ModuleCat.extendScalars (α l).hom).obj N),
      (ModuleCat.extendScalars (d.ι.app l).hom).map w ≫
          (cancelIsoApp (α l).hom (d.ι.app l).hom β.hom (hβ l) N).hom =
        (cancelIsoApp (α l).hom (d.ι.app l).hom β.hom (hβ l) M).hom ≫ v := by
  let _ (l : K) : Algebra A (E.obj l) := (α l).hom.toAlgebra
  let _ : Algebra A d.pt := β.hom.toAlgebra
  have ha {l m : K} (e : l ⟶ m) (x : A) :
      E.map e (algebraMap A (E.obj l) x) = algebraMap A (E.obj m) x :=
    congrArg (fun k ↦ (ConcreteCategory.hom k) x) (hα e)
  have haR (l : K) (x : A) : d.ι.app l (algebraMap A (E.obj l) x) = algebraMap A d.pt x :=
    (hβ l x).symm
  obtain ⟨l, w, hw⟩ := DCAG.RingFilteredColimits.exists_descend_rTensor haR ha hd M N v.hom
  let w₀ := ModuleCat.ofHom w
  let w' : (ModuleCat.extendScalars (α l).hom).obj M ⟶
    (ModuleCat.extendScalars (α l).hom).obj N := w₀
  exact ⟨l, w', DCAG.ModuleCat.extendScalars_map_comp_cancelIsoApp (α l).hom (d.ι.app l).hom
    β.hom (hβ l) M N (DCAG.RingFilteredColimits.legAlgHom haR l) (fun _ ↦ rfl) v w' hw⟩

include hc in
/-- For a cofiltered diagram of affine schemes, a morphism between the pullbacks to the limit of two
modules of finite presentation on a stage is the pullback of a morphism on a later stage. -/
theorem exists_map_of_pullback_canonical_of_isAffine (i : I)
    (F G : (D.obj i).Modules) [F.IsFinitePresentation] [G.IsFinitePresentation]
    (φ : (Scheme.Modules.pullback (c.π.app i)).obj F ⟶
      (Scheme.Modules.pullback (c.π.app i)).obj G) :
    ∃ (j : I) (e : j ⟶ i)
      (φj : (Scheme.Modules.pullback (D.map e)).obj F ⟶
        (Scheme.Modules.pullback (D.map e)).obj G),
      (Scheme.Modules.pullback (c.π.app j)).map φj ≫
          canHom (c.π.app j) (D.map e) (c.π.app i) (c.w e) G
        = canHom (c.π.app j) (D.map e) (c.π.app i) (c.w e) F ≫ φ := by
  have : IsAffine c.pt := Scheme.isAffine_of_isLimit c hc
  have hqF : F.IsQuasicoherent := _root_.SheafOfModules.isQuasicoherent_of_isFinitePresentation F
  have hqG : G.IsQuasicoherent := _root_.SheafOfModules.isQuasicoherent_of_isFinitePresentation G
  have hd : IsColimit (Scheme.Γ.mapCocone (c.whisker (Over.forget i)).op) :=
    have (k : (Over i)ᵒᵖ) : IsAffine ((Over.forget i ⋙ D).op.obj k).unop :=
      inferInstanceAs (IsAffine (D.obj k.unop.left))
    isColimitOfPreserves Scheme.Γ
      ((Functor.Initial.isLimitWhiskerEquiv (Over.forget i) c).symm hc).op
  have := finitePresentation_sectionsTop F
  let p (j : I) : c.pt ⟶ D.obj j := c.π.app j
  obtain ⟨l, w, hw⟩ := exists_extendScalars_map_comp_cancelIsoApp hd
    (fun l ↦ (D.map l.unop.hom).appTop)
    (fun e ↦ (Scheme.Hom.comp_appTop (D.map e.unop.left) _).symm.trans
      (by rw [← D.map_comp, Over.w e.unop]))
    (p i).appTop
    (fun l ↦ hp_triangle (p l.unop.left) (D.map l.unop.hom) (p i) (c.w l.unop.hom))
    (ModuleCat.of Γ(D.obj i, ⊤) ↑Γ(F, ⊤)) (ModuleCat.of Γ(D.obj i, ⊤) ↑Γ(G, ⊤))
    (((bcTop (p i) F).hom ≫ appTopHom φ) ≫ (bcTop (p i) G).inv)
  let g := D.map l.unop.hom
  have := isFinitePresentation_pullback g F
  have := isFinitePresentation_pullback g G
  have := _root_.SheafOfModules.isQuasicoherent_of_isFinitePresentation
    ((Scheme.Modules.pullback g).obj F)
  have := _root_.SheafOfModules.isQuasicoherent_of_isFinitePresentation
    ((Scheme.Modules.pullback g).obj G)
  obtain ⟨φj, hφj⟩ := exists_hom_app_top_eq (F := (Scheme.Modules.pullback g).obj F)
    (G := (Scheme.Modules.pullback g).obj G) ((bcTop g F).inv ≫ w ≫ (bcTop g G).hom).hom
  replace hφj := ModuleCat.hom_ext (f := appTopHom φj) (LinearMap.ext hφj)
  refine ⟨l.unop.left, l.unop.hom, φj, canonical_eq_of_descend (p l.unop.left) g
    (p i) (c.w l.unop.hom) F G φ φj w (by rw [hφj]; exact Iso.hom_inv_id_assoc _ _) ?_⟩
  exact (Category.assoc _ _ _).symm.trans
    ((Iso.eq_comp_inv (bcTop (p i) G)).mp (hw.trans (Category.assoc _ _ _).symm))

end Limit

/-! ### The index morphism universe -/

section IndexHomUniverse

open CategoryTheory.Functor CategoryTheory.Functor.FullImage

/-- The existence of a morphism `φj` at a stage `g` pulling back to `φ` through the canonical
identifications is invariant under replacing `g` by an equal morphism `g'`. -/
theorem exists_canonical_congr {W Z X : Scheme.{u}} (q : W ⟶ Z) {g g' : Z ⟶ X}
    (h : g = g') (pi : W ⟶ X) (hpi : q ≫ g = pi) (hpi' : q ≫ g' = pi) (F G : X.Modules)
    (φ : (Scheme.Modules.pullback pi).obj F ⟶ (Scheme.Modules.pullback pi).obj G)
    (hex : ∃ φj' : (Scheme.Modules.pullback g').obj F ⟶ (Scheme.Modules.pullback g').obj G,
      (Scheme.Modules.pullback q).map φj' ≫ canHom q g' pi hpi' G
        = canHom q g' pi hpi' F ≫ φ) :
    ∃ φj : (Scheme.Modules.pullback g).obj F ⟶ (Scheme.Modules.pullback g).obj G,
      (Scheme.Modules.pullback q).map φj ≫ canHom q g pi hpi G
        = canHom q g pi hpi F ≫ φ := by
  subst h
  exact hex

variable {I : Type u} [Category.{v} I] [IsCofiltered I] (D : I ⥤ Scheme.{u}) (c : Cone D)
  [∀ i, IsAffine (D.obj i)]

include c in
/-- `exists_map_of_pullback_canonical_of_isAffine` for an index category with morphisms in any
universe. -/
theorem exists_map_of_pullback_canonical_of_isAffine' (hc : IsLimit c) (i : I)
    (F G : (D.obj i).Modules) [F.IsFinitePresentation] [G.IsFinitePresentation]
    (φ : (Scheme.Modules.pullback (c.π.app i)).obj F ⟶
      (Scheme.Modules.pullback (c.π.app i)).obj G) :
    ∃ (j : I) (e : j ⟶ i)
      (φj : (Scheme.Modules.pullback (D.map e)).obj F ⟶
        (Scheme.Modules.pullback (D.map e)).obj G),
      (Scheme.Modules.pullback (c.π.app j)).map φj ≫
          canHom (c.π.app j) (D.map e) (c.π.app i) (c.w e) G
        = canHom (c.π.app j) (D.map e) (c.π.app i) (c.w e) F ≫ φ := by
  obtain ⟨j, gm, hgm⟩ :=
    @exists_map_of_pullback_canonical_of_isAffine (FullImage D) _ _ (ι D) (cone D c)
      (isLimitCone D hc) (fun j ↦ inferInstanceAs (IsAffine (D.obj j.as))) ⟨i⟩ F G ‹_› ‹_› φ
  refine ⟨j.as, hom D gm, ?_⟩
  exact exists_canonical_congr (c.π.app j.as) (map_hom D gm) (c.π.app i)
    (c.w (hom D gm)) ((cone D c).w gm) F G φ hgm

end IndexHomUniverse

end DCAG.AlgebraicGeometry.ModuleLimits
