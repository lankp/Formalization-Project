/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SectionProduct/Stalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Topology.Sheaves.Sheafify
public import SchemeTheory.PropertiesOfSchemes.SectionRingGeometric.Basic

/-!
# Surjectivity on stalks and multiplication with a section

## Main definitions

* `DCAG.SectionProduct.SurjStalk`: a morphism of modules is surjective on the stalk at a point
* `DCAG.SectionProduct.pgerm`, `DCAG.SectionProduct.pstalkHom`: germs and maps of stalks for
  presheaves of modules

## Main results

* `DCAG.SectionProduct.SurjStalk.whiskerLeft`, `DCAG.SectionProduct.SurjStalk.whiskerRight`: the
  tensor product with a module preserves surjectivity on stalks.
* `DCAG.SectionProduct.surjStalk_mulMap`: multiplication `L^⊗ m ⟶ L^⊗ (n + m)` with a section `s` of
  `L^⊗ n` is surjective on the stalk at `x` if `s` is.

## References

* [Stacks Project, Tag 01CV](https://stacks.math.columbia.edu/tag/01CV)
* [Stacks Project, Tag 05NA](https://stacks.math.columbia.edu/tag/05NA)
-/

@[expose] public section

open CategoryTheory Category AlgebraicGeometry Opposite MonoidalCategory
  DCAG.SheafOfModules.TensorSheafification
open DCAG (ringPresheaf)
open TopologicalSpace
open scoped TensorProduct

universe u

namespace DCAG.SectionProduct

variable {X : Scheme.{u}}

/-- The structure presheaf of a scheme is a sheaf of rings. It is an abbreviation for a proof that
occurs in the types. -/
abbrev hStruct (X : Scheme.{u}) : Presheaf.IsSheaf (Opens.grothendieckTopology ↥X)
    (ringPresheaf X.presheaf) :=
  DCAG.SheafInternalHom.isSheaf_structureRingPresheaf X

/-- The germ at `x` of sections of a presheaf of modules, as an additive map. -/
noncomputable def pgerm (P : PresheafOfModulesOfCommRing.{u} X.presheaf) (U : X.Opens) (x : X)
    (hx : x ∈ U) : P.obj (op U) →+ TopCat.Presheaf.stalk (C := Ab.{u}) P.presheaf x :=
  (TopCat.Presheaf.germ (C := Ab.{u}) P.presheaf U x hx).hom

/-- The map of stalks at `x` of a morphism of presheaves of modules, as an additive map. -/
noncomputable def pstalkHom {P Q : PresheafOfModulesOfCommRing.{u} X.presheaf} (φ : P ⟶ Q)
    (x : X) :
    TopCat.Presheaf.stalk (C := Ab.{u}) P.presheaf x →+
      TopCat.Presheaf.stalk (C := Ab.{u}) Q.presheaf x :=
  ((TopCat.Presheaf.stalkFunctor Ab.{u} x).map
    ((PresheafOfModules.toPresheaf (ringPresheaf X.presheaf)).map φ)).hom

/-- The map of stalks maps the germ of a section to the germ of its image. -/
theorem pstalkHom_pgerm {P Q : PresheafOfModulesOfCommRing.{u} X.presheaf} (φ : P ⟶ Q) (x : X)
    (U : X.Opens) (hx : x ∈ U) (t : P.obj (op U)) :
    pstalkHom φ x (pgerm P U x hx t) = pgerm Q U x hx (φ.app (op U) t) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx
    ((PresheafOfModules.toPresheaf (ringPresheaf X.presheaf)).map φ) t

/-- Every element of a stalk is the germ of a section. -/
theorem exists_pgerm_eq (P : PresheafOfModulesOfCommRing.{u} X.presheaf) {x : X}
    (z : TopCat.Presheaf.stalk (C := Ab.{u}) P.presheaf x) :
    ∃ (U : X.Opens) (hx : x ∈ U) (t : P.obj (op U)), pgerm P U x hx t = z := by
  obtain ⟨U, hx, t, ht⟩ := TopCat.Presheaf.exists_germ_eq (C := Ab.{u}) P.presheaf z
  exact ⟨U, hx, t, ht⟩

/-- The germ of a restriction is the germ of the section. -/
theorem pgerm_res (P : PresheafOfModulesOfCommRing.{u} X.presheaf) {U V : X.Opens} (i : U ⟶ V)
    (x : X) (hx : x ∈ U) (s : P.obj (op V)) :
    pgerm P U x hx (P.map i.op s) = pgerm P V x (leOfHom i hx) s :=
  TopCat.Presheaf.germ_res_apply (C := Ab.{u}) P.presheaf i x hx s

/-- Two sections with the same germ at `x` agree on a neighbourhood of `x`. -/
theorem pgerm_eq_exists (P : PresheafOfModulesOfCommRing.{u} X.presheaf) (x : X) {U V : X.Opens}
    (hU : x ∈ U) (hV : x ∈ V) (s : P.obj (op U)) (t : P.obj (op V))
    (h : pgerm P U x hU s = pgerm P V x hV t) :
    ∃ (W : X.Opens) (_ : x ∈ W) (iU : W ⟶ U) (iV : W ⟶ V), P.map iU.op s = P.map iV.op t := by
  obtain ⟨W, hW, iU, iV, he⟩ := TopCat.Presheaf.germ_eq (C := Ab.{u}) P.presheaf x hU hV s t h
  exact ⟨W, hW, iU, iV, he⟩

/-- The map of stalks of a composite is the composite of the maps of stalks. -/
theorem pstalkHom_comp {P Q R : PresheafOfModulesOfCommRing.{u} X.presheaf} (φ : P ⟶ Q)
    (ψ : Q ⟶ R) (x : X) (m : TopCat.Presheaf.stalk (C := Ab.{u}) P.presheaf x) :
    pstalkHom (φ ≫ ψ) x m = pstalkHom ψ x (pstalkHom φ x m) := by
  obtain ⟨U, hx, t, rfl⟩ := exists_pgerm_eq P m
  rw [pstalkHom_pgerm φ, pstalkHom_pgerm ψ]
  exact pstalkHom_pgerm (φ ≫ ψ) x U hx t

/-- The map of stalks of the identity is the identity. -/
theorem pstalkHom_id (P : PresheafOfModulesOfCommRing.{u} X.presheaf) (x : X)
    (m : TopCat.Presheaf.stalk (C := Ab.{u}) P.presheaf x) : pstalkHom (𝟙 P) x m = m := by
  obtain ⟨U, hx, t, rfl⟩ := exists_pgerm_eq P m
  exact pstalkHom_pgerm (𝟙 P) x U hx t

/-- An isomorphism of presheaves of modules is bijective on stalks. -/
theorem pstalkHom_bijective_of_isIso {P Q : PresheafOfModulesOfCommRing.{u} X.presheaf}
    (φ : P ⟶ Q) [IsIso φ] (x : X) : Function.Bijective (pstalkHom φ x) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨pstalkHom (inv φ) x, fun m ↦ ?_, fun m ↦ ?_⟩
  · rw [← pstalkHom_comp, IsIso.hom_inv_id, pstalkHom_id]
  · rw [← pstalkHom_comp, IsIso.inv_hom_id, pstalkHom_id]

/-- The germ of the tensor product of two restricted sections is that of the tensor product of the
sections. -/
theorem pgerm_tmul_res (A Q : PresheafOfModulesOfCommRing.{u} X.presheaf) {U W : X.Opens}
    (i : W ⟶ U) (x : X) (hxW : x ∈ W) (a : A.obj (op U)) (q : Q.obj (op U)) :
    pgerm (PresheafOfModules.tensorObj A Q) W x hxW
        (A.map i.op a ⊗ₜ[(ringPresheaf X.presheaf).obj (op W)] Q.map i.op q) =
      pgerm (PresheafOfModules.tensorObj A Q) U x (leOfHom i hxW)
        (a ⊗ₜ[(ringPresheaf X.presheaf).obj (op U)] q) :=
  pgerm_res (PresheafOfModules.tensorObj A Q) i x hxW
    (a ⊗ₜ[(ringPresheaf X.presheaf).obj (op U)] q)

/-- The map of stalks of `𝟙 A ⊗ φ` maps the germ of `a ⊗ p` to that of `a ⊗ φ p`. -/
theorem pstalkHom_whiskerLeft_pgerm_tmul (A : PresheafOfModulesOfCommRing.{u} X.presheaf)
    {P Q : PresheafOfModulesOfCommRing.{u} X.presheaf} (φ : P ⟶ Q) (x : X) (W : X.Opens)
    (hxW : x ∈ W) (a : A.obj (op W)) (p : P.obj (op W)) :
    pstalkHom (PresheafOfModules.tensorHom (𝟙 A) φ) x
        (pgerm (PresheafOfModules.tensorObj A P) W x hxW
          (a ⊗ₜ[(ringPresheaf X.presheaf).obj (op W)] p)) =
      pgerm (PresheafOfModules.tensorObj A Q) W x hxW
        (a ⊗ₜ[(ringPresheaf X.presheaf).obj (op W)] φ.app (op W) p) :=
  pstalkHom_pgerm (PresheafOfModules.tensorHom (𝟙 A) φ) x W hxW _

/-- The tensor product with a presheaf of modules preserves surjectivity on stalks. -/
theorem pstalkHom_whiskerLeft_surjective (A : PresheafOfModulesOfCommRing.{u} X.presheaf)
    {P Q : PresheafOfModulesOfCommRing.{u} X.presheaf} (φ : P ⟶ Q) (x : X)
    (h : Function.Surjective (pstalkHom φ x)) :
    Function.Surjective (pstalkHom (PresheafOfModules.tensorHom (𝟙 A) φ) x) := by
  intro z
  obtain ⟨U, hxU, w, rfl⟩ := exists_pgerm_eq (PresheafOfModules.tensorObj A Q) z
  rw [← AddMonoidHom.mem_range]
  induction w using TensorProduct.inductionOn with
  | tmul a q =>
    obtain ⟨ξ, hξ⟩ := h (pgerm Q U x hxU q)
    obtain ⟨U₁, hxU₁, p, rfl⟩ := exists_pgerm_eq P ξ
    obtain ⟨W, hxW, i₁, i₂, heq⟩ := pgerm_eq_exists Q x hxU₁ hxU (φ.app (op U₁) p) q
      ((pstalkHom_pgerm φ x U₁ hxU₁ p).symm.trans hξ)
    refine ⟨pgerm (PresheafOfModules.tensorObj A P) W x hxW
      (A.map i₂.op a ⊗ₜ[(ringPresheaf X.presheaf).obj (op W)] P.map i₁.op p), ?_⟩
    refine (pstalkHom_whiskerLeft_pgerm_tmul A φ x W hxW _ _).trans ?_
    refine Eq.trans (congrArg (fun z ↦ pgerm (PresheafOfModules.tensorObj A Q) W x hxW
      (A.map i₂.op a ⊗ₜ[(ringPresheaf X.presheaf).obj (op W)] z)) ?_)
      (pgerm_tmul_res A Q i₂ x hxW a q)
    exact (PresheafOfModules.naturality_apply φ i₁.op p).trans heq
  | add w w' hw hw' =>
    exact (map_add (pgerm (PresheafOfModules.tensorObj A Q) U x hxU) w w') ▸ add_mem hw hw'

/-- The map from a presheaf of modules to its sheafification is bijective on stalks. -/
theorem pstalkHom_toSheafify_bijective (P : PresheafOfModulesOfCommRing.{u} X.presheaf) (x : X) :
    Function.Bijective (pstalkHom (toSheafify X.presheaf (hStruct X) P) x) := by
  have h1 : (PresheafOfModules.toPresheaf (ringPresheaf X.presheaf)).map
      (toSheafify X.presheaf (hStruct X) P) =
      CategoryTheory.toSheafify (Opens.grothendieckTopology ↥X) P.presheaf :=
    PresheafOfModules.toPresheaf_map_sheafificationAdjunction_unit_app
      (𝟙 (structureSheaf X.presheaf (hStruct X)).obj) P
  have hiso : IsIso ((TopCat.Presheaf.stalkFunctor Ab.{u} x).map
      ((PresheafOfModules.toPresheaf (ringPresheaf X.presheaf)).map
        (toSheafify X.presheaf (hStruct X) P))) := by
    rw [h1]
    exact TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x Ab.{u} P.presheaf
  exact ConcreteCategory.bijective_of_isIso _

/-- The functor from modules on a scheme to presheaves of modules. It is an abbreviation, so that
the lemmas on its two factors apply. -/
noncomputable abbrev forgetFun (X : Scheme.{u}) :
    SheafOfModules.{u} (structureSheaf X.presheaf (hStruct X)) ⥤
      PresheafOfModules.{u} (structureSheaf X.presheaf (hStruct X)).obj :=
  SheafOfModules.forget (structureSheaf X.presheaf (hStruct X)) ⋙
    PresheafOfModules.restrictScalars (𝟙 (structureSheaf X.presheaf (hStruct X)).obj)

/-- Sheafification of presheaves of modules preserves surjectivity on stalks. -/
theorem surjective_pstalkHom_sheafify_map
    {P Q : PresheafOfModulesOfCommRing.{u} X.presheaf} (φ : P ⟶ Q) (x : X)
    (h : Function.Surjective (pstalkHom φ x)) :
    Function.Surjective
      (pstalkHom ((forgetFun X).map ((sheafify X.presheaf (hStruct X)).map φ)) x) := by
  have hnat : φ ≫ toSheafify X.presheaf (hStruct X) Q =
      toSheafify X.presheaf (hStruct X) P ≫
        (forgetFun X).map ((sheafify X.presheaf (hStruct X)).map φ) :=
    (sheafifyAdjunction X.presheaf (hStruct X)).unit.naturality φ
  intro z
  obtain ⟨w, hw⟩ := (pstalkHom_toSheafify_bijective Q x).2 z
  obtain ⟨v, hv⟩ := h w
  refine ⟨pstalkHom (toSheafify X.presheaf (hStruct X) P) x v, ?_⟩
  have e := congrArg
    (fun ψ : P ⟶ (forgetFun X).obj ((sheafify X.presheaf (hStruct X)).obj Q) ↦
      pstalkHom ψ x v) hnat
  have l := pstalkHom_comp φ (toSheafify X.presheaf (hStruct X) Q) x v
  have r := pstalkHom_comp (toSheafify X.presheaf (hStruct X) P)
    ((forgetFun X).map ((sheafify X.presheaf (hStruct X)).map φ)) x v
  rw [← r, ← e, l, hv, hw]

section SheafLevel

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory

/-- A morphism of modules is surjective on the stalk at `x`. -/
def SurjStalk {M N : X.Modules} (φ : M ⟶ N) (x : X) : Prop :=
  Function.Surjective (DCAG.ModuleStalk.mapFun φ x)

/-- An isomorphism of modules is bijective on stalks. -/
theorem mapFun_bijective_of_isIso {M N : X.Modules} (φ : M ⟶ N) [IsIso φ] (x : X) :
    Function.Bijective (DCAG.ModuleStalk.mapFun φ x) :=
  Function.bijective_iff_has_inverse.mpr ⟨DCAG.ModuleStalk.mapFun (inv φ) x,
    fun _ ↦ by
      rw [← DCAG.ModuleStalk.mapFun_comp, IsIso.hom_inv_id, DCAG.ModuleStalk.mapFun_id],
    fun _ ↦ by
      rw [← DCAG.ModuleStalk.mapFun_comp, IsIso.inv_hom_id, DCAG.ModuleStalk.mapFun_id]⟩

/-- A morphism with a right inverse is surjective on stalks. -/
theorem surjStalk_of_inv {M N : X.Modules} {e : M ⟶ N} {e' : N ⟶ M} (he : e' ≫ e = 𝟙 N)
    (x : X) : SurjStalk e x := fun z ↦
  ⟨DCAG.ModuleStalk.mapFun e' x z, by
    rw [← DCAG.ModuleStalk.mapFun_comp, he, DCAG.ModuleStalk.mapFun_id]⟩

/-- The composite of two morphisms that are surjective on the stalk at `x` is so. -/
theorem SurjStalk.comp {M N K : X.Modules} {φ : M ⟶ N} {ψ : N ⟶ K} {x : X}
    (hφ : SurjStalk φ x) (hψ : SurjStalk ψ x) : SurjStalk (φ ≫ ψ) x := by
  intro z
  obtain ⟨w, hw⟩ := hψ z
  obtain ⟨v, hv⟩ := hφ w
  exact ⟨v, by rw [DCAG.ModuleStalk.mapFun_comp, hv, hw]⟩

/-- If `φ ≫ e` is surjective on the stalk at `x` and `e` has a left inverse, then `φ` is surjective
on it. -/
theorem SurjStalk.of_comp_right {M N K : X.Modules} (φ : M ⟶ N) {e : N ⟶ K} {e' : K ⟶ N}
    (he : e ≫ e' = 𝟙 N) {x : X} (h : SurjStalk (φ ≫ e) x) : SurjStalk φ x := by
  have hinj : Function.Injective (DCAG.ModuleStalk.mapFun e x) :=
    Function.LeftInverse.injective (g := DCAG.ModuleStalk.mapFun e' x) fun a ↦ by
      rw [← DCAG.ModuleStalk.mapFun_comp, he, DCAG.ModuleStalk.mapFun_id]
  intro z
  obtain ⟨v, hv⟩ := h (DCAG.ModuleStalk.mapFun e x z)
  rw [DCAG.ModuleStalk.mapFun_comp] at hv
  exact ⟨v, hinj hv⟩

/-- If `e ≫ ψ` is surjective on the stalk at `x`, then so is `ψ`. -/
theorem SurjStalk.of_comp_left {M N K : X.Modules} {e : M ⟶ N} (ψ : N ⟶ K) {x : X}
    (h : SurjStalk (e ≫ ψ) x) : SurjStalk ψ x := by
  intro z
  obtain ⟨v, hv⟩ := h z
  exact ⟨DCAG.ModuleStalk.mapFun e x v, by
    rw [← DCAG.ModuleStalk.mapFun_comp]; exact hv⟩

/-- Surjectivity on stalks is invariant under equality of morphisms. -/
theorem surjStalk_congr {M N : X.Modules} {φ ψ : M ⟶ N} (h : φ = ψ) {x : X}
    (hφ : SurjStalk φ x) : SurjStalk ψ x := h ▸ hφ

/-- Sheafification preserves surjectivity on stalks, for morphisms in `X.Modules`. -/
theorem surjStalk_sheafify_map {P Q : PresheafOfModulesOfCommRing.{u} X.presheaf} (φ : P ⟶ Q)
    (x : X) (h : Function.Surjective (pstalkHom φ x)) :
    SurjStalk (M := (sheafify X.presheaf (hStruct X)).obj P)
      (N := (sheafify X.presheaf (hStruct X)).obj Q)
      ((sheafify X.presheaf (hStruct X)).map φ) x :=
  surjective_pstalkHom_sheafify_map φ x h

/-- The sheafification `DCAG.SheafOfModules.Tensor.sheafification` preserves surjectivity on
stalks. -/
theorem surjStalk_sheafification_map {P Q : PresheafOfModulesOfCommRing.{u} X.presheaf}
    (φ : P ⟶ Q) (x : X) (h : Function.Surjective (pstalkHom φ x)) :
    SurjStalk ((DCAG.SheafOfModules.Tensor.sheafification
      ⟨X.presheaf, Presheaf.isSheaf_of_isSheaf_comp _ X.presheaf
        (forget₂ CommRingCat RingCat) (hStruct X)⟩).map φ) x := by
  let e := DCAG.SheafOfModules.Tensor.sheafificationIso.{u, u, u, u}
    ⟨X.presheaf, Presheaf.isSheaf_of_isSheaf_comp _ X.presheaf
      (forget₂ CommRingCat RingCat) (hStruct X)⟩
  exact SurjStalk.of_comp_left _ (surjStalk_congr (e.hom.naturality φ)
    ((surjStalk_sheafify_map φ x h).comp (surjStalk_of_inv (e.inv_hom_id_app Q) x)))

/-- If `f` is surjective on the stalk at `x`, then so is `A ◁ f`. -/
theorem SurjStalk.whiskerLeft (A : X.Modules) {M N : X.Modules} (f : M ⟶ N) {x : X}
    (h : SurjStalk f x) : SurjStalk (A ◁ f) x := by
  set e := DCAG.SheafInternalHom.tensorLeftIso X.presheaf (hStruct X) A with he
  refine SurjStalk.of_comp_right _ (e.hom_inv_id_app N) ?_
  refine surjStalk_congr (e.hom.naturality f).symm ?_
  exact (surjStalk_of_inv (e.inv_hom_id_app M) x).comp
    (surjStalk_sheafification_map (PresheafOfModules.tensorHom (𝟙 A.val) f.val) x
      (pstalkHom_whiskerLeft_surjective A.val f.val x h))

/-- If `f` is surjective on the stalk at `x`, then so is `f ▷ A`. -/
theorem SurjStalk.whiskerRight {M N : X.Modules} (f : M ⟶ N) (A : X.Modules) {x : X}
    (h : SurjStalk f x) : SurjStalk (f ▷ A) x := by
  have hb : A ◁ f = (β_ A M).hom ≫ (f ▷ A) ≫ (β_ A N).inv := by
    rw [← Category.assoc, ← BraidedCategory.braiding_naturality_right A f,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact SurjStalk.of_comp_right _ (β_ A N).inv_hom_id
    (SurjStalk.of_comp_left _ (surjStalk_congr hb (h.whiskerLeft A)))

end SheafLevel

section MulMap

attribute [local instance] DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory

attribute [local implicit_reducible] MonoidalCategory.tensorPow

/-- Multiplication with a section `s` is surjective on the stalk at `x` if `s` is. -/
theorem surjStalk_mulMap (L : X.Modules) (n : ℕ) (s : DCAG.GradedSections.powSections L n)
    (x : X) (h : SurjStalk s x) (m : ℕ) :
    SurjStalk (DCAG.GradedSections.mulMap s m) x := by
  induction m with
  | zero => exact h
  | succ m ih => exact SurjStalk.whiskerRight (DCAG.GradedSections.mulMap s m) L ih

end MulMap

end DCAG.SectionProduct
