/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Presheaf/WellPowered.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Submodule
public import Mathlib.CategoryTheory.Subobject.WellPowered

/-!
# Presheaves of modules are well-powered

The subobjects of a presheaf of modules are its families of submodules that are stable under
restriction. The universes of the site, the rings and the modules are independent, while Mathlib's
`PresheafOfModules.wellPowered` has one universe.

## Main definitions

* `PresheafOfModules.subobjectSubmodule`: this bijection.

## Main results

* `PresheafOfModules.wellPowered'`: presheaves of modules are well-powered.

## References

This is the smallness input to [Stacks Project, Tag 040B](https://stacks.math.columbia.edu/tag/040B)
(the isomorphism classes of invertible modules on a ringed site form a set), whose site, morphism
and section universes are independent; see also [Stacks Project, Tag
01CW](https://stacks.math.columbia.edu/tag/01CW).
-/

@[expose] public section

universe v v₁ u₁ u

open CategoryTheory Limits

namespace PresheafOfModules

variable {C : Type u₁} [Category.{v₁} C] {R : Cᵒᵖ ⥤ RingCat.{u}}

section Range

variable {M₀ M₁ M₂ M : PresheafOfModules.{v} R}

/-- The family of pointwise ranges of a morphism of presheaves of modules. -/
def Submodule.range (f : M₁ ⟶ M₂) : M₂.Submodule where
  obj X := LinearMap.range (Hom.app f X).hom
  map {_ _} g := by
    rintro x ⟨p, rfl⟩
    exact ⟨M₁.map g p, by simpa using naturality_apply f g p⟩

/-- The value of `Submodule.range f` at `X` is the range of `f` at `X`. -/
@[simp]
lemma Submodule.range_obj (f : M₁ ⟶ M₂) (X : Cᵒᵖ) :
    (Submodule.range f).obj X = LinearMap.range (Hom.app f X).hom :=
  rfl

/-- The range of the inclusion `N.ι` of a submodule `N` is `N` itself. -/
@[simp]
lemma Submodule.range_ι (N : M.Submodule) : Submodule.range N.ι = N := by
  refine Submodule.ext fun X => ?_
  rw [Submodule.range_obj,
    show (Hom.app N.ι X).hom = (N.obj X).subtype from rfl]
  exact _root_.Submodule.range_subtype _

/-- The range of a composite `f ≫ g` is contained in the range of `g`. -/
lemma Submodule.range_comp_le (f : M₁ ⟶ M₂) (g : M₂ ⟶ M) :
    Submodule.range (f ≫ g) ≤ Submodule.range g := fun X => by
  simpa only [Submodule.range_obj, comp_app, ModuleCat.hom_comp] using
    LinearMap.range_comp_le_range (Hom.app f X).hom (Hom.app g X).hom

/-- Precomposing with an isomorphism does not change the range. -/
lemma Submodule.range_isIso_comp (i : M₀ ⟶ M₁) [IsIso i] (g : M₁ ⟶ M) :
    Submodule.range (i ≫ g) = Submodule.range g := by
  refine Submodule.ext fun X => ?_
  rw [Submodule.range_obj, Submodule.range_obj, comp_app, ModuleCat.hom_comp,
    LinearMap.range_comp, LinearMap.range_eq_top.2 (surjective_of_epi i X),
    _root_.Submodule.map_top]

end Range

section FactorThru

variable {M₁ M₂ M : PresheafOfModules.{v} R} (f : M₁ ⟶ M) (g : M₂ ⟶ M) [Mono g]
  (h : Submodule.range f ≤ Submodule.range g)

/-- The value at `X` of the factorization of `f` through the monomorphism `g`. -/
noncomputable def factorThruApp (X : Cᵒᵖ) : M₁.obj X ⟶ M₂.obj X :=
  ModuleCat.ofHom
    ((LinearEquiv.ofInjective (Hom.app g X).hom (injective_of_mono g X)).symm.toLinearMap ∘ₗ
      LinearMap.codRestrict _ (Hom.app f X).hom fun a => h X ⟨a, rfl⟩)

/-- The component `factorThruApp f g h X` composed with `g` at `X` is `f` at `X`. -/
@[simp]
lemma app_factorThruApp (X : Cᵒᵖ) (a : M₁.obj X) :
    Hom.app g X (factorThruApp f g h X a) = Hom.app f X a :=
  congrArg Subtype.val
    ((LinearEquiv.ofInjective (Hom.app g X).hom (injective_of_mono g X)).apply_symm_apply
      (LinearMap.codRestrict _ (Hom.app f X).hom (fun a => h X ⟨a, rfl⟩) a))

/-- The components `factorThruApp f g h` commute with the restriction maps of `M₁` and `M₂`. -/
lemma factorThruApp_naturality {X Y : Cᵒᵖ} (u : X ⟶ Y) (a : M₁.obj X) :
    factorThruApp f g h Y (M₁.map u a) = M₂.map u (factorThruApp f g h X a) :=
  injective_of_mono g Y
    ((app_factorThruApp f g h Y (M₁.map u a)).trans
      ((naturality_apply f u a).trans
        ((congrArg (fun z : M.obj X => M.map u z) (app_factorThruApp f g h X a)).symm.trans
          (naturality_apply g u (factorThruApp f g h X a)).symm)))

/-- The factorization of `f : M₁ ⟶ M` through a monomorphism `g : M₂ ⟶ M` whose pointwise
ranges contain those of `f`. -/
noncomputable def factorThru : M₁ ⟶ M₂ where
  app := factorThruApp f g h
  naturality u := by
    ext a
    exact factorThruApp_naturality f g h u a

/-- The factorization `factorThru f g h` composed with `g` is `f`. -/
@[reassoc (attr := simp)]
lemma factorThru_comp : factorThru f g h ≫ g = f := by
  ext X a
  exact app_factorThruApp f g h X a

end FactorThru

section Subobject

variable {M : PresheafOfModules.{v} R}

/-- Two subobjects are comparable if and only if the images of their monomorphisms are. -/
lemma mk_le_mk_iff_range_le {M₁ M₂ : PresheafOfModules.{v} R} (f : M₁ ⟶ M) (g : M₂ ⟶ M)
    [Mono f] [Mono g] :
    Subobject.mk f ≤ Subobject.mk g ↔ Submodule.range f ≤ Submodule.range g :=
  ⟨fun hle =>
      (congrArg Submodule.range (Subobject.ofMkLEMk_comp hle)).symm.trans_le
        (Submodule.range_comp_le (Subobject.ofMkLEMk f g hle) g),
    fun hle => Subobject.mk_le_mk_of_comm _ (factorThru_comp f g hle)⟩

/-- The arrow of the subobject `Subobject.mk f` has the same range as the monomorphism `f`. -/
@[simp]
lemma Submodule.range_mk_arrow {M₁ : PresheafOfModules.{v} R} (f : M₁ ⟶ M) [Mono f] :
    Submodule.range (Subobject.mk f).arrow = Submodule.range f :=
  (Submodule.range_isIso_comp (Subobject.underlyingIso f).inv (Subobject.mk f).arrow).symm.trans
    (congrArg Submodule.range (Subobject.underlyingIso_arrow f))

/-- The subobjects of `M` are the families of submodules that are stable under restriction. -/
noncomputable def subobjectSubmodule (M : PresheafOfModules.{v} R) :
    Subobject M ≃o M.Submodule where
  toFun P := Submodule.range P.arrow
  invFun N := Subobject.mk N.ι
  left_inv P :=
    Eq.trans
      (le_antisymm ((mk_le_mk_iff_range_le _ _).2 (by simp))
        ((mk_le_mk_iff_range_le _ _).2 (by simp)))
      (Subobject.mk_arrow P)
  right_inv N := by simp
  map_rel_iff' {P Q} :=
    (mk_le_mk_iff_range_le P.arrow Q.arrow).symm.trans
      (by rw [Subobject.mk_arrow, Subobject.mk_arrow])

/-- The category of presheaves of modules is well-powered. -/
instance wellPowered' : WellPowered.{max u₁ v} (PresheafOfModules.{v} R) where
  subobject_small M := small_of_injective (subobjectSubmodule M).injective

end Subobject

end PresheafOfModules
