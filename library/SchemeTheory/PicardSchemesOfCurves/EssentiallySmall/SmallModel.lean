/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Picard/EssentiallySmall/SmallModel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; revised, and without the
declarations that this library does not need; docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.CategoryTheory.ObjectProperty.Small

/-!
# Smallness of a class of sheaves of modules from a bound on its sections

Let `R` be a sheaf of rings on a site `(C, J)`. A class of sheaves of `R`-modules is essentially
small if there are sets `T X`, for the objects `X` of the site, such that the sections `L(X)` of
every member `L` of the class inject into `T X`: the images of the sections, with the addition, the
scalar multiplication and the restriction maps, determine `L` up to isomorphism.

## Main definitions

* `DCAG.SheafOfModules.SmallModel.RawModel`: subsets of the sets `T X` with functions in the place
  of the addition, the scalar multiplication and the restriction maps.
* `DCAG.SheafOfModules.SmallModel.RawModel.Realizes`: a presheaf of modules is isomorphic to such
  data.

## Main results

* `DCAG.SheafOfModules.essentiallySmall_of_exists_injective_sections`: a class of sheaves of
  modules with bounded sections is essentially small.
* `DCAG.SheafOfModules.locallySmall`: the category of sheaves of modules is locally small.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

universe t v u w

namespace DCAG.SheafOfModules

namespace SmallModel

variable {C : Type u} [Category.{v} C] {R : Cᵒᵖ ⥤ RingCat.{w}} {T : Cᵒᵖ → Type t}

/-- Subsets of the sets `T X` with functions in the place of the addition, the scalar multiplication
and the restriction maps of a presheaf of `R`-modules. No axioms are required. -/
structure RawModel (R : Cᵒᵖ ⥤ RingCat.{w}) (T : Cᵒᵖ → Type t) where
  /-- The set of sections over each object. -/
  carrier : ∀ X : Cᵒᵖ, Set (T X)
  /-- The addition of sections. -/
  add : ∀ X : Cᵒᵖ, carrier X → carrier X → carrier X
  /-- The scalar multiplication on sections. -/
  smul : ∀ X : Cᵒᵖ, R.obj X → carrier X → carrier X
  /-- The restriction maps. -/
  res : ∀ {X Y : Cᵒᵖ}, (X ⟶ Y) → carrier X → carrier Y

/-- A presheaf of modules `M` is *realized* by `d` if there are bijections from the sections of `M`
to the subsets of `d` that are compatible with addition, scalar multiplication and restriction. -/
def RawModel.Realizes (d : RawModel R T) (M : PresheafOfModules.{w} R) : Prop :=
  ∃ e : ∀ X : Cᵒᵖ, (M.obj X) ≃ (d.carrier X),
    (∀ (X : Cᵒᵖ) (a b : M.obj X), e X (a + b) = d.add X (e X a) (e X b)) ∧
    (∀ (X : Cᵒᵖ) (r : R.obj X) (a : M.obj X), e X (r • a) = d.smul X r (e X a)) ∧
    (∀ (X Y : Cᵒᵖ) (f : X ⟶ Y) (a : M.obj X), e Y (M.map f a) = d.res f (e X a))

/-- Two presheaves of modules that are realized by the same data are isomorphic. -/
theorem RawModel.nonempty_iso {d : RawModel R T} {M N : PresheafOfModules.{w} R}
    (hM : d.Realizes M) (hN : d.Realizes N) : Nonempty (M ≅ N) := by
  obtain ⟨e, hadd, hsmul, hres⟩ := hM
  obtain ⟨e', hadd', hsmul', hres'⟩ := hN
  refine ⟨PresheafOfModules.isoMk (fun X ↦ LinearEquiv.toModuleIso
    { (e X).trans (e' X).symm with
      map_add' a b := (e' X).injective (by simp [hadd, hadd'])
      map_smul' r a := (e' X).injective (by simp [hsmul, hsmul']) }) fun X Y f ↦ ?_⟩
  refine ModuleCat.hom_ext (LinearMap.ext fun a ↦ (e' Y).injective ?_)
  change e' Y ((e' Y).symm (e Y (M.map f a))) = e' Y (N.map f ((e' X).symm (e X a)))
  rw [Equiv.apply_symm_apply, hres, hres', Equiv.apply_symm_apply]

/-- A presheaf of modules whose sections over every `X` inject into `T X` is realized by some
data. -/
theorem exists_realizes {M : PresheafOfModules.{w} R}
    (h : ∀ X : Cᵒᵖ, ∃ f : M.obj X → T X, Function.Injective f) :
    ∃ d : RawModel R T, d.Realizes M := by
  choose f hf using h
  let e : ∀ X, M.obj X ≃ Set.range (f X) := fun X ↦ Equiv.ofInjective (f X) (hf X)
  refine ⟨{ carrier := fun X ↦ Set.range (f X)
            add := fun X a b ↦ e X ((e X).symm a + (e X).symm b)
            smul := fun X r a ↦ e X (r • (e X).symm a)
            res := fun {X Y} g a ↦ e Y (M.map g ((e X).symm a)) }, e, ?_, ?_, ?_⟩
  · intro X a b; simp
  · intro X r a; simp
  · intro X Y g a; simp

end SmallModel

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

open SmallModel in
/-- **A class of sheaves of modules with bounded sections is essentially small**: here the sections
over `X` of all members of the class inject into the set `T X`. -/
theorem essentiallySmall_of_exists_injective_sections
    {R : Sheaf J RingCat.{w}} (P : ObjectProperty (SheafOfModules.{w} R))
    (T : Cᵒᵖ → Type t)
    (h : ∀ L : SheafOfModules.{w} R, P L → ∀ X : Cᵒᵖ,
      ∃ f : L.val.obj X → T X, Function.Injective f) :
    ObjectProperty.EssentiallySmall.{max u v w t} P := by
  let ι := {d : RawModel R.obj T // ∃ L : SheafOfModules.{w} R, P L ∧ d.Realizes L.val}
  refine ⟨ObjectProperty.ofObj fun d : ι ↦ d.2.choose, inferInstance, fun L hL ↦ ?_⟩
  obtain ⟨d, hd⟩ := exists_realizes (h L hL)
  let i : ι := ⟨d, L, hL, hd⟩
  obtain ⟨e⟩ := RawModel.nonempty_iso hd i.2.choose_spec.2
  exact ⟨_, ⟨i⟩, ⟨(SheafOfModules.fullyFaithfulForget R).preimageIso e⟩⟩

/-- The category of sheaves of modules on a site with objects in `Type u`, morphisms in `Type v` and
sections in `Type w` is locally `max u v w`-small. -/
theorem locallySmall {R : Sheaf J RingCat.{w}} :
    LocallySmall.{max u v w} (SheafOfModules.{w} R) where
  hom_small X Y := small_of_injective
    (f := fun (f : X ⟶ Y) ↦ fun (Z : Cᵒᵖ) (a : X.val.obj Z) ↦ (f.val.app Z a : Y.val.obj Z))
    (fun _ _ hfg ↦ SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun Z ↦
      ModuleCat.hom_ext (LinearMap.ext fun a ↦ congrFun (congrFun hfg Z) a)))

end DCAG.SheafOfModules

end
