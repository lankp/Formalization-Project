/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/MeromorphicQuasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.ModulesOnSites.MixedUniverseTensor
public import Preliminaries.ModulesOnSites.Presheaf.CartesianRestriction
public import Preliminaries.Topology.Irreducible.GenericPoints
public import Preliminaries.Topology.Sober.Generization

/-!
# Raising the universe of rings and of cartesian presheaves of modules

## Main definitions

* `CommRingCat.uliftFunctor` is the functor that raises the universe of commutative rings.
* `DCAG.PresheafOfModules.algModule` is the presheaf of `R`-modules underlying a presheaf of
  `R`-algebras.

## Main results

* `CategoryTheory.Presheaf.isSheaf_of_isSheaf_forget_commRingCat`: a presheaf of commutative rings
  is a sheaf if its presheaf of sets is one, for any universe of the rings.
* `DCAG.PresheafOfModules.isIso_restrictionBaseChange_uliftSections`: raising the universe of the
  sections of a presheaf of modules preserves the bijectivity of base change comparisons.

## Implementation notes

Mathlib's `CategoryTheory.Presheaf.isSheaf_iff_isSheaf_forget` asks the category of rings for limits
of the size of the site. The small étale site of an algebraic space is one universe above its rings.

## References

* [Stacks Project, Tag 0EN6](https://stacks.math.columbia.edu/tag/0EN6)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct

universe t u v r

/-! ### The universe lift of commutative rings -/

namespace CommRingCat

/-- The functor that raises the universe of commutative rings. -/
def uliftFunctor : CommRingCat.{u} ⥤ CommRingCat.{max u t} where
  obj R := CommRingCat.of (ULift.{t} R)
  map f := CommRingCat.ofHom f.hom.ulift
  map_id _ := by ext x; rfl
  map_comp _ _ := by ext x; rfl

/-- The universe lift of commutative rings is fully faithful. -/
def fullyFaithfulUliftFunctor : (uliftFunctor.{t, u}).FullyFaithful where
  preimage {_ _} f := CommRingCat.ofHom
    ((ULift.ringEquiv.toRingHom.comp f.hom).comp ULift.ringEquiv.symm.toRingHom)
  map_preimage {_ _} f := by ext x; rfl
  preimage_map {_ _} f := by ext x; rfl

/-- The universe lift of commutative rings is full. -/
instance : (uliftFunctor.{t, u}).Full := fullyFaithfulUliftFunctor.full

/-- The universe lift of commutative rings is faithful. -/
instance : (uliftFunctor.{t, u}).Faithful := fullyFaithfulUliftFunctor.faithful

end CommRingCat

namespace CategoryTheory.Presheaf

/-- A presheaf of commutative rings on a site is a sheaf if its underlying presheaf of sets is one.
The rings can lie in a universe below that of the site. -/
theorem isSheaf_of_isSheaf_forget_commRingCat {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) (Q : Cᵒᵖ ⥤ CommRingCat.{r})
    (h : Presieve.IsSheaf J (Q ⋙ forget CommRingCat.{r})) : Presheaf.IsSheaf J Q := by
  refine Presheaf.isSheaf_of_isSheaf_comp J Q (CommRingCat.uliftFunctor.{max u v, r}) ?_
  rw [Presheaf.isSheaf_iff_isSheaf_comp J _ (forget CommRingCat.{max r u v})]
  refine (isSheaf_iff_isSheaf_of_type _ _).2 ?_
  have e : (Q ⋙ CommRingCat.uliftFunctor.{max u v, r}) ⋙ forget CommRingCat.{max r u v} ≅
      (Q ⋙ forget CommRingCat.{r}) ⋙ uliftFunctor.{max u v, r} :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)
  refine Presieve.isSheaf_iso J e.symm ?_
  rwa [Presieve.isSheaf_comp_uliftFunctor_iff]

end CategoryTheory.Presheaf

/-! ### Presheaves of modules -/

namespace DCAG.PresheafOfModules

variable {C : Type u} [Category.{v} C] (R A : Cᵒᵖ ⥤ CommRingCat.{r}) (α : R ⟶ A)

/-- The presheaf of `R`-modules underlying a presheaf of commutative `R`-algebras. -/
noncomputable abbrev algModule :
    PresheafOfModules.{r} (R ⋙ forget₂ CommRingCat.{r} RingCat.{r}) :=
  (PresheafOfModules.restrictScalars
      (Functor.whiskerRight α (forget₂ CommRingCat.{r} RingCat.{r}))).obj
    (PresheafOfModules.unit (A ⋙ forget₂ CommRingCat.{r} RingCat.{r}))

universe m

/-- Raising the universe of the sections preserves being cartesian over a morphism. -/
theorem isIso_restrictionBaseChange_uliftSections
    {C : Type u} [Category.{v} C] {R : Cᵒᵖ ⥤ CommRingCat.{r}}
    (M : PresheafOfModules.{max m r} (R ⋙ forget₂ CommRingCat RingCat))
    {X Y : Cᵒᵖ} (f : X ⟶ Y)
    (h : IsIso (restrictionBaseChange.{u, v, r, m} M f)) :
    IsIso (restrictionBaseChange.{u, v, r, max t m} (M.uliftSections.{t}) f) := by
  have hb : Function.Bijective (restrictionBaseChange.{u, v, r, m} M f) := by
    have := h
    exact ConcreteCategory.bijective_of_isIso _
  let _ : Algebra (R.obj X) (R.obj Y) := (R.map f).hom.toAlgebra
  let d : ULift.{t} (M.obj Y) ≃ₗ[R.obj Y] (M.obj Y) := ULift.moduleEquiv
  let e : TensorProduct (R.obj X) (R.obj Y) (ULift.{t} (M.obj X)) ≃ₗ[R.obj Y]
      TensorProduct (R.obj X) (R.obj Y) (M.obj X) :=
    TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl (R.obj Y) (R.obj Y))
      ULift.moduleEquiv
  let L : TensorProduct (R.obj X) (R.obj Y) (ULift.{t} (M.obj X)) →ₗ[R.obj Y] (M.obj Y) :=
    d.toLinearMap ∘ₗ (restrictionBaseChange.{u, v, r, max t m} (M.uliftSections.{t}) f).hom
  let L' : TensorProduct (R.obj X) (R.obj Y) (ULift.{t} (M.obj X)) →ₗ[R.obj Y] (M.obj Y) :=
    (restrictionBaseChange.{u, v, r, m} M f).hom ∘ₗ e.toLinearMap
  have key (z) : L z = L' z := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul b x =>
      exact ((congrArg d (restrictionBaseChange_tmul.{u, v, r, max t m}
        (M.uliftSections.{t}) f b x)).trans (map_smul d b _)).trans
        (restrictionBaseChange_tmul.{u, v, r, m} M f b (ULift.down x)).symm
  have hfun : ⇑(restrictionBaseChange.{u, v, r, max t m} (M.uliftSections.{t}) f) =
      d.symm ∘ restrictionBaseChange.{u, v, r, m} M f ∘ e :=
    funext fun z ↦ (d.symm_apply_eq.2 (key z).symm).symm
  exact (ConcreteCategory.isIso_iff_bijective _).mpr
    (hfun ▸ d.symm.bijective.comp (hb.comp e.bijective))

end DCAG.PresheafOfModules

end
