/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SchemeAsSpaceYoneda.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.CategoryTheory.Sites.Subcanonical
public import SchemeTheory.TopologiesOnSchemes.Smooth.BigSite
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeAsSpace

/-!
# The algebraic space of a scheme and the Yoneda embedding

The algebraic space `schemeSpace U` of a scheme `U` over `S` is the presheaf `h_U`.

## Main definitions

* `AlgebraicGeometry.schemeSpaceFunctorCompιIso`: the functor `U ↦ schemeSpace U` followed by the
  inclusion into presheaves is the Yoneda embedding.
* `AlgebraicGeometry.schemeSpaceIso`: its component `(schemeSpace U).obj ≅ h_U`.

## Main results

* `AlgebraicGeometry.schemeSpaceMap_inj`, `AlgebraicGeometry.schemeSpaceMap_surjective`: the functor
  is fully faithful.
* `AlgebraicGeometry.isPullback_schemeSpaceMap_iff`: it preserves and reflects cartesian squares.

## Implementation notes

`schemeSpaceFunctorCompιIso` is irreducible: its components are identities only by the
definition of `schemeSpace`, on which no proof relies.

## References

* [Stacks Project, Tag 025Z](https://stacks.math.columbia.edu/tag/025Z)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The value of `schemeSpaceFunctor` at a scheme. -/
@[simp]
theorem schemeSpaceFunctor_obj (U : BigFppfOver B S hS) :
    (schemeSpaceFunctor B S hS).obj U = schemeSpace U :=
  rfl

/-- The value of `schemeSpaceFunctor` at a morphism of schemes. -/
@[simp]
theorem schemeSpaceFunctor_map {U V : BigFppfOver B S hS} (g : U ⟶ V) :
    (schemeSpaceFunctor B S hS).map g = schemeSpaceMap g :=
  rfl

variable (B S hS) in
/-- The functor `U ↦ schemeSpace U` followed by the inclusion into presheaves is the Yoneda
embedding. -/
irreducible_def schemeSpaceFunctorCompιIso :
    schemeSpaceFunctor B S hS ⋙ ObjectProperty.ι _ ≅ yoneda :=
  NatIso.ofComponents (fun U ↦ Iso.refl (yoneda.obj U)) (fun _ ↦ rfl)

/-- The presheaf underlying the algebraic space of `U` is `h_U`. -/
def schemeSpaceIso (U : BigFppfOver B S hS) : (schemeSpace U).obj ≅ yoneda.obj U :=
  (schemeSpaceFunctorCompιIso B S hS).app U

/-- The component of `schemeSpaceFunctorCompιIso` at `U` is `schemeSpaceIso U`. -/
@[simp]
theorem schemeSpaceFunctorCompιIso_hom_app (U : BigFppfOver B S hS) :
    (schemeSpaceFunctorCompιIso B S hS).hom.app U = (schemeSpaceIso U).hom :=
  rfl

/-- The component of the inverse of `schemeSpaceFunctorCompιIso` at `U` is that of
`schemeSpaceIso U`. -/
@[simp]
theorem schemeSpaceFunctorCompιIso_inv_app (U : BigFppfOver B S hS) :
    (schemeSpaceFunctorCompιIso B S hS).inv.app U = (schemeSpaceIso U).inv :=
  rfl

/-- The isomorphism `schemeSpaceIso` is natural. -/
@[reassoc (attr := simp)]
theorem schemeSpaceMap_hom_comp_schemeSpaceIso_hom {U V : BigFppfOver B S hS} (g : U ⟶ V) :
    (schemeSpaceMap g).hom ≫ (schemeSpaceIso V).hom = (schemeSpaceIso U).hom ≫ yoneda.map g :=
  (schemeSpaceFunctorCompιIso B S hS).hom.naturality g

/-- The inverse of `schemeSpaceIso` is natural. -/
@[reassoc (attr := simp)]
theorem schemeSpaceIso_inv_comp_schemeSpaceMap_hom {U V : BigFppfOver B S hS} (g : U ⟶ V) :
    (schemeSpaceIso U).inv ≫ (schemeSpaceMap g).hom = yoneda.map g ≫ (schemeSpaceIso V).inv :=
  ((schemeSpaceFunctorCompιIso B S hS).inv.naturality g).symm

/-- The morphism of presheaves underlying `schemeSpaceMap g` is `h_g`, up to `schemeSpaceIso`. -/
theorem schemeSpaceMap_hom_eq {U V : BigFppfOver B S hS} (g : U ⟶ V) :
    (schemeSpaceMap g).hom = (schemeSpaceIso U).hom ≫ yoneda.map g ≫ (schemeSpaceIso V).inv := by
  rw [← schemeSpaceMap_hom_comp_schemeSpaceIso_hom_assoc, Iso.hom_inv_id, Category.comp_id]

/-- A morphism of schemes is determined by the morphism of their algebraic spaces. -/
@[simp]
theorem schemeSpaceMap_inj {U V : BigFppfOver B S hS} {g g' : U ⟶ V} :
    schemeSpaceMap g = schemeSpaceMap g' ↔ g = g' := by
  refine ⟨fun h ↦ yoneda.map_injective ?_, fun h ↦ h ▸ rfl⟩
  rw [← cancel_mono (schemeSpaceIso V).inv, ← schemeSpaceIso_inv_comp_schemeSpaceMap_hom,
    ← schemeSpaceIso_inv_comp_schemeSpaceMap_hom, h]

/-- Every morphism between the algebraic spaces of two schemes comes from a morphism of schemes. -/
theorem schemeSpaceMap_surjective {U V : BigFppfOver B S hS} :
    Function.Surjective (schemeSpaceMap : (U ⟶ V) → (schemeSpace U ⟶ schemeSpace V)) := by
  intro f
  refine ⟨yoneda.preimage ((schemeSpaceIso U).inv ≫ f.hom ≫ (schemeSpaceIso V).hom),
    ObjectProperty.hom_ext _ ?_⟩
  simp [schemeSpaceMap_hom_eq]

instance : (schemeSpaceFunctor B S hS).Full :=
  ⟨fun f ↦ schemeSpaceMap_surjective f⟩

instance : (schemeSpaceFunctor B S hS).Faithful :=
  ⟨fun h ↦ schemeSpaceMap_inj.mp h⟩

/-- A morphism of schemes is an isomorphism if and only if the morphism of their algebraic spaces is
one. -/
theorem isIso_schemeSpaceMap_iff {U V : BigFppfOver B S hS} (g : U ⟶ V) :
    IsIso (schemeSpaceMap g) ↔ IsIso g :=
  ⟨fun h ↦
    have : IsIso ((schemeSpaceFunctor B S hS).map g) := h
    isIso_of_fully_faithful (schemeSpaceFunctor B S hS) g,
    fun _ ↦ inferInstanceAs (IsIso ((schemeSpaceFunctor B S hS).map g))⟩

/-- A square of schemes over `S` is cartesian if and only if the square of the presheaves of their
algebraic spaces is. -/
theorem isPullback_schemeSpaceMap_hom_iff {P U V W : BigFppfOver B S hS} {fst : P ⟶ U}
    {snd : P ⟶ V} {f : U ⟶ W} {g : V ⟶ W} :
    IsPullback (schemeSpaceMap fst).hom (schemeSpaceMap snd).hom (schemeSpaceMap f).hom
      (schemeSpaceMap g).hom ↔ IsPullback fst snd f g := by
  refine ⟨fun h ↦ ?_, fun h ↦ (h.map yoneda).of_iso (schemeSpaceIso P).symm
    (schemeSpaceIso U).symm (schemeSpaceIso V).symm (schemeSpaceIso W).symm
    (schemeSpaceIso_inv_comp_schemeSpaceMap_hom fst).symm
    (schemeSpaceIso_inv_comp_schemeSpaceMap_hom snd).symm
    (schemeSpaceIso_inv_comp_schemeSpaceMap_hom f).symm
    (schemeSpaceIso_inv_comp_schemeSpaceMap_hom g).symm⟩
  exact (h.of_iso (schemeSpaceIso P) (schemeSpaceIso U) (schemeSpaceIso V) (schemeSpaceIso W)
    (schemeSpaceMap_hom_comp_schemeSpaceIso_hom fst)
    (schemeSpaceMap_hom_comp_schemeSpaceIso_hom snd)
    (schemeSpaceMap_hom_comp_schemeSpaceIso_hom f)
    (schemeSpaceMap_hom_comp_schemeSpaceIso_hom g)).of_map_of_faithful yoneda

/-- A square of schemes over `S` is cartesian if and only if the square of their algebraic spaces
is. -/
theorem isPullback_schemeSpaceMap_iff {P U V W : BigFppfOver B S hS} {fst : P ⟶ U}
    {snd : P ⟶ V} {f : U ⟶ W} {g : V ⟶ W} :
    IsPullback (schemeSpaceMap fst) (schemeSpaceMap snd) (schemeSpaceMap f) (schemeSpaceMap g) ↔
      IsPullback fst snd f g := by
  rw [← isPullback_schemeSpaceMap_hom_iff]
  exact ⟨fun h ↦ AlgebraicSpaces.isPullback_hom B S hS h,
    fun h ↦ IsPullback.of_map_of_faithful (ObjectProperty.ι _) (f := schemeSpaceMap fst)
      (g := schemeSpaceMap snd) (h := schemeSpaceMap f) (i := schemeSpaceMap g) h⟩

end AlgebraicGeometry
