/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SchemeAsSpaceYoneda.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeAsSpace

/-!
# The algebraic space of a scheme, through the Yoneda embedding

`AlgebraicGeometry.schemeSpace U` is the algebraic space of a scheme `U` over `S`, its presheaf of
points (Stacks 025Z), and `AlgebraicGeometry.schemeSpaceMap` the morphism induced by a morphism of
schemes. This file is the interface through which consumers use them without unfolding their
definitions: it identifies the underlying presheaf with the representable one by a natural
isomorphism, and describes the morphisms out of and into the algebraic space of a scheme and its
points.

## Main definitions

* `AlgebraicGeometry.schemeSpaceFunctorCompιIso`: the corestricted Yoneda embedding followed by
  the inclusion into presheaves is the Yoneda embedding; its components are
  `AlgebraicGeometry.schemeSpaceIso U : (schemeSpace U).obj ≅ yoneda.obj U`.
* `AlgebraicGeometry.schemeSpaceMap_inj` and `AlgebraicGeometry.schemeSpaceMap_surjective`:
  schemes form a full subcategory of algebraic spaces (the instances `Full` and `Faithful`; the
  bundled `Functor.FullyFaithful` is `AlgebraicGeometry.schemeSpaceFunctorFullyFaithful`, in
  `StacksFrontier/AlgebraicGeometry/Spaces/Topologies/BigPhEtaleSchemeSlices.lean`).

## Main results

* `AlgebraicGeometry.isPullback_schemeSpaceMap_iff`: a square of schemes is cartesian exactly when
  the square of their algebraic spaces is.

## Implementation notes

`AlgebraicGeometry.schemeSpaceFunctorCompιIso` is sealed by `irreducible_def`, so a consumer
of this interface cannot rely on the isomorphism being the identity; the definitions of
`AlgebraicGeometry.schemeSpace` and `AlgebraicGeometry.schemeSpaceMap` are not sealed, since some
consumers still use their definitional form. `AlgebraicGeometry.schemeSpace_eq`,
`AlgebraicGeometry.schemeSpace_obj`
and `AlgebraicGeometry.schemeSpaceMap_hom` record the definitional description, and
`AlgebraicGeometry.schemeSpaceIso_hom_eq_eqToHom` relates the isomorphism to it.

The functoriality lemmas `schemeSpaceMap_comp` and `schemeSpaceMap_injective` live in
`library/AlgebraicSpaceTheory/MorphismsOfAlgebraicSpaces/Quot/CurveFamilies.lean` and
`StacksFrontier/Deformation/Examples/Geometric/CurvesDeformationComparison.lean`; here
`AlgebraicGeometry.schemeSpaceFunctor_map` reduces them to `CategoryTheory.Functor.map_comp` and
`AlgebraicGeometry.schemeSpaceMap_inj`.

## References

* [Stacks Project, Tag 025Z](https://stacks.math.columbia.edu/tag/025Z)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The corestricted Yoneda embedding takes a scheme to its algebraic space. -/
@[simp]
theorem schemeSpaceFunctor_obj (U : BigFppfOver B S hS) :
    (schemeSpaceFunctor B S hS).obj U = schemeSpace U :=
  rfl

/-- The corestricted Yoneda embedding takes a morphism of schemes to the induced morphism of
algebraic spaces. -/
@[simp]
theorem schemeSpaceFunctor_map {U V : BigFppfOver B S hS} (g : U ⟶ V) :
    (schemeSpaceFunctor B S hS).map g = schemeSpaceMap g :=
  rfl

variable (B S hS) in
/-- The corestricted Yoneda embedding followed by the inclusion of algebraic spaces into
presheaves is the Yoneda embedding. Sealed: consumers use it through
`AlgebraicGeometry.schemeSpaceIso` and the naturality lemmas below. -/
irreducible_def schemeSpaceFunctorCompιIso :
    schemeSpaceFunctor B S hS ⋙ ObjectProperty.ι _ ≅ yoneda :=
  NatIso.ofComponents (fun U => Iso.refl (yoneda.obj U)) (fun _ => rfl)

/-- The presheaf underlying the algebraic space of a scheme is the representable presheaf. -/
def schemeSpaceIso (U : BigFppfOver B S hS) : (schemeSpace U).obj ≅ yoneda.obj U :=
  (schemeSpaceFunctorCompιIso B S hS).app U

/-- The component at `U` of `AlgebraicGeometry.schemeSpaceFunctorCompιIso` is
`AlgebraicGeometry.schemeSpaceIso U`. -/
@[simp]
theorem schemeSpaceFunctorCompιIso_hom_app (U : BigFppfOver B S hS) :
    (schemeSpaceFunctorCompιIso B S hS).hom.app U = (schemeSpaceIso U).hom :=
  rfl

/-- The inverse of `AlgebraicGeometry.schemeSpaceFunctorCompιIso` at `U` is the inverse of
`AlgebraicGeometry.schemeSpaceIso U`. -/
@[simp]
theorem schemeSpaceFunctorCompιIso_inv_app (U : BigFppfOver B S hS) :
    (schemeSpaceFunctorCompιIso B S hS).inv.app U = (schemeSpaceIso U).inv :=
  rfl

/-! #### The induced morphism -/

/-- `AlgebraicGeometry.schemeSpaceIso` is natural. -/
@[reassoc (attr := simp)]
theorem schemeSpaceMap_hom_comp_schemeSpaceIso_hom {U V : BigFppfOver B S hS} (g : U ⟶ V) :
    (schemeSpaceMap g).hom ≫ (schemeSpaceIso V).hom = (schemeSpaceIso U).hom ≫ yoneda.map g :=
  (schemeSpaceFunctorCompιIso B S hS).hom.naturality g

/-- `AlgebraicGeometry.schemeSpaceIso` is natural. -/
@[reassoc (attr := simp)]
theorem schemeSpaceIso_inv_comp_schemeSpaceMap_hom {U V : BigFppfOver B S hS} (g : U ⟶ V) :
    (schemeSpaceIso U).inv ≫ (schemeSpaceMap g).hom = yoneda.map g ≫ (schemeSpaceIso V).inv :=
  ((schemeSpaceFunctorCompιIso B S hS).inv.naturality g).symm

/-- The morphism underlying `AlgebraicGeometry.schemeSpaceMap` is the Yoneda image of the
morphism, read through `AlgebraicGeometry.schemeSpaceIso`. -/
theorem schemeSpaceMap_hom_eq {U V : BigFppfOver B S hS} (g : U ⟶ V) :
    (schemeSpaceMap g).hom = (schemeSpaceIso U).hom ≫ yoneda.map g ≫ (schemeSpaceIso V).inv := by
  rw [← schemeSpaceMap_hom_comp_schemeSpaceIso_hom_assoc, Iso.hom_inv_id, Category.comp_id]

/-- The morphism of algebraic spaces induced by a morphism of schemes determines it. -/
@[simp]
theorem schemeSpaceMap_inj {U V : BigFppfOver B S hS} {g g' : U ⟶ V} :
    schemeSpaceMap g = schemeSpaceMap g' ↔ g = g' := by
  refine ⟨fun h => yoneda.map_injective ?_, fun h => h ▸ rfl⟩
  rw [← cancel_mono (schemeSpaceIso V).inv, ← schemeSpaceIso_inv_comp_schemeSpaceMap_hom,
    ← schemeSpaceIso_inv_comp_schemeSpaceMap_hom, h]

/-- Every morphism between the algebraic spaces of two schemes is induced by a morphism of
schemes. -/
theorem schemeSpaceMap_surjective {U V : BigFppfOver B S hS} :
    Function.Surjective (schemeSpaceMap : (U ⟶ V) → (schemeSpace U ⟶ schemeSpace V)) := by
  intro f
  refine ⟨yoneda.preimage ((schemeSpaceIso U).inv ≫ f.hom ≫ (schemeSpaceIso V).hom),
    ObjectProperty.hom_ext _ ?_⟩
  simp [schemeSpaceMap_hom_eq]

/-- Every morphism between the algebraic spaces of two schemes comes from a morphism of schemes. -/
instance : (schemeSpaceFunctor B S hS).Full :=
  ⟨fun f => schemeSpaceMap_surjective f⟩

/-- A morphism of schemes is determined by the induced morphism of algebraic spaces. -/
instance : (schemeSpaceFunctor B S hS).Faithful :=
  ⟨fun h => schemeSpaceMap_inj.mp h⟩

/-- The morphism of algebraic spaces induced by a morphism of schemes is an isomorphism exactly
when the morphism of schemes is. -/
theorem isIso_schemeSpaceMap_iff {U V : BigFppfOver B S hS} (g : U ⟶ V) :
    IsIso (schemeSpaceMap g) ↔ IsIso g :=
  ⟨fun h =>
    have : IsIso ((schemeSpaceFunctor B S hS).map g) := h
    isIso_of_fully_faithful (schemeSpaceFunctor B S hS) g,
    fun _ => inferInstanceAs (IsIso ((schemeSpaceFunctor B S hS).map g))⟩

/-! #### Morphisms out of and into the algebraic space of a scheme -/

/-! #### Points -/

/-! ### Fibre products -/

/-- A square of schemes over `S` is cartesian exactly when the square of their algebraic spaces
is cartesian as a square of presheaves. -/
theorem isPullback_schemeSpaceMap_hom_iff {P U V W : BigFppfOver B S hS} {fst : P ⟶ U}
    {snd : P ⟶ V} {f : U ⟶ W} {g : V ⟶ W} :
    IsPullback (schemeSpaceMap fst).hom (schemeSpaceMap snd).hom (schemeSpaceMap f).hom
      (schemeSpaceMap g).hom ↔ IsPullback fst snd f g := by
  refine ⟨fun h => ?_, fun h => (h.map yoneda).of_iso (schemeSpaceIso P).symm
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

/-- A square of schemes over `S` is cartesian exactly when the square of their algebraic spaces
is cartesian. -/
theorem isPullback_schemeSpaceMap_iff {P U V W : BigFppfOver B S hS} {fst : P ⟶ U}
    {snd : P ⟶ V} {f : U ⟶ W} {g : V ⟶ W} :
    IsPullback (schemeSpaceMap fst) (schemeSpaceMap snd) (schemeSpaceMap f) (schemeSpaceMap g) ↔
      IsPullback fst snd f g := by
  rw [← isPullback_schemeSpaceMap_hom_iff]
  exact ⟨fun h => AlgebraicSpaces.isPullback_hom B S hS h,
    fun h => IsPullback.of_map_of_faithful (ObjectProperty.ι _) (f := schemeSpaceMap fst)
      (g := schemeSpaceMap snd) (h := schemeSpaceMap f) (i := schemeSpaceMap g) h⟩

end AlgebraicGeometry

end
