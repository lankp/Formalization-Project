/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Groupoids/EtaleLocalizationStabilizerPart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.More.Splittings
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.SplittingSituations
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import SchemeTheory.MoreOnGroupoidSchemes.SliceSituation
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.Defs

/-!
# Finite sets of quasi-finite points of a fibre

A finite set of points of a fibre at each of which the morphism is quasi-finite is open and closed
in the fibre, and the open subscheme it cuts out is finite over the residue field.

Étale localization of a groupoid scheme `(U, R, s, t, c)` at a point `u` of `U` uses this for the
fibre of `s` over `u`.  The finite set consists of the arrows from `u` to itself (Stacks 04RL), or
of those that underlie the points of the stabilizer over `u` (Stacks 0DTB).

## Main results

* `AlgebraicGeometry.isClopen_singleton_fiber_of_quasiFiniteAt`: a point of a fibre at which the
  morphism is quasi-finite is an open and closed point of that fibre.
* `AlgebraicGeometry.exists_fiberOpens_of_finite_of_quasiFiniteAt`: a finite set of points of a
  fibre at each of which the morphism is quasi-finite is open and closed, and the open subscheme
  of the fibre it cuts out is finite over the residue field.

## Implementation notes

Quasi-finiteness of `f` at `x` gives openness of the singleton `{x}` inside the fibre
`f.fiber (f x)` by `AlgebraicGeometry.Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber`.
Transporting that to the fibre `f.fiber y` over a point `y` with `f x = y` is done through the
homeomorphism `AlgebraicGeometry.Scheme.Hom.fiberHomeo` onto the set-theoretic preimage, where
the two fibres become the same set.  Finiteness over the residue field is then
`AlgebraicGeometry.IsFinite.of_locallyQuasiFinite`: the open subscheme has finitely many points,
each of them open, so it is discrete and quasi-compact over the residue field.

## References

* [Stacks Project, Tag 04RK](https://stacks.math.columbia.edu/tag/04RK)
* [Stacks Project, Tag 04RL](https://stacks.math.columbia.edu/tag/04RL)
* [Stacks Project, Tag 0DTB](https://stacks.math.columbia.edu/tag/0DTB)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}}

/-- A homeomorphism carries open and closed subsets to open and closed subsets. -/
private theorem isClopen_image_homeomorph {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] (h : α ≃ₜ β) {s : Set α} : IsClopen (h '' s) ↔ IsClopen s :=
  ⟨fun hc => ⟨h.isClosed_image.mp hc.1, h.isOpen_image.mp hc.2⟩,
    fun hc => ⟨h.isClosed_image.mpr hc.1, h.isOpen_image.mpr hc.2⟩⟩

/-- A point of the fibre of `f` over `y` at which `f` is quasi-finite is an open and closed
point of that fibre. -/
theorem isClopen_singleton_fiber_of_quasiFiniteAt (f : X ⟶ Y) [LocallyOfFiniteType f] (y : Y)
    (x : f.fiber y) (hx : f.QuasiFiniteAt (f.fiberι y x)) :
    IsClopen ({x} : Set (f.fiber y)) := by
  have hfx : f (f.fiberι y x) = y := (f.fiberHomeo y x).2
  have h₁ : IsClopen ({(⟨f.fiberι y x, rfl⟩ : f ⁻¹' {f (f.fiberι y x)})} :
      Set (f ⁻¹' {f (f.fiberι y x)})) := by
    have himage : (f.fiberHomeo (f (f.fiberι y x))) '' {f.asFiber (f.fiberι y x)} =
        {(⟨f.fiberι y x, rfl⟩ : f ⁻¹' {f (f.fiberι y x)})} := by
      rw [Set.image_singleton]
      exact congrArg _ (Subtype.ext (by simp))
    exact himage ▸ (isClopen_image_homeomorph (f.fiberHomeo (f (f.fiberι y x)))).mpr
      (Scheme.Hom.QuasiFiniteAt.isClopen_singleton_asFiber f hx)
  let e : (f ⁻¹' {y} : Set X) ≃ₜ (f ⁻¹' {f (f.fiberι y x)} : Set X) :=
    Homeomorph.setCongr (by rw [hfx])
  have h₂ : IsClopen ({f.fiberHomeo y x} : Set (f ⁻¹' {y})) := by
    have himage : e '' {f.fiberHomeo y x} =
        {(⟨f.fiberι y x, rfl⟩ : f ⁻¹' {f (f.fiberι y x)})} := by
      ext z
      simp [e, Homeomorph.setCongr]
    exact (isClopen_image_homeomorph e).mp (himage ▸ h₁)
  rw [← isClopen_image_homeomorph (f.fiberHomeo y), Set.image_singleton]
  exact h₂

/-- A finite set of points of the fibre of `f` over `y`, at each of which `f` is quasi-finite,
is open and closed, and the open subscheme of the fibre which it cuts out is finite over the
residue field of `y`.

This is the decomposition `F_u = Z_u ⨿ (F_u ∖ Z_u)` which starts the étale localization of a
groupoid at a point: `Z_u` is the finite set in question, and it is a summand because it is open
and closed. -/
theorem exists_fiberOpens_of_finite_of_quasiFiniteAt (f : X ⟶ Y) [LocallyOfFiniteType f]
    (y : Y) (A : Set (f.fiber y)) (hA : A.Finite)
    (hqf : ∀ x ∈ A, f.QuasiFiniteAt (f.fiberι y x)) :
    ∃ W : (f.fiber y).Opens, (W : Set (f.fiber y)) = A ∧ IsClosed A ∧
      IsFinite (W.ι ≫ f.fiberToSpecResidueField y) := by
  classical
  have hsingle : ∀ x ∈ A, IsClopen ({x} : Set (f.fiber y)) := fun x hx =>
    isClopen_singleton_fiber_of_quasiFiniteAt f y x (hqf x hx)
  have hAopen : IsOpen A := by
    rw [← Set.biUnion_of_singleton A]
    exact isOpen_biUnion fun x hx => (hsingle x hx).2
  have hAclosed : IsClosed A := by
    rw [← Set.biUnion_of_singleton A]
    exact hA.isClosed_biUnion fun x hx => (hsingle x hx).1
  let W : (f.fiber y).Opens := ⟨A, hAopen⟩
  refine ⟨W, rfl, hAclosed, ?_⟩
  have : Finite W.toScheme := hA.to_subtype
  have : LocallyOfFiniteType (f.fiberToSpecResidueField y) := by
    change LocallyOfFiniteType (pullback.snd f (Y.fromSpecResidueField y))
    infer_instance
  have : QuasiCompact (W.ι ≫ f.fiberToSpecResidueField y) :=
    ⟨fun _ _ _ => (Set.toFinite _).isCompact⟩
  have : DiscreteTopology W.toScheme := by
    refine discreteTopology_iff_isOpen_singleton.2 fun z => ?_
    have hz : IsOpen ((Subtype.val : W.toScheme → f.fiber y) ⁻¹' {z.1}) :=
      (hsingle z.1 z.2).2.preimage continuous_subtype_val
    have heq : ({z} : Set W.toScheme) =
        (Subtype.val : W.toScheme → f.fiber y) ⁻¹' {z.1} :=
      Set.ext fun _ => Subtype.ext_iff
    exact heq ▸ hz
  have : LocallyQuasiFinite (W.ι ≫ f.fiberToSpecResidueField y) :=
    locallyQuasiFinite_iff_isDiscrete_preimage_singleton.mpr fun _ =>
      _root_.isDiscrete_iff_discreteTopology.mpr inferInstance
  exact IsFinite.of_locallyQuasiFinite (W.ι ≫ f.fiberToSpecResidueField y)

end AlgebraicGeometry

end
