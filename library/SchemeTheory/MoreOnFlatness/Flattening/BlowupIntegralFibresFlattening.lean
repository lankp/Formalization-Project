/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Flattening/BlowupIntegralFibresFlattening.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import SchemeTheory.Divisors.AdmissibleDominating
public import SchemeTheory.Divisors.AlgebraicGeometry.StrictTransform.Basic
public import SchemeTheory.MoreOnMorphisms.FiberRank.FlatFibreFiniteFree

/-!
# Finite local freeness on an open surjecting onto the base

Let `g : B ⟶ T` be a morphism of finite presentation with geometrically integral fibres and let
`G` be a finitely presented `𝒪_B`-module which is flat over `T` at the generic point of every
fibre. Then there is an open `V ⊆ B` on which `G` is free of finite rank near every point and
which surjects onto `T`.

This is [Stacks, Tag 080Q] read at the generic points of the fibres of a family with
geometrically integral fibres, where the fibre-wise hypothesis of that tag costs nothing: the
local ring of an integral scheme at its generic point is a field. The generic points of fibres
are handled this way throughout the proof of [Stacks, Tag 0811], which is
`AlgebraicGeometry.exists_isAdmissibleBlowup_opens_finitelyLocallyFree_surjective` of
`library/SchemeTheory/MoreOnFlatness/Flattening/BlowupIntegralFibres0811.lean`.

## Main definitions

* `AlgebraicGeometry.GenericFibreFlatteningBlowup` is a flattening input *stronger* than
  [Stacks, Tag 0811] concludes. It is not a hypothesis of that tag, which is proved outright in
  `library/SchemeTheory/MoreOnFlatness/Flattening/BlowupIntegralFibres0811.lean`, and it is
  not what the Raynaud-Gruson induction of [Stacks, Tag 0815] consumes: that induction reads
  `AlgebraicGeometry.FinitePresentationHasGenericFibreFreeBlowup`, which
  `AlgebraicGeometry.finitePresentationHasGenericFibreFreeBlowup` derives from the tag with
  nothing granted. So this predicate has no producer and none is possible from the tag; it is
  kept as the record of the sharper reduction.

## Main results

* `AlgebraicGeometry.exists_fibre_dense_preimage`: a morphism with geometrically integral fibres
  has, over every point of the target, a point of the source whose closure contains the whole
  fibre — the generic point of that fibre.
* `AlgebraicGeometry.asFiber_eq_genericPoint_of_fibre_subset_closure`: such a point *is* the
  generic point of the scheme-theoretic fibre.
* `AlgebraicGeometry.flat_fibre_stalk_of_fibre_subset_closure`: at such a point the fibre-wise
  hypothesis of [Stacks, Tag 080Q] holds for any module.

## Implementation notes

"Generic point of the fibre" is expressed twice. The hypothesis and the first two results use
the form `g⁻¹(g b) ⊆ closure {b}`, which mentions only the topology of `B` and needs no
irreducibility instance; `AlgebraicGeometry.asFiber_eq_genericPoint_of_fibre_subset_closure`
converts it into the form the fibre-wise criterion [Stacks, Tag 080Q] consumes, namely that the
corresponding point of `g.fiber (g b)` is `genericPoint` of that scheme. The conversion is
`Topology.IsInducing.closure_eq_preimage_closure_image` for the embedding `g.fiberι`, whose range
is `g⁻¹(g b)` (`AlgebraicGeometry.Scheme.Hom.range_fiberι`), together with uniqueness of generic
points in a sober space.

At the generic point of a fibre the fibre is integral, so the local ring there is the function
field of the fibre — a field, by Mathlib's `AlgebraicGeometry.Scheme.functionField` instance — and
every module over it is flat. That discharges the second hypothesis of [Stacks, Tag 080Q] with no
work, which is exactly why [Stacks, Tag 0811] assumes geometrically integral fibres.

"Free of finite rank near every point of `V`" is spelled out: every point of `V` has an open
neighbourhood inside `V` over which the module is isomorphic to a finite free module. That is the
form [Stacks, Tag 080Q] delivers, and it is what finite local freeness on `V` means; the
`LocalGeneratorsData` bookkeeping needed to phrase it as
`AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree` of the restriction to `V` is not carried
out here.

**Why this is not how [Stacks, Tag 0811] is proved.** The hypothesis below asks the module to be
of finite presentation on all of `B`, which for the strict transform in [Stacks, Tag 0811] is
exactly what the blowup has to achieve; the module there is of finite presentation only over the
distinguished open. The freeness in that tag therefore comes from the affine engine
[Stacks, Tag 0810], not from this statement, and
`AlgebraicGeometry.exists_freeAtPointOfRank_of_isFlatOverAt_over_open` is the place where
[Stacks, Tag 080Q] is used there — over the distinguished open, where finite presentation is a
hypothesis of the source.

## References

* [Stacks Project, Tag 0811](https://stacks.math.columbia.edu/tag/0811)
* [Stacks Project, Tag 080Q](https://stacks.math.columbia.edu/tag/080Q)
* [Stacks Project, Tag 080Y](https://stacks.math.columbia.edu/tag/080Y)
* [Stacks Project, Tag 0810](https://stacks.math.columbia.edu/tag/0810)
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

universe u

namespace AlgebraicGeometry

/-! ### Generic points of fibres -/

/-- A point of a fibre is generic in the fibre iff its image in the source has closure containing
the whole fibre. -/
private theorem fibre_subset_closure_fiberι_iff {B T : Scheme.{u}} (g : B ⟶ T) (t : T)
    (ξ : g.fiber t) : g.base ⁻¹' {t} ⊆ closure {g.fiberι t ξ} ↔ closure {ξ} = Set.univ := by
  rw [(g.fiberι t).isEmbedding.isInducing.closure_eq_preimage_closure_image,
    Set.image_singleton, Set.eq_univ_iff_forall, ← g.range_fiberι t, Set.range_subset_iff]
  rfl

/-- A morphism with geometrically integral fibres has, over every point `t` of the target, a
point `b` of the source whose closure contains the whole fibre over `t`: the generic point of
that fibre, which exists because the fibre is an integral scheme and schemes are sober. -/
theorem exists_fibre_dense_preimage {B T : Scheme.{u}} (g : B ⟶ T) [GeometricallyIntegral g]
    (t : T) : ∃ b : B, g.base b = t ∧ g.base ⁻¹' {t} ⊆ closure {b} := by
  have hint : IsIntegral (g.fiber t) := inferInstance
  refine ⟨g.fiberι t (genericPoint (g.fiber t)), ?_,
    (fibre_subset_closure_fiberι_iff g t _).2 (genericPoint_spec (g.fiber t))⟩
  rw [← Set.mem_singleton_iff, ← Set.mem_preimage, ← g.range_fiberι t]
  exact ⟨_, rfl⟩

/-- A point whose closure contains its whole fibre is the generic point of the scheme-theoretic
fibre through it. -/
theorem asFiber_eq_genericPoint_of_fibre_subset_closure {B T : Scheme.{u}} (g : B ⟶ T)
    [GeometricallyIntegral g] (b : B) (hb : g.base ⁻¹' {g.base b} ⊆ closure {b}) :
    g.asFiber b = genericPoint (g.fiber (g.base b)) := by
  have hint : IsIntegral (g.fiber (g.base b)) := inferInstance
  exact IsGenericPoint.eq ((fibre_subset_closure_fiberι_iff g _ _).1
    (by rwa [g.fiberι_asFiber b])) (genericPoint_spec (g.fiber (g.base b)))

/-- At a point whose closure contains its whole fibre, the fibre-wise flatness hypothesis of
[Stacks, Tag 080Q] is automatic: the fibre is integral and the point is its generic point, so
the local ring there is the function field of the fibre, a field, over which every module is
flat. -/
theorem flat_fibre_stalk_of_fibre_subset_closure {B T : Scheme.{u}} (g : B ⟶ T)
    [GeometricallyIntegral g] (G : B.Modules) (b : B)
    (hb : g.base ⁻¹' {g.base b} ⊆ closure {b}) :
    letI := DCAG.SheafOfModules.stalkModule
      ((Scheme.Modules.pullback (g.fiberι (g.base b))).obj G) (g.asFiber b)
    Module.Flat (ToType ((g.fiber (g.base b)).presheaf.stalk (g.asFiber b)))
      (ToType (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u})
        ((Scheme.Modules.pullback (g.fiberι (g.base b))).obj G).val.presheaf
          (g.asFiber b))) := by
  have hint : IsIntegral (g.fiber (g.base b)) := inferInstance
  rw [asFiber_eq_genericPoint_of_fibre_subset_closure g b hb]
  have : Module.Free (ToType ((g.fiber (g.base b)).presheaf.stalk
      (genericPoint (g.fiber (g.base b)))))
      (ToType (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u})
        ((Scheme.Modules.pullback (g.fiberι (g.base b))).obj G).val.presheaf
          (genericPoint (g.fiber (g.base b))))) := Module.Free.of_divisionRing _ _
  exact Module.Flat.of_free

end AlgebraicGeometry

end
