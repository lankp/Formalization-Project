/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Flattening/GenericFibrePointFreeness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.IrreducibleDevissage.GenericFreeNeighbourhood
public import SchemeTheory.MoreOnFlatness.Flattening.FreeRankLocus
public import SchemeTheory.MoreOnMorphisms.FiberRank.FlatFibreFiniteFree
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.RankFromBasis
public import SchemeTheory.Varieties.Smooth.GeometricallyReducedFibres
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Freeness of some rank near a point generic in its fibre

Let `f : X ⟶ S` be a smooth morphism of finite presentation, let `F` be an `𝒪_X`-module of finite
presentation and let `x` be a point of `X` which is the generic point of the fibre of `f` through
it. If `F` is flat over `S` at `x`, then `F` is free of some finite rank on a neighbourhood of
`x`. This is Stacks 080Q with its fibre hypothesis discharged: a fibre of a smooth morphism is
reduced, a fibre with a generic point is irreducible, so the local ring of the fibre at that
generic point is a field and every module over it is flat.

The generic-point hypothesis is also shown to pass to an open subscheme of the source, and
freeness of a fixed rank near a point of an open subscheme is shown to be freeness of that rank
near the corresponding point of the ambient scheme. Together these let the statement be applied
on a quasi-compact — in practice affine — open of a source which is not itself quasi-compact over
the base, where Stacks 080Q does not apply directly.

## Main results

* `AlgebraicGeometry.freeAtPointOfRank_of_opens`: freeness of a fixed rank near a point of an open
  subscheme is freeness of that rank near the corresponding point of the ambient scheme.

## Implementation notes

The two topological lemmas `isGenericPoint_univ_subtype_iff` and
`isGenericPoint_univ_preimage_of_isEmbedding` reduce `IsGenericPoint _ Set.univ` on a subspace to a
containment in a closure in the ambient space, which is what makes the comparison of the fibre of
`W.ι ≫ f` with the fibre of `f` a one-line consequence of
`Topology.IsEmbedding.closure_eq_preimage_closure_image`. Mathlib's `Scheme.Hom.fiberHomeo`
transports between the fibre as a scheme and the fibre as a subspace of the source, and
`AlgebraicGeometry.FreeAtGenericPointsSituation.isGenericPoint_univ_of_surjective` carries
`IsGenericPoint _ Set.univ` along those homeomorphisms.

Irreducibility of the fibre is *derived* from the generic point rather than assumed: the closure of
the generic point is the whole fibre and the closure of a point is irreducible. This is why no
geometric irreducibility hypothesis appears, even though the companion statement for the
flattening functors of Stacks 05MP is used only for families whose fibres are geometrically
irreducible.

Pushing freeness forward along an open immersion uses `AlgebraicGeometry.Scheme.Hom.isoImage` to
identify the witness open of the subscheme with its image, and then
`AlgebraicGeometry.invertibleRank_pullback_comp` to compare the two pullbacks of the module.

## References

* [Stacks Project, Tag 080Q](https://stacks.math.columbia.edu/tag/080Q)
* [Stacks Project, Tag 05MP](https://stacks.math.columbia.edu/tag/05MP)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-! ### Freeness of some rank near a generic point of a fibre -/

/-- A trivialisation of a module over an open neighbourhood of a point exhibits it as free of that
rank near the point. -/
theorem freeAtPointOfRank_of_over_iso_free {X : Scheme.{u}} (F : X.Modules)
    {x : X} {U : X.Opens} (hU : x ∈ U) (n : ℕ)
    (e : F.over U ≅ SheafOfModules.free.{u} (ULift.{u} (Fin n))) :
    FreeAtPointOfRank F x n := by
  have e1 : F.restrict U.ι ≅ SheafOfModules.free.{u} (ULift.{u} (Fin n)) :=
    (DCAG.AlgebraicGeometry.IrreducibleDevissage.restrictFunctorIsoOfOverIso
        U (ULift.{u} (Fin n)) F e).symm ≪≫
      _root_.restrictFunctor_obj_free_iso U.ι _
  have h3 : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
      ((Scheme.Modules.pullback U.ι).obj F) n :=
    SheafOfModules.IsFiniteLocallyFreeOfRank.of_iso.{u, u, u}
      ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app F)
      (SheafOfModules.IsFiniteLocallyFreeOfRank.of_iso.{u, u, u} e1.symm
        (SheafOfModules.isFiniteLocallyFreeOfRank_free.{u, u, u} n))
  exact ⟨U, hU, { exists_isFiniteLocallyFreeOfRankData :=
    h3.exists_isFiniteLocallyFreeOfRankData }⟩

/-- Freeness of a fixed rank near a point of an open subscheme is freeness of that rank near the
corresponding point of the ambient scheme: the witness open transports to its image. -/
theorem freeAtPointOfRank_of_opens {X : Scheme.{u}} (F : X.Modules) (W : X.Opens)
    (x : W.toScheme) (n : ℕ)
    (h : FreeAtPointOfRank ((Scheme.Modules.pullback W.ι).obj F) x n) :
    FreeAtPointOfRank F (W.ι x) n := by
  obtain ⟨U, hxU, hU⟩ := h
  refine ⟨W.ι ''ᵁ U, (Scheme.Hom.apply_mem_image_iff W.ι).mpr hxU, ?_⟩
  refine invertibleRank_pullback_comp F n (a := (W.ι.isoImage U).inv) (b := U.ι ≫ W.ι)
    (d := (W.ι ''ᵁ U).ι) ?_
    (invertibleRank_of_moduleIso ((Scheme.Modules.pullbackComp U.ι W.ι).app F) n hU)
  rw [← Scheme.Hom.isoImage_hom_ι]
  simp

end AlgebraicGeometry

end
