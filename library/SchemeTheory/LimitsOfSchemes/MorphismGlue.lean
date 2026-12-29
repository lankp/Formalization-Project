/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ModuleLimits/MorphismGlue.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.LimitsOfSchemes.PullbackCanonical
public import SchemeTheory.LimitsOfSchemes.EventualMapEq
public import SchemeTheory.LimitsOfSchemes.AffineFaithful
public import SchemeTheory.LimitsOfSchemes.Descend

/-!
# Descent of a morphism of finitely presented modules through a cofiltered limit of
quasi-compact quasi-separated schemes

[Stacks Project, Tag 01ZR] (2) is proved for a cofiltered diagram of *affine* schemes in
`library/SchemeTheory/LimitsOfSchemes/CanonicalDescent.lean`.  The source passes from
there to a diagram of quasi-compact quasi-separated schemes by Zariski glueing.  This file
collects the local-to-global apparatus that passage needs.

## Main results

* `DCAG.AlgebraicGeometry.ModuleLimits.hom_ext_of_pullback_cover`: two morphisms of sheaves of
  modules whose pullbacks along the inclusions of the members of an open covering agree are
  equal.

The conditional statements of [Stacks Project, Tag 01ZR] (1) live in
`StacksFrontier/AlgebraicGeometry/ModuleLimits/DescendResidue.lean` and
`library/SchemeTheory/LimitsOfSchemes/AffineFaithful.lean`.

## Implementation notes

Everything is phrased with `AlgebraicGeometry.Scheme.Modules.pullback` along the inclusion of an
open rather than with `AlgebraicGeometry.Scheme.Modules.restrictFunctor`.  That is what makes the
comparisons uniform: every identification in play is then built from
`AlgebraicGeometry.Scheme.Modules.pullbackComp` and `pullbackCongr`, so the only coherence ever
needed is `DCAG.AlgebraicGeometry.ModuleLimits.canHom_comp`.  The one place where the
restriction functor is unavoidable is the locality of an equality of morphisms, and there it is
removed in a single step by the natural isomorphism
`AlgebraicGeometry.Scheme.Modules.restrictFunctorIsoPullback`.

The diagram of preimages of an open `W` of a stage `E.obj k` is
`AlgebraicGeometry.EventualLimit.preimageDiagram E k W`, indexed by `CategoryTheory.Over k`,
whose terminal object `CategoryTheory.Over.mk (𝟙 k)` carries the open `E.map (𝟙 k) ⁻¹ᵁ W` rather
than `W` itself.  No isomorphism is transported to repair this: the arguments are run with
`E.map (𝟙 k) ⁻¹ᵁ W` throughout, as in
`DCAG.AlgebraicGeometry.ModuleLimits.exists_pullback_map_eq_of_isLimit`.  Working over
`Over k` rather than over the ambient index category is also what makes the finitely many stages
produced below refinable to a single one *compatibly*: a morphism of `Over k` to the terminal
object is unique, so the composites through different intermediate stages agree automatically,
which they need not do in the ambient index category.

## References

* [Stacks Project, Tag 01ZR](https://stacks.math.columbia.edu/tag/01ZR)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

namespace DCAG.AlgebraicGeometry.ModuleLimits

/-! ### Locality of an equality of morphisms, in the pullback spelling -/

/-- Two morphisms of sheaves of modules on a scheme are equal as soon as their pullbacks along
the inclusions of the members of an open covering agree.  This is
`DCAG.AlgebraicGeometry.ModuleLimits.hom_ext_of_restrict_cover` read through
`AlgebraicGeometry.Scheme.Modules.restrictFunctorIsoPullback`. -/
theorem hom_ext_of_pullback_cover {X : Scheme.{u}} {M N : X.Modules} {ι : Type*}
    (W : ι → X.Opens) (hW : ∀ x : X, ∃ a, x ∈ W a) {φ ψ : M ⟶ N}
    (h : ∀ a, (Scheme.Modules.pullback (W a).ι).map φ =
      (Scheme.Modules.pullback (W a).ι).map ψ) : φ = ψ := by
  refine hom_ext_of_restrict_cover W hW (fun a => ?_)
  have e := Scheme.Modules.restrictFunctorIsoPullback (W a).ι
  rw [← Iso.cancel_iso_hom_right _ _ (e.app N), Iso.app_hom, e.hom.naturality φ,
    e.hom.naturality ψ, h a]

end DCAG.AlgebraicGeometry.ModuleLimits

end
