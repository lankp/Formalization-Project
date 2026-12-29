/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProperTrace.Defs
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointPushforward.FiniteTwistedInverseImage
public import Preliminaries.Tags.Attribute

/-!
# The trace map of a finite morphism

## Main results

* `DCAG.Duality.exists_iso_derivedHomSheaf_qcqsTrace`: for a finite morphism `g`, the complex
  $\mathbf{R}g_*g^!M$ is $\mathbf{R}\mathcal{H}om(g_*\mathcal{O}_Y, M)$ as a complex of
  $g_*\mathcal{O}_Y$-modules, and the trace map is evaluation at one.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Reminder 9.7 (2).
* [Stacks Project](https://stacks.math.columbia.edu), Tags 0AVW, 0AX2, 0AX3, 0BV0.
-/

public section

open AlgebraicGeometry CategoryTheory DCAG.AlgebraicGeometry.DerivedAffinePushforward

attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace DCAG.Duality

variable {Y W : Scheme.{u}} [CompactSpace Y] [QuasiSeparatedSpace Y] [CompactSpace W]
  [QuasiSeparatedSpace W]

/-- **Reminder 9.7 (2)** (`remind:vanishing-dualizing`), finite morphisms.

Source statement: "Suppose that $g$ is finite.  Then $\mathbf{R}g_\ast g^!M \cong
\operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}}_{\mathcal{O}_W}(g_\ast\mathcal{O}_Y, M)$ as
complexes of $g_\ast\mathcal{O}_Y$-modules.  Moreover, $\operatorname{Tr}_{g,M}$ is induced by
$\mathcal{O}_W \to g_\ast\mathcal{O}_Y$."

The isomorphism `e` is one in $D(g_*\mathcal{O}_Y)$: its source is $\mathbf{R}g_*g^!M$ with its
structure of a complex of $g_*\mathcal{O}_Y$-modules, and its target is AxiomMath's
`AlgebraicGeometry.derivedHomSheaf` at `M`.  The equation says that the trace map is `e`, over
$\mathcal{O}_W$, followed by the counit of the adjunction between restriction of scalars and
$\mathbf{R}\mathcal{H}om(g_*\mathcal{O}_Y, -)$.  This counit is evaluation at one, the map induced
by $\mathcal{O}_W \to g_*\mathcal{O}_Y$
(`AlgebraicGeometry.derivedRestrictScalarsHomAdjunction_counit_fac`).

A finite morphism to a Noetherian scheme is pseudo-coherent, so the source's morphisms are covered.
AxiomMath has $\mathbf{R}\mathcal{H}om$ on the standard derived categories and $g^!$ on the locally
small ones; the equivalences `AlgebraicGeometry.structureSheafModelEquiv` and
`AlgebraicGeometry.pushforwardRingModelEquiv`, the identity on complexes, pass between them.  The
theorem is AxiomMath's `AlgebraicGeometry.ι_map_twistedInverseImageAdjunction_counit_app_eq`
([Stacks, Tags 0AX2 and 0AX3]). -/
@[paper Lan26m "remind:vanishing-dualizing" "(2, finite morphisms)"]
theorem exists_iso_derivedHomSheaf_qcqsTrace (g : Y ⟶ W) [IsFinite g] [PseudoCoherent g]
    (M : quasiCoherentDerivedCategory W) (hM : DerivedCategoryB.IsBoundedBelow M.obj) :
    ∃ e : (derivedPushforwardOverRing.{u} g).obj ((properShriek g).obj M).obj ≅
        (pushforwardRingModelEquiv g).functor.obj
          ((derivedHomSheaf g).obj ((structureSheafModelEquiv W).inverse.obj M.obj)),
      ((qcqsTrace g).app M).hom =
        (derivedPushforwardOverRingCompRestrictScalarsIso.{u} g).hom.app
            ((properShriek g).obj M).obj ≫
          (scalarRestriction g).mapDerivedCategory.map e.hom ≫
            (scalarRestrictionAdjunctionLS g).counit.app M.obj :=
  ⟨(derivedPushforwardOverRingCompTwistedInverseImageIso g).app ⟨M, hM⟩,
    ι_map_twistedInverseImageAdjunction_counit_app_eq g ⟨M, hM⟩⟩

end DCAG.Duality
