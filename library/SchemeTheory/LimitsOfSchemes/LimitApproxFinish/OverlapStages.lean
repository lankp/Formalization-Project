/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/LimitApproxFinish/OverlapStages.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import SchemeTheory.LimitsOfSchemes.FiniteTypeApproximation.CompatibleOpens

/-!
# The stages of a quasi-compact open realized as an inverse limit

Let `D` be a cofiltered diagram of schemes with affine transition morphisms, let `c` be a cone over
it, and let `V j ≤ D.obj j` be a transition-compatible family of quasi-compact opens cutting the
open `U` out of the vertex, with the restricted cone limiting.

## Main results

* `AlgebraicGeometry.isAffineHom_compatibleOpensDiagram_map`: the transition morphisms of
  `AlgebraicGeometry.compatibleOpensDiagram` are affine.
* `AlgebraicGeometry.compactSpace_compatibleOpensDiagram_obj` and
  `AlgebraicGeometry.quasiSeparatedSpace_compatibleOpensDiagram_obj` are the other two standing
  hypotheses of that file, for the subdiagram.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

variable {J : Type u} [Category.{u} J] {D : J ⥤ Scheme.{u}} {c : Cone D}
  (V : ∀ j, (D.obj j).Opens) (hV : ∀ ⦃j k : J⦄ (f : j ⟶ k), D.map f ⁻¹ᵁ V k = V j)

/-- The transition morphisms of a compatible family of opens are affine if those of the diagram
are. -/
instance isAffineHom_compatibleOpensDiagram_map
    [∀ {i j : J} (f : i ⟶ j), IsAffineHom (D.map f)] {j k : J} (f : j ⟶ k) :
    IsAffineHom ((compatibleOpensDiagram D V hV).map f) :=
  MorphismProperty.of_isPullback
    (IsOpenImmersion.isPullback _ _ _ _
      (Scheme.Hom.resLE_comp_ι (D.map f) (hV f).ge).symm (by simpa using hV f)).flip
    inferInstance

/-- The stages of a compatible family of quasi-compact opens are quasi-compact. -/
lemma compactSpace_compatibleOpensDiagram_obj
    (hVc : ∀ j, IsCompact (V j : Set (D.obj j))) (j : J) :
    CompactSpace ((compatibleOpensDiagram D V hV).obj j) :=
  isCompact_iff_compactSpace.mp (hVc j)

/-- The stages of a compatible family of opens of quasi-separated schemes are quasi-separated. -/
lemma quasiSeparatedSpace_compatibleOpensDiagram_obj
    (hqs : ∀ j, QuasiSeparatedSpace (D.obj j)) (j : J) :
    QuasiSeparatedSpace ((compatibleOpensDiagram D V hV).obj j) :=
  have := hqs j
  quasiSeparatedSpace_of_quasiSeparated (V j).ι

end AlgebraicGeometry
