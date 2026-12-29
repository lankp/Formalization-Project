/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/RepresentableOfCharts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.QuadrupleGluesProof
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.QuadrupleSmall

/-!
# Tag 01NV from the charts of Tag 01NU

Let `S` be a scheme and `𝒜` a graded `𝒪_S`-algebra (Situation 01NN), and fix an integer `d`.
[Stacks, Tag 01NV] says that the functor `F_d` of Section 01NS is representable by a scheme over
`S`, and the source proves it in four steps:

1. `F_d` is a sheaf on the big Zariski site;
2. `F_d` has a family of subfunctors which are representable by schemes, the charts;
3. those subfunctors cover `F_d`;
4. a Zariski sheaf covered by representable open subfunctors is representable.

Step (4) is Mathlib's [Stacks, Tag 01JJ]. Steps (2) and (3) together are [Stacks, Tag 01NU] in
the form the charts want. Step (1) is `...RelativeProjQcohSheaf.Fd.isSheaf_functor` of
`library/SchemeTheory/ConstructionsOfSchemes/RelativeProjQcohSheaf/QuadrupleGluesProof.lean`. This
file
deduces Tag 01NV from the charts alone, for an arbitrary graded algebra and integer `d`; the
charts themselves are constructed, for Situation 01NN and `d ≥ 1`, in
`library/SchemeTheory/ConstructionsOfSchemes/RelativeProjQcohSheaf/AffineOpenCharts.lean`.

## Main results

* `...RelativeProjQcohSheaf.Fd.exists_amalgamation_opens`: **a compatible family of classes on a
  covering of a test scheme by opens has an amalgamation**, with no hypothesis. This is
  `...RelativeProjQcohSheaf.Fd.exists_amalgamation_opens_of_quadrupleGlues` fed
  `quadrupleGlues_proof`.

## Implementation notes

`Fd.isSheaf_functor` lives downstream of `...RelativeProjQcohSheaf.SmallModel` and
`...RelativeProjQcohSheaf.QuadrupleSmall`, which state the forms of Tag 01NV with the sheaf
property as a hypothesis `hsheaf`, so the forms without it are stated here.

## References

* [Stacks Project, Tag 01NV](https://stacks.math.columbia.edu/tag/01NV)
* [Stacks Project, Tag 01NU](https://stacks.math.columbia.edu/tag/01NU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

open AlgebraicGeometry DCAG.RingedSpace

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

variable {S : Scheme.{u}}
  (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)) (d : ℤ)

/-! ### The amalgamation of classes along a covering by opens, unconditionally -/

/-- **A compatible family of classes of `F_d` on a covering of a test scheme by opens has an
amalgamation**, with no hypothesis: the morphism to `S` is glued rather than assumed, and so is
the quadruple over it. This is
`...RelativeProjQcohSheaf.Fd.exists_amalgamation_opens_of_quadrupleGlues` with its hypothesis
`hglue` supplied by `...RelativeProjQcohSheaf.quadrupleGlues_proof`. -/
theorem Fd.exists_amalgamation_opens
    (T : Scheme.{u}) (ι : Type u) (W : ι → T.Opens) (hW : ∀ x : T, ∃ a, x ∈ W a)
    (ξ : ∀ a, Fd A d (W a).toScheme)
    (hcompat : ∀ a b, Fd.pullback (T.homOfLE (inf_le_left : W a ⊓ W b ≤ W a)) (ξ a) =
      Fd.pullback (T.homOfLE (inf_le_right : W a ⊓ W b ≤ W b)) (ξ b)) :
    ∃ t : Fd A d T, ∀ a, Fd.pullback (W a).ι t = ξ a :=
  Fd.exists_amalgamation_opens_of_quadrupleGlues (quadrupleGlues_proof A d) T ι W hW ξ hcompat

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

end
