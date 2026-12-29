/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AffineCover/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.Cech.AffineVanishing
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyGlue.AffineOpenVanishing
public import SchemeTheory.CohomologyOfSchemes.SerreCriterionH1.Hgroup
public import Preliminaries.CohomologyOfSheaves.CechToCohomology.AcyclicCovering
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Čech cohomology of a quasi-coherent module for a cover with affine intersections

Let `X` be a scheme, let `U` be an open subset of `X` covered by a family `Ui` all of whose
finite intersections `U_{i₀…i_p}` are affine open, and let `F` be a quasi-coherent
`𝒪_X`-module. Then the canonical comparison from the Čech cohomology of the cover to the
cohomology of `F` over `U` is an isomorphism of `Γ(U, 𝒪_X)`-modules in every degree. This is
[Stacks, Tag 01XD].

## Implementation notes

The source states the tag for a cover of the whole scheme; the statement here is for a cover of
an arbitrary open `U`, and the source's statement is the case `U = ⊤`. The Čech complex functor
and the derived global-sections functor of [Stacks, Tag 01EQ] both take values in
`ModuleCat (SectionRing 𝒪_X U)`, so the conclusion is an isomorphism of `Γ(U, 𝒪_X)`-modules.

## References

* [Stacks Project, Tag 01XD](https://stacks.math.columbia.edu/tag/01XD)
* [Stacks Project, Tag 01ET](https://stacks.math.columbia.edu/tag/01ET)
* [Stacks Project, Tag 01EQ](https://stacks.math.columbia.edu/tag/01EQ)
* [Stacks Project, Tag 01XB](https://stacks.math.columbia.edu/tag/01XB)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry
open DCAG.Cohomology.CechDerived

universe u

attribute [local instance] HasDerivedCategory.standard

namespace DCAG.Cohomology.CechAffineCover

variable (X : Scheme.{u})

/-- **Serre vanishing in the spelling [Stacks, Tag 01ET] consumes.** The higher cohomology of a
quasi-coherent module on an affine open vanishes, stated for the module-valued right derived
functor of `SheafOfModules.evaluation` rather than for `Hgroup`. -/
theorem isZero_rightDerived_evaluation_of_isAffineOpen (F : X.Modules) [F.IsQuasicoherent]
    (V : X.Opens) (hV : IsAffineOpen V) (n : ℕ) (hn : 0 < n) :
    IsZero (((SheafOfModules.evaluation X.ringCatSheaf (op V)).rightDerived n).obj F) :=
  DCAG.SerreCriterionH1.isZero_rightDerived_evaluation_of_isZero_hgroup
    X.ringCatSheaf V n F
    (DCAG.Cohomology.Cech.isZero_hgroup_of_isAffineOpen X F V hV n hn)

end DCAG.Cohomology.CechAffineCover

end
