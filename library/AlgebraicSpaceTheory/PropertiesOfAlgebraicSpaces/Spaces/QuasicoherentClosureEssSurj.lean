/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasicoherentClosureEssSurj.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteTypeQuasicoherentSubobjects
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentCokernelsOnSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentFiniteProducts

/-!
# Local smallness of the category of modules on an algebraic space

The small étale site of an algebraic space is essentially small (Stacks 03G0).  So the category of
`𝒪_F`-modules in the universe of the schemes is a Grothendieck abelian category, and in particular
locally small.

## References

* [Stacks Project, Tag 03M1](https://stacks.math.columbia.edu/tag/03M1)
* [Stacks Project, Tag 03DU](https://stacks.math.columbia.edu/tag/03DU)
* [Stacks Project, Tag 03DW](https://stacks.math.columbia.edu/tag/03DW)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 03G0](https://stacks.math.columbia.edu/tag/03G0)
* [Stacks Project, Tag 03M3](https://stacks.math.columbia.edu/tag/03M3)
* [Stacks Project, Tag 077U](https://stacks.math.columbia.edu/tag/077U)
* [Stacks Project, Tag 077V](https://stacks.math.columbia.edu/tag/077V)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe w u

namespace AlgebraicGeometry.Space

open _root_.AlgebraicGeometry.Space.SmallEtale

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-! ### Local smallness of the modules at the universe of the schemes -/

/-- The category of `𝒪_F`-modules in the universe of the schemes is locally small. -/
theorem locallySmall_modules_smallEtale : LocallySmall.{u} (Modules.{u, u} B S hS F hF) :=
  have hes : EssentiallySmall.{u} (smallEtaleRingedSite B S hS F hF).C := by
    change EssentiallySmall.{u} (SmallEtale B S hS F)
    infer_instance
  (SheafOfModules.isGrothendieckAbelian_of_essentiallySmall
    ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O))).locallySmall

end AlgebraicGeometry.Space
