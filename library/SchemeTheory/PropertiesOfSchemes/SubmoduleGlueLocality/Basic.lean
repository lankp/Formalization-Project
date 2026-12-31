/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SubmoduleGlueLocality/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.ModulesOnSites.OverFunctorExact
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardExact
public import Preliminaries.SheavesOfModules.SheafRankOne.Basic
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.CohomologyOfSchemes.Modules.CoherentLocal
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentLocal
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.QuasiCoherentExtension
public import SchemeTheory.PropertiesOfSchemes.SubmoduleGlueOpens.Basic
public import SchemeTheory.PropertiesOfSchemes.SubmoduleRestrict.Basic

/-!
# The restriction of a glued submodule to a member of the cover

## Main results

* `DCAG.AlgebraicGeometry.SubmoduleGlueLocality.restrictTo_glue_of_le`: the submodule glued from the
  `N i` over the `W i` restricts on `W j` to the restriction of `N j`.

## References

* [Stacks Project, Tag 01PF](https://stacks.math.columbia.edu/tag/01PF)
* [Stacks Project, Tag 01PE](https://stacks.math.columbia.edu/tag/01PE)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry

universe w u

namespace DCAG.AlgebraicGeometry.SubmoduleGlueLocality

open DCAG.AlgebraicGeometry.SubmoduleGlueOpens DCAG.AlgebraicGeometry.SubmoduleRestrict

variable {X : Scheme.{u}} {F : X.Modules}

/-- The submodule glued from the submodules `N i` over the opens `W i` has the same restriction to
`W j` as `N j`. -/
theorem restrictTo_glue_of_le {ι : Type*} (W : ι → X.Opens) (N : ι → F.Submodule)
    (hagree : Agree W N) (j : ι) :
    restrictTo (W j).ι (glue W N) = restrictTo (W j).ι (N j) := by
  refine SheafOfModules.Submodule.ext (PresheafOfModules.Submodule.ext fun V ↦ ?_)
  have key : (glue W N).obj (op ((W j).ι ''ᵁ V.unop)) = (N j).obj (op ((W j).ι ''ᵁ V.unop)) :=
    glue_obj_of_le W N hagree ((W j).ι_image_le V.unop)
  refine SetLike.ext fun x ↦ ?_
  change x ∈ (glue W N).obj (op ((W j).ι ''ᵁ V.unop)) ↔
    x ∈ (N j).obj (op ((W j).ι ''ᵁ V.unop))
  rw [key]

end DCAG.AlgebraicGeometry.SubmoduleGlueLocality
