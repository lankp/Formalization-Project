/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FiniteTypeSubmodule/Locality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.FiniteDirectImageCoherent.Basic
public import SchemeTheory.PropertiesOfSchemes.FiniteTypeSubmodule.Affine
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentLocal

/-!
# Finite type is local on the base, and transports along open immersions by range

Three facts about `SheafOfModules.IsFiniteType` for sheaves of modules on a scheme.

The first two concern an open immersion `f : Y ⟶ X` whose range is contained in an open `V` of
`X`: such a morphism factors through `V`, so a statement about `M.restrict V.ι` transports to one
about `M.restrict f`.

The third is locality: a quasi-coherent module which is of finite type on each member of an open
covering is of finite type.

## Main results

* `DCAG.AlgebraicGeometry.FiniteTypeSubmodule.isFiniteType_of_restrict_cover`: a quasi-coherent
  module of finite type on each member of an open covering is of finite type.

## References

* [Stacks Project, Tag 01XZ](https://stacks.math.columbia.edu/tag/01XZ)
* [Stacks Project, Tag 01PB](https://stacks.math.columbia.edu/tag/01PB)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.FiniteTypeSubmodule

open DCAG.AlgebraicGeometry.FiniteDirectImageCoherent in
/-- **Being of finite type is local on the base, for a quasi-coherent module.** A quasi-coherent
module which is of finite type on each member of an open covering of the scheme is of finite
type. -/
theorem isFiniteType_of_restrict_cover {X : Scheme.{u}} (M : X.Modules) [M.IsQuasicoherent]
    {ι : Type*} (U : ι → X.Opens) (hcov : iSup U = ⊤)
    (hft : ∀ i, (M.restrict (U i).ι).IsFiniteType) :
    SheafOfModules.IsFiniteType.{u, u, u} M := by
  classical
  refine DCAG.AlgebraicGeometry.CoherentTFAE.isFiniteType_of_cover_isFiniteTildeOn M
    (ι := {V : X.affineOpens // ∃ i, (V : X.Opens) ≤ U i})
    (fun V => (V.1 : X.Opens)) (IsOpenCover.mk ?_) (fun V => V.1.2) (fun V => ?_)
  · refine top_le_iff.1 fun x _ => ?_
    obtain ⟨i, hi⟩ : ∃ i, x ∈ U i := by
      have : x ∈ (⊤ : X.Opens) := trivial
      rw [← hcov] at this
      exact Opens.mem_iSup.1 this
    obtain ⟨W, hW, hxW, hWU⟩ :=
      (Opens.isBasis_iff_nbhd.1 (X.isBasis_affineOpens)) hi
    exact Opens.mem_iSup.2 ⟨⟨⟨W, hW⟩, ⟨i, hWU⟩⟩, hxW⟩
  · obtain ⟨i, hi⟩ := V.2
    exact isFiniteTildeOn_of_moduleFinite_sections M V.1
      (module_finite_sections_of_isFiniteType_restrict M V.1.2
        (isFiniteType_restrict_of_le M hi (hft i)))

end DCAG.AlgebraicGeometry.FiniteTypeSubmodule

end
