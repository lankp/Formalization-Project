/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/SupportedSectionsDisjointOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.Topology.Sheaves.Stalks
public import SchemeTheory.PropertiesOfSchemes.Sheaves.Modules.SupportedSubmodule

/-!
# Sections with support vanish on an open disjoint from the support

Let `F` be a module on a scheme `X`, `Z` a subset and `F_Z` the submodule of sections with support
in `Z`.

## Main results

* `DCAG.Modules.supportedSections_restrict_isZero`,
  `DCAG.Modules.supportedSections_pullback_isZero`: the restriction of `F_Z` to an open disjoint
  from `Z` is zero.
* `DCAG.Modules.isIso_pullback_supportedSections_quotient`: the quotient map `F ⟶ F / F_Z` is an
  isomorphism on an open disjoint from `Z`.

## References

* [Stacks Project, Tag 084L](https://stacks.math.columbia.edu/tag/084L)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace DCAG.Modules

/-- The restriction to an open disjoint from `Z` of the module of sections with support in `Z` is
zero. -/
theorem supportedSections_restrict_isZero
    {X : Scheme.{u}} (F : X.Modules) (Z : Set X) (W : X.Opens)
    (hW : Disjoint (W : Set X) Z) :
    IsZero ((Scheme.Modules.restrictFunctor W.ι).obj
      (AlgebraicGeometry.SheafOfModules.supportedSectionsSubmodule Z F).toSheafOfModules) := by
  refine (IsZero.iff_id_eq_zero _).2 ?_
  apply _root_.SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro V
  ext s
  refine Subtype.ext ?_
  apply TopCat.Presheaf.section_ext ⟨F.presheaf, F.isSheaf⟩
  intro x hx
  have hxW : x ∈ W := by
    obtain ⟨y, hy, rfl⟩ := hx
    exact y.2
  exact (s.property x hx (Set.disjoint_left.mp hW hxW)).trans (map_zero _).symm

/-- The pullback to an open disjoint from `Z` of the module of sections with support in `Z` is
zero. -/
theorem supportedSections_pullback_isZero
    {X : Scheme.{u}} (F : X.Modules) (Z : Set X) (W : X.Opens)
    (hW : Disjoint (W : Set X) Z) :
    IsZero ((Scheme.Modules.pullback W.ι).obj
      (AlgebraicGeometry.SheafOfModules.supportedSectionsSubmodule Z F).toSheafOfModules) :=
  (supportedSections_restrict_isZero F Z W hW).of_iso
    ((Scheme.Modules.restrictFunctorIsoPullback W.ι).app _).symm

/-- The quotient map by the sections with support in `Z` is an isomorphism on an open disjoint from
`Z`. -/
theorem isIso_pullback_supportedSections_quotient
    {X : Scheme.{u}} (F : X.Modules) (Z : Set X) (W : X.Opens)
    (hW : Disjoint (W : Set X) Z) :
    IsIso ((Scheme.Modules.pullback W.ι).map
      (cokernel.π
        (AlgebraicGeometry.SheafOfModules.supportedSectionsSubmodule Z F).ι)) := by
  let T := Scheme.Modules.pullback W.ι
  let i := (AlgebraicGeometry.SheafOfModules.supportedSectionsSubmodule Z F).ι
  exact CokernelCofork.IsColimit.isIso_π _
    (isColimitOfHasCokernelOfPreservesColimit T i)
    ((supportedSections_pullback_isZero F Z W hW).eq_of_src _ _)

end DCAG.Modules
