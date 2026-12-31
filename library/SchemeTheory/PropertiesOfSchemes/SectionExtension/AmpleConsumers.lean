/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SectionExtension/AmpleConsumers.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.PropertiesOfSchemes.AmpleCluster.QuasiAffineAndImmersion
public import SchemeTheory.PropertiesOfSchemes.AmpleAffineAvoidance.AmpleFiniteSet
public import SchemeTheory.PropertiesOfSchemes.SectionExtension.Ample
public import SchemeTheory.PropertiesOfSchemes.SectionExtension.Consumers
import Preliminaries.Tags.EgaSgaAttribute
import Preliminaries.Tags.StacksAttribute

/-!
# Consequences of ampleness

Let `L` be an ample invertible module on a scheme `X`.

## Main results

* `DCAG.SectionExtension.isBasisNonvanishing_of_isAmple` and
  `DCAG.SectionExtension.isBasisAffineNonvanishing_of_isAmple`: the nonvanishing loci of the global
  sections of the positive powers of `L`, and the affine ones among them, form a basis of the
  topology ([Stacks, Tag 01Q3]).
* `DCAG.SectionExtension.isAmple_pullbackModule`: the pullback of `L` along a quasi-compact
  immersion is ample ([Stacks, Tag 0B3E]).
* `DCAG.SectionExtension.exists_affine_nvOpen_containing_finite_le_of_isAmple`: a finite subset of
  an open `W` lies in an affine nonvanishing locus inside `W` ([Stacks, Tag 09NV]).

## References

* [Stacks Project, Tag 01PW](https://stacks.math.columbia.edu/tag/01PW)
* [Stacks Project, Tag 01Q3](https://stacks.math.columbia.edu/tag/01Q3)
* [Stacks Project, Tag 0B3E](https://stacks.math.columbia.edu/tag/0B3E)
* [Stacks Project, Tag 01VN](https://stacks.math.columbia.edu/tag/01VN)
* [Stacks Project, Tag 09NV](https://stacks.math.columbia.edu/tag/09NV)
* [Stacks Project, Tag 0892](https://stacks.math.columbia.edu/tag/0892)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open DCAG.Ample

universe u

namespace DCAG.SectionExtension

/-! ### Bases of the topology -/

section Clauses

variable (X : Scheme.{u}) (L : X.Modules) [IsInvertibleModule X L]

/-- Let `L` be ample on `X`. The nonvanishing loci of the global sections of the positive powers of
`L` form a basis of the topology of `X` ([Stacks, Tag 01Q3 (3)]). -/
theorem isBasisNonvanishing_of_isAmple (hL : IsAmple X L) :
    DCAG.AmpleTheory.IsBasisNonvanishing X L :=
  isBasisNonvanishing_of_isSectionRatio X L (isSectionRatio_of_isAmple L hL) hL

/-- Let `L` be ample on `X`. The affine nonvanishing loci of the global sections of the positive
powers of `L` form a basis of the topology of `X` ([Stacks, Tag 01Q3 (4)]). -/
theorem isBasisAffineNonvanishing_of_isAmple (hL : IsAmple X L) :
    DCAG.AmpleTheory.IsBasisAffineNonvanishing X L :=
  isBasisAffineNonvanishing_of_isSectionRatio X L (isSectionRatio_of_isAmple L hL) hL

end Clauses

/-! ### Pullback -/

/-- The pullback of an ample invertible module is ample along a quasi-compact immersion, an
immersion of a quasi-compact scheme, a quasi-compact topological embedding and a topological
embedding of a quasi-compact scheme ([Stacks, Tag 0B3E]). -/
@[stacks 0B3E, ega "II 4.6.13" "(i bis), absolute case"]
theorem isAmple_pullbackModule {X' X : Scheme.{u}} (i : X' ⟶ X) (L : X.Modules)
    [IsInvertibleModule X L] (hL : IsAmple X L)
    (hi : (QuasiCompact i ∧ IsImmersion i) ∨ (CompactSpace X' ∧ IsImmersion i) ∨
      (QuasiCompact i ∧ Topology.IsEmbedding i) ∨
      (CompactSpace X' ∧ Topology.IsEmbedding i)) :
    IsAmple X' (DCAG.AmpleLocallyClosed.pullbackModule i L) :=
  isAmple_modulePullback_of_isSectionRatio i L hL hi (isSectionRatio_of_isAmple L hL)

/-! ### Affine nonvanishing loci around finitely many points -/

section AmpleFiniteAffineNonvanishing

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory
  DCAG.SectionRingGeometric.schemePreadditive
  DCAG.SectionRingGeometric.schemeTensorRightAdditive

variable {X : Scheme.{u}} (L : X.Modules) [IsInvertibleModule X L]

/-- Let `L` be ample on `X`. A finite subset of an open `W` lies in an affine open contained in `W`
that is the nonvanishing locus of a homogeneous section of positive degree ([Stacks, Tag 09NV]). -/
theorem exists_affine_nvOpen_containing_finite_le_of_isAmple (hL : IsAmple X L) {E : Set X}
    (hE : E.Finite) (W : X.Opens) (hEW : E ⊆ (W : Set X)) :
    ∃ (d : ℕ) (a : DCAG.GradedSections.powSections L d), 1 ≤ d ∧
      E ⊆ (DCAG.AmpleFiniteAvoidance.nvOpen L a : Set X) ∧
        DCAG.AmpleFiniteAvoidance.nvOpen L a ≤ W ∧
          IsAffineOpen (DCAG.AmpleFiniteAvoidance.nvOpen L a) :=
  DCAG.AmpleAffineAvoidance.exists_affine_nvOpen_containing_finite_le_of_ample L
    (isBasisNonvanishing_of_isAmple X L hL) hL hE W hEW

end AmpleFiniteAffineNonvanishing

end DCAG.SectionExtension
