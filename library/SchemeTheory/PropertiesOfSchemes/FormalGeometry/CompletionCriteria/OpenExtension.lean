/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalGeometry/CompletionCriteria/OpenExtension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Limits.SmallComplete
public import Mathlib.CategoryTheory.Sites.Abelian
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import Preliminaries.SheavesOfModules.FiniteLocallyFree.Sheaf
public import Preliminaries.SheavesOfModules.SectionsColimit.Basic
public import Preliminaries.Topology.OpensMapFinal
public import SchemeTheory.CohomologyOfSchemes.FlatBaseChange.Sections
public import SchemeTheory.CohomologyOfSchemes.PullbackSections.Qcqs
public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.BasicOpen

/-!
# Extension of a quasi-coherent module from a quasi-compact open

## Main results

* `AlgebraicGeometry.exists_quasicoherent_restrict_iso`: a quasi-coherent module on a scheme with a
  quasi-compact open immersion `j` into `X` is the restriction of one on `X`, namely of `j_* G`.

## References

* [Stacks Project, Tag 01PE](https://stacks.math.columbia.edu/tag/01PE)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry

/-- Let `j : U ⟶ X` be a quasi-compact open immersion.  Every quasi-coherent module on `U` is
isomorphic to the restriction of a quasi-coherent module on `X`. -/
@[stacks 01PE "extend_quasicoherent", ega "I 1.4.2"]
lemma exists_quasicoherent_restrict_iso {U X : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] [QuasiCompact j] (G : U.Modules) [G.IsQuasicoherent] :
    ∃ (F : X.Modules) (_ : F.IsQuasicoherent), Nonempty (F.restrict j ≅ G) :=
  ⟨(pushforward j).obj G, inferInstance, ⟨(restrictFunctorAdjCounitIso j).app G⟩⟩

end AlgebraicGeometry
