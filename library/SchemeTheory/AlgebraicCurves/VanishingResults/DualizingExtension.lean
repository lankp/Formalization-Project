/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/VanishingResults/DualizingExtension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; without the declarations that this
library does not need; docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Preliminaries.CohomologyOfSheaves.ModuleComparison.CohomologyPresheafComparison
public import Preliminaries.CohomologyOfSheaves.Vanishing.SpectralSpaces
public import Preliminaries.HomologicalAlgebra.Homology.ShortComplex.ShortExact
public import SchemeTheory.MoreOnGroupoidSchemes.SectionsOnIntersection
public import SchemeTheory.Varieties.EulerChar.CohomologyComparison
public import SchemeTheory.Varieties.EulerCharAdditivity.Basic

/-!
# Vanishing of cohomology above the dimension

On a scheme $X$ that is proper over a field, the cohomology of every $\mathcal{O}_X$-module vanishes
above the dimension of $X$.  This is Grothendieck's vanishing theorem for abelian sheaves on a
Noetherian space, applied to the underlying abelian sheaf.

## Main results

* `AlgebraicGeometry.isZero_cohomologyOverField_of_topologicalKrullDim_le`: $H^i(X, \mathcal{F}) =
  0$ for $i > \dim X$.

## References

* [Stacks Project, Tag 02UZ](https://stacks.math.columbia.edu/tag/02UZ)
* [Stacks Project, Tag 01F1](https://stacks.math.columbia.edu/tag/01F1)
* [Stacks Project, Tag 03FD](https://stacks.math.columbia.edu/tag/03FD)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.Cohomology.ModuleComparison
  (isZero_rightDerivedSections_iff_isZero_cohomologyPresheaf)
open DCAG.Cohomology.TerminalCohomology (subsingleton_H_iff_subsingleton_H'_top)
open DCAG.CohomologyVanishing (subsingleton_sheafCohomology_of_noetherianSpace_of_dim_le)

universe u

namespace AlgebraicGeometry

/-- Let $X$ be a proper scheme of dimension at most $d$ over a field.  Then $H^i(X, \mathcal{F}) =
0$ for every $\mathcal{O}_X$-module $\mathcal{F}$ and every $i > d$. -/
@[stacks 02UZ "the vanishing Hⁱ(X, ℱ) = 0 for i above the dimension, for the modules on a \
scheme proper over a field, read through the comparison of Tag 01F1 (1) with the cohomology of \
the underlying abelian sheaf"]
theorem isZero_cohomologyOverField_of_topologicalKrullDim_le (k : Type u) [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f] (F : X.Modules) {d i : ℕ}
    (hdim : topologicalKrullDim X ≤ (d : WithBot ℕ∞)) (hi : d < i) :
    IsZero (cohomologyOverField k f F i) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := { }
  have := (subsingleton_H_iff_subsingleton_H'_top
    ((SheafOfModules.toSheaf X.ringCatSheaf).obj F) i).1
    (subsingleton_sheafCohomology_of_noetherianSpace_of_dim_le hdim hi _)
  exact (isZero_cohomologyOverField_iff_isZero_hgroup k f F i).2
    ((isZero_rightDerivedSections_iff_isZero_cohomologyPresheaf _ _ ⊤ i F).2
      (AddCommGrpCat.isZero_of_subsingleton _))

end AlgebraicGeometry

end
