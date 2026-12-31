/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Intersection/TorFormula/TorSheafStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; without the declarations that this
library does not need; docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Intersection.TorFormula.CoherentTorSheaves
public import Preliminaries.CohomologyOnSites.KFlat.ChosenResolution
public import Preliminaries.CommutativeAlgebra.Depth.Localization
public import Preliminaries.DerivedCategories.Embedding.ExtendMap
public import Preliminaries.ModulesOnSites.Presheaf.SheafInternalHomFirstVariable
public import Preliminaries.ModulesOnSites.Sheaf.InternalHomRestriction
public import Preliminaries.ModulesOnSites.Sheaf.TensorHomAdjunction
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.KFlat.ProjectiveResolution
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleTensor
public import Preliminaries.MoreOnAlgebra.Tor.InDegree
public import Preliminaries.MoreOnAlgebra.TorsionFree
public import Preliminaries.SheavesOfModules.Coherent
public import Preliminaries.SheavesOfModules.ReflexiveHull.LocalKernelPresentation
public import SchemeTheory.CohomologyOfSchemes.Coherent.LocalHom
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.Divisors.Reflexive.DualMap
public import SchemeTheory.Divisors.Reflexive.ExtensionChain.StalkCriterion
public import SchemeTheory.Divisors.ReflexiveHull.DualStalk

/-!
# A K-flat resolution of a module

Every $\mathcal{O}_X$-module $\mathcal{F}$ on a scheme has a K-flat resolution
$\mathcal{K}^\bullet \to \mathcal{F}$, functorial in the category of complexes.  Derived tensor
products with $\mathcal{F}$, and so the sheaves $\operatorname{Tor}_p^{\mathcal{O}_X}(\mathcal{F},
\mathcal{G})$, are computed from it.

## Main definitions

* `AlgebraicGeometry.TorFormula.flatRes`: the chosen K-flat resolution of a module.
* `AlgebraicGeometry.TorFormula.flatResHom`: its augmentation, a quasi-isomorphism.

## References

* [Stacks Project, Tag 0AZT](https://stacks.math.columbia.edu/tag/0AZT)
* [Stacks Project, Tag 06YF](https://stacks.math.columbia.edu/tag/06YF)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace
open DCAG.AlgebraicGeometry.ReflexiveModules (schemeRingedSite)

universe u

namespace AlgebraicGeometry.TorFormula

variable (X : Scheme.{u}) (F : X.Modules)

/-- Presheaves of abelian groups on the open subsets of a scheme have a sheafification. -/
instance hasWeakSheafify_schemeRingedSite :
    HasWeakSheafify (schemeRingedSite X).J AddCommGrpCat.{u} :=
  inferInstanceAs (HasWeakSheafify (Opens.grothendieckTopology ↥X) AddCommGrpCat.{u})

/-- A morphism of presheaves of abelian groups on the open subsets of a scheme induces an
isomorphism of sheaves if and only if it is locally bijective. -/
instance wEqualsLocallyBijective_schemeRingedSite :
    (schemeRingedSite X).J.WEqualsLocallyBijective AddCommGrpCat.{u} :=
  inferInstanceAs ((Opens.grothendieckTopology ↥X).WEqualsLocallyBijective AddCommGrpCat.{u})

/-- The chosen K-flat resolution of an $\mathcal{O}_X$-module placed in degree $0$. -/
def flatRes : CochainComplex X.Modules ℤ :=
  DCAG.Cohomology.kFlatResolution (schemeRingedSite X)
    ((HomologicalComplex.single X.Modules (ComplexShape.up ℤ) 0).obj F)

/-- The augmentation of the chosen K-flat resolution. -/
def flatResHom : flatRes X F ⟶ (HomologicalComplex.single X.Modules (ComplexShape.up ℤ) 0).obj F :=
  DCAG.Cohomology.kFlatResolutionHom (schemeRingedSite X)
    ((HomologicalComplex.single X.Modules (ComplexShape.up ℤ) 0).obj F)

/-- The chosen resolution is K-flat. -/
theorem flatRes_kFlat : DCAG.SheafOfModules.KFlat.{u, u, u} X.sheaf (flatRes X F) :=
  DCAG.Cohomology.kFlatResolution_kFlat (schemeRingedSite X) _

/-- The augmentation of the chosen resolution is a quasi-isomorphism. -/
instance flatResHom_quasiIso : QuasiIso (flatResHom X F) :=
  DCAG.Cohomology.kFlatResolutionHom_quasiIso (schemeRingedSite X) _

end AlgebraicGeometry.TorFormula

end
