/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DeRham/ExteriorPowerPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.DifferentialGradedSheaves.DeRham.Complex.ExteriorAlgebraComparison
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorAlgebraPullbackIso
public import Preliminaries.SheavesOfModules.DeRham.Complex.DifferentialForms
public import SchemeTheory.Descent.FpqcQuasiFinite
public import SchemeTheory.Descent.SchemeProperty.FpqcLocal
public import SchemeTheory.Descent.SurjectiveEtaleDescent
public import SchemeTheory.MorphismsOfSchemes.Descent.Germs.EtaleQuasiFinite
public import SchemeTheory.MorphismsOfSchemes.Differentials.Functoriality
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.ChosenEtaleSite
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite

/-!
# Exterior powers and pullback

For a morphism of schemes `f : X' ⟶ X` and a module `F` on `X`, `f^*(⋀ⁿ F) ≅ ⋀ⁿ(f^* F)`.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.exteriorPowerPullbackIso`: the exterior power of a sheaf of
  modules on a scheme commutes with pullback: `f^*(⋀ⁿ F) ≅ ⋀ⁿ(f^*F)`, the exterior-algebra case of
  [Stacks, Tag 01CI] in degree `n`.

## References

* [Stacks Project, Tag 01CI](https://stacks.math.columbia.edu/tag/01CI)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- The exterior power of a sheaf of modules on a scheme commutes with pullback:
`f^*(⋀ⁿ F) ≅ ⋀ⁿ(f^*F)`, the exterior-algebra case of [Stacks, Tag 01CI] in degree `n`. -/
noncomputable def exteriorPowerPullbackIso {X' X : Scheme.{u}} (f : X' ⟶ X) (F : X.Modules)
    (n : ℤ) :
    (Scheme.Modules.pullback f).obj (exteriorPower F n) ≅
      exteriorPower ((Scheme.Modules.pullback f).obj F) n :=
  (DCAG.PullbackExteriorAlgebra.exteriorAlgebraPullbackIso f.toLRSHom.toShHom
      (exteriorAlgebra F) (exteriorGenerator F)
      (exteriorAlgebra ((Scheme.Modules.pullback f).obj F))
      (exteriorGenerator ((Scheme.Modules.pullback f).obj F))
      (isExteriorAlgebra_exteriorAlgebra F)
      (isExteriorAlgebra_exteriorAlgebra _)).app n

end AlgebraicGeometry.Scheme.Modules
