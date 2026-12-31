/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Fibres/BertiniFamilyDivisors.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; docstrings.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.BaseAlgebra
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.DegreeZero.AtPrime
public import Preliminaries.CommutativeAlgebra.ProjectiveSpectrum.Topology
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.ModulesOnSites.Sheaf.RingedPoint
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackProperties
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.SheavesOfModules.Divisors.TensorPower
public import Preliminaries.SheavesOfModules.SheafRankOne.Basic
public import Preliminaries.SheavesOnSpaces.Conormal.RestrictPullback
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.ChowHomologyAndChernClasses.ZeroScheme.Pullback
public import SchemeTheory.Descent.EffectiveEpi.QuasicoherentSectionsEqualizer.GlobalSections
public import SchemeTheory.Divisors.RegularSectionCorrespondence
public import SchemeTheory.MorphismsOfSchemes.QuasiSeparated.LocalizedRestriction
public import SchemeTheory.PropertiesOfSchemes.FreeSections
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Global sections of a sheaf of modules as a module over the base ring

For a scheme `X` over a ring `k` and a sheaf of modules `L` on `X`, the global sections `Γ(X, L)`
are a `k`-module.

## Main definitions

* `DCAG.Bertini.baseRingHom`: the ring map `k → Γ(X, 𝒪_X)`.
* `DCAG.Bertini.globalSections`: the `k`-module `Γ(X, L)`.

## References

* [Stacks Project, Tag 0G47](https://stacks.math.columbia.edu/tag/0G47)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace DCAG.Bertini

/-- The ring map `k → Γ(X, 𝒪_X)` given by the structure morphism of a scheme over `k`. -/
def baseRingHom (k : Type u) [CommRing k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) :
    k →+* (X.ringCatSheaf.obj.obj (op ⊤)) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom

/-- The global sections `Γ(X, L)` of a sheaf of modules on a scheme over `k`, as a `k`-module by
restriction of scalars along `k → Γ(X, 𝒪_X)`. -/
@[ega "I 2.2.5"]
def globalSections (k : Type u) [CommRing k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    (L : X.Modules) : ModuleCat.{u} k :=
  (ModuleCat.restrictScalars (baseRingHom k f)).obj (L.val.obj (op ⊤))

end DCAG.Bertini

end
