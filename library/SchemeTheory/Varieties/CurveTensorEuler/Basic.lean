/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CurveTensorEuler/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; proofs, docstrings.
-/
module

public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.ModulesOnSites.Differentials
public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.AlgebraicGeometry.ResidueField
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace
public import Preliminaries.SheavesOfModules.LocallyFree
public import SchemeTheory.Varieties.Curve.Defs
public import SchemeTheory.Varieties.Curve.Degree
public import SchemeTheory.Varieties.EulerChar.EulerCharacteristic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The fibre rank of a sheaf of modules at a point

The fibre of a sheaf of modules at a point of a scheme is the tensor product of its stalk with the
residue field over the local ring. The fibre rank is its dimension over the residue field.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.fiberRank`: the dimension over the residue field of the
  fibre of a sheaf of modules at a point.

## Implementation notes

The stalk of the module is taken in the category of presheaves of modules, and carries its
module structure over the stalk of the structure sheaf; the residue field is an algebra over
that stalk through `Scheme.residue`. Both instances have to be supplied explicitly, since
neither is found by instance search.

## References

* [Stacks Project, Tag 05P2](https://stacks.math.columbia.edu/tag/05P2)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- The fibre rank of a sheaf of modules `F` at a point `x`: the dimension over `κ(x)` of the tensor
product of the stalk `F_x` with `κ(x)` over the local ring at `x`. It is `0` if this dimension is
infinite. -/
@[sga "1 I 7.5" "more general"]
def fiberRank {X : Scheme.{u}} (F : X.Modules) (x : X) : ℕ :=
  letI : Module (X.presheaf.stalk x) (F.presheaf.stalk x) :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := X.presheaf) F.val x
  letI : Algebra (X.presheaf.stalk x) (X.residueField x) :=
    (X.residue x).hom.toAlgebra
  Module.finrank (X.residueField x)
    (X.residueField x ⊗[X.presheaf.stalk x] F.presheaf.stalk x)

end AlgebraicGeometry.Scheme.Modules

end
