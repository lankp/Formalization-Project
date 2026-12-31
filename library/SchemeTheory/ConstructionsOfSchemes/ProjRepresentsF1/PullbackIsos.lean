/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjRepresentsF1/PullbackIsos.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
public import SchemeTheory.ConstructionsOfSchemes.ProjRepresentsF1.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwists.Statement
public import Preliminaries.SheavesOfModules.PullbackTensorIso.Invertible
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree

/-!
# Pullback of sheaves of modules on schemes and tensor products

Pullback along a morphism of schemes `g : T' ⟶ T` commutes with the tensor product of sheaves of
modules: `g^*(M ⊗ N) ≅ g^*M ⊗ g^*N` ([Stacks, Tag 01CD]).

## References

* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProjTwists

namespace DCAG.AlgebraicGeometry.ProjRepresentsF1

universe u

variable {T T' : Scheme.{u}} (g : T' ⟶ T)

/-! ### The isomorphism for schemes -/

/-- Pullback along a morphism of schemes commutes with the tensor product of sheaves of modules,
`g^*(M ⊗ N) ≅ g^*M ⊗ g^*N` ([Stacks, Tag 01CD]).

It is one component of the isomorphism of bifunctors `DCAG.PullbackTensorIso.pullbackTensorIso`, for
the morphism of ringed spaces underlying `g`. -/
public def pullbackTensorSchemeIso (M N : T.Modules) :
    (Scheme.Modules.pullback g).obj
        (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
          ⟨(T).presheaf, (T).IsSheaf⟩).obj M).obj N) ≅
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
          ⟨(T').presheaf, (T').IsSheaf⟩).obj ((Scheme.Modules.pullback g).obj M)).obj
        ((Scheme.Modules.pullback g).obj N) :=
  (DCAG.PullbackTensorIso.pullbackTensorIso g.toLRSHom.toShHom).app (M, N)

end DCAG.AlgebraicGeometry.ProjRepresentsF1

end
