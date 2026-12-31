/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Cohomology/InjectiveQcoh/InjectiveQcohSpace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentModules
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.WeaklyAssociatedPushforward
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackQuasicoherence
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import SchemeTheory.Descent.LocalProperties.Noetherian

/-!
# Direct and inverse images of quasi-coherent modules on algebraic spaces

## References

* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03M9](https://stacks.math.columbia.edu/tag/03M9)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

variable {X Y : AlgebraicSpaces B S hS}

/-- The direct image along `j : Y ⟶ X` on quasi-coherent modules, if it preserves them. -/
noncomputable def chartQuasicoherentPushforward (j : Y ⟶ X)
    (hqc : ∀ M : QuasicoherentSheaves.{u, u} B S hS Y.1 Y.2,
      ((modulePushforward B S hS j).obj M.obj).IsQuasicoherentOnSite) :
    QuasicoherentSheaves.{u, u} B S hS Y.1 Y.2 ⥤
      QuasicoherentSheaves.{u, u} B S hS X.1 X.2 :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ modulePushforward B S hS j) hqc

/-- For an étale `j`, the inverse image of quasi-coherent modules is left adjoint to the direct
image. -/
noncomputable def chartQuasicoherentAdjunction (j : Y ⟶ X) (hjet : IsEtale B S hS j.hom)
    (hqc : ∀ M : QuasicoherentSheaves.{u, u} B S hS Y.1 Y.2,
      ((modulePushforward B S hS j).obj M.obj).IsQuasicoherentOnSite) :
    quasicoherentPullbackOfIsEtale B S hS j hjet ⊣
      chartQuasicoherentPushforward B S hS j hqc :=
  (modulePullbackAdjunction B S hS j).restrictFullyFaithful
    (ObjectProperty.fullyFaithfulι _) (ObjectProperty.fullyFaithfulι _)
    (Iso.refl _) (Iso.refl _)

/-- For an étale `j`, the inverse image of quasi-coherent modules is faithful if that of all modules
is. -/
theorem faithful_quasicoherentPullbackOfIsEtale (j : Y ⟶ X) (hjet : IsEtale B S hS j.hom)
    [(modulePullback B S hS j).Faithful] :
    (quasicoherentPullbackOfIsEtale B S hS j hjet).Faithful := by
  constructor
  intro M N g h hgh
  have hgh0 := congrArg CategoryTheory.InducedCategory.Hom.hom hgh
  have hgh' : (modulePullback B S hS j).map g.hom = (modulePullback B S hS j).map h.hom := hgh0
  exact CategoryTheory.InducedCategory.hom_ext ((modulePullback B S hS j).map_injective hgh')

end AlgebraicGeometry.Space
