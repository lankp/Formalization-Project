/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartBaseChangeVanishingChartRing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.Canonical
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.HomDescent
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeAmple
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompact
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleLocalRingFibreProduct
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedCriteria
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartModuleRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackQuasicoherentFromChartDiagrams
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheafChartRestriction
public import SchemeTheory.MorphismsOfSchemes.QuasiAffineSource.Basic
public import SchemeTheory.PropertiesOfSchemes.AmpleAndExtension.Separated
public import SchemeTheory.PropertiesOfSchemes.AmpleBridge.Basic

/-!
# Restriction of a map of modules to an étale chart

Let `V` be a scheme étale over an algebraic space `Y`.  The restriction of a map of `𝒪_Y`-modules to
`V`, as an algebraic space, has the same map on global sections as the given map on the sections
over `V`.

## Main results

* `AlgebraicGeometry.Space.etaleModulePullback_chartToSpace_map_val_app_idEtaleChart`: the statement
  above.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

/-- Let `u` be a map of modules on an algebraic space `Y` and `V` a scheme étale over `Y`.  On the
global sections over `V`, the restriction of `u` to `V` is the map of `u` on the sections over `V`.
-/
theorem etaleModulePullback_chartToSpace_map_val_app_idEtaleChart
    {F G : Modules.{u, u} B S hS Y.1 Y.2} (u : F ⟶ G) (V : SmallEtale B S hS Y.1) :
    ((etaleModulePullback B S hS (chartToSpace B S hS Y V)
          (isEtale_chartToSpace B S hS Y V)).map u).val.app
        (op (idEtaleChart B S hS ((SmallEtale.toOver B S hS Y.1).obj V))) =
      u.val.app (op V) :=
  QuasiCoherentDescent.etaleModulePullback_map_val_app B S hS
    (chartToSpace B S hS Y V) (isEtale_chartToSpace B S hS Y V) u _

end AlgebraicGeometry.Space

end
