/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleModulePullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtalePostcomp

/-!
# Pullback of modules along an étale morphism of algebraic spaces

Let `f : X ⟶ Y` be an étale morphism of algebraic spaces over `S`.  A chart `U ⟶ X` and its
composite with `f` have the same scheme.  The pullback of modules along `f` is therefore the
restriction along `AlgebraicGeometry.Space.smallEtalePostcomp`, without a change of rings.

## Main definitions

* `AlgebraicGeometry.Space.etaleModulePullback`: the pullback of modules along `f`.

## References

* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
-/

@[expose] public section

open CategoryTheory

universe u m

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

/-- Composition with an étale morphism is continuous for the topologies of the small étale ringed
sites. -/
instance smallEtaleRingedSite_isContinuous_smallEtalePostcomp
    (f : X ⟶ Y) (hf : IsEtale B S hS f.hom) :
    (smallEtalePostcomp B S hS f hf).IsContinuous
      (smallEtaleRingedSite B S hS X.1 X.2).J
      (smallEtaleRingedSite B S hS Y.1 Y.2).J := by
  change (smallEtalePostcomp B S hS f hf).IsContinuous
    (SmallEtale.topology B S hS X.1) (SmallEtale.topology B S hS Y.1)
  infer_instance

/-- The pullback of modules along an étale morphism `f : X ⟶ Y` of algebraic spaces. -/
noncomputable def etaleModulePullback (f : X ⟶ Y) (hf : IsEtale B S hS f.hom) :
    Modules.{u, m} B S hS Y.1 Y.2 ⥤ Modules.{u, m} B S hS X.1 X.2 :=
  SheafOfModules.pushforward (F := smallEtalePostcomp B S hS f hf)
    (𝟙 ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)))

/-- The map on sections over a chart `U` of `X` of a morphism between pullbacks of modules, as a map
between the sections over the composite chart of `Y`. -/
noncomputable def etaleModulePullbackHomApp (f : X ⟶ Y) (hf : IsEtale B S hS f.hom)
    {M N : Modules.{u, m} B S hS Y.1 Y.2}
    (ψ : (etaleModulePullback B S hS f hf).obj M ⟶ (etaleModulePullback B S hS f hf).obj N)
    (U : SmallEtale B S hS X.1) :
    M.val.obj (Opposite.op ((smallEtalePostcomp B S hS f hf).obj U)) ⟶
      N.val.obj (Opposite.op ((smallEtalePostcomp B S hS f hf).obj U)) :=
  ψ.val.app (Opposite.op U)

/-- The map `etaleModulePullbackHomApp` is the map on sections over `U`, applied to an element. -/
theorem etaleModulePullbackHomApp_apply (f : X ⟶ Y) (hf : IsEtale B S hS f.hom)
    {M N : Modules.{u, m} B S hS Y.1 Y.2}
    (ψ : (etaleModulePullback B S hS f hf).obj M ⟶ (etaleModulePullback B S hS f hf).obj N)
    (U : SmallEtale B S hS X.1)
    (t : M.val.obj (Opposite.op ((smallEtalePostcomp B S hS f hf).obj U))) :
    etaleModulePullbackHomApp B S hS f hf ψ U t = ψ.val.app (Opposite.op U) t := rfl

/-- The map `etaleModulePullbackHomApp` is the map on sections over `U`. -/
theorem etaleModulePullbackHomApp_eq (f : X ⟶ Y) (hf : IsEtale B S hS f.hom)
    {M N : Modules.{u, m} B S hS Y.1 Y.2}
    (ψ : (etaleModulePullback B S hS f hf).obj M ⟶ (etaleModulePullback B S hS f hf).obj N)
    (U : SmallEtale B S hS X.1) :
    etaleModulePullbackHomApp B S hS f hf ψ U = ψ.val.app (Opposite.op U) := rfl

end AlgebraicGeometry.Space

end
