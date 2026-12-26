/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.Topology.Sheaves.Cohomology.GlobalDerivedHomLinear
public import StacksFrontier.AlgebraicGeometry.Variety.EulerChar.CohomologyLinear

/-!
# The cohomology of the derived sheaf hom of a scheme over a field, linearly over the field

Let $f : X \to \operatorname{Spec} k$ be a scheme over a field, $R\Gamma$ a right derived functor
of the global sections functor of $X$ and $E$, $F$ objects of $D(\mathcal O_X)$.  The module
$H^n(R\Gamma(X, R\mathcal{H}om(E, F)))$ over $\Gamma(X, \mathcal O_X)$, with its scalars
restricted to $k$, is $\operatorname{Hom}_{D(\mathcal O_X)}(E, F[n])$ with the $k$-linear
structure `AlgebraicGeometry.modulesLinearOverField` of $D(\mathcal O_X)$.

## Main definitions

* `AlgebraicGeometry.Scheme.baseFieldToGlobalFunctions`: the ring map
  $k \to \Gamma(X, \mathcal O_X)$ of a scheme over $k$.
* `AlgebraicGeometry.Scheme.homologyRightDerivedSectionsDerivedSheafHomLinearEquivOverField`:
  $H^n(R\Gamma(X, R\mathcal{H}om(E, F))) \simeq_k \operatorname{Hom}(E, F[n])$.

## Main results

* `AlgebraicGeometry.Scheme.baseFieldToGlobalFunctions_smul`: on $D(\mathcal O_X)$, a scalar of
  $k$ acts as its image in $\Gamma(X, \mathcal O_X)$.

## References

* [Stacks, Tag 0B6A]
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.Cohomology.HypercohomologyEdge.HomologyComparison (homotopySections)
open scoped Stacks.Topology.SheafTensorAdditiveOnOpens

universe u

attribute [local instance 10000] HasDerivedCategory.standard

noncomputable section

namespace AlgebraicGeometry.Scheme

attribute [local instance] RingedSpace.linearGlobalFunctions

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- The ring map $k \to \Gamma(X, \mathcal O_X)$ of a scheme $f : X \to \operatorname{Spec} k$
over a field: the map on global functions of $f$ after $k = \Gamma(\operatorname{Spec} k,
\mathcal O)$. -/
def baseFieldToGlobalFunctions :
    k →+* (structureSheafRing X.toRingedSpace).obj.obj (op ⊤) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom

/-- The image of $c \in k$ in $\Gamma(X, \mathcal O_X)$ is the image under $f$ of the global
function $c$ of $\operatorname{Spec} k$. -/
theorem baseFieldToGlobalFunctions_apply (c : k) :
    baseFieldToGlobalFunctions k f c = f.appTop.hom ((Scheme.ΓSpecIso (.of k)).inv.hom c) :=
  rfl

/-- On the modules on a scheme $X$ over a field $k$, the image in $\Gamma(X, \mathcal O_X)$ of a
scalar $c \in k$ acts on an object as $c$ acts for the $k$-linear structure
`AlgebraicGeometry.modulesLinearOverField`. -/
theorem baseFieldToGlobalFunctions_smul_id (c : k)
    (B : Stacks.SheafOfModules.StructureSheafModules X.sheaf) :
    baseFieldToGlobalFunctions k f c • 𝟙 B =
      (letI : Linear k (Stacks.SheafOfModules.StructureSheafModules X.sheaf) :=
          modulesLinearOverField k f;
        c • 𝟙 B) := by
  ext U x
  rfl

/-- On the derived category of modules on a scheme $X$ over a field $k$, a scalar $c \in k$ acts,
for the $k$-linear structure `AlgebraicGeometry.modulesLinearOverField`, as its image in
$\Gamma(X, \mathcal O_X)$ acts. -/
theorem baseFieldToGlobalFunctions_smul (c : k)
    {E F : DerivedCategory (Stacks.SheafOfModules.StructureSheafModules X.sheaf)} (g : E ⟶ F) :
    baseFieldToGlobalFunctions k f c • g =
      (letI : Linear k (Stacks.SheafOfModules.StructureSheafModules X.sheaf) :=
          modulesLinearOverField k f;
        c • g) := by
  let : Linear k (Stacks.SheafOfModules.StructureSheafModules X.sheaf) :=
    modulesLinearOverField k f
  exact DerivedCategory.smul_eq_smul_of_forall _ c (baseFieldToGlobalFunctions_smul_id k f c) g

variable
  (RΓ : DerivedCategory (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) ⥤
    DerivedCategory (ModuleCat.{u} ((structureSheafRing X.toRingedSpace).obj.obj (op ⊤))))
  (α : homotopySections (structureSheafRing X.toRingedSpace)
      (⊤ : TopologicalSpace.Opens X.toRingedSpace.carrier) ⟶ DerivedCategory.Qh ⋙ RΓ)
  [RΓ.IsRightDerivedFunctor α
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
      (ComplexShape.up ℤ))]

/-- **The cohomology of the derived sheaf hom of a scheme over a field computes morphisms in the
derived category, linearly over the field.**  For a scheme $f : X \to \operatorname{Spec} k$, a
right derived functor $R\Gamma$ of the global sections functor of $X$ and objects $E$, $F$ of
$D(\mathcal O_X)$, the $\Gamma(X, \mathcal O_X)$-module $H^n(R\Gamma(X, R\mathcal{H}om(E, F)))$,
with its scalars restricted along $k \to \Gamma(X, \mathcal O_X)$, is
$\operatorname{Hom}_{D(\mathcal O_X)}(E, F[n])$ with the $k$-linear structure
`AlgebraicGeometry.modulesLinearOverField`.  On elements it is
`AlgebraicGeometry.RingedSpace.homologyRightDerivedSectionsDerivedSheafHomAddEquiv`
([Stacks, Tag 0B6A]). -/
def homologyRightDerivedSectionsDerivedSheafHomLinearEquivOverField
    (E F : DerivedCategory X.Modules) (n : ℤ) :
    letI := modulesLinearOverField k f
    ((ModuleCat.restrictScalars (baseFieldToGlobalFunctions k f)).obj
        ((DerivedCategory.homologyFunctor
            (ModuleCat.{u} ((structureSheafRing X.toRingedSpace).obj.obj (op ⊤))) n).obj
          (RΓ.obj (((Stacks.SheafOfModules.derivedSheafHom X.sheaf).obj (op E)).obj F))))
      ≃ₗ[k] (E ⟶ F⟦n⟧) :=
  letI := modulesLinearOverField k f
  AddEquiv.toLinearEquiv (M₂ := (E ⟶ F⟦n⟧))
    (RingedSpace.homologyRightDerivedSectionsDerivedSheafHomAddEquiv X.toRingedSpace RΓ α E F n)
    fun c x ↦
      (RingedSpace.homologyRightDerivedSectionsDerivedSheafHomAddEquiv_smul X.toRingedSpace RΓ α
        E F n (baseFieldToGlobalFunctions k f c) x).trans
        (baseFieldToGlobalFunctions_smul k f c _)

/-- The linear equivalence
`AlgebraicGeometry.Scheme.homologyRightDerivedSectionsDerivedSheafHomLinearEquivOverField` is
`AlgebraicGeometry.RingedSpace.homologyRightDerivedSectionsDerivedSheafHomAddEquiv` on
elements. -/
@[simp]
theorem homologyRightDerivedSectionsDerivedSheafHomLinearEquivOverField_apply
    (E F : DerivedCategory X.Modules) (n : ℤ)
    (x : (DerivedCategory.homologyFunctor
          (ModuleCat.{u} ((structureSheafRing X.toRingedSpace).obj.obj (op ⊤))) n).obj
        (RΓ.obj (((Stacks.SheafOfModules.derivedSheafHom X.sheaf).obj (op E)).obj F))) :
    homologyRightDerivedSectionsDerivedSheafHomLinearEquivOverField k f RΓ α E F n x =
      RingedSpace.homologyRightDerivedSectionsDerivedSheafHomAddEquiv X.toRingedSpace RΓ α E F
        n x :=
  rfl

end AlgebraicGeometry.Scheme
