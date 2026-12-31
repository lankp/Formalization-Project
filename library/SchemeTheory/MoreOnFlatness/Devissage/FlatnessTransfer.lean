/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Devissage/FlatnessTransfer.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.HomologicalAlgebra.Abelian.Basic
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Tensor
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Flat
public import Preliminaries.SheavesOfModules.RingedSpace.Flat
public import SchemeTheory.Descent.Finiteness.PushforwardFinite
public import SchemeTheory.Descent.GermSourceAndTarget.Flat
public import SchemeTheory.LocalCohomology.CoherentPushforwardCriteria.ClosedImmersionCoherence
public import SchemeTheory.MoreOnFlatness.Devissage.ElementaryDevissage
public import SchemeTheory.MoreOnMorphisms.FiniteSingletonFibre
public import SchemeTheory.MorphismsOfSchemes.Birational.DenseOpenIso
public import SchemeTheory.MorphismsOfSchemes.FinitePresentation.LocallyNoetherian
public import SchemeTheory.MorphismsOfSchemes.Flat.AffinePushforward
public import SchemeTheory.PropertiesOfSchemes.IntegralApproximation.Basic

/-!
# Flatness of a direct image along a finite morphism with one point in the fibre

Let $i : X → Y$ be a finite morphism over $S$ such that $x$ is the only point over $i(x)$. A
quasi-coherent module on $X$ is flat over $S$ at $x$ if and only if its direct image is flat over
$S$ at $i(x)$.

## Main results

* `AlgebraicGeometry.isFlatOverAt_pushforward_iff`

## References

* [Stacks Project, Tag 057U](https://stacks.math.columbia.edu/tag/057U)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- Let `i : X ⟶ Y` be a finite morphism over `S` such that `x` is the only point over `i x`. A
quasi-coherent module on `X` is flat over `S` at `x` if and only if its direct image is flat over
`S` at `i x`. -/
theorem isFlatOverAt_pushforward_iff {X Y S : Scheme.{u}} (i : X ⟶ Y) (p : Y ⟶ S)
    (f : X ⟶ S) (hcomp : i ≫ p = f) [IsFinite i] (F : X.Modules) [F.IsQuasicoherent] (x : X)
    (hfiber : i ⁻¹' ({i x} : Set Y) = {x}) :
    IsFlatOverAt f.toLRSHom.toShHom F x ↔
      IsFlatOverAt p.toLRSHom.toShHom ((Scheme.Modules.pushforward i).obj F) (i x) := by
  obtain ⟨e⟩ := stalk_isomorphic_pushforward_of_finite_singleton_fiber i x hfiber F
  let Mx := TopCat.Presheaf.stalk F.val.presheaf x
  let My := TopCat.Presheaf.stalk ((Scheme.Modules.pushforward i).obj F).val.presheaf (i x)
  rw [← hcomp]
  let R := S.presheaf.stalk (p (i x))
  let A := Y.presheaf.stalk (i x)
  let α := (p.stalkMap (i x)).hom
  let β := (i.stalkMap x).hom
  let : Algebra R A := α.toAlgebra
  let : Module (X.presheaf.stalk x) Mx :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := X.presheaf) F.val x
  let : Module A Mx := Module.compHom _ β
  let : Module (Y.presheaf.stalk (i x)) My :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := Y.presheaf) ((Scheme.Modules.pushforward i).obj F).val (i x)
  let : Module R Mx := Module.compHom _ ((i ≫ p).stalkMap x).hom
  let : Module R My := Module.compHom _ α
  have : IsScalarTower R A Mx := IsScalarTower.of_algebraMap_smul fun r z => by
    change β (α r) • z = ((i ≫ p).stalkMap x).hom r • z
    exact congrArg (fun φ ↦ φ.hom r • z) (Scheme.Hom.stalkMap_comp i p x).symm
  have : IsScalarTower R A My := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : LinearMap.CompatibleSMul Mx My R A := ⟨fun g r z => by
    rw [← IsScalarTower.algebraMap_smul (R := R) (A := A) (M := My) r (g z),
      ← IsScalarTower.algebraMap_smul (R := R) (A := A) (M := Mx) r z]
    exact g.map_smul _ _⟩
  change Module.Flat R Mx ↔ Module.Flat R My
  exact Module.Flat.equiv_iff (e.toLinearEquiv.restrictScalars R)

end AlgebraicGeometry

end
