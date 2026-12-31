/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FlatModuleAtGeometricPoint.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FlatEtaleLocalRing
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricStalkBaseChange

/-!
# Flatness of a module over the target at a geometric point

Let `f : X ⟶ Y` be a morphism of algebraic spaces, `F` an `𝒪_X`-module and `x̄` a geometric point of
`X` with image `ȳ`.

## Main definitions

* `AlgebraicGeometry.Space.IsFlatOverAtOnChartDiagram`: **Stacks 05VU, (1)**, at one point of one
  commutative square of étale charts.
* `AlgebraicGeometry.Space.IsFlatOverAtGeometricPoint`: **Stacks 05VU, (2)**, the stalk `F_x̄` is
  flat over the étale local ring `𝒪_{Y, ȳ}`.

## Main results

* `AlgebraicGeometry.Space.flat_chartLocalRing_geometricModuleStalk_iff`: `F_x̄` is flat over `𝒪_{Y,
  ȳ}` if and only if it is flat over the local ring of a chart of `Y`.

## References

* [Stacks Project, Tag 05VU](https://stacks.math.columbia.edu/tag/05VU)
-/

@[expose] public noncomputable section

open CategoryTheory IsLocalRing

universe u m

/-- Flatness of a module is unchanged by restriction of scalars along a ring isomorphism. -/
private theorem flat_compHom_ringEquiv_iff
    {R T M : Type*} [CommRing R] [CommRing T] [AddCommGroup M] [Module T M]
    (e : R ≃+* T) :
    letI : Module R M := Module.compHom M e.toRingHom
    (Module.Flat R M ↔ Module.Flat T M) := by
  let : Algebra R T := e.toRingHom.toAlgebra
  let : Module R M := Module.compHom M e.toRingHom
  let : IsScalarTower R T M := IsScalarTower.of_algebraMap_smul (fun _ _ ↦ rfl)
  let : IsLocalization (⊥ : Submonoid R) T :=
    IsLocalization.of_le_isUnit_of_bijective (by
      rintro x ⟨r, hr, rfl⟩
      have hr' : r = 1 := hr
      simp [hr']) e.bijective
  exact (Module.flat_iff_of_isLocalization T (⊥ : Submonoid R) M).symm

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- For a commutative square of étale charts `U ⟶ V` of `f` and a point `u` of `U`, the restriction
of `F` to `U` is flat over `V` at `u`. -/
noncomputable abbrev IsFlatOverAtOnChartDiagram {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) {f : X ⟶ Y}
    (F : Modules.{u, u} B S hS X hX) (d : ChartDiagram B S hS X Y f)
    (u : chartScheme d.U) : Prop :=
  AlgebraicGeometry.IsFlatOverAt
    (LocallyRingedSpace.forgetToSheafedSpace.map
      ((BigFppfOver.toScheme B S hS).map d.g).toLRSHom)
    (restrictToChart B S hS hX F d.U) u

/-- **Stacks 05VU, (2).** The stalk of the `𝒪_X`-module `F` at the geometric point `x̄` is flat over
the étale local ring of `Y` at the image of `x̄`. -/
noncomputable def IsFlatOverAtGeometricPoint {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (F : Modules.{u, m} B S hS X.1 X.2) (xbar : GeometricPoint B S hS X.1) : Prop :=
  letI : Module (etaleLocalRing B S hS Y.1 (geometricPointMap f.hom xbar))
      (geometricModuleStalk B S hS X xbar F) :=
    Module.compHom _ (etaleLocalRingMap X.2 f.hom xbar)
  Module.Flat (etaleLocalRing B S hS Y.1 (geometricPointMap f.hom xbar))
    (geometricModuleStalk B S hS X xbar F)

/-- A module with zero stalk at `x̄` is flat over the target at `x̄`. -/
theorem isFlatOverAtGeometricPoint_of_subsingleton_geometricModuleStalk
    {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (F : Modules.{u, m} B S hS X.1 X.2)
    (xbar : GeometricPoint B S hS X.1)
    (h : Subsingleton (geometricModuleStalk B S hS X xbar F)) :
    IsFlatOverAtGeometricPoint B S hS f F xbar := by
  let : Module (etaleLocalRing B S hS Y.1 (geometricPointMap f.hom xbar))
      (geometricModuleStalk B S hS X xbar F) :=
    Module.compHom _ (etaleLocalRingMap X.2 f.hom xbar)
  have := h
  exact Module.Flat.of_retract
    (M := etaleLocalRing B S hS Y.1 (geometricPointMap f.hom xbar))
    0 0 (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)

/-- The stalk `F_x̄` is flat over the local ring `𝒪_{V, v}` of an étale chart of `Y` at the image
`ȳ` of `x̄` if and only if it is flat over the étale local ring `𝒪_{Y, ȳ}`, the strict henselization
of `𝒪_{V, v}`. -/
theorem flat_chartLocalRing_geometricModuleStalk_iff {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (F : Modules.{u, m} B S hS X.1 X.2) (xbar : GeometricPoint B S hS X.1)
    (V : SmallEtaleNeighborhood (geometricPointMap f.hom xbar)) :
    letI : Module (etaleLocalRing B S hS Y.1 (geometricPointMap f.hom xbar))
        (geometricModuleStalk B S hS X xbar F) :=
      Module.compHom _ (etaleLocalRingMap X.2 f.hom xbar)
    letI : Module (chartLocalRing B S hS Y.1 V) (geometricModuleStalk B S hS X xbar F) :=
      Module.compHom _ ((etaleLocalRingMap X.2 f.hom xbar).comp
        (chartLocalRingToEtaleLocalRing B S hS Y.1 Y.2 V))
    (Module.Flat (chartLocalRing B S hS Y.1 V) (geometricModuleStalk B S hS X xbar F) ↔
      IsFlatOverAtGeometricPoint B S hS f F xbar) := by
  let T := chartHenselizationTower B S hS Y.1 V
  let e := chartStrictHenselizationEquiv B S hS Y.1 Y.2 V
  let N := geometricModuleStalk B S hS X xbar F
  let : Module (etaleLocalRing B S hS Y.1 (geometricPointMap f.hom xbar)) N :=
    Module.compHom _ (etaleLocalRingMap X.2 f.hom xbar)
  let : Module T.strictHenselization N := Module.compHom _ e.toRingHom
  let : Module T.henselization N :=
    Module.compHom _ (algebraMap T.henselization T.strictHenselization)
  let : Module (chartLocalRing B S hS Y.1 V) N :=
    Module.compHom _ (algebraMap _ T.strictHenselization)
  have h1 : List.TFAE [Module.Flat (chartLocalRing B S hS Y.1 V) N,
      Module.Flat T.henselization N, Module.Flat T.strictHenselization N] :=
    flat_tfae_henselization (R := (chartLocalRing B S hS Y.1 V))
      (Rh := T.henselization) (Rsh := T.strictHenselization)
      (K := separableClosure (ResidueField (chartLocalRing B S hS Y.1 V))
        (chartGeometricPoint V).residueField) (Msh := N)
  have h2 := flat_compHom_ringEquiv_iff (M := N) e
  exact (h1.out 1 3).trans h2

end AlgebraicGeometry.Space

end
