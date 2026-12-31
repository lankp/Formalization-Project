/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/ExtensionByZeroConservative.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.Perfect.MayerVietorisStalkDegeneracies
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesAbelian
public import Mathlib.RingTheory.Etale.Finite
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.CommRingModuleData
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit

/-!
# Extension by zero along an étale morphism is conservative

Let `f : X ⟶ Y` be an étale morphism of algebraic spaces. The stalk of `f_! M` at the image of a
geometric point `x` of `X` has the stalk of `M` at `x` as a summand. So `f_!` reflects zero objects
and, being exact, isomorphisms.

## Main results

* `AlgebraicGeometry.Space.isZero_of_isZero_leftAdjoint_etaleModulePullback`: extension by zero
  reflects zero objects.
* `AlgebraicGeometry.Space.isIso_of_isIso_map_leftAdjoint_etaleModulePullback`: it reflects
  isomorphisms of modules.
* `AlgebraicGeometry.Space.isIso_of_isIso_mapDerivedCategory_map_leftAdjoint_etaleModulePullback`:
  it reflects isomorphisms of the derived category.

## Implementation notes

Extension by zero is an arbitrary left adjoint of the restriction.

## References

* [Stacks Project, Tag 08GU](https://stacks.math.columbia.edu/tag/08GU)
* [Stacks Project, Tag 04K5](https://stacks.math.columbia.edu/tag/04K5)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v₁ v₂ u₁ u₂ u

namespace CategoryTheory

/-- An exact functor of abelian categories that reflects zero objects reflects isomorphisms. -/
theorem Functor.isIso_of_isIso_map_of_reflects_isZero {A : Type u₁} [Category.{v₁} A] [Abelian A]
    {D : Type u₂} [Category.{v₂} D] [Abelian D] (F : A ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (hF : ∀ M : A, IsZero (F.obj M) → IsZero M) {Xo Yo : A} (g : Xo ⟶ Yo)
    (hg : IsIso (F.map g)) : IsIso g := by
  have := hg
  have hm : Mono g :=
    Preadditive.mono_of_isZero_kernel g
      (hF _ ((isZero_kernel_of_mono (F.map g)).of_iso (PreservesKernel.iso F g)))
  have he : Epi g :=
    Preadditive.epi_of_isZero_cokernel g
      (hF _ ((isZero_cokernel_of_epi (F.map g)).of_iso (PreservesCokernel.iso F g)))
  exact isIso_of_mono_of_epi g

end CategoryTheory

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A sheaf of modules on the small étale site whose stalks at all geometric points are zero is
zero. -/
theorem isZero_of_forall_isZero_edsModuleStalk {X : AlgebraicSpaces B S hS}
    (M : Modules.{u, u} B S hS X.1 X.2)
    (h : ∀ x : GeometricPoint B S hS X.1, IsZero ((edsModuleStalk B S hS x).obj M)) :
    IsZero M := by
  refine DCAG.isZero_of_forall_isZero_sheafModuleFiber (structureRingSheaf B S hS X)
    (isConservativeFamilyOfPoints_etaleSitePoint B S hS X.1 X.2) ?_
  rintro ⟨Φ, hΦ⟩
  obtain ⟨x, rfl⟩ := (ObjectProperty.ofObj_iff _ Φ).1 hΦ
  exact h x

variable {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (hf : IsEtale B S hS f.hom)

/-- A geometric point of `X` as a lift of its image in `Y`. -/
def tautologicalGeometricPointLift (x : GeometricPoint B S hS X.1) :
    GeometricPointLift B S hS f.hom (geometricPointMap f.hom x) :=
  ⟨x.val.value, rfl⟩

/-- The extension by zero along an étale morphism reflects zero objects. -/
theorem isZero_of_isZero_etaleModuleLowerShriek (M : Modules.{u, u} B S hS X.1 X.2)
    (h : IsZero ((etaleModuleLowerShriek B S hS f hf).obj M)) : IsZero M := by
  refine isZero_of_forall_isZero_edsModuleStalk B S hS M fun x ↦ ?_
  refine isZero_edsModuleStalk_of_isZero_sheafFiber B S hS M x ?_
  have hshriek : IsZero ((etaleSitePoint B S hS Y.1 (geometricPointMap f.hom x) Y.2).sheafFiber.obj
      ((SheafOfModules.toSheaf (structureRingSheaf B S hS Y)).obj
        ((etaleModuleLowerShriek B S hS f hf).obj M))) :=
    Functor.map_isZero _ (Functor.map_isZero _ h)
  have habelian : IsZero
      ((etaleSitePoint B S hS Y.1 (geometricPointMap f.hom x) Y.2).sheafFiber.obj
        ((abelianEtaleExtensionByZero B S hS f hf).obj
          ((SheafOfModules.toSheaf (structureRingSheaf B S hS X)).obj M))) :=
    hshriek.of_iso
      (((etaleSitePoint B S hS Y.1 (geometricPointMap f.hom x) Y.2).sheafFiber
        (A := AddCommGrpCat.{u})).mapIso ((etaleModuleShriekForgetIso B S hS f hf).app M))
  have hsum : IsZero (∐ fun t : GeometricPointLift B S hS f.hom (geometricPointMap f.hom x) ↦
      (liftSitePoint B S hS f t).sheafFiber.obj
        ((SheafOfModules.toSheaf (structureRingSheaf B S hS X)).obj M)) :=
    habelian.of_iso (EtaleShriekStalk.stalkExtensionByZeroIso B S hS f hf
      (geometricPointMap f.hom x) _).symm
  have h₀ := IsZero.of_mono
    (Sigma.ι (fun t : GeometricPointLift B S hS f.hom (geometricPointMap f.hom x) ↦
      (liftSitePoint B S hS f t).sheafFiber.obj
        ((SheafOfModules.toSheaf (structureRingSheaf B S hS X)).obj M))
      (tautologicalGeometricPointLift B S hS f x)) hsum
  exact h₀

variable {shriek : Modules.{u, u} B S hS X.1 X.2 ⥤ Modules.{u, u} B S hS Y.1 Y.2}
  (adj : shriek ⊣ etaleModulePullback.{u, u} B S hS f hf)

include adj in
/-- A left adjoint of the restriction along an étale morphism reflects zero objects. -/
theorem isZero_of_isZero_leftAdjoint_etaleModulePullback (M : Modules.{u, u} B S hS X.1 X.2)
    (h : IsZero (shriek.obj M)) : IsZero M :=
  isZero_of_isZero_etaleModuleLowerShriek B S hS f hf M
    (h.of_iso ((Adjunction.leftAdjointUniq adj
      (etaleModuleLowerShriekAdjunction B S hS f hf)).app M).symm)

include adj in
/-- An exact left adjoint of the restriction along an étale morphism reflects isomorphisms of
modules. -/
theorem isIso_of_isIso_map_leftAdjoint_etaleModulePullback [shriek.Additive]
    [PreservesFiniteLimits shriek] [PreservesFiniteColimits shriek]
    {M N : Modules.{u, u} B S hS X.1 X.2} (α : M ⟶ N) (h : IsIso (shriek.map α)) : IsIso α :=
  Functor.isIso_of_isIso_map_of_reflects_isZero shriek
    (fun P hP ↦ isZero_of_isZero_leftAdjoint_etaleModulePullback B S hS f hf adj P hP) α h

attribute [local instance] HasDerivedCategory.standard

include adj in
/-- An exact left adjoint of the restriction along an étale morphism reflects isomorphisms of the
derived category. -/
theorem isIso_of_isIso_mapDerivedCategory_map_leftAdjoint_etaleModulePullback [shriek.Additive]
    [PreservesFiniteLimits shriek] [PreservesFiniteColimits shriek]
    {K L : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)} (φ : K ⟶ L)
    (h : IsIso (shriek.mapDerivedCategory.map φ)) : IsIso φ := by
  rw [DerivedCategory.isIso_iff]
  intro n
  exact isIso_of_isIso_map_leftAdjoint_etaleModulePullback B S hS f hf adj _
    ((shriek.isIso_mapDerivedCategory_map_iff φ).1 h n)

end AlgebraicGeometry.Space
