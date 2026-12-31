/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/FlatteningStratification/AffineFlatness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import Preliminaries.SheavesOfModules.SectionsColimit.Basic
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModuleFunctors
public import SchemeTheory.CohomologyOfSchemes.AffinePushforward.Basic
public import SchemeTheory.Divisors.Meromorphic.AffineSections
public import SchemeTheory.MoreOnFlatness.FlatteningFunctor.ModuleIsoFlatness
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence.AffineOpenHom
public import SchemeTheory.MorphismsOfSchemes.Flat.QuasicoherentCriteria
public import SchemeTheory.MorphismsOfSchemes.FlatMorphisms.PullbackFlatness
public import SchemeTheory.Schemes.Points.ModuleStalkSpecialization
public import SchemeTheory.Schemes.QuasiCoherent.AffineTilde
import SchemeTheory.Divisors.RelativeAssassinTwo.AffineOpen

/-!
# Flatness over an affine base

## Main results

* `AlgebraicGeometry.isFlatOver_iff_flat_sections`: a quasi-coherent module on an affine scheme `X`
  over an affine scheme `S` is flat over `S` if and only if its global sections are flat over the
  functions of `S`.
* `Module.Flat.of_semilinearEquiv`: flatness is invariant under semilinear isomorphisms.

## References

* [Stacks Project, Tag 01U4](https://stacks.math.columbia.edu/tag/01U4)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction
open TensorProduct
open scoped TensorProduct

universe u v w

/-- Let `e : A ≃+* B` be an isomorphism of rings, `M` an `A`-module and `N` a flat `B`-module.  If
there is an `e`-semilinear isomorphism `M ≃+ N`, then `M` is flat. -/
theorem Module.Flat.of_semilinearEquiv {A B M N : Type*} [CommRing A] [CommRing B]
    [AddCommGroup M] [AddCommGroup N] [Module A M] [Module B N] [Module.Flat B N]
    (e : A ≃+* B) (l : M ≃+ N) (hl : ∀ a m, l (a • m) = e a • l m) : Module.Flat A M :=
  let : Algebra A B := e.toRingHom.toAlgebra
  let : Module A N := Module.compHom N e.toRingHom
  have : IsScalarTower A B N := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : Module.Flat A B := RingHom.Flat.of_bijective e.bijective
  have : Module.Flat A N := Module.Flat.trans A B N
  Module.Flat.of_linearEquiv (l.toLinearEquiv (R := A) hl)

namespace AlgebraicGeometry

/-- Let `f : X ⟶ S` be a morphism of affine schemes.  A quasi-coherent module on `X` is flat over
`S` if and only if its global sections are flat over the functions of `S`. -/
theorem isFlatOver_iff_flat_sections {X S : Scheme.{u}} [IsAffine X] [IsAffine S]
    (f : X ⟶ S) (F : X.Modules) [F.IsQuasicoherent] :
    IsFlatOver f.toLRSHom.toShHom F ↔
      let : Module Γ(S, ⊤) Γ(F, ⊤) := Module.compHom _ f.appTop.hom
      Module.Flat Γ(S, ⊤) Γ(F, ⊤) := by
  have key₁ := (isFlatOver_tfae f F).out 1 2
  have key₄ := (isFlatOver_tfae f F).out 4 1
  have htop : (⊤ : X.Opens) ≤ f ⁻¹ᵁ ⊤ := by simp
  have hinst : Module.compHom Γ(F, ⊤) (f.appLE (⊤ : S.Opens) (⊤ : X.Opens) htop).hom =
      Module.compHom Γ(F, ⊤) f.appTop.hom := by
    rw [DCAG.AffineAlgebraEquivalence.appLE_top_top]
  refine ⟨fun h ↦ hinst ▸ key₁.mp h ⊤ (isAffineOpen_top X) ⊤ (isAffineOpen_top S) htop,
    fun h ↦ key₄.mp ⟨PUnit.{u + 1}, fun _ ↦ ⊤, ?_, fun _ ↦ isAffineOpen_top S,
      fun _ ↦ ⟨PUnit.{u + 1}, fun _ ↦ ⊤, by simp, fun _ ↦ isAffineOpen_top X, fun _ ↦ ?_⟩⟩⟩
  · simp [TopologicalSpace.IsOpenCover]
  · dsimp only
    exact hinst.symm ▸ h

/-- Flatness over `S` of the inverse image of a module on `X` may be tested on a scheme isomorphic
to `X`. -/
theorem isFlatOver_pullback_iff_of_iso {X Y Z S : Scheme.{u}} (f : X ⟶ S) (g : X ⟶ Z)
    (e : Y ≅ X) (F : Z.Modules) [F.IsQuasicoherent] :
    IsFlatOver f.toLRSHom.toShHom ((Scheme.Modules.pullback g).obj F) ↔
      IsFlatOver (e.hom ≫ f).toLRSHom.toShHom
        ((Scheme.Modules.pullback (e.hom ≫ g)).obj F) := by
  refine (isFlatOver_iff_modulePullback_isFlatOver e.hom f
    ((Scheme.Modules.pullback g).obj F)).trans ?_
  exact isFlatOver_iff_of_moduleIso _ ((Scheme.Modules.pullbackComp e.hom g).app F)

end AlgebraicGeometry
