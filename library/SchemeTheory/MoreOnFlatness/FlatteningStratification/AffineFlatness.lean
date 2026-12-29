/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/FlatteningStratification/AffineFlatness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Localization
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence2.AffineOpenHom
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import SchemeTheory.Divisors.Meromorphic.AffineSections
import SchemeTheory.Divisors.RelativeAssassinTwo.AffineOpen
public import SchemeTheory.MoreOnFlatness.FlatteningFunctor.ModuleIsoFlatness
public import SchemeTheory.MorphismsOfSchemes.Flat.QuasicoherentCriteria
public import SchemeTheory.MorphismsOfSchemes.FlatMorphisms.PullbackFlatness
public import SchemeTheory.Schemes.QuasiCoherent.AffineTilde

/-!
# Flatness over the base, read on affine sections

A quasi-coherent module `F` on a scheme `X` over `S` is flat over `S` exactly when, for every
pair of affine opens `U ⊆ f⁻¹ V`, the module `Γ(F, U)` is flat over `Γ(S, V)`. This file derives
three consequences of that criterion: flatness over an affine base is flatness of the global
sections; flatness is detected by a flat covering family of pullbacks; and the flatness of a base
change along a map of affine schemes is the flatness of an extension of scalars of the module of
sections.

## Main results

* `AlgebraicGeometry.isFlatOver_iff_flat_sections`: for a morphism of affine schemes, flatness
  over the target is flatness of the global sections.

## Implementation notes

The scalar action of `Γ(S, V)` on `Γ(F, U)` is the restriction along `f.appLE V U`, written
with `Module.compHom`. Comparing it with an `Algebra`-derived action is what
`Module.compHom_algebraMap` and `Module.Flat.compHom_ringEquiv_iff` are for; the latter is
deduced from `Module.Flat.of_semilinearEquiv`, flatness transported along a ring isomorphism
together with a compatible additive isomorphism of modules.

Pullback of modules along a morphism of schemes is `AlgebraicGeometry.Scheme.Modules.pullback`,
while the flatness criteria of Stacks 02JZ are stated for the ringed-space functor
`RingedSpaceModuleAdjunction.modulePullback`. The two agree definitionally, and the comparison
is made explicit by `AlgebraicGeometry.schemeModulesPullback_eq`, so that no transparency
setting is needed to move between them.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction
open TensorProduct
open scoped TensorProduct

universe u v w

/-- Flatness transfers along a ring isomorphism together with a compatible additive
isomorphism of modules. -/
public theorem Module.Flat.of_semilinearEquiv {A B M N : Type*} [CommRing A] [CommRing B]
    [AddCommGroup M] [AddCommGroup N] [Module A M] [Module B N] [Module.Flat B N]
    (e : A ≃+* B) (l : M ≃+ N) (hl : ∀ a m, l (a • m) = e a • l m) : Module.Flat A M :=
  let : Algebra A B := e.toRingHom.toAlgebra
  let : Module A N := Module.compHom N e.toRingHom
  have : IsScalarTower A B N := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : Module.Flat A B := RingHom.Flat.of_bijective e.bijective
  have : Module.Flat A N := Module.Flat.trans A B N
  Module.Flat.of_linearEquiv (l.toLinearEquiv (R := A) hl)

namespace AlgebraicGeometry

/-- The pullback of a quasi-coherent module along a morphism of schemes is quasi-coherent. -/
public instance pullback_isQuasicoherent {X Y : Scheme.{u}} (f : X ⟶ Y) (F : Y.Modules)
    [F.IsQuasicoherent] : ((Scheme.Modules.pullback f).obj F).IsQuasicoherent :=
  DCAG.AlgebraicGeometry.AffineBaseChange.isQuasicoherent_pullback f F

/-- **Flatness over an affine base, on an affine source.** For a morphism of affine schemes,
flatness over the target is flatness of the global sections of the module over the global
functions on the target. -/
public theorem isFlatOver_iff_flat_sections {X S : Scheme.{u}} [IsAffine X] [IsAffine S]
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

/-- Flatness over the base of a pullback module is unchanged by replacing the source with an
isomorphic scheme. -/
public theorem isFlatOver_pullback_iff_of_iso {X Y Z S : Scheme.{u}} (f : X ⟶ S) (g : X ⟶ Z)
    (e : Y ≅ X) (F : Z.Modules) [F.IsQuasicoherent] :
    IsFlatOver f.toLRSHom.toShHom ((Scheme.Modules.pullback g).obj F) ↔
      IsFlatOver (e.hom ≫ f).toLRSHom.toShHom
        ((Scheme.Modules.pullback (e.hom ≫ g)).obj F) := by
  refine (isFlatOver_iff_modulePullback_isFlatOver e.hom f
    ((Scheme.Modules.pullback g).obj F)).trans ?_
  exact isFlatOver_iff_of_moduleIso _ ((Scheme.Modules.pullbackComp e.hom g).app F)

end AlgebraicGeometry
