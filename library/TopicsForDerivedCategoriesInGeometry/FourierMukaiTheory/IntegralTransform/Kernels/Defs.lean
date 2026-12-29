/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Limits
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.QuasicoherentStructureSheaf
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedPullbackLocallyFree
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullback
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCategory.Defs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.PseudoCoherentCohomologyUnconditional
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.StructureSheaf.Defs
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposUnitStructureMap

/-!
# The structure sheaf, the kernel of the identity functor and the ideal sheaf of the diagonal

The vocabulary on kernels of the results of [GL26], [GL26b] and [Lan26g] stated in `Preprints/`: the
structure sheaf as an object of the derived category; its direct image along the diagonal, the
kernel of the identity functor; the canonical morphism from the structure sheaf to the derived
direct image of the structure sheaf; the ideal sheaf of the diagonal; and the convolution of
kernels.  It holds definitions only; their API is in
`FourierMukaiTheory/IntegralTransform/Kernels/Basic.lean`,
`FourierMukaiTheory/IntegralTransform/Kernels/Diagonal.lean`,
`FourierMukaiTheory/IntegralTransform/Kernels/Convolution.lean`,
`FourierMukaiTheory/Examples/EllipticFibration/StructureCone.lean` and
`FourierMukaiTheory/Examples/EllipticFibration/IdealSheaf.lean`, which import this file.

## Main definitions

* `DCAG.IntegralTransform.diagKernel`: its direct image along the diagonal.
* `DCAG.IntegralTransform.triple` with `p₁₂`, `p₂₃`, `p₁₃`, and
  `DCAG.IntegralTransform.convolution`: the convolution `K₂ ⋆ K₁`.
* `DCAG.IntegralTransform.Elliptic.structureMap`: the map `𝒪_Y ⟶ g_*𝒪_X` of a morphism
  `g : X ⟶ Y`.
* `DCAG.IntegralTransform.Elliptic.idealSheaf`: the ideal sheaf of the diagonal, in degree
  zero.

## Implementation notes

The modules on the small étale site carry several instances of an abelian category.  Two are
switched off here, and AxiomMath's `PseudoCoherentCohomologyUnconditional` is imported, so that the
structure sheaf is formed with `AlgebraicGeometry.Space.modules_abelian`, as in the files that use
it.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*.
* [GL26b] E. Guisado Villalgordo, P. Lank, *Remarks on Fourier–Mukai invariances*.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.IntegralTransform

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Structure

variable (X : AlgebraicSpaces B S hS)

end Structure

section Diagonal

variable {S' Y : AlgebraicSpaces B S hS} (f : Y ⟶ S')

/-- **The kernel `RΔ_*𝒪_Y ∈ D(Y ×_S Y)`** (GL26 Lemma 2.25), `Δ = pullback.diagonal f`.  An
abbreviation, so that the statements on direct images $Rf_*$ (`push`) apply to it as they stand. -/
abbrev diagKernel : D B S hS (pullback f f) :=
  (push (pullback.diagonal f)).obj (structureObj Y)

end Diagonal

section Triple

variable {S' Y₁ Y₂ Y₃ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S') (f₃ : Y₃ ⟶ S')

/-- `Y₁ ×_S Y₂ ×_S Y₃`, modelled as `(Y₁ ×_S Y₂) ×_{Y₂} (Y₂ ×_S Y₃)`. -/
abbrev triple : AlgebraicSpaces B S hS := pullback (pullback.snd f₁ f₂) (pullback.fst f₂ f₃)

/-- `p₁₂ : Y₁ ×_S Y₂ ×_S Y₃ ⟶ Y₁ ×_S Y₂`. -/
abbrev p₁₂ : triple f₁ f₂ f₃ ⟶ pullback f₁ f₂ := pullback.fst _ _

/-- `p₂₃ : Y₁ ×_S Y₂ ×_S Y₃ ⟶ Y₂ ×_S Y₃`. -/
abbrev p₂₃ : triple f₁ f₂ f₃ ⟶ pullback f₂ f₃ := pullback.snd _ _

/-- `p₁₃ : Y₁ ×_S Y₂ ×_S Y₃ ⟶ Y₁ ×_S Y₃`. -/
abbrev p₁₃ : triple f₁ f₂ f₃ ⟶ pullback f₁ f₃ :=
  pullback.lift (p₁₂ f₁ f₂ f₃ ≫ pullback.fst f₁ f₂) (p₂₃ f₁ f₂ f₃ ≫ pullback.snd f₂ f₃)
    (by
      simp only [Category.assoc, pullback.condition]
      rw [← Category.assoc, pullback.condition, Category.assoc, pullback.condition])

/-- `M₀ = Lp₁₂^*K₁ ⊗^L Lp₂₃^*K₂ ∈ D(Y₁ ×_S Y₂ ×_S Y₃)`. -/
abbrev convMiddle (K₁ : D B S hS (pullback f₁ f₂)) (K₂ : D B S hS (pullback f₂ f₃)) :
    D B S hS (triple f₁ f₂ f₃) :=
  tensorObj ((pull (p₁₂ f₁ f₂ f₃)).obj K₁) ((pull (p₂₃ f₁ f₂ f₃)).obj K₂)

/-- **The convolution of kernels** (GL26 §2.5, before Lemma 2.26):
`K₂ ⋆ K₁ = Rp₁₃_*(Lp₁₂^*K₁ ⊗^L Lp₂₃^*K₂) ∈ D(Y₁ ×_S Y₃)`. -/
def convolution (K₁ : D B S hS (pullback f₁ f₂)) (K₂ : D B S hS (pullback f₂ f₃)) :
    D B S hS (pullback f₁ f₃) :=
  (push (p₁₃ f₁ f₂ f₃)).obj (convMiddle f₁ f₂ f₃ K₁ K₂)

end Triple

end DCAG.IntegralTransform

namespace DCAG.IntegralTransform

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

end DCAG.IntegralTransform

namespace DCAG.IntegralTransform.Elliptic

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section StructureMap

variable {X Y : AlgebraicSpaces B S hS} (g : X ⟶ Y)

/-- **The structure map `g^♯ : 𝒪_Y ⟶ g_*𝒪_X`** of modules: AxiomMath's
`RingedToposHom.unitStructureMap` of the morphism of small étale ringed topoi of `g` (on sections,
`g^♯`), read in the model `modulePushforward` of `g_*` (Stacks 03LU). -/
def structureMap : SheafOfModules.unit (ringedToposStructureRingSheaf B S hS Y) ⟶
    (modulePushforward B S hS g).obj
      (SheafOfModules.unit (ringedToposStructureRingSheaf B S hS X)) :=
  RingedToposHom.unitStructureMap (smallEtaleRingedToposHom B S hS g) ≫
    (pushforwardModulesIsoModulePushforward B S hS g).hom.app _

end StructureMap

/-- **The ideal sheaf `𝓘_{Δ_f}` of the diagonal** (GL26 §11), placed in degree zero: the kernel of
the structure map `Δ_f^♯ : 𝒪_{Y ×_X Y} ⟶ (Δ_f)_*𝒪_Y` (`structureMap`). -/
abbrev idealSheaf {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X) : D B S hS (pullback f f) :=
  (DerivedCategory.singleFunctor _ 0).obj (kernel (structureMap (pullback.diagonal f)))

end DCAG.IntegralTransform.Elliptic
