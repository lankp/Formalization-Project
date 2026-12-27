/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.DerivedCategory.Defs
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.RingedToposUnitStructureMap
public import StacksFrontier.AlgebraicGeometry.Spaces.Limits
public import StacksFrontier.AlgebraicGeometry.Spaces.PseudoCoherentCohomologyUnconditional
public import StacksFrontier.AlgebraicGeometry.Spaces.QuasicoherentStructureSheaf
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedPullbackLocallyFree
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleModulePullback

/-!
# The structure sheaf, the kernel of the identity functor and the ideal sheaf of the diagonal

The vocabulary on kernels of the results of [GL26], [GL26b] and [Lan26g] stated in `Preprints/`: the
structure sheaf as an object of the derived category; its direct image along the diagonal, the
kernel of the identity functor; the canonical morphism from the structure sheaf to the derived
direct image of the structure sheaf; the ideal sheaf of the diagonal; and the convolution of
kernels.  It holds definitions only; their API is in
`FourierMukai/IntegralTransform/Kernels/Basic.lean`,
`FourierMukai/IntegralTransform/Kernels/Diagonal.lean`,
`FourierMukai/IntegralTransform/Kernels/Convolution.lean`,
`FourierMukai/Examples/EllipticFibration/StructureCone.lean` and
`FourierMukai/Examples/EllipticFibration/IdealSheaf.lean`, which import this file.

## Main definitions

* `FourierMukai.IntegralTransform.structureObj`: the structure sheaf as an object of `D(X)`.
* `FourierMukai.IntegralTransform.structureQcObj`: the same object, in `D_qc(X)`.
* `FourierMukai.IntegralTransform.diagKernel`: its direct image along the diagonal.
* `FourierMukai.IntegralTransform.triple` with `p₁₂`, `p₂₃`, `p₁₃`, and
  `FourierMukai.IntegralTransform.convolution`: the convolution `K₂ ⋆ K₁`.
* `FourierMukai.IntegralTransform.Elliptic.structureUnit`: the canonical morphism `𝒪_Y ⟶ Rg_*𝒪_X` of
  a morphism `g : X ⟶ Y`.
* `FourierMukai.IntegralTransform.Elliptic.structureMap`: the map `𝒪_Y ⟶ g_*𝒪_X` of a morphism
  `g : X ⟶ Y`.
* `FourierMukai.IntegralTransform.Elliptic.idealSheaf`: the ideal sheaf of the diagonal, in degree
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

namespace FourierMukai.IntegralTransform

open FourierMukai.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Structure

variable (X : AlgebraicSpaces B S hS)

/-- **`𝒪_X ∈ D(𝒪_X)`**: the structure sheaf of the small étale site of `X`, in degree zero.  It is
AxiomMath's `AlgebraicGeometry.Space.structureDerived X` in the spelling of the small étale site
(`structureObj_eq_structureDerived`).  An abbreviation, so that a morphism induced by an isomorphism
of modules is an isomorphism. -/
abbrev structureObj : D B S hS X :=
  (DerivedCategory.singleFunctor (Space.Modules.{u, u} B S hS X.1 X.2) 0).obj
  (SheafOfModules.unit _)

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

end FourierMukai.IntegralTransform

namespace FourierMukai.IntegralTransform

open FourierMukai.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- `𝒪_X` as an object of `D_qc(X)`.  An abbreviation, so that its underlying object is read as
`structureObj X` in the types of morphisms. -/
abbrev structureQcObj (X : AlgebraicSpaces B S hS) : (Dqc X).FullSubcategory :=
  ⟨structureObj X, fun i ↦ by
    have key {C : Type (u + 1)} [Category.{u + 1} C] [Abelian C] [HasDerivedCategory.{u + 1} C]
        (M : C) {i : ℤ} (hi : i ≠ 0) : IsZero ((DerivedCategory.homologyFunctor C i).obj
          ((DerivedCategory.singleFunctor C 0).obj M)) := by
      rcases lt_or_gt_of_ne hi with hi | hi
      · exact DerivedCategory.isZero_of_isGE _ 0 i hi
      · exact DerivedCategory.isZero_of_isLE _ 0 i hi
    by_cases hi : i = 0
    · subst hi
      exact SheafOfModules.IsQuasicoherentOnSite.of_iso
        ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app _).symm
        (SheafOfModules.isQuasicoherentOnSite_unit _)
    · exact SheafOfModules.IsQuasicoherentOnSite.of_isZero (key _ hi)⟩

end FourierMukai.IntegralTransform

namespace FourierMukai.IntegralTransform.Elliptic

open FourierMukai.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section StructureMap

variable {X Y : AlgebraicSpaces B S hS} (g : X ⟶ Y)

/-- `Lg^*𝒪_Y ≅ 𝒪_X`: AxiomMath's `smallEtaleDerivedModulePullbackUnitIso`.  An abbreviation: it is
the notation of the statements for AxiomMath's isomorphism. -/
abbrev pullStructureIso : (pull g).obj (structureObj Y) ≅ structureObj X :=
  smallEtaleDerivedModulePullbackUnitIso g

/-- **The unit `𝒪_Y ⟶ Rg_*𝒪_X`**: the unit of `Lg^* ⊣ Rg_*` at `𝒪_Y`, followed by `Rg_*` of
`Lg^*𝒪_Y ≅ 𝒪_X`.  For `g` the diagonal of `f`, this is the unit
`𝒪_{Y ×_X Y} ⟶ R(Δ_f)_*𝒪_Y` of
[GL26, Lemma 11.1 (`lem:ideal_sheaf_relatively_perfect`)]. -/
def structureUnit : structureObj Y ⟶ (push g).obj (structureObj X) :=
  (pullPushAdj g).unit.app (structureObj Y) ≫ (push g).map (pullStructureIso g).hom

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

end FourierMukai.IntegralTransform.Elliptic
