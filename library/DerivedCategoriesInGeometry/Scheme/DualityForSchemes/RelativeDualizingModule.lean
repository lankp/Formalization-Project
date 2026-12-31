/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/RelativeDualizingModule.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStructureSheaf
public import Preliminaries.DerivedCategories.Duality.QuasiCoherentPushforwardAdjoint

/-!
# The twisted inverse image and the relative dualizing complex

Let `f : X ⟶ Y` be a morphism of schemes for which `Rf_*` maps `D_QCoh(𝒪_X)` to `D_QCoh(𝒪_Y)` and
has there a right adjoint `f^×`.  For `ω_Y` in `D_QCoh(𝒪_Y)`, the relative dualizing complex is
`ω_X = f^× ω_Y`, and the relative dualizing module is its cohomology in degree `-dim X`.

## Main definitions

* `DCAG.Duality.twistedInverseImage`: the functor `f^×`, [Stacks, Tag 0A9E].
* `DCAG.Duality.relativeDualizingComplex`: the complex `f^× ω_Y`.
* `DCAG.Duality.relativeDualizingModule`: its cohomology in degree `-dim X`, [Stacks, Tag 0AWI].
* `DCAG.Duality.relativeDualizingComplexHomEquiv`: `Hom(K, f^× ω_Y) ≃ Hom(Rf_* K, ω_Y)`.
* `DCAG.Duality.relativeDualizingComplexTrace`: the trace map `Rf_* f^× ω_Y ⟶ ω_Y`.

## Main results

* `DCAG.Duality.isQuasicoherent_relativeDualizingModule`: the relative dualizing module is
  quasi-coherent.

## References

* [Stacks Project, Tag 0A9E](https://stacks.math.columbia.edu/tag/0A9E)
* [Stacks Project, Tag 0AWI](https://stacks.math.columbia.edu/tag/0AWI)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty

universe w u

namespace DCAG.Duality

variable {X Y : Scheme.{u}} (f : X ⟶ Y)
  [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w} Y.Modules]
  (hpush : ∀ (K : quasiCoherentDerivedCategory X) (i : ℤ),
    ((DerivedCategory.homologyFunctor Y.Modules i).obj
      ((derivedPushforward f).obj K.obj)).IsQuasicoherent)

section TwistedInverseImage

variable [(quasiCoherentDerivedPushforward f hpush).IsLeftAdjoint]

/-- **The twisted inverse image** `f^×`: the right adjoint of `Rf_*` on complexes with
quasi-coherent cohomology ([Stacks, Tag 0A9E]).  For a proper morphism it is `f^!`. -/
def twistedInverseImage :
    quasiCoherentDerivedCategory Y ⥤ quasiCoherentDerivedCategory X :=
  (quasiCoherentDerivedPushforward f hpush).rightAdjoint

/-- The adjunction `Rf_* ⊣ f^×`. -/
def twistedInverseImageAdjunction :
    quasiCoherentDerivedPushforward f hpush ⊣ twistedInverseImage f hpush :=
  Adjunction.ofIsLeftAdjoint (quasiCoherentDerivedPushforward f hpush)

/-- The relative dualizing complex `f^× ω_Y` of an object `ω_Y` of `D_QCoh(𝒪_Y)`. -/
def relativeDualizingComplex (ωY : quasiCoherentDerivedCategory Y) :
    quasiCoherentDerivedCategory X :=
  (twistedInverseImage f hpush).obj ωY

/-- The relative dualizing module: the cohomology sheaf of `f^× ω_Y` in degree `-dim X` ([Stacks,
Tag 0AWI]). -/
def relativeDualizingModule (ωY : quasiCoherentDerivedCategory Y) : X.Modules :=
  (DerivedCategory.homologyFunctor X.Modules
    (-(ENat.toNat ((topologicalKrullDim X).getD 0) : ℤ))).obj
      (relativeDualizingComplex f hpush ωY).obj

/-- The relative dualizing module is quasi-coherent. -/
theorem isQuasicoherent_relativeDualizingModule (ωY : quasiCoherentDerivedCategory Y) :
    (relativeDualizingModule f hpush ωY).IsQuasicoherent :=
  (relativeDualizingComplex f hpush ωY).property _

end TwistedInverseImage

section Duality

variable [(quasiCoherentDerivedPushforward f hpush).IsLeftAdjoint]
  (ωY : quasiCoherentDerivedCategory Y)

/-- **Duality.** `Hom(K, f^× ω_Y) ≃ Hom(Rf_* K, ω_Y)` for `K` in `D_QCoh(𝒪_X)`. -/
def relativeDualizingComplexHomEquiv (K : quasiCoherentDerivedCategory X) :
    (K ⟶ relativeDualizingComplex f hpush ωY) ≃
      ((quasiCoherentDerivedPushforward f hpush).obj K ⟶ ωY) :=
  ((twistedInverseImageAdjunction f hpush).homEquiv K ωY).symm

/-- The trace map `Rf_* f^× ω_Y ⟶ ω_Y`, the counit of `Rf_* ⊣ f^×`. -/
def relativeDualizingComplexTrace :
    (quasiCoherentDerivedPushforward f hpush).obj (relativeDualizingComplex f hpush ωY) ⟶ ωY :=
  (twistedInverseImageAdjunction f hpush).counit.app ωY

/-- Duality sends a map `u : K ⟶ f^× ω_Y` to `Rf_* u` followed by the trace map. -/
@[simp]
theorem relativeDualizingComplexHomEquiv_apply (K : quasiCoherentDerivedCategory X)
    (u : K ⟶ relativeDualizingComplex f hpush ωY) :
    relativeDualizingComplexHomEquiv f hpush ωY K u =
      (quasiCoherentDerivedPushforward f hpush).map u ≫
        relativeDualizingComplexTrace f hpush ωY :=
  (twistedInverseImageAdjunction f hpush).homEquiv_counit K ωY u

end Duality

end DCAG.Duality
