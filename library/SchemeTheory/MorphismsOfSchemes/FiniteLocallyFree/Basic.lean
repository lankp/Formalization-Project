/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/FiniteLocallyFree/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FiniteFlat
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.Local
public import SchemeTheory.Schemes.QuasiCoherent.AffineTilde
public import Preliminaries.CommutativeAlgebra.Module.LocallyFree.SheafBridge
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.LocalProperties.FinitePresentation
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Finite locally free morphisms

## Main results

* `DCAG.Morphisms.specMap_finiteLocallyFree_iff_module`: a morphism `Spec S ⟶ Spec R` is finite
  locally free if and only if `S` is a finite locally free `R`-module.
* `DCAG.Morphisms.IsFiniteLocallyFree.isFinite`, `DCAG.Morphisms.IsFiniteLocallyFree.flat`,
  `DCAG.Morphisms.IsFiniteLocallyFree.locallyOfFinitePresentation`: a finite locally free morphism
  is finite, flat and locally of finite presentation.
* `DCAG.Morphisms.IsFiniteLocallyFree.universallyOpen`: it is universally open.

## References

* [Stacks Project, Tag 02KB](https://stacks.math.columbia.edu/tag/02KB)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules (restrictFunctor)

universe u

namespace DCAG.Morphisms

/-- The direct image of the structure sheaf under `Spec S ⟶ Spec R` is the quasi-coherent module of
the `R`-module `S`. -/
def specMapPushforwardIso (R S : CommRingCat.{u}) (φ : R ⟶ S) :
    pushforwardStructureSheaf (Spec.map φ) ≅
      tilde ((ModuleCat.restrictScalars φ.hom).obj (ModuleCat.of S S)) :=
  (Scheme.Modules.pushforward (Spec.map φ)).mapIso (tildeSelf (R := S)).symm ≪≫
    (pushforwardTildeIso R S φ).app (ModuleCat.of S S)

/-- A morphism `Spec S ⟶ Spec R` is finite locally free if and only if `S` is a finite locally free
`R`-module. -/
theorem specMap_finiteLocallyFree_iff_module (R S : CommRingCat.{u}) (φ : R ⟶ S) :
    IsFiniteLocallyFree (Spec.map φ) ↔
      Module.IsFiniteLocallyFree R
        ((ModuleCat.restrictScalars φ.hom).obj (ModuleCat.of S S)) := by
  rw [isFiniteLocallyFree_iff_pointwise]
  simp only [and_iff_right (show IsAffineHom (Spec.map φ) by infer_instance)]
  rw [← AlgebraicGeometry.isFiniteLocallyFree_tilde_iff]
  exact ⟨fun h ↦ .of_iso (specMapPushforwardIso R S φ) h,
    fun h ↦ .of_iso (specMapPushforwardIso R S φ).symm h⟩

/-- A finite locally free morphism is finite. -/
theorem IsFiniteLocallyFree.isFinite {X S : Scheme.{u}} (f : X ⟶ S)
    [IsFiniteLocallyFree f] : IsFinite f :=
  ((isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation f).mp ‹_›).1

/-- A finite locally free morphism is flat. -/
theorem IsFiniteLocallyFree.flat {X S : Scheme.{u}} (f : X ⟶ S)
    [IsFiniteLocallyFree f] : Flat f :=
  ((isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation f).mp ‹_›).2.1

/-- A finite locally free morphism is locally of finite presentation. -/
theorem IsFiniteLocallyFree.locallyOfFinitePresentation {X S : Scheme.{u}} (f : X ⟶ S)
    [IsFiniteLocallyFree f] : LocallyOfFinitePresentation f :=
  ((isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation f).mp ‹_›).2.2

/-- A finite locally free morphism is universally open. -/
@[sga "3 V 4.1.1" "more general"]
theorem IsFiniteLocallyFree.universallyOpen {X S : Scheme.{u}} (f : X ⟶ S)
    [IsFiniteLocallyFree f] : UniversallyOpen f := by
  have := IsFiniteLocallyFree.flat f
  have := IsFiniteLocallyFree.locallyOfFinitePresentation f
  infer_instance

/-- A finite locally free morphism is open. -/
theorem IsFiniteLocallyFree.isOpenMap {X S : Scheme.{u}} (f : X ⟶ S)
    [IsFiniteLocallyFree f] : IsOpenMap f.base := by
  have := IsFiniteLocallyFree.universallyOpen f
  exact f.isOpenMap

end DCAG.Morphisms

end
