/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/Leray/FunctorialSpectralObject.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Triangulated.TStructure.SpectralObject
public import Preliminaries.CohomologyOfSheaves.Leray.ModuleSheafSpectralSequence

/-!
# The spectral object of the truncations of an object

Let `Φ` be a triangulated functor between bounded below derived categories. The canonical
truncations of an object `K` give, after `Φ` and `H^0`, a spectral object that is functorial in `K`,
with `H^n(a ≤ b) = H^n(Φ(τ^{≥a} τ^{<b} K))`. For `Φ = RΓ(Y, -)` and `Rf_* K` in place of `K` it
gives the Leray spectral sequence of a morphism of ringed spaces `f : X ⟶ Y`.

## Main definitions

* `DCAG.Cohomology.LerayTruncation.cohomologySpectralObjectFunctor`: the spectral object of `Φ`.
* `DCAG.Cohomology.LerayTruncation.lerayCohomologySpectralObject`: the spectral object of `f`.

## References

* [Stacks Project, Tag 01F2](https://stacks.math.columbia.edu/tag/01F2)
* [Stacks Project, Tag 015N](https://stacks.math.columbia.edu/tag/015N)
* [J.-L. Verdier, *Des catégories dérivées des catégories abéliennes*, II.4]
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open RingedSpaceModuleAdjunction Triangulated

universe w w' v v' u u'

namespace DCAG.Cohomology.LerayTruncation

section Generic

variable {B : Type u} {C : Type u'} [Category.{v} B] [Category.{v'} C] [Abelian B] [Abelian C]
  [HasDerivedCategory.{w} B] [HasDerivedCategory.{w'} C]

/-- For a triangulated functor `Φ : D⁺(B) ⥤ D⁺(C)`, the functor that sends `K` to the spectral
object with `H^n(a ≤ b) = H^n(Φ(τ^{≥a} τ^{<b} K))`. -/
noncomputable def cohomologySpectralObjectFunctor
    (Φ : DerivedCategory.Plus B ⥤ DerivedCategory.Plus C)
    [Φ.CommShift ℤ] [Φ.IsTriangulated] :
    DerivedCategory.Plus B ⥤ Abelian.SpectralObject C EInt :=
  DerivedCategory.Plus.TStructure.t.spectralObjectFunctor ⋙
    Φ.mapTriangulatedSpectralObject EInt ⋙
    Triangulated.SpectralObject.mapHomologicalFunctorFunctor
      (DerivedCategory.Plus.homologyFunctor C 0) EInt

end Generic

section Leray

attribute [local instance] HasDerivedCategory.standard

attribute [local instance] DCAG.Cohomology.PushforwardAcyclic.sheafOfModules_abelian
  LerayModules.evaluationAdditive

/-- The right derived functor `RF : D⁺(A) ⥤ D⁺(D)` commutes with the shift. -/
noncomputable local instance commShiftRightDerivedFunctorPlus {A : Type u} {D : Type u'}
    [Category.{v} A] [Category.{v'} D] [Abelian A] [Abelian D]
    [HasDerivedCategory.{w} A] [HasDerivedCategory.{w'} D] (F : A ⥤ D) [F.Additive]
    [EnoughInjectives A] : F.rightDerivedFunctorPlus.CommShift ℤ :=
  Functor.IsRightDerivedFunctor.commShift _ F.rightDerivedFunctorPlusUnith
    (HomotopyCategory.Plus.quasiIso A) ℤ

/-- The right derived functor `RF : D⁺(A) ⥤ D⁺(D)` is triangulated ([Stacks, Tag 0159], part
(1)). -/
local instance isTriangulatedRightDerivedFunctorPlus {A : Type u} {D : Type u'}
    [Category.{v} A] [Category.{v'} D] [Abelian A] [Abelian D]
    [HasDerivedCategory.{w} A] [HasDerivedCategory.{w'} D] (F : A ⥤ D) [F.Additive]
    [EnoughInjectives A] : F.rightDerivedFunctorPlus.IsTriangulated :=
  Functor.isTriangulated_of_isRightDerivedFunctor_mapHomotopyCategoryPlus F _
    F.rightDerivedFunctorPlusUnith

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-- The Leray spectral object of a morphism of ringed spaces `f : X ⟶ Y`: the functor that sends `K`
to the spectral object of `Γ(Y, 𝒪_Y)`-modules with `H^n(a ≤ b) = H^n(Y, τ^{≥a} τ^{<b} Rf_* K)`. -/
noncomputable def lerayCohomologySpectralObject :
    DerivedCategory.Plus (SheafOfModules.{u} (structureSheafRing X)) ⥤
      Abelian.SpectralObject
        (ModuleCat.{u} ((structureSheafRing Y).obj.obj (op (⊤ : Opens Y.carrier)))) EInt :=
  (modulePushforward f).rightDerivedFunctorPlus ⋙
    cohomologySpectralObjectFunctor
      (SheafOfModules.evaluation (structureSheafRing Y)
        (op (⊤ : Opens Y.carrier))).rightDerivedFunctorPlus

end Leray

end DCAG.Cohomology.LerayTruncation

end
