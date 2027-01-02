/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedTilde/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import Preliminaries.HomologicalAlgebra.Abelian.Basic
public import SchemeTheory.Schemes.Modules.TildeExactness

/-!
# Derived sheafification on an affine scheme

For a commutative ring `R` the functor `M ↦ M̃` from `R`-modules to `𝒪_{Spec R}`-modules is exact,
so it induces a functor `D(R) ⥤ D(𝒪_{Spec R})`. The cohomology sheaves of a complex in the image are
the sheaves `H^n(M^•)^~`, so the functor lands in `D_QCoh(𝒪_{Spec R})`.

## Main definitions

* `AlgebraicGeometry.derivedTilde`: derived sheafification `D(R) ⥤ D_QCoh(𝒪_{Spec R})`.
* `AlgebraicGeometry.derivedTildeCompι`: followed by the inclusion it is
  `(tilde.functor R).mapDerivedCategory`.
* `AlgebraicGeometry.derivedTildeFactors`: it is degreewise sheafification followed by localization.

## Main results

* `AlgebraicGeometry.isQuasicoherent_homology_mapDerivedCategory_obj`: the cohomology sheaves of the
  image of a complex of `R`-modules are quasi-coherent.

## References

* [Stacks Project, Tag 06Z0](https://stacks.math.columbia.edu/tag/06Z0)
* [Stacks Project, Tag 01HV](https://stacks.math.columbia.edu/tag/01HV)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w w' u

namespace AlgebraicGeometry

variable (R : CommRingCat.{u}) [HasDerivedCategory.{w} (ModuleCat.{u} R)]
  [HasDerivedCategory.{w'} (Spec R).Modules]

/-- The cohomology sheaves of the image of a complex of `R`-modules under `D(R) ⥤ D(𝒪_{Spec R})` are
quasi-coherent. -/
theorem isQuasicoherent_homology_mapDerivedCategory_obj
    (K : DerivedCategory (ModuleCat.{u} R)) (n : ℤ) :
    SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf
      ((DerivedCategory.homologyFunctor (Spec R).Modules n).obj
        ((tilde.functor R).mapDerivedCategory.obj K)) := by
  obtain ⟨L, ⟨e⟩⟩ : (DerivedCategory.Q (C := ModuleCat.{u} R)).essImage K :=
    Functor.EssSurj.mem_essImage (F := DerivedCategory.Q) K
  let F := tilde.functor R
  let ε : (DerivedCategory.homologyFunctor (Spec R).Modules n).obj
      (F.mapDerivedCategory.obj K) ≅ F.obj (L.homology n) :=
    (DerivedCategory.homologyFunctor _ n).mapIso (F.mapDerivedCategory.mapIso e.symm) ≪≫
      (DerivedCategory.homologyFunctor _ n).mapIso (F.mapDerivedCategoryFactors.app L) ≪≫
      (DerivedCategory.homologyFunctorFactors _ n).app
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj L) ≪≫
      (L.sc n).mapHomologyIso F
  exact (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).prop_of_iso ε.symm inferInstance

/-- The complexes of `𝒪_{Spec R}`-modules with quasi-coherent cohomology are stable under the shift.
-/
instance derivedQuasicoherent_isStableUnderShift :
    (DerivedCategoryB.derivedCategoryB (A := (Spec R).Modules)
      (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf)).IsStableUnderShift ℤ := by
  refine ⟨fun a ↦ ⟨fun X hX n ↦ ?_⟩⟩
  exact (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).prop_of_iso
    (((DerivedCategory.homologyFunctor (Spec R).Modules 0).shiftIso a n (a + n) rfl).app X).symm
    (hX (a + n))

/-- Derived sheafification `D(R) ⥤ D_QCoh(𝒪_{Spec R})`, induced by the exact functor `M ↦ M̃`
[Stacks, Tag 06Z0]. -/
def derivedTilde :
    DerivedCategory (ModuleCat.{u} R) ⥤
      (DerivedCategoryB.derivedCategoryB (A := (Spec R).Modules)
        (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf)).FullSubcategory :=
  (DerivedCategoryB.derivedCategoryB (A := (Spec R).Modules)
    (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf)).lift
      (tilde.functor R).mapDerivedCategory (isQuasicoherent_homology_mapDerivedCategory_obj R)

/-- Derived sheafification followed by the inclusion into `D(𝒪_{Spec R})` is the derived functor of
`M ↦ M̃`. -/
def derivedTildeCompι :
    derivedTilde R ⋙ (DerivedCategoryB.derivedCategoryB (A := (Spec R).Modules)
      (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf)).ι ≅
      (tilde.functor R).mapDerivedCategory :=
  ObjectProperty.liftCompιIso _ _ _

/-- After the inclusion into `D(𝒪_{Spec R})`, derived sheafification is degreewise sheafification
followed by localization. -/
def derivedTildeFactors :
    DerivedCategory.Q ⋙ (derivedTilde R ⋙
      (DerivedCategoryB.derivedCategoryB (A := (Spec R).Modules)
        (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf)).ι) ≅
      (tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q :=
  Functor.isoWhiskerLeft _ (derivedTildeCompι R) ≪≫
    (tilde.functor R).mapDerivedCategoryFactors

/-- Derived sheafification commutes with the shift. -/
instance instCommShiftDerivedTilde : (derivedTilde R).CommShift ℤ :=
  Functor.CommShift.ofComp (derivedTildeCompι R) ℤ

/-- The isomorphism `derivedTildeCompι` is compatible with the shift. -/
instance derivedTildeCompι_natTrans_commShift :
    NatTrans.CommShift (derivedTildeCompι R).hom ℤ :=
  Functor.CommShift.ofComp_compatibility (derivedTildeCompι R) ℤ

end AlgebraicGeometry

end
