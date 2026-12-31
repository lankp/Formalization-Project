/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/DerivedFunctorDegreeZero.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Abelian.Injective.Resolution
public import Preliminaries.DerivedCategories.DerivedCategory.HomToInjectiveSingle
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Exactness

/-!
# The degree zero cohomology of a right derived functor on the unbounded derived category

Let `w : A ⥤ B` be a left exact functor of abelian categories, `A` with enough injectives, and `Rw`
a right derived functor of `w` on `D(A)` that carries objects `X[0]` to `D^{≥ 0}(B)`.  Then the map
`w ⟶ H⁰(Rw(-[0]))` given by the unit of `Rw` is an isomorphism.

## Main definitions

* `DCAG.DerivedFunctor.mapSingleQhIso`: the functor `K(A) ⥤ D(B)` induced by `w` carries `X[n]` to
  `w(X)[n]`.
* `DCAG.DerivedFunctor.singleUnitHomology`: the map `w(X) ⟶ Hⁿ(Rw(X[n]))`.

## Main results

* `DCAG.DerivedFunctor.isIso_unit_app_single_of_injective`: the unit of `Rw` is invertible at `J[0]`
  for an injective object `J`.
* `DCAG.DerivedFunctor.isIso_singleUnitHomology_app`: `w(X) ⟶ H⁰(Rw(X[0]))` is an isomorphism.

## References

* [Stacks Project, Tag 05TD](https://stacks.math.columbia.edu/tag/05TD)
* [Stacks Project, Tag 015A](https://stacks.math.columbia.edu/tag/015A)
* [Stacks Project, Tag 0EZA](https://stacks.math.columbia.edu/tag/0EZA)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Triangulated ZeroObject DerivedCategory

namespace DCAG.DerivedFunctor

universe wA vA uA wB vB uB

variable {A : Type uA} [Category.{vA} A] [Abelian A] [HasDerivedCategory.{wA} A]
  {B : Type uB} [Category.{vB} B] [Abelian B] [HasDerivedCategory.{wB} B]

/-! ## The two sides of the unit at a complex concentrated in one degree -/

variable (w : A ⥤ B) [w.Additive]

/-- The functor `K(A) ⥤ D(B)` induced by `w` carries `X[n]` to `w(X)[n]`. -/
def mapSingleQhIso (n : ℤ) :
    HomotopyCategory.singleFunctor A n ⋙ w.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ Qh ≅
      w ⋙ DerivedCategory.singleFunctor B n :=
  Functor.isoWhiskerRight (HomotopyCategory.singleFunctorPostcompQuotientIso A n)
      (w.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ Qh) ≪≫
    Functor.isoWhiskerLeft (CochainComplex.singleFunctor A n)
      (Functor.isoWhiskerRight (w.mapHomotopyCategoryFactors (ComplexShape.up ℤ)) Qh) ≪≫
    Functor.isoWhiskerRight
      (HomologicalComplex.singleMapHomologicalComplex w (ComplexShape.up ℤ) n)
      (HomotopyCategory.quotient B (ComplexShape.up ℤ) ⋙ Qh) ≪≫
    Functor.isoWhiskerLeft w
      (Functor.isoWhiskerRight (HomotopyCategory.singleFunctorPostcompQuotientIso B n).symm Qh ≪≫
        (DerivedCategory.singleFunctorIsoCompQh B n).symm)

/-- The degree `n` cohomology of `w(X)[n]` is `w(X)`. -/
def singleUnitSourceIso (n : ℤ) :
    HomotopyCategory.singleFunctor A n ⋙ w.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ Qh ⋙
        DerivedCategory.homologyFunctor B n ≅
      w :=
  Functor.isoWhiskerRight (mapSingleQhIso w n) (DerivedCategory.homologyFunctor B n) ≪≫
    Functor.isoWhiskerLeft w (DerivedCategory.singleFunctorCompHomologyFunctorIso B n) ≪≫
    Functor.rightUnitor w

variable (Rw : DerivedCategory A ⥤ DerivedCategory B)

/-- The functor `X ↦ Hⁿ(Rw(X[n]))`, with `X[n]` in the derived category or in the homotopy category.
-/
def singleUnitTargetIso (n : ℤ) :
    HomotopyCategory.singleFunctor A n ⋙ Qh ⋙ Rw ⋙ DerivedCategory.homologyFunctor B n ≅
      DerivedCategory.singleFunctor A n ⋙ Rw ⋙ DerivedCategory.homologyFunctor B n :=
  Functor.isoWhiskerRight (DerivedCategory.singleFunctorIsoCompQh A n).symm
    (Rw ⋙ DerivedCategory.homologyFunctor B n)

variable (α : w.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ Qh ⟶ Qh ⋙ Rw)

/-- The map `w(X) ⟶ Hⁿ(Rw(X[n]))` given by the unit of `Rw`; its source and its target are
identified by `singleUnitSourceIso` and `singleUnitTargetIso`. -/
def singleUnitHomology (n : ℤ) :
    HomotopyCategory.singleFunctor A n ⋙ w.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ Qh ⋙
        DerivedCategory.homologyFunctor B n ⟶
      HomotopyCategory.singleFunctor A n ⋙ Qh ⋙ Rw ⋙
        DerivedCategory.homologyFunctor B n :=
  Functor.whiskerRight (Functor.whiskerLeft (HomotopyCategory.singleFunctor A n) α)
    (DerivedCategory.homologyFunctor B n)

/-- The value of `singleUnitHomology` at an object. -/
lemma singleUnitHomology_app (n : ℤ) (X : A) :
    (singleUnitHomology w Rw α n).app X =
      (DerivedCategory.homologyFunctor B n).map
        (α.app ((HomotopyCategory.singleFunctor A n).obj X)) :=
  rfl

/-! ## Left exactness of `R⁰w` -/

variable [Rw.CommShift ℤ] [Rw.IsTriangulated]

/-- If `Rw` carries the objects `X[0]` to `D^{≥ 0}(B)`, then `X ↦ H⁰(Rw(X[0]))` is left exact. -/
lemma preservesFiniteLimits_singleCompDerivedCompHomology
    (hGE : ∀ X : A, (Rw.obj ((DerivedCategory.singleFunctor A 0).obj X)).IsGE 0) :
    PreservesFiniteLimits (DerivedCategory.singleFunctor A 0 ⋙ Rw ⋙
      DerivedCategory.homologyFunctor B 0) := by
  rw [Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono]
  intro S hS
  have hT : Rw.mapTriangle.obj hS.singleTriangle ∈ distTriang (DerivedCategory B) :=
    Rw.map_distinguished _ hS.singleTriangle_distinguished
  have hz : IsZero (((DerivedCategory.homologyFunctor B 0).shift (-1 : ℤ)).obj
      (Rw.obj ((DerivedCategory.singleFunctor A 0).obj S.X₃))) := by
    have := hGE S.X₃
    exact DerivedCategory.isZero_of_isGE _ 0 (-1) (by norm_num)
  exact ⟨(DerivedCategory.homologyFunctor B 0).homologySequence_exact₂ _ hT 0,
    ((DerivedCategory.homologyFunctor B 0).homologySequence_mono_shift_map_mor₁_iff
      _ hT (-1) 0 (by ring)).2 (hz.eq_of_src _ _)⟩

/-! ## The comparison is invertible -/

section Injective

omit [Rw.CommShift ℤ] [Rw.IsTriangulated]
variable [Rw.IsRightDerivedFunctor α (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))]

/-- If K-injective resolutions exist in `A`, then the unit of `Rw` is invertible at `J[0]` for an
injective object `J`. -/
lemma isIso_unit_app_single_of_injective
    (hres : ∀ K : CochainComplex A ℤ, ∃ (I : CochainComplex A ℤ) (f : K ⟶ I),
      I.IsKInjective ∧ QuasiIso f)
    (J : A) (hJ : Injective J) :
    IsIso (α.app ((HomotopyCategory.singleFunctor A 0).obj J)) := by
  exact (Functor.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective
    (w.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ Qh) hres).2 Qh Rw α _
    (CochainComplex.isKInjective_of_injective _ 0)

end Injective

variable [EnoughInjectives A]

/-- For a left exact functor `w`, the map `w(X) ⟶ H⁰(Rw(X[0]))` is an isomorphism. -/
lemma isIso_singleUnitHomology_app [PreservesFiniteLimits w]
    (hGE : ∀ X : A, (Rw.obj ((DerivedCategory.singleFunctor A 0).obj X)).IsGE 0)
    (hinj : ∀ J : A, Injective J →
      IsIso (α.app ((HomotopyCategory.singleFunctor A 0).obj J)))
    (X : A) : IsIso ((singleUnitHomology w Rw α 0).app X) := by
  have := preservesFiniteLimits_singleCompDerivedCompHomology Rw hGE
  have i₁ : PreservesFiniteLimits (HomotopyCategory.singleFunctor A 0 ⋙
      w.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ Qh ⋙
      DerivedCategory.homologyFunctor B 0) :=
    preservesFiniteLimits_of_natIso (singleUnitSourceIso w 0).symm
  have i₂ : PreservesFiniteLimits (HomotopyCategory.singleFunctor A 0 ⋙ Qh ⋙ Rw ⋙
      DerivedCategory.homologyFunctor B 0) :=
    preservesFiniteLimits_of_natIso (singleUnitTargetIso Rw 0).symm
  have hβ : ∀ J : A, Injective J → IsIso ((singleUnitHomology w Rw α 0).app J) := by
    intro J hJ
    rw [singleUnitHomology_app]
    have := hinj J hJ
    infer_instance
  let P := injectiveResolution X
  have h₀ := hβ (P.cocomplex.X 0) (P.injective 0)
  have h₁ := hβ (P.cocomplex.X 1) (P.injective 1)
  exact Functor.isIso_app_of_isLimit_kernelFork P.ι_f_zero_comp_complex_d
    (singleUnitHomology w Rw α 0) P.isLimitKernelFork

end DCAG.DerivedFunctor

end
