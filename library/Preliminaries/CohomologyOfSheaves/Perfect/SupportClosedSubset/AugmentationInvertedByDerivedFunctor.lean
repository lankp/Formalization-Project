/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/SupportClosedSubset/AugmentationInvertedByDerivedFunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedTriangulated
public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.AcyclicResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.DeltaFunctor
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Preliminaries.DerivedCategories.DefinedAt
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Exactness
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Leray
public import Preliminaries.Injectives.KInjective.FunctorialResolution
public import Preliminaries.DerivedCategories.DerivedCategory.Basic
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Homology.HomologicalComplex
public import SchemeTheory.Schemes.RelativeMayerVietoris.Restriction
public import Preliminaries.CohomologyOfSheaves.Cech.AlternatingCochainGroups

/-!
# The extended alternating Čech complex represents cohomology with support (Stacks 0G7M)

Let `X` be a scheme, `f₁, …, f_c ∈ Γ(X, 𝒪_X)` global functions, `Z` the complement of
`⋃ᵢ X.basicOpen fᵢ`, and `F` a quasi-coherent `𝒪_X`-module.  Stacks 0G7M asserts that the
extended alternating Čech complex `𝓕^•` of Stacks 0G7I represents `i_* R𝓗_Z(F)` in
`D_Z(𝒪_X)`, the comparison being the augmentation of Stacks 0G7L.

The source argues in three steps.  First, `𝓕^•` lies in `D_Z(𝒪_X)`, so applying `i_* R𝓗_Z`
to it changes nothing (Stacks 0AEF).  Second, every positive-degree term `𝓕^p` is a direct
image `(U_{i₀…i_p} → X)_* (F|_{U_{i₀…i_p}})` along an affine morphism, so it is its own derived
direct image (Stacks 01XC) and therefore killed by `R𝓗_Z` (Stacks 0G73).  Third, a complex
whose positive-degree terms are killed and whose degree-`0` term is `F` has the augmentation as
an isomorphism after applying the derived functor.

This file proves the third step, and proves it for an arbitrary additive, finite-limit-preserving
functor out of `X.Modules` in place of sections supported on `Z` — so the geometry enters only
through the hypothesis the other two steps discharge.  The reduction is unconditional: nothing
here is assumed beyond the Stacks 0G7I complex and the Stacks 0G7L augmentation.

## Main results

Supporting results about total right derived functors, none of them specific to schemes:

* `DCAG.Perfect.CechAugmentation.isTriangulated_of_isRightDerivedFunctor`: a total right derived
  functor on the
  unbounded derived category of a Grothendieck abelian category is triangulated.

## Implementation notes

The augmentation is a map of `ℤ`-indexed complexes `ψ : 𝓕^• ⟶ F[0]`, obtained by extending the
`ℕ`-indexed projection by zero.  It is an *epimorphism*, because it is an isomorphism in degree
`0` and its target vanishes elsewhere; so the kernel short exact sequence gives a distinguished
triangle, and `RH` inverts `ψ` exactly when it kills `kernel ψ`.  The kernel vanishes in degrees
`≤ 0` and is the complex's own term in each positive degree, which is why the hypothesis is
stated on those terms.

Killing `kernel ψ` is *not* immediate from killing its terms: the complex is unbounded above.
The route is `Functor.isIso_totalRightDerivedUnit_app_of_rightAcyclic`, which needs each term to
be right acyclic — and that is extracted from the same vanishing hypothesis by
`rightAcyclic_and_isZero_of_isZero_obj_single`, running the comparison with the bounded-below
right derived functor in the opposite direction.  Both directions go through
`nonempty_obj_iso_rightDerivedFunctorPlus`, which compares `RH` with `F.rightDerivedFunctorPlus`
on a bounded-below object by resolving it injectively.

`isTriangulated_of_isRightDerivedFunctor` is what makes the triangle argument available at all,
and it is proved from the functorial K-injective resolution of Stacks 079P: K-injective complexes
are a class of objects on which the comparison is invertible and which is closed under the third
object of a triangle, which is exactly the input `Functor.isTriangulated_of_leftExtension` wants.

The section variables `H` and `α` are pulled in with `include`: the two main statements mention
only `RH`, so the instance `[RH.IsRightDerivedFunctor α _]` — whose type mentions `α`, which
mentions `H` — would otherwise be dropped, and the proofs would fail with `H` reported as an
unknown identifier rather than as a missing hypothesis.

## References

* [Stacks Project, Tag 0G7I](https://stacks.math.columbia.edu/tag/0G7I)
* [Stacks Project, Tag 0G7L](https://stacks.math.columbia.edu/tag/0G7L)
* [Stacks Project, Tag 0G7M](https://stacks.math.columbia.edu/tag/0G7M)
* [Stacks Project, Tag 0AEF](https://stacks.math.columbia.edu/tag/0AEF)
* [Stacks Project, Tag 01XC](https://stacks.math.columbia.edu/tag/01XC)
* [Stacks Project, Tag 0G73](https://stacks.math.columbia.edu/tag/0G73)
* [Stacks Project, Tag 079P](https://stacks.math.columbia.edu/tag/079P)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

namespace DCAG.Perfect.CechAugmentation

/-! ### Generic facts about total right derived functors -/

section Generic

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]

/-- Every complex in a Grothendieck abelian category admits a K-injective resolution, supplied by
the functorial resolution of Stacks 079P. -/
public theorem exists_isKInjective_quasiIso {C : Type*} [Category* C] [Abelian C]
    [IsGrothendieckAbelian C] (K : CochainComplex C ℤ) :
    ∃ (J : CochainComplex C ℤ) (q : K ⟶ J), J.IsKInjective ∧ QuasiIso q :=
  ⟨_, (DCAG.Injectives.kInjectiveResolutionInclusion C).app K,
    DCAG.Injectives.kInjectiveResolutionFunctor_obj_isKInjective C K,
    DCAG.Injectives.kInjectiveResolutionInclusion_quasiIso C K⟩

/-- A comparison transformation exhibiting a right derived functor is invertible at every
K-injective complex. -/
public theorem isIso_app_quotient_obj_of_isKInjective (F : A ⥤ B) [F.Additive]
    (R : DerivedCategory A ⥤ DerivedCategory B)
    (β : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ R)
    [R.IsRightDerivedFunctor β (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))]
    (hres : ∀ K : CochainComplex A ℤ, ∃ (J : CochainComplex A ℤ) (q : K ⟶ J),
      J.IsKInjective ∧ QuasiIso q)
    (I : CochainComplex A ℤ) (hI : I.IsKInjective) :
    IsIso (β.app ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj I)) :=
  (Functor.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective
    (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh) hres).2
      (DerivedCategory.Qh (C := A)) R β I hI

/-- A total right derived functor on the unbounded derived category of a Grothendieck abelian
category is triangulated: K-injective complexes provide the left extension's triangles. -/
public theorem isTriangulated_of_isRightDerivedFunctor
    [IsGrothendieckAbelian A] (F : A ⥤ B) [F.Additive]
    (RF : DerivedCategory A ⥤ DerivedCategory B)
    (α : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ RF)
    [RF.IsRightDerivedFunctor α (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))] :
    letI := Functor.IsRightDerivedFunctor.commShift RF α
      (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) ℤ
    RF.IsTriangulated := by
  let _ := Functor.IsRightDerivedFunctor.commShift RF α
    (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) ℤ
  apply Functor.isTriangulated_of_leftExtension RF α
  intro X Y f
  let e (W : DerivedCategory A) : DerivedCategory.Qh.obj ((HomotopyCategory.quotient A
      (ComplexShape.up ℤ)).obj ((DCAG.Injectives.kInjectiveResolutionFunctor A).obj
        (DerivedCategory.Q.objPreimage W))) ≅ W :=
    (DerivedCategory.quotientCompQhIso A).app _ ≪≫
      (asIso (DerivedCategory.Q.map ((DCAG.Injectives.kInjectiveResolutionInclusion A).app
        (DerivedCategory.Q.objPreimage W)))).symm ≪≫
      DerivedCategory.Q.objObjPreimageIso W
  let I := (DCAG.Injectives.kInjectiveResolutionFunctor A).obj (DerivedCategory.Q.objPreimage X)
  let J := (DCAG.Injectives.kInjectiveResolutionFunctor A).obj (DerivedCategory.Q.objPreimage Y)
  let eI := e X
  let eJ := e Y
  obtain ⟨g, hg⟩ := (CochainComplex.IsKInjective.Qh_map_bijective
      ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj I) J).surjective
    (eI.hom ≫ f ≫ eJ.inv)
  obtain ⟨Z, g₂, g₃, hT⟩ := Pretriangulated.distinguished_cocone_triangle g
  have hZ := ObjectProperty.ext_of_isTriangulatedClosed₃
    (HomotopyCategory.subcategoryAcyclic A).rightOrthogonal _ hT
      (CochainComplex.IsKInjective.rightOrthogonal I)
      (CochainComplex.IsKInjective.rightOrthogonal J)
  obtain ⟨L, rfl⟩ := HomotopyCategory.quotient_obj_surjective Z
  have hL : CochainComplex.IsKInjective L :=
    (CochainComplex.isKInjective_iff_rightOrthogonal L).2 hZ
  have hc := isIso_app_quotient_obj_of_isKInjective F RF α exists_isKInjective_quasiIso
  exact ⟨Pretriangulated.Triangle.mk g g₂ g₃, hT,
    hc I (DCAG.Injectives.kInjectiveResolutionFunctor_obj_isKInjective A _),
    hc J (DCAG.Injectives.kInjectiveResolutionFunctor_obj_isKInjective A _), hc L hL,
    ⟨Arrow.isoMk eI eJ (by simp [hg])⟩⟩

/-- The value of a total right derived functor on a bounded-below object agrees with the value of
the bounded-below right derived functor, up to isomorphism. -/
public theorem nonempty_obj_iso_rightDerivedFunctorPlus
    [EnoughInjectives A] (F : A ⥤ B) [F.Additive]
    (R : DerivedCategory A ⥤ DerivedCategory B)
    (β : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ R)
    (hcomp : ∀ I : CochainComplex A ℤ, I.IsKInjective →
      IsIso (β.app ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj I)))
    (E : DerivedCategory.Plus A) (a : ℤ) (hE : E.obj.IsGE a) :
    Nonempty (R.obj E.obj ≅ (F.rightDerivedFunctorPlus.obj E).obj) := by
  obtain ⟨K, _, ⟨e⟩⟩ := E.obj.exists_iso_Q_obj_of_isGE a
  obtain ⟨I, f, hf, hI, hIa⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective K a
  let J : HomotopyCategory.Plus A :=
    ⟨(HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj I,
      (HomotopyCategory.plus_quotient_obj_iff I).2 ((CochainComplex.plus_iff A I).2 ⟨a, hIa⟩)⟩
  have : ∀ n : ℤ, Injective (J.obj.as.X n) := hI
  have hc := hcomp I (CochainComplex.isKInjective_of_injective I a)
  let eI : DerivedCategory.Qh.obj J.obj ≅ E.obj :=
    (DerivedCategory.quotientCompQhIso A).app I ≪≫
      (asIso (DerivedCategory.Q.map f)).symm ≪≫ e.symm
  let eP : DerivedCategory.Plus.Qh.obj J ≅ E := DerivedCategory.Plus.ι.preimageIso eI
  exact ⟨R.mapIso eI.symm ≪≫ (asIso (β.app J.obj)).symm ≪≫
    DerivedCategory.Plus.ι.mapIso (asIso (F.rightDerivedFunctorPlusUnith.app J)) ≪≫
    DerivedCategory.Plus.ι.mapIso (F.rightDerivedFunctorPlus.mapIso eP)⟩

end Generic

end DCAG.Perfect.CechAugmentation

end
