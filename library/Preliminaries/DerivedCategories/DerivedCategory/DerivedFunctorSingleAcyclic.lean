/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/DerivedFunctorSingleAcyclic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.DerivedFunctorDegreeZero
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedFunctorSingleRightDerived

/-!
# A right derived functor at an acyclic object placed in degree zero

Let `w : A ⥤ B` be a left exact functor of abelian categories, `A` with enough injectives, and `Rw`
a right derived functor of `w` on `D(A)`.  The unit of `Rw` is a map `w(X)[0] ⟶ Rw(X[0])`, natural
in `X`, and an isomorphism if `Rⁿw(X) = 0` for `n > 0`.

## Main definitions

* `DCAG.DerivedFunctor.singleUnit`: the map `w(X)[0] ⟶ Rw(X[0])`.

## Main results

* `DCAG.DerivedFunctor.isIso_singleUnit_app`: it is an isomorphism at a `w`-acyclic object.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits DerivedCategory

namespace DCAG.DerivedFunctor

universe wA vA uA wB vB uB

variable {A : Type uA} [Category.{vA} A] [Abelian A] [HasDerivedCategory.{wA} A]
  {B : Type uB} [Category.{vB} B] [Abelian B] [HasDerivedCategory.{wB} B]
  (w : A ⥤ B) [w.Additive] (Rw : DerivedCategory A ⥤ DerivedCategory B)
  (α : w.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ Qh ⟶ Qh ⋙ Rw)

/-- The map `w(X)[0] ⟶ Rw(X[0])` given by the unit of `Rw`, natural in `X`. -/
def singleUnit :
    w ⋙ DerivedCategory.singleFunctor B 0 ⟶ DerivedCategory.singleFunctor A 0 ⋙ Rw :=
  (mapSingleQhIso w 0).inv ≫ Functor.whiskerLeft (HomotopyCategory.singleFunctor A 0) α ≫
    (Functor.isoWhiskerRight (DerivedCategory.singleFunctorIsoCompQh A 0) Rw).inv

/-- On `H⁰`, the map `singleUnit` is `singleUnitHomology`, up to the identifications of source and
target. -/
lemma homologyFunctor_map_singleUnit_app (X : A) :
    (homologyFunctor B 0).map ((singleUnit w Rw α).app X) =
      (homologyFunctor B 0).map ((mapSingleQhIso w 0).inv.app X) ≫
        (singleUnitHomology w Rw α 0).app X ≫
          (homologyFunctor B 0).map
            ((Functor.isoWhiskerRight (DerivedCategory.singleFunctorIsoCompQh A 0) Rw).inv.app
              X) := by
  rw [singleUnitHomology_app, singleUnit]
  exact (Functor.map_comp _ _ _).trans (congrArg (_ ≫ ·) (Functor.map_comp _ _ _))

variable [Rw.CommShift ℤ] [Rw.IsTriangulated]
  [Rw.IsRightDerivedFunctor α (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))]
  [EnoughInjectives A] [PreservesFiniteLimits w]

/-- If `Rw` carries the objects `X[0]` to `D^{≥ 0}(B)` and `Rⁿw(X) = 0` for `n > 0`, then `w(X)[0] ⟶
Rw(X[0])` is an isomorphism. -/
theorem isIso_singleUnit_app
    (hGE : ∀ X : A, (Rw.obj ((DerivedCategory.singleFunctor A 0).obj X)).IsGE 0)
    (hres : ∀ K : CochainComplex A ℤ, ∃ (I : CochainComplex A ℤ) (f : K ⟶ I),
      I.IsKInjective ∧ QuasiIso f)
    (X : A) (hX : ∀ n : ℕ, 0 < n → IsZero ((w.rightDerived n).obj X)) :
    IsIso ((singleUnit w Rw α).app X) := by
  rw [DerivedCategory.isIso_iff]
  intro n
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · have h₁ : IsZero ((homologyFunctor B n).obj
        ((DerivedCategory.singleFunctor B 0).obj (w.obj X))) :=
      DerivedCategory.isZero_of_isGE _ 0 n hn
    have := hGE X
    have h₂ : IsZero ((homologyFunctor B n).obj
        (Rw.obj ((DerivedCategory.singleFunctor A 0).obj X))) :=
      DerivedCategory.isZero_of_isGE _ 0 n hn
    exact ⟨⟨0, h₁.eq_of_src _ _, h₂.eq_of_src _ _⟩⟩
  · have := isIso_singleUnitHomology_app w Rw α hGE
      (fun J hJ ↦ isIso_unit_app_single_of_injective w Rw α hres J hJ) X
    rw [homologyFunctor_map_singleUnit_app]
    infer_instance
  · have h₁ : IsZero ((homologyFunctor B n).obj
        ((DerivedCategory.singleFunctor B 0).obj (w.obj X))) :=
      DerivedCategory.isZero_of_isLE _ 0 n hn
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m := ⟨n.toNat, (Int.toNat_of_nonneg hn.le).symm⟩
    have h₂ : IsZero ((homologyFunctor B (m : ℤ)).obj
        (Rw.obj ((DerivedCategory.singleFunctor A 0).obj X))) :=
      (hX m (by exact_mod_cast hn)).of_iso
        ((singleCompDerivedCompHomologyIsoRightDerived w Rw α hres m).app X)
    exact ⟨⟨0, h₁.eq_of_src _ _, h₂.eq_of_src _ _⟩⟩

end DCAG.DerivedFunctor

end
