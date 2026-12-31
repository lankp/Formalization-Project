/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedPushforward/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.AffinePushforward.Basic

/-!
# The zeroth higher direct image

For a morphism of schemes `f`, `R⁰ f_* ≅ f_*`.

## Main definitions

* `DCAG.AlgebraicGeometry.DerivedPushforward.pushforwardRightDerivedZeroIso`: this isomorphism.

## Main results

* `DCAG.AlgebraicGeometry.DerivedPushforward.isQuasicoherent_rightDerived_zero_iff`: `R⁰ f_* F` is
  quasi-coherent if and only if `f_* F` is.
* `AlgebraicGeometry.DerivedPushforward.isQuasicoherent_rightDerived_zero_of_isAffineHom`: `R⁰ f_*
  F` is quasi-coherent if `f` is affine and `F` is quasi-coherent.

## References

* [Stacks Project, Tag 02KG](https://stacks.math.columbia.edu/tag/02KG)
* [Stacks Project, Tag 05TD](https://stacks.math.columbia.edu/tag/05TD)
* [Stacks Project, Tag 01XJ](https://stacks.math.columbia.edu/tag/01XJ)
* [Stacks Project, Tag 0EX4](https://stacks.math.columbia.edu/tag/0EX4)
-/

@[expose] public section

open CategoryTheory Limits
open AlgebraicGeometry

universe v' u' u

namespace DCAG.AlgebraicGeometry.DerivedPushforward

/-! ### The zeroth higher direct image is the pushforward -/

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The isomorphism `R⁰ f_* ≅ f_*`. -/
noncomputable def pushforwardRightDerivedZeroIso :
    (Scheme.Modules.pushforward f).rightDerived 0 ≅ Scheme.Modules.pushforward f :=
  Functor.rightDerivedZeroIsoSelf _

variable (F : X.Modules)

/-- The isomorphism `R⁰ f_* F ≅ f_* F`. -/
noncomputable def pushforwardRightDerivedZeroObjIso :
    ((Scheme.Modules.pushforward f).rightDerived 0).obj F ≅
      (Scheme.Modules.pushforward f).obj F :=
  (pushforwardRightDerivedZeroIso f).app F

/-! ### Quasi-coherence and finite type in degree zero -/

/-- The module `R⁰ f_* F` is quasi-coherent if and only if `f_* F` is. -/
theorem isQuasicoherent_rightDerived_zero_iff :
    (((Scheme.Modules.pushforward f).rightDerived 0).obj F).IsQuasicoherent ↔
      ((Scheme.Modules.pushforward f).obj F).IsQuasicoherent :=
  ⟨fun _ => (SheafOfModules.isQuasicoherent Y.ringCatSheaf).prop_of_iso
      (pushforwardRightDerivedZeroObjIso f F) inferInstance,
    fun _ => (SheafOfModules.isQuasicoherent Y.ringCatSheaf).prop_of_iso
      (pushforwardRightDerivedZeroObjIso f F).symm inferInstance⟩

/-- For an affine morphism `f` and a quasi-coherent module `F`, `R⁰ f_* F` is quasi-coherent. -/
instance isQuasicoherent_rightDerived_zero_of_isAffineHom [IsAffineHom f] [F.IsQuasicoherent] :
    (((Scheme.Modules.pushforward f).rightDerived 0).obj F).IsQuasicoherent :=
  (isQuasicoherent_rightDerived_zero_iff f F).2 inferInstance

end DCAG.AlgebraicGeometry.DerivedPushforward

end
