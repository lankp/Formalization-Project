/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/FreeSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import SchemeTheory.PropertiesOfSchemes.RestrictFree

/-!
# The global sections of a free module on an affine scheme

On an affine scheme `T` with ring of functions `A = Γ(T, ⊤)`, the global sections of the free module
on `ι` are the free `A`-module on `ι`.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.free`: the free module on `ι`, as an object of `X.Modules`.
* `AlgebraicGeometry.freeSectionsEquiv`: the statement above.

## References

* [Stacks Project, Tag 01I8](https://stacks.math.columbia.edu/tag/01I8)
* [Stacks Project, Tag 01PB](https://stacks.math.columbia.edu/tag/01PB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.AlgebraicGeometry.CoherentFinite DCAG.AlgebraicGeometry.CoherentTFAE

universe u

namespace AlgebraicGeometry

namespace Scheme.Modules

/-- The free module on `ι` on a scheme. -/
abbrev free (X : Scheme.{u}) (ι : Type u) : X.Modules := SheafOfModules.free ι

end Scheme.Modules

/-- The free module on an affine scheme, transported to the spectrum of its ring of functions, is
the free module there. -/
def freeSpecRestrictIso (T : Scheme.{u}) [IsAffine T] (ι : Type u) :
    specRestrict (Scheme.Modules.free T ι) (isAffineOpen_top T) ≅
      Scheme.Modules.free (Spec Γ(T, (⊤ : T.Opens))) ι :=
  (Scheme.Modules.restrictFunctor (isAffineOpen_top T).isoSpec.inv).mapIso
      (Scheme.Modules.restrictFunctorObjFree (⊤ : T.Opens).ι ι) ≪≫
    Scheme.Modules.restrictFunctorObjFree (isAffineOpen_top T).isoSpec.inv ι

/-- The module over `Γ(T, ⊤)` of the free module on `ι` is the free module on `ι`. -/
def freeSpecModuleIso (T : Scheme.{u}) [IsAffine T] (ι : Type u) :
    specModule (Scheme.Modules.free T ι) (isAffineOpen_top T) ≅
      ModuleCat.of Γ(T, (⊤ : T.Opens)) (ι →₀ Γ(T, (⊤ : T.Opens))) :=
  moduleSpecΓFunctor.mapIso (freeSpecRestrictIso T ι) ≪≫
    moduleSpecΓFunctor.mapIso (tildeFinsupp (R := Γ(T, (⊤ : T.Opens))) ι).symm ≪≫
    (tilde.isoTop (ModuleCat.of Γ(T, (⊤ : T.Opens)) (ι →₀ Γ(T, (⊤ : T.Opens))))).symm

/-- The global sections of the free module on `ι` on an affine scheme `T` are the free `Γ(T,
⊤)`-module on `ι`. -/
def freeSectionsEquiv (T : Scheme.{u}) [IsAffine T] (ι : Type u) :
    Γ(Scheme.Modules.free T ι, (⊤ : T.Opens)) ≃ₗ[Γ(T, (⊤ : T.Opens))]
      (ι →₀ Γ(T, (⊤ : T.Opens))) :=
  (specSectionsEquiv (Scheme.Modules.free T ι) (isAffineOpen_top T)).symm.trans
    (freeSpecModuleIso T ι).toLinearEquiv

end AlgebraicGeometry
