/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/SingleQuasiCoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import Preliminaries.CohomologyOfSheaves.Cech.AlternatingCochainGroups
public import Preliminaries.CohomologyOfSheaves.ToRingedSite
public import Preliminaries.DerivedCategories.Duality.AffineVanishing.UpperBounds
public import Preliminaries.DerivedCategories.Duality.QuasiCoherentPushforwardAdjoint
public import SchemeTheory.CohomologyOfSchemes.CoherentDevissage.Ideals
public import SchemeTheory.Schemes.RelativeMayerVietoris.Restriction

/-!
# Quasi-coherent modules in one degree

A quasi-coherent module `F` on a scheme `X`, placed in degree `n`, is an object of `D_QCoh(𝒪_X)`.

## Main definitions

* `DCAG.Duality.singleQuasiCoherent`: this object.
-/

@[expose] public noncomputable section

universe w u

open CategoryTheory AlgebraicGeometry

namespace DCAG.Duality

variable {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules]

/-- The quasi-coherent module `F` in degree `n`, as an object of `D_QCoh(𝒪_X)`. -/
def singleQuasiCoherent (F : X.Modules) (hF : F.IsQuasicoherent) (n : ℤ) :
    quasiCoherentDerivedCategory X :=
  ⟨(DerivedCategory.singleFunctor X.Modules n).obj F, fun i ↦ by
    have := containsZero_isQuasicoherent X
    rcases lt_trichotomy i n with h | rfl | h
    · exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_isZero
        (DerivedCategory.isZero_of_isGE ((DerivedCategory.singleFunctor X.Modules n).obj F) n i h)
    · exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
        ((DerivedCategory.singleFunctorCompHomologyFunctorIso X.Modules i).app F).symm hF
    · exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_isZero
        (DerivedCategory.isZero_of_isLE ((DerivedCategory.singleFunctor X.Modules n).obj F) n i h)⟩

/-- The object of `D(𝒪_X)` underlying `singleQuasiCoherent F hF n` is `F` in degree `n`. -/
@[simp]
theorem singleQuasiCoherent_obj (F : X.Modules) (hF : F.IsQuasicoherent) (n : ℤ) :
    (singleQuasiCoherent F hF n).obj = (DerivedCategory.singleFunctor X.Modules n).obj F :=
  rfl

end DCAG.Duality
