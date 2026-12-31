/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/RegularSectionAssociatedPoints.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import SchemeTheory.Divisors.ZeroSchemeData
public import SchemeTheory.Divisors.Meromorphic.RegularSections
public import SchemeTheory.Divisors.EmbeddedPoints.SupportStalk
public import SchemeTheory.Divisors.AssociatedPointsMono.Basic
public import Mathlib.RingTheory.Regular.IsSMulRegular
public import Preliminaries.SheavesOfModules.PullbackTensorIso.Invertible
public import SchemeTheory.CohomologyOfSchemes.CoherentTFAE.Basic
public import SchemeTheory.PropertiesOfSchemes.InvertibleClasses.Basic
public import SchemeTheory.PropertiesOfSchemes.NonvanishingOpen.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOneLocal
public import Preliminaries.SheavesOfModules.NonvanishingPullback.StalkBridge
public import SchemeTheory.MorphismsOfSchemes.AffineQcohPushforward.Basic

/-!
# The stalks of an invertible module

Let `X` be a scheme and `L` an invertible `𝒪_X`-module. The stalk of `L` at a point `x` is free of
rank one over `𝒪_{X,x}`. For `L = 𝒪_X` the germ of the unit section is a basis.

## Main results

* `DCAG.Divisors.nonempty_stalk_linearEquiv_of_isInvertible`: the stalk at a point of an invertible
  `𝒪_X`-module is free of rank one over the local ring of `X` at that point

## References

* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open DCAG.SheafOfModules.TensorStalkRingedSpace (ringStalk grpStalk)
open scoped DCAG.ModuleStalk

universe u

namespace DCAG.Divisors

variable {X : Scheme.{u}}

/-- The structure sheaf of a scheme, regarded as a module over itself. -/
noncomputable def structureModule (X : Scheme.{u}) : X.Modules :=
  SheafOfModules.unit X.ringCatSheaf

/-- The structure sheaf is quasi-coherent as a module over itself. -/
instance isQuasicoherent_structureModule (X : Scheme.{u}) :
    (structureModule X).IsQuasicoherent :=
  DCAG.AlgebraicGeometry.AffineQcohPushforward.isQuasicoherent_unit X

/-- The stalk at a point of an invertible `𝒪_X`-module is free of rank one over the local ring of
`X` at that point. -/
theorem nonempty_stalk_linearEquiv_of_isInvertible (L : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
    (x : X) :
    Nonempty (TopCat.Presheaf.stalk (C := Ab.{u}) L.presheaf x ≃ₗ[X.presheaf.stalk x]
      X.presheaf.stalk x) := by
  have hinv : DCAG.SheafOfModules.IsInvertible X.presheaf
      (structureSheafRing X.toRingedSpace).property L := ‹_›
  rw [← DCAG.NonvanishingPullback.stalkModule_eq_scheme L x]
  exact DCAG.SheafOfModules.nonempty_grpStalk_linearEquiv X.toRingedSpace L x

/-- The germ at `x` of the unit section of the structure sheaf, read as a section of `𝒪_X`
regarded as a module over itself. -/
noncomputable abbrev unitStalkGerm (x : X) :
    TopCat.Presheaf.stalk (C := Ab.{u}) (structureModule X).presheaf x :=
  DCAG.SheafOfModules.unitGerm X.toRingedSpace x

/-- The stalk of `𝒪_X`, regarded as an `𝒪_X`-module, is free of rank one on the germ of the
unit section. -/
theorem bijective_smul_unitStalkGerm (x : X) :
    Function.Bijective fun r : X.presheaf.stalk x => r • unitStalkGerm x := by
  have hb := (DCAG.SheafOfModules.unitStalkLinearEquiv X.toRingedSpace x).bijective
  have he : ⇑(DCAG.SheafOfModules.unitStalkLinearEquiv X.toRingedSpace x) =
      fun r : X.presheaf.stalk x => r • unitStalkGerm x := by
    rw [← DCAG.NonvanishingPullback.stalkModule_eq_scheme (structureModule X) x]
    exact funext fun r => rfl
  rw [← he]
  exact hb

/-- The germ of the unit section is a basis of the stalk of `𝒪_X` as a module over itself: the
stalk of the structure sheaf as an `𝒪_X`-module is free of rank one. -/
noncomputable def unitStalkLinearEquiv (x : X) :
    X.presheaf.stalk x ≃ₗ[X.presheaf.stalk x]
      TopCat.Presheaf.stalk (C := Ab.{u}) (structureModule X).presheaf x :=
  LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton (X.presheaf.stalk x) _ (unitStalkGerm x))
    (bijective_smul_unitStalkGerm x)

/-- The isomorphism `unitStalkLinearEquiv x` sends `r` to `r` times the germ of the unit
section. -/
@[simp]
theorem unitStalkLinearEquiv_apply (x : X) (r : X.presheaf.stalk x) :
    unitStalkLinearEquiv x r = r • unitStalkGerm x := rfl

end DCAG.Divisors

end
