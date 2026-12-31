/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Ample/Defs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerCoherence
public import Preliminaries.SheavesOfModules.Divisors.TensorPower
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FinitePresentationStalk
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorInvertible

/-!
# Ample invertible sheaves

An invertible module on a scheme is ample if the scheme is quasi-compact and every point lies in an
affine nonvanishing locus of a global section of a positive tensor power.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.IsAmple`: ampleness of an invertible module.

## Main results

* `AlgebraicGeometry.Scheme.Modules.IsAmple.compactSpace`,
  `AlgebraicGeometry.Scheme.Modules.IsAmple.exists_affine_nonvanishingLocus`: its two conditions.

## References

* [EGA II, Definition 4.5.3]
* [Stacks Project, Tag 01PS](https://stacks.math.columbia.edu/tag/01PS)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- Presheaves of abelian groups on the opens of a scheme admit sheafification. -/
noncomputable local instance (X : Scheme.{u}) :
    HasSheafify (Opens.grothendieckTopology ↥X) AddCommGrpCat.{u} :=
  hasSheafifyEssentiallySmallSite _ _

/-- On the opens of a scheme, the morphisms of presheaves of abelian groups inverted by
sheafification are exactly the locally bijective ones. -/
noncomputable local instance (X : Scheme.{u}) :
    (Opens.grothendieckTopology ↥X).WEqualsLocallyBijective AddCommGrpCat.{u} :=
  GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall _

/-- The integer tensor powers of a module on a scheme that is invertible for the class
`DCAG.SheafOfModules.IsInvertible` are invertible for the class
`DCAG.SheafOfModules.IsInvertible`. -/
instance isInvertible_tensorPower (Y : Scheme.{u}) (M : Y.Modules)
    [DCAG.SheafOfModules.IsInvertible Y.toRingedSpace.presheaf
      (structureSheafRing Y.toRingedSpace).property M] (n : ℤ) :
    DCAG.SheafOfModules.IsInvertible Y.toRingedSpace.presheaf
      (structureSheafRing Y.toRingedSpace).property
      (DCAG.SheafOfModules.TensorPower.tensorPower Y.toRingedSpace.presheaf
        (structureSheafRing Y.toRingedSpace).property M n) := by
  have h := DCAG.SheafOfModules.TensorPower.isInvertible_tensorPower
    Y.toRingedSpace.presheaf (structureSheafRing Y.toRingedSpace).property M n
  obtain ⟨F, hF, ⟨u⟩⟩ := h.exists_tensorFunctor
  exact ⟨F, hF, ⟨{ ι := u.ι, bijective := u.bijective }⟩⟩

variable (X : Scheme.{u}) (L : X.Modules)
  [DCAG.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
    (structureSheafRing X.toRingedSpace).property L]

/-- An invertible module on a scheme is ample if the scheme is quasi-compact and every point lies in
an affine open which is the nonvanishing locus of a global section of a positive tensor power. -/
@[stacks 01PS, ega "II 4.5.3"]
def IsAmple : Prop :=
  CompactSpace X ∧ ∀ x : X, ∃ n : ℕ, 1 ≤ n ∧
    ∃ s : (DCAG.SheafOfModules.TensorPower.tensorPower X.toRingedSpace.presheaf
        (structureSheafRing X.toRingedSpace).property L (n : ℤ)).sections,
      x ∈ DCAG.SheafOfModules.nonvanishingOpen
          (X := X.toLocallyRingedSpace.toRingedSpace)
          (DCAG.SheafOfModules.TensorPower.tensorPower X.toRingedSpace.presheaf
            (structureSheafRing X.toRingedSpace).property L (n : ℤ)) s ∧
        IsAffineOpen (DCAG.SheafOfModules.nonvanishingOpen
          (X := X.toLocallyRingedSpace.toRingedSpace)
          (DCAG.SheafOfModules.TensorPower.tensorPower X.toRingedSpace.presheaf
            (structureSheafRing X.toRingedSpace).property L (n : ℤ)) s)

/-- Ampleness, unfolded. -/
theorem isAmple_iff :
    IsAmple X L ↔ (CompactSpace X ∧ ∀ x : X, ∃ n : ℕ, 1 ≤ n ∧
      ∃ s : (DCAG.SheafOfModules.TensorPower.tensorPower X.toRingedSpace.presheaf
          (structureSheafRing X.toRingedSpace).property L (n : ℤ)).sections,
        x ∈ DCAG.SheafOfModules.nonvanishingOpen
            (X := X.toLocallyRingedSpace.toRingedSpace)
            (DCAG.SheafOfModules.TensorPower.tensorPower X.toRingedSpace.presheaf
              (structureSheafRing X.toRingedSpace).property L (n : ℤ)) s ∧
          IsAffineOpen (DCAG.SheafOfModules.nonvanishingOpen
            (X := X.toLocallyRingedSpace.toRingedSpace)
            (DCAG.SheafOfModules.TensorPower.tensorPower X.toRingedSpace.presheaf
              (structureSheafRing X.toRingedSpace).property L (n : ℤ)) s)) :=
  Iff.rfl

namespace IsAmple

variable {X L}

/-- A scheme with an ample invertible module is quasi-compact. -/
theorem compactSpace (h : IsAmple X L) : CompactSpace X := h.1

/-- For an ample module, every point lies in an affine open which is the nonvanishing locus of a
global section of a positive tensor power. -/
theorem exists_affine_nonvanishingLocus (h : IsAmple X L) (x : X) :
    ∃ n : ℕ, 1 ≤ n ∧
      ∃ s : (DCAG.SheafOfModules.TensorPower.tensorPower X.toRingedSpace.presheaf
          (structureSheafRing X.toRingedSpace).property L (n : ℤ)).sections,
        x ∈ DCAG.SheafOfModules.nonvanishingOpen
            (X := X.toLocallyRingedSpace.toRingedSpace)
            (DCAG.SheafOfModules.TensorPower.tensorPower X.toRingedSpace.presheaf
              (structureSheafRing X.toRingedSpace).property L (n : ℤ)) s ∧
          IsAffineOpen (DCAG.SheafOfModules.nonvanishingOpen
            (X := X.toLocallyRingedSpace.toRingedSpace)
            (DCAG.SheafOfModules.TensorPower.tensorPower X.toRingedSpace.presheaf
              (structureSheafRing X.toRingedSpace).property L (n : ℤ)) s) :=
  h.2 x

end IsAmple

end AlgebraicGeometry.Scheme.Modules
