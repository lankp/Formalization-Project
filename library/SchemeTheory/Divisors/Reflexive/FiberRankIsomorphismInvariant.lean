/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/Reflexive/FiberRankIsomorphismInvariant.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.WittVector.IsPoly
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatShortExactSequence
public import SchemeTheory.PropertiesOfSchemes.Stalk
public import SchemeTheory.Varieties.CurveTensorEuler.Basic

/-!
# The fibre rank of a module is an isomorphism invariant

The fibre rank of an `𝒪_X`-module at a point `x` is the dimension over the residue field at `x`
of the fibre `κ(x) ⊗_{𝒪_{X,x}} ℱ_x`.  Isomorphic modules have isomorphic stalks, so they have
isomorphic fibres and the same fibre rank.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.stalkLinearEquivOfIso`: the stalk at `x` of an isomorphism of
  `𝒪_X`-modules, as a linear equivalence over the local ring at `x`

## Main results

* `AlgebraicGeometry.Scheme.Modules.fiberRank_eq_of_iso`: isomorphic modules have the same fibre
  rank at every point
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.Scheme.Modules

open DCAG.SheafOfModules.FlatShortExact (abStalk stalkModule stalkLinearMap stalkF)

variable {X : Scheme.{u}} {F G : X.Modules}

/-- The stalk at `x` of an isomorphism of `𝒪_X`-modules, as a linear equivalence over the local ring
at `x`. -/
public def stalkLinearEquivOfIso (e : F ≅ G) (x : X) :
    letI := stalkModule (X := X.toRingedSpace) F x
    letI := stalkModule (X := X.toRingedSpace) G x
    ToType (F.presheaf.stalk x) ≃ₗ[ToType (X.presheaf.stalk x)] ToType (G.presheaf.stalk x) :=
  letI := stalkModule (X := X.toRingedSpace) F x
  letI := stalkModule (X := X.toRingedSpace) G x
  LinearEquiv.ofBijective (stalkLinearMap (X := X.toRingedSpace) e.hom x) <| by
    have h : (stalkLinearMap (X := X.toRingedSpace) e.hom x :
          abStalk (X := X.toRingedSpace) F x → abStalk (X := X.toRingedSpace) G x) =
        ((stalkF (X := X.toRingedSpace) x).mapIso e).addCommGroupIsoToAddEquiv := rfl
    rw [h]
    exact ((stalkF (X := X.toRingedSpace) x).mapIso e).addCommGroupIsoToAddEquiv.bijective

/-- Isomorphic modules have the same fibre rank at every point. -/
public theorem fiberRank_eq_of_iso (e : F ≅ G) (x : X) : fiberRank F x = fiberRank G x := by
  let := stalkModule (X := X.toRingedSpace) F x
  let := stalkModule (X := X.toRingedSpace) G x
  let : Algebra (ToType (X.presheaf.stalk x)) (X.residueField x) := (X.residue x).hom.toAlgebra
  exact (LinearEquiv.baseChange (ToType (X.presheaf.stalk x)) (X.residueField x)
    (ToType (F.presheaf.stalk x)) (ToType (G.presheaf.stalk x))
    (stalkLinearEquivOfIso e x)).finrank_eq

end AlgebraicGeometry.Scheme.Modules

end
