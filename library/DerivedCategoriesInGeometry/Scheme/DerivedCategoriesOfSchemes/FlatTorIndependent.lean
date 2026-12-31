/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/RelativelyPerfectFibres.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.TotallySplit
public import Preliminaries.MoreOnAlgebra.Tor.Flat
public import SchemeTheory.MoreOnMorphisms.Perfect.TorIndependence

/-!
# Flat morphisms are Tor independent

## Main results

* `AlgebraicGeometry.torIndependent_of_flat`: a flat morphism is Tor independent of every morphism
  to the same base.

## References

* [Stacks Project, Tag 08IA](https://stacks.math.columbia.edu/tag/08IA)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

attribute [local instance 10000] HasDerivedCategory.standard SheafOfModules.instAbelian

/-- A flat morphism of schemes is Tor independent of every morphism to the same base. -/
theorem torIndependent_of_flat {X S Y : Scheme.{u}} (f : X ⟶ S) [Flat f] (g : Y ⟶ S) :
    TorIndependent f g := by
  intro x y h p hp
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by lia⟩
  let _ : Algebra (S.presheaf.stalk (f.base x)) (X.presheaf.stalk x) :=
    (f.stalkMap x).hom.toAlgebra
  have : Module.Flat (S.presheaf.stalk (f.base x)) (X.presheaf.stalk x) :=
    AlgebraicGeometry.Flat.stalkMap f x
  exact isZero_Tor_succ_of_flat _ _ n

end AlgebraicGeometry
