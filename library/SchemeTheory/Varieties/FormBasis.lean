/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.Topology.KrullDimension
public import Preliminaries.SheavesOfModules.DeRham.Complex.DifferentialForms
public import SchemeTheory.ChowHomologyAndChernClasses.MeromorphicOrder.Stalk
public import SchemeTheory.DeRhamCohomology.DeRham.Complex.RelativeDifferentialForms

import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerRank
import SchemeTheory.ChowHomologyAndChernClasses.ChernComponent.Trivialization
import SchemeTheory.ChowHomologyAndChernClasses.ChernComponentModuleIso
import SchemeTheory.DeRhamCohomology.DeRham.Gysin.GysinChartRestriction
import SchemeTheory.Divisors.DepthTwoReflexiveExtension.Restrict
import SchemeTheory.MorphismsOfSchemes.Smooth.RelativeDimension
import SchemeTheory.Varieties.Curve.SmoothRelativeDimension
import SchemeTheory.Varieties.Defs.Dimension.NonemptyOpen
import SchemeTheory.Varieties.Smooth.ConnectedRelativeDimension
import SchemeTheory.Varieties.Smooth.SmoothLocus

/-!
# Differential forms of top degree near a regular point

On an integral scheme `Z` of dimension `d`, locally of finite type over a perfect field, the sheaf
of differential forms of degree `d` has a basis on a neighbourhood of every regular point.

## Main results

* `AlgebraicGeometry.Scheme.isTrivializedNear_relativeDifferentialForms`: this basis.

## References

* [Stacks Project, Tag 02G1](https://stacks.math.columbia.edu/tag/02G1)
-/

@[expose] public section

universe u

open CategoryTheory TopologicalSpace Opposite
open DCAG.Divisors

namespace AlgebraicGeometry.Scheme

/-- A module whose restriction to an open subscheme `W` has a basis near a point of `W` has a basis
near this point. -/
theorem isTrivializedNear_of_restrict {X : Scheme.{u}} (L : X.Modules) (W : X.Opens) (x : W)
    (h : IsTrivializedNear (L.restrict W.ι) x) : IsTrivializedNear L (x : X) := by
  obtain ⟨V, hxV, t, ht⟩ := h
  refine ⟨W.ι ''ᵁ V, ⟨x, hxV, rfl⟩, t, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  let σ := (W.stalkIso y).commRingCatIsoToRingEquiv
  let e := DCAG.AlgebraicGeometry.DepthTwoReflexiveExtension.restrictStalkSemilinearEquiv W L y
  have he : e ((L.restrict W.ι).presheaf.germ V y hy t) =
      L.presheaf.germ (W.ι ''ᵁ V) y.1 ⟨y, hy, rfl⟩ t :=
    congrArg (fun φ ↦ (ConcreteCategory.hom φ) t)
      (Modules.germ_restrictStalkNatIso_hom_app W.ι y L hy)
  have h : (fun r ↦ r • L.presheaf.germ (W.ι ''ᵁ V) y.1 ⟨y, hy, rfl⟩ t) ∘ σ =
      e ∘ fun r ↦ r • (L.restrict W.ι).presheaf.germ V y hy t :=
    funext fun r ↦ (congrArg (σ r • ·) he.symm).trans (e.map_smulₛₗ r _).symm
  exact (Function.Bijective.of_comp_iff _ σ.bijective).mp (h ▸ e.bijective.comp (ht y hy))

/-- Let `Z` be an integral scheme of dimension `d`, locally of finite type over a perfect field.
Then the sheaf of differential forms of degree `d` has a basis near every regular point. -/
theorem isTrivializedNear_relativeDifferentialForms (k : Type u) [Field k] [PerfectField k]
    {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k)) [IsIntegral Z] [LocallyOfFiniteType f] {d : ℕ}
    (hd : topologicalKrullDim Z = d) (z : Z) [IsRegularLocalRing (Z.presheaf.stalk z)] :
    IsTrivializedNear (f.relativeDifferentialForms (d : ℤ)) z := by
  have h : z ∈ {x : Z | InfinitesimalLifting.SmoothAt f x} :=
    smoothAt_locus_eq_regular_locus k f ▸ ‹IsRegularLocalRing (Z.presheaf.stalk z)›
  obtain ⟨W, hzW, hW⟩ := h
  have : Smooth (W.ι ≫ f) := by
    rw [← f.resLE_comp_ι (U := ⊤) (V := W) le_top]
    infer_instance
  have : Nonempty W := ⟨⟨z, hzW⟩⟩
  have : IrreducibleSpace W := W.ι.isOpenEmbedding.irreducibleSpace
  obtain ⟨n, hn⟩ := exists_smoothOfRelativeDimension_of_connectedSpace (W.ι ≫ f)
  obtain rfl : n = d := by
    have h := (topologicalKrullDim_eq_of_smoothOfRelativeDimension (W.ι ≫ f) n).symm.trans
      ((topologicalKrullDim_eq_of_isOpen k Z f W W.isOpen ⟨z, hzW⟩).symm.trans hd)
    exact_mod_cast h
  have := AlgebraicGeometry.isFiniteLocallyFreeOfRank_relativeDifferentials n (W.ι ≫ f)
  have : SheafOfModules.IsInvertible W.toScheme.presheaf W.toScheme.ringCatSheaf.2
      (Hom.relativeDifferentialForms (W.ι ≫ f) (n : ℤ)) :=
    Modules.isInvertible_exteriorPower_self (Hom.relativeDifferentials (W.ι ≫ f)) n
  let e := DCAG.AlgebraicGeometry.DifferentialsRestrict.relativeDifferentialFormsRestrictIso f W n
  refine isTrivializedNear_of_restrict _ W ⟨z, hzW⟩ ?_
  have h := isTrivializedNear_of_isInvertible
    (L := Hom.relativeDifferentialForms (W.ι ≫ f) (n : ℤ)) ⟨z, hzW⟩
  exact h.mapStalkLinearMap _ _ e.inv _

end AlgebraicGeometry.Scheme
