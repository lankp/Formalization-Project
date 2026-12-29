/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/FlatteningFunctors/FpqcSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.Over
public import SchemeTheory.MoreOnFlatness.FlatteningFunctors.FpqcDescent

/-!
# The four flattening functors are fpqc sheaves

In the situation of a homomorphism `u : F ⟶ G` of quasi-coherent modules on a scheme `X` over
`S`, the four subterminal functors recording whether the base change `u_T` is an isomorphism, a
monomorphism, an epimorphism, or zero satisfy the sheaf condition for the fpqc topology.

Each is a subterminal functor, so the sheaf condition reduces to the reflection statements of
`SchemeTheory.MoreOnFlatness.FlatteningFunctors.FpqcDescent`: a compatible family of
sections over an fpqc covering is exactly the assertion that the condition holds over every
member of the covering, and amalgamation is the reflection.

## Main results

* `DCAG.Flatness.ModuleMapBaseChangeSituation.isomorphismFunctor_isSheaf_fpqc`,
  `surjectivityFunctor_isSheaf_fpqc`, `zeroFunctor_isSheaf_fpqc` and
  `injectivityFunctor_isSheaf_fpqc`.

## Implementation notes

The first three functors are defined on all of `Over S` and the topology is
`AlgebraicGeometry.Scheme.fpqcTopology.over S`.  The injectivity functor is defined only on the
subcategory with flat morphisms, so the topology there is the comap of
`AlgebraicGeometry.Scheme.fpqcPrecoverage` along the inclusion followed by the forgetful functor
to schemes.

## References

* [Stacks Project, Tag 05MJ](https://stacks.math.columbia.edu/tag/05MJ)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace DCAG.Flatness.ModuleMapBaseChangeSituation

/-- A subterminal functor on schemes over `S`, given by a predicate that is fpqc local on the base,
satisfies the sheaf condition for the fpqc topology. -/
private theorem isSheaf_fpqc_of_forall_iff {S : Scheme.{u}} (F : (Over S)ᵒᵖ ⥤ Type)
    (P : Over S → Prop) (toProp : ∀ T, F.obj (op T) → P T)
    (ofProp : ∀ T, P T → F.obj (op T))
    (h : ∀ (T : Over S) (𝒰 : Precoverage.ZeroHypercover.{u + 1} Scheme.fpqcPrecoverage T.left),
      P T ↔ ∀ i, P (Over.mk (𝒰.f i ≫ T.hom)))
    (subsingleton : ∀ (T : Over S) (a b : F.obj (op T)), a = b) :
    Presheaf.IsSheaf (Scheme.fpqcTopology.over S) F := by
  rw [isSheaf_iff_isSheaf_of_type]
  change Presieve.IsSheaf ((Scheme.fpqcPrecoverage.toGrothendieck).over S) F
  rw [CategoryTheory.over_toGrothendieck_eq_toGrothendieck_comap_forget
    Scheme.fpqcPrecoverage S,
    Precoverage.isSheaf_toGrothendieck_iff_of_isStableUnderBaseChange]
  intro T R hR
  obtain ⟨ι, Y, g, rfl⟩ := R.exists_eq_ofArrows
  let 𝒰 : Scheme.fpqcPrecoverage.ZeroHypercover T.left :=
    ⟨⟨ι, fun i ↦ (Y i).left, fun i ↦ (g i).left⟩, by
      simpa [Precoverage.mem_comap_iff] using hR⟩
  rw [Presieve.isSheafFor_arrows_iff]
  intro x _
  have hlocal (i : ι) : P (Over.mk (𝒰.f i ≫ T.hom)) := by
    have : Over.mk ((g i).left ≫ T.hom) = Y i :=
      CostructuredArrow.obj_ext _ _ rfl (CostructuredArrow.w (g i)).symm
    exact this ▸ toProp _ (x i)
  exact ⟨ofProp T ((h T 𝒰).2 hlocal), fun _ ↦ subsingleton _ _ _,
    fun _ _ ↦ subsingleton _ _ _⟩

/-- The isomorphism functor of a homomorphism of quasi-coherent modules satisfies the sheaf
condition for the fpqc topology on schemes over the base. -/
@[stacks 05MJ "iso_fpqc"]
theorem isomorphismFunctor_isSheaf_fpqc (D : ModuleMapBaseChangeSituation.{u}) :
    Presheaf.IsSheaf (Scheme.fpqcTopology.over D.S) D.isomorphismFunctor :=
  isSheaf_fpqc_of_forall_iff _ _ (fun _ ↦ PLift.down) (fun _ ↦ PLift.up)
    D.isIsomorphismAfterBaseChange_iff_fpqcCover
    (fun _ ⟨_⟩ ⟨_⟩ ↦ rfl)

end DCAG.Flatness.ModuleMapBaseChangeSituation

end
