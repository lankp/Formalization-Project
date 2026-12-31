/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/FlatteningFunctors/FpqcSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.MoreOnFlatness.FlatteningFunctors.FpqcDescent

/-!
# The isomorphism functor is an fpqc sheaf

Let `X` be a scheme over `S` and `u : F ⟶ G` a homomorphism of quasi-coherent
`𝒪_X`-modules.  The functor on schemes over `S` that says whether the inverse image of `u` on
`X ×_S T` is an isomorphism is a sheaf for the fpqc topology.

## Main results

* `DCAG.Flatness.ModuleMapBaseChangeSituation.isomorphismFunctor_isSheaf_fpqc`

## References

* [Stacks Project, Tag 05MJ](https://stacks.math.columbia.edu/tag/05MJ)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace DCAG.Flatness.ModuleMapBaseChangeSituation

/-- A functor on schemes over `S` with at most one section over each `T`, given by a condition that
is fpqc local on the base, is a sheaf for the fpqc topology. -/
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

/-- The isomorphism functor is a sheaf for the fpqc topology on schemes over `S`. -/
@[stacks 05MJ "iso_fpqc"]
theorem isomorphismFunctor_isSheaf_fpqc (D : ModuleMapBaseChangeSituation.{u}) :
    Presheaf.IsSheaf (Scheme.fpqcTopology.over D.S) D.isomorphismFunctor :=
  isSheaf_fpqc_of_forall_iff _ _ (fun _ ↦ PLift.down) (fun _ ↦ PLift.up)
    D.isIsomorphismAfterBaseChange_iff_fpqcCover
    (fun _ ⟨_⟩ ⟨_⟩ ↦ rfl)

end DCAG.Flatness.ModuleMapBaseChangeSituation
