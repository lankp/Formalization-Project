/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoproductCountable
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.CoproductDisjointEtaleCovering
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoproductQuasiCompact
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.CoveringComparisonTopologies

/-!
# An algebraic space as the disjoint union of open subspaces

Finitely many open immersions `j i : U i ⟶ X` of algebraic spaces with pairwise disjoint images that
cover the points of `X` exhibit `X` as the disjoint union of the `U i`, in the category of sheaves
on the big fppf site.

## Main results

* `AlgebraicGeometry.Space.nonempty_isColimit_of_isOpenImmersion`: the colimit property.

## References

* [Stacks] The Stacks Project, Tags 04P2 and 0DFQ.

## Tags

algebraic space, disjoint union, coproduct
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

variable {ι : Type u} [Finite ι] {U : ι → AlgebraicSpaces B S hS} {X : AlgebraicSpaces B S hS}
  (j : ∀ i, U i ⟶ X)

/-- Finitely many open immersions of algebraic spaces with pairwise disjoint images that cover the
points of the target exhibit it as the disjoint union of the sources, as a sheaf.  AxiomMath's
`isColimit_cofan_of_disjoint_etaleCovering` is the property among algebraic spaces; the disjoint
union of the sheaves is an algebraic space. -/
theorem nonempty_isColimit_of_isOpenImmersion (hj : ∀ i, IsOpenImmersion B S hS (j i).hom)
    (hd : Pairwise fun i l ↦ Disjoint (Set.range (pointsMap B S hS _ (j i).hom))
      (Set.range (pointsMap B S hS _ (j l).hom)))
    (hcov : ∀ x : points B S hS X.1, ∃ i, x ∈ Set.range (pointsMap B S hS _ (j i).hom)) :
    Nonempty (IsColimit (Cofan.mk ((algebraicSpacesToSheaf B S hS).obj X)
      fun i ↦ (algebraicSpacesToSheaf B S hS).map (j i))) := by
  let F := algebraicSpacesToSheaf B S hS
  obtain ⟨C, c, ⟨hc⟩⟩ : ∃ (C : _) (c : ∀ i, F.obj (U i) ⟶ C), Nonempty (IsColimit (Cofan.mk C c)) :=
    ⟨_, fun i ↦ colimit.ι (Discrete.functor fun i ↦ F.obj (U i)) ⟨i⟩, ⟨colimit.isColimit _⟩⟩
  let W : AlgebraicSpaces B S hS :=
    ⟨C.obj, isAlgebraicSpace_finiteCoproduct B S hS _ (fun i ↦ (U i).2) C _ hc⟩
  let w (i : ι) : U i ⟶ W := ObjectProperty.homMk (c i).hom
  have hW : IsColimit (Cofan.mk W w) :=
    isColimitOfReflects F ((isColimitMapCoconeCofanMkEquiv F _ _).symm hc)
  have hX : IsColimit (Cofan.mk X j) :=
    isColimit_cofan_of_disjoint_etaleCovering B S hS j
      (fun i ↦ mono_of_isOpenImmersion B S hS _ (hj i))
      ⟨X.2, fun i ↦ (U i).2, fun i ↦ isEtale_of_isOpenImmersion B S hS (hj i),
        Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.2 (hcov x)⟩ hd
  exact ⟨hc.ofIsoColimit (Cofan.ext (F.mapIso (hW.coconePointUniqueUpToIso hX)) fun i ↦
    (F.map_comp _ _).symm.trans (congrArg F.map (hW.comp_coconePointUniqueUpToIso_hom hX ⟨i⟩)))⟩

end AlgebraicGeometry.Space
