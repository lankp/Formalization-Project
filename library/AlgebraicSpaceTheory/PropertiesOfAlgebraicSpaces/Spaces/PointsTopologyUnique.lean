/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/PointsTopologyUnique.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointTopologyEtaleOpen
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints

/-!
# Existence and uniqueness of the topology on the points of an algebraic space

There is a unique way to topologize the points of all algebraic spaces over `S` such that a scheme
has its usual topology, every morphism is continuous on points, and an étale morphism from a scheme
is open on points.

## Main definitions

* `AlgebraicGeometry.Space.PointTopologyFamily`: a family of topologies with these three properties.
* `AlgebraicGeometry.Space.pointTopologyFamily`: the family given by
  `AlgebraicGeometry.Space.pointTopology`.

## Main results

* `AlgebraicGeometry.Space.PointTopologyFamily.topology_eq`: every such family is given by
  `AlgebraicGeometry.Space.pointTopology`.
* `AlgebraicGeometry.Space.existsUnique_pointTopologyFamily`: there is exactly one such family.

## References

* [Stacks Project, Tag 03BX](https://stacks.math.columbia.edu/tag/03BX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- An étale morphism of the big fppf site of `S` is open on points. -/
theorem isOpenMap_pointsMap_yonedaMap_of_etale {U V : BigFppfOver B S hS} (h : U ⟶ V)
    (hh : Etale ((BigFppfOver.toScheme B S hS).map h)) :
    @IsOpenMap _ _ (pointTopology B S hS (yoneda.obj U))
      (pointTopology B S hS (yoneda.obj V))
      (pointsMap B S hS (yoneda.obj U) (yoneda.map h)) :=
  (isOpenMap_pointsMap_yoneda_iff B S hS h).2 ((BigFppfOver.toScheme B S hS).map h).isOpenMap

/-! ### Étale morphisms from a scheme -/

/-! ### Families of topologies -/

/-- A family of topologies on the points of the algebraic spaces over `S` which is the usual
topology on a scheme, and for which every morphism is continuous and every étale morphism from a
scheme is open on points. -/
structure PointTopologyFamily where
  /-- The topology on the points of an algebraic space. -/
  topology : ∀ (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u),
    IsAlgebraicSpace B S hS F → TopologicalSpace (points B S hS F)
  /-- On a scheme, a set of points is open exactly when it is given by an open subset of the scheme.
  -/
  scheme : ∀ (U : BigFppfOver B S hS) (W : Set (points B S hS (yoneda.obj U))),
    @IsOpen _ (topology (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U)) W ↔
      ∃ V : Set ((BigFppfOver.toScheme B S hS).obj U),
        IsOpen V ∧
          ∀ p : FieldValuedPoint B S hS (yoneda.obj U),
            (p.class B S hS (yoneda.obj U) ∈ W ↔ schemePoint B S hS U p ∈ V)
  /-- Every morphism of algebraic spaces is continuous on points. -/
  continuous : ∀ {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
      (hF : IsAlgebraicSpace B S hS F) (hG : IsAlgebraicSpace B S hS G) (f : F ⟶ G),
    @Continuous _ _ (topology F hF) (topology G hG) (pointsMap B S hS F f)
  /-- An étale morphism from a scheme to an algebraic space is open on points. -/
  etale_isOpenMap : ∀ {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
      (hF : IsAlgebraicSpace B S hS F) (U : BigFppfOver B S hS) (f : yoneda.obj U ⟶ F),
    (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) f →
    @IsOpenMap _ _ (topology (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U))
      (topology F hF) (pointsMap B S hS (yoneda.obj U) f)

/-- The family given by `AlgebraicGeometry.Space.pointTopology`. -/
def pointTopologyFamily : PointTopologyFamily B S hS where
  topology F _ := pointTopology B S hS F
  scheme U W := isOpen_yoneda_iff_isSchemeOpen B S hS U W
  continuous _ _ f := continuous_pointsMap B S hS f
  etale_isOpenMap _ _ f hf := isOpenMap_pointsMap_of_presheafEtale B S hS f hf

/-- On a represented presheaf every family is given by `AlgebraicGeometry.Space.pointTopology`. -/
theorem PointTopologyFamily.topology_yoneda (t : PointTopologyFamily B S hS)
    (U : BigFppfOver B S hS) :
    t.topology (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U) =
      pointTopology B S hS (yoneda.obj U) := by
  ext W
  exact (t.scheme U W).trans (isOpen_yoneda_iff_isSchemeOpen B S hS U W).symm

/-- Every family with the three properties is given by `AlgebraicGeometry.Space.pointTopology`. -/
theorem PointTopologyFamily.topology_eq (t : PointTopologyFamily B S hS)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F) :
    t.topology F hF = pointTopology B S hS F := by
  obtain ⟨U, p, hpSurj, hpEtale⟩ := hF.exists_atlas
  have hsurj : Function.Surjective (pointsMap B S hS (yoneda.obj U) p) :=
    (presheafSurjective_iff_isSurjective_yoneda B S hS F hF U p).mp hpSurj
  have key : ∀ (tU : TopologicalSpace (points B S hS (yoneda.obj U)))
      (tF : TopologicalSpace (points B S hS F)),
      @IsOpenMap _ _ tU tF (pointsMap B S hS (yoneda.obj U) p) →
      @Continuous _ _ tU tF (pointsMap B S hS (yoneda.obj U) p) →
      tF = TopologicalSpace.coinduced (pointsMap B S hS (yoneda.obj U) p) tU :=
    fun _ _ ho hc ↦ (ho.isQuotientMap hc hsurj).eq_coinduced
  rw [key _ _ (t.etale_isOpenMap hF U p hpEtale)
      (t.continuous (isAlgebraicSpace_yoneda B S hS U) hF p),
    key _ _ (isOpenMap_pointsMap_of_presheafEtale B S hS p hpEtale) (continuous_pointsMap B S hS p),
    PointTopologyFamily.topology_yoneda B S hS t U]

/-- There is exactly one family of topologies on the points of the algebraic spaces over `S` which
is the usual topology on a scheme, and for which every morphism is continuous and every étale
morphism from a scheme is open on points. -/
@[stacks 03BX]
theorem existsUnique_pointTopologyFamily :
    ∃! _t : PointTopologyFamily B S hS, True := by
  refine ⟨pointTopologyFamily B S hS, trivial, ?_⟩
  rintro ⟨topology, scheme, continuous, etale_isOpenMap⟩ -
  have htop : topology = (pointTopologyFamily B S hS).topology := by
    funext F hF
    exact PointTopologyFamily.topology_eq B S hS
      ⟨topology, scheme, continuous, etale_isOpenMap⟩ F hF
  subst htop
  rfl

/-- Two families of topologies with the three properties are equal. -/
theorem PointTopologyFamily.eq (t t' : PointTopologyFamily B S hS) : t = t' :=
  ((existsUnique_pointTopologyFamily B S hS).unique trivial trivial :)

end AlgebraicGeometry.Space

end
