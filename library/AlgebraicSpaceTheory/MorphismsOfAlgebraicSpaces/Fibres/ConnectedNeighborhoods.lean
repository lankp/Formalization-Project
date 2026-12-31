/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/Fibres/ConnectedNeighborhoods.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ElementaryEtaleNeighborhood
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.MapDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactComposition
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleCharts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.GeometricPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresented
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsTopology
public import SchemeTheory.MoreOnMorphisms.ResidueField
public import SchemeTheory.Schemes.ResidueFieldMapFromSpec

/-!
# Connected algebraic spaces, quasi-compact and étale morphisms of schemes

A morphism of schemes over `S` that is quasi-compact, respectively étale, is so as a morphism of
algebraic spaces.

## References

* [Stacks Project, Tag 02LF](https://stacks.math.columbia.edu/tag/02LF)
* [Stacks Project, Tag 0A1A](https://stacks.math.columbia.edu/tag/0A1A)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The space of points of the presheaf `F` is connected. -/
abbrev ConnectedPoints (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) : Prop :=
  @ConnectedSpace (points B S hS F) (pointTopology B S hS F)

/-- A quasi-compact morphism of schemes over `S` is quasi-compact as a morphism of algebraic spaces.
-/
theorem quasiCompact_schemeMap_isQuasiCompact {A D : BigFppfOver B S hS} (s : A ⟶ D)
    (h : QuasiCompact ((BigFppfOver.toScheme B S hS).map s)) :
    IsQuasiCompact B S hS (yoneda.map s) := by
  have := inverseImage_isStableUnderBaseChange B S hS (P := @QuasiCompact.{u}) inferInstance
  exact isQuasiCompact_of_presheaf_quasiCompact B S hS
    ((MorphismProperty.relative_map_iff (F := yoneda)).2 h)

/-- A quasi-compact morphism followed by an isomorphism is quasi-compact. -/
theorem IsQuasiCompact.postcomp_iso {F G H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (f : F ⟶ G) (e : G ≅ H) (h : IsQuasiCompact B S hS f) :
    IsQuasiCompact B S hS (f ≫ e.hom) :=
  isQuasiCompact_of_isPullback B S hS
    (IsPullback.of_horiz_isIso_mono (fst := 𝟙 F) (snd := f ≫ e.hom) (f := f) (g := e.inv)
      ⟨by simp⟩) h

/-- An étale morphism of schemes over `S` is étale as a morphism of algebraic spaces. -/
theorem etale_yoneda {W V : BigFppfOver B S hS} (m : W ⟶ V)
    (hm : Etale ((BigFppfOver.toScheme B S hS).map m)) : IsEtale B S hS (yoneda.map m) :=
  isEtale_of_presheaf_etale B S hS ((presheaf_yoneda_map_etale_iff B S hS m).2 hm)

end AlgebraicGeometry.Space

end
