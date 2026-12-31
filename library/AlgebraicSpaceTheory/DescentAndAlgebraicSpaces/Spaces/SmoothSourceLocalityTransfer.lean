/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmoothSourceLocalityTransfer.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.LocalOnSource.TopologyTransfer
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FlatFpqcLocality
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmoothFlat
public import SchemeTheory.Descent.Morphisms.SmoothSourceLocality

/-!
# Smooth morphisms are smooth local on the source

## Main results

* `AlgebraicGeometry.Space.isSmooth_yoneda_map_iff`: a morphism of schemes is smooth if and only if
  it is a smooth morphism of algebraic spaces.
* `AlgebraicGeometry.Space.isSmooth_isLocalAtSource_smooth`: being smooth is smooth local on the
  source.
-/

@[expose] public section

open CategoryTheory

namespace AlgebraicGeometry.Space

universe u v

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A morphism of the big fppf site of `S` is a smooth morphism of algebraic spaces if and only if
its morphism of schemes is smooth. -/
theorem isSmooth_yoneda_map_iff {U V : BigFppfOver B S hS} (j : U ⟶ V) :
    IsSmooth B S hS (yoneda.map j) ↔ Smooth ((BigFppfOver.toScheme B S hS).map j) := by
  refine ⟨fun hj ↦ hj U V (𝟙 _) (𝟙 _) j (presheaf_etale_id B S hS U) (presheaf_etale_id B S hS V)
    (by simp), fun hj ↦ ?_⟩
  change HoldsOnEveryEtaleChart B S hS
    (@Smooth.{u} : MorphismProperty Scheme.{u}) (yoneda.map j)
  rw [holdsOnEveryEtaleChart_iff_representable
    (B := B) (S := S) (hS := hS) (P := @Smooth.{u})
    Smooth.isEtaleLocalOnSourceAndTarget]
  have hpre : yoneda.preimage ((yoneda.obj U).reprW.hom ≫ yoneda.map j ≫
      (yoneda.obj V).reprW.inv) = (yoneda.preimageIso (yoneda.obj U).reprW).hom ≫ j ≫
        (yoneda.preimageIso (yoneda.obj V).reprW).inv := yoneda.map_injective (by simp)
  rw [hpre, Functor.map_comp, Functor.map_comp]
  infer_instance

/-- **Stacks 06F2.** Being smooth is local on the source for the smooth topology on the algebraic
spaces over `S`. -/
@[stacks 06F2]
instance isSmooth_isLocalAtSource_smooth :
    MorphismProperty.IsLocalAtSource
      (fun ⦃F G : AlgebraicSpaces B S hS⦄ (f : F ⟶ G) ↦ IsSmooth B S hS f.hom)
      (Topology.precoverage.{u, v} .smooth B S hS) :=
  have : MorphismProperty.IsLocalAtSource @Smooth.{u} (Topology.schemePrecoverage .smooth) :=
    inferInstanceAs (MorphismProperty.IsLocalAtSource @Smooth.{u} (Scheme.precoverage @Smooth.{u}))
  Topology.isLocalAtSource_of_schemes B S hS .smooth (Topology.hasCoveringStability_smooth B S hS)
    (@Smooth.{u}) Smooth.isEtaleLocalOnSourceAndTarget

end AlgebraicGeometry.Space

end
