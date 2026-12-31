/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CoproductQuasiCompact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoproductAlgebraic
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.CoproductSummands
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsTopologyUnique
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasiCompactPointSpace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ZariskiCoveringPoints
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.Topology.Sober.Defs
public import SchemeTheory.Schemes.ResidueFieldMapFromSpec
public import SchemeTheory.TopologiesOnSchemes.Fppf.FiniteCoproducts

/-!
# Finite coproducts of quasi-compact algebraic spaces

A coproduct of finitely many algebraic spaces over `S` is an algebraic space over `S`, and it is
quasi-compact if all summands are.  This is Stacks 040T.

## Main results

* `AlgebraicGeometry.Space.isAlgebraicSpace_finiteCoproduct`: the coproduct is an algebraic space.
* `AlgebraicGeometry.Space.isQuasiCompactSpace_finiteCoproduct`: it is quasi-compact.

## References

* [Stacks Project, Tag 040T](https://stacks.math.columbia.edu/tag/040T)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry

namespace Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A coproduct of finitely many algebraic spaces over `S` is an algebraic space over `S`. This is
part of Stacks 040T. -/
@[stacks 040T "algebraicity"]
theorem isAlgebraicSpace_finiteCoproduct {I : Type v} [Finite I]
    (F : I → (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hF : ∀ i, IsAlgebraicSpace B S hS (F i))
    (G : Sheaf (BigFppfOver.topology B S hS) (Type u))
    (ι : ∀ i, (⟨F i, (hF i).isSheaf⟩ :
      Sheaf (BigFppfOver.topology B S hS) (Type u)) ⟶ G)
    (hG : IsColimit (Cofan.mk G ι)) : IsAlgebraicSpace B S hS G.obj := by
  classical
  choose U f hUf using fun i ↦ (hF i).exists_atlas
  exact isAlgebraicSpace_coproduct B S hS F hF G ι hG U f (fun i ↦ (hUf i).1)
    (fun i ↦ (hUf i).2) (∐ U) (fun i ↦ Sigma.ι U i) (coproductIsCoproduct U)

/-- The case of `isQuasiCompactSpace_finiteCoproduct` in which the index type is in the universe of
the schemes. -/
private theorem isQuasiCompactSpace_finiteCoproduct_of_small {I : Type u} [Finite I]
    (F : I → (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hF : ∀ i, IsAlgebraicSpace B S hS (F i))
    (hqc : ∀ i, IsQuasiCompactSpace B S hS (F i))
    (G : Sheaf (BigFppfOver.topology B S hS) (Type u))
    (ι : ∀ i, (⟨F i, (hF i).isSheaf⟩ :
      Sheaf (BigFppfOver.topology B S hS) (Type u)) ⟶ G)
    (hG : IsColimit (Cofan.mk G ι)) : IsQuasiCompactSpace B S hS G.obj := by
  have hAlg := isAlgebraicSpace_finiteCoproduct B S hS F hF G ι hG
  have hopen (j) : IsOpenSubspace B S hS (Subfunctor.range (ι j).hom) :=
    isOpenSubspace_range_cofan_inj ι hG j (hF j)
  have hcover : IsZariskiCover B S hS I fun j ↦ Subfunctor.range (ι j).hom :=
    ⟨hopen, Sheaf.isLocallySurjective_sigmaDesc_of_range_le _ ι hG
      (fun j ↦ (Subfunctor.range (ι j).hom).ι) fun j ↦ by rw [Subfunctor.range_ι]⟩
  have hcompact (j) : IsCompact (Set.range (pointsMap B S hS
      (Subfunctor.range (ι j).hom).toFunctor (Subfunctor.range (ι j).hom).ι)) := by
    have : Mono (ι j).hom := Sheaf.mono_hom_cofan_inj ι hG j
    have : CompactSpace (points B S hS (F j)) :=
      (isQuasiCompactSpace_iff_compactSpace_points B S hS (F j) (hF j)).mp (hqc j)
    rw [range_pointsMap_ι_range B S hS (ι j).hom]
    exact isCompact_range (continuous_pointsMap B S hS (ι j).hom)
  refine (isQuasiCompactSpace_iff_compactSpace_points B S hS G.obj hAlg).mpr ⟨?_⟩
  rw [← (isZariskiCover_iff_iUnion_points B S hS G.obj hAlg _ _ hopen).mp hcover]
  exact isCompact_iUnion hcompact

/-- A coproduct of finitely many quasi-compact algebraic spaces over `S` is quasi-compact. This is
part of Stacks 040T. -/
@[stacks 040T "quasi-compactness"]
theorem isQuasiCompactSpace_finiteCoproduct {I : Type v} [Finite I]
    (F : I → (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hF : ∀ i, IsAlgebraicSpace B S hS (F i))
    (hqc : ∀ i, IsQuasiCompactSpace B S hS (F i))
    (G : Sheaf (BigFppfOver.topology B S hS) (Type u))
    (ι : ∀ i, (⟨F i, (hF i).isSheaf⟩ :
      Sheaf (BigFppfOver.topology B S hS) (Type u)) ⟶ G)
    (hG : IsColimit (Cofan.mk G ι)) : IsQuasiCompactSpace B S hS G.obj := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin I
  let e' : ULift.{u} (Fin n) ≃ I := Equiv.ulift.trans e.symm
  exact isQuasiCompactSpace_finiteCoproduct_of_small B S hS (fun j ↦ F (e' j)) (fun j ↦ hF (e' j))
    (fun j ↦ hqc (e' j)) G (fun j ↦ ι (e' j)) (Cofan.isColimitEquivOfEquiv e' (Cofan.mk G ι) hG)

end Space

end AlgebraicGeometry
