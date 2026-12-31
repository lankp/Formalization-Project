/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/IndQuasiAffineFpqcSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; statements and proofs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Topologies.Fpqc.DescentDataBridge
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Topologies.Fpqc.SeparatedAtlas
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Topologies.Fpqc.SheafConditionDisjointUnion
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Topologies.Fpqc.SheafConditionMiddle
public import SchemeTheory.MoreOnGroupoidSchemes.Descent.IndQuasiAffineFpqcEffective
public import SchemeTheory.MoreOnMorphisms.IndQuasiAffineSeparated
public import SchemeTheory.MorphismsOfSchemes.Descent.Germs.EtaleQuasiFinite
import Preliminaries.Tags.StacksAttribute

/-!
# Algebraic spaces are sheaves for the fpqc topology

## Main results

* `AlgebraicGeometry.IsAlgebraicSpace.isSheafFor_singleton_of_isAffine`: an algebraic space
  satisfies the sheaf condition for a surjective flat morphism of affine schemes.
* `AlgebraicGeometry.IsAlgebraicSpace.isSheaf_fpqc`: an algebraic space is a sheaf for the fpqc
  topology.

## References

* [Stacks Project, Tag 0APL](https://stacks.math.columbia.edu/tag/0APL)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.IsAlgebraicSpace

variable {B : BigFppfSite.{u}} {S : Scheme.{u}}
variable {hS : B.Contains S} {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- An algebraic space over $S$ satisfies the sheaf condition for a surjective flat morphism of
affine schemes of the big fppf site of $S$. -/
theorem isSheafFor_singleton_of_isAffine (hF : IsAlgebraicSpace B S hS F)
    {T T' : BigFppfOver B S hS} (f : T' ⟶ T) [IsAffine ((BigFppfOver.toScheme B S hS).obj T)]
    [IsAffine ((BigFppfOver.toScheme B S hS).obj T')]
    [Surjective ((BigFppfOver.toScheme B S hS).map f)]
    [Flat ((BigFppfOver.toScheme B S hS).map f)] :
    Presieve.IsSheafFor F (Presieve.singleton f) := by
  obtain ⟨U, u, hUsep, hus, hue⟩ := hF.exists_isSeparated_etale_surjective_atlas
  have hR : Presieve.singleton f ∈
      Scheme.fpqcPrecoverage.comap (BigFppfOver.toScheme B S hS) T := by
    rw [Precoverage.mem_comap_iff, ← Presieve.ofArrows_pUnit.{0}, Presieve.map_ofArrows,
      Presieve.ofArrows_pUnit]
    exact Scheme.Hom.singleton_mem_fpqcPrecoverage _
  refine hF.isSheafFor_fpqc_of_exists_compatible_section hR fun x hx ↦ ?_
  let c : yoneda.obj T' ⟶ F := yonedaEquiv.symm (x f (Presieve.singleton_self f))
  have hc : yonedaEquiv c = x f (Presieve.singleton_self f) := Equiv.apply_symm_apply _ _
  have sq := hue.rep.isPullback' c
  have hps := hus.property c _ _ sq
  have hpe := Space.etale_of_isPullback_yoneda hue sq
  have := Space.isSeparated_of_isPullback_yoneda hUsep sq
  obtain ⟨_, _⟩ := locallyQuasiFinite_of_etale
    ((BigFppfOver.toScheme B S hS).map (hue.rep.snd c))
  have := isIndQuasiAffineHom_of_isSeparated_of_locallyQuasiFinite
    ((BigFppfOver.toScheme B S hS).map (hue.rep.snd c))
  have hcc : yoneda.map (pullback.fst f f) ≫ c = yoneda.map (pullback.snd f f) ≫ c := by
    refine yonedaEquiv.injective ?_
    rw [← yonedaEquiv_naturality, ← yonedaEquiv_naturality, hc]
    exact hx _ _ _ _ pullback.condition
  obtain ⟨W, w, k, hk, hinv⟩ := BigFppfOver.exists_isPullback_of_isIndQuasiAffineHom sq hcc
  obtain ⟨hw, a, ha⟩ := exists_compatible_section_of_isPullback inferInstance inferInstance
    inferInstance sq hps hpe hk hinv
  refine ⟨W, w, hw, a, fun Y Z y g hg v h ↦ ?_⟩
  cases hg
  exact (ha y v h).trans (congrArg _ hc)

/-- An algebraic space is a sheaf for the fpqc topology. -/
@[stacks 0APL]
theorem isSheaf_fpqc (hF : IsAlgebraicSpace B S hS F) :
    Presheaf.IsSheaf
      ((Scheme.fpqcPrecoverage.comap (BigFppfOver.toScheme B S hS)).toGrothendieck) F :=
  hF.isSheaf_fpqc_of_isSheafFor_singleton_affine
    fun _ _ f _ _ _ _ _ ↦ hF.isSheafFor_singleton_of_isAffine f

end AlgebraicGeometry.IsAlgebraicSpace

end
