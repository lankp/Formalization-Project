/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ZariskiCoverGlue.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.GroupSpaces.TorsorsWithEquivariantMap

/-!
# Glueing morphisms along a Zariski covering

A morphism from an algebraic space to a sheaf is given by compatible morphisms on the
members of a Zariski covering.

## Main results

* `Space.familyImage_sieveOfSection_mem_of_isLocallySurjective`: if `∐ i, P i ⟶ P` is locally
  surjective, then the images of the `P i` cover every section of `P`.
* `Space.glueHom_of_isZariskiCover`

## References

* [Stacks Project, Tag 02YY](https://stacks.math.columbia.edu/tag/02YY)
* [Stacks Project, Tag 089J](https://stacks.math.columbia.edu/tag/089J)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

section Bridge

universe v₁ u₁

variable {C : Type u₁} [Category.{v₁} C] {I : Type v₁} {P : Cᵒᵖ ⥤ Type v₁}
  {Pi : I → Cᵒᵖ ⥤ Type v₁}

/-- If `∐ i, P i ⟶ P` is locally surjective, then the images of the `P i` cover every section of
`P`. -/
theorem familyImage_sieveOfSection_mem_of_isLocallySurjective (J : GrothendieckTopology C)
    (p : ∀ i, Pi i ⟶ P) [HasCoproduct Pi]
    (h : Presheaf.IsLocallySurjective J (Sigma.desc p)) (Z : C)
    (x : P.obj (Opposite.op Z)) : (familyImage p).sieveOfSection x ∈ J Z := by
  refine J.superset_covering ?_ (Presheaf.imageSieve_mem J (Sigma.desc p) x)
  intro W g hg
  obtain ⟨tW, htW⟩ := hg
  have hc : IsColimit (((evaluation Cᵒᵖ (Type v₁)).obj (Opposite.op W)).mapCocone
      (colimit.cocone (Discrete.functor Pi))) :=
    isColimitOfPreserves _ (colimit.isColimit _)
  obtain ⟨⟨i⟩, y, hy⟩ := Types.jointly_surjective_of_isColimit hc tW
  have hy' : (Sigma.ι Pi i).app (Opposite.op W) y = tW := hy
  refine ⟨i, y, ?_⟩
  rw [← htW, ← hy', ← types_comp_apply ((Sigma.ι Pi i).app (Opposite.op W))
    ((Sigma.desc p).app (Opposite.op W)), ← NatTrans.comp_app, Sigma.ι_comp_desc]

end Bridge

section ZariskiCover

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The members of a Zariski covering cover every section. -/
theorem familyImage_sieveOfSection_mem_of_isZariskiCover
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {I : Type u} (U : I → Subfunctor F)
    (hU : IsZariskiCover B S hS I U) (Z : BigFppfOver B S hS)
    (x : F.obj (Opposite.op Z)) :
    (familyImage fun i ↦ (U i).ι).sieveOfSection x ∈ BigFppfOver.topology B S hS Z :=
  familyImage_sieveOfSection_mem_of_isLocallySurjective _ _ hU.2 Z x

/-- Compatible morphisms on the members of a Zariski covering glue uniquely. -/
theorem glueHom_of_isZariskiCover {F Q : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {I : Type u}
    (U : I → Subfunctor F) (hU : IsZariskiCover B S hS I U)
    (hQ : Presheaf.IsSheaf (BigFppfOver.topology B S hS) Q)
    (φ : ∀ i, (U i).toFunctor ⟶ Q)
    (hφ : ∀ Z i j (x : (U i).toFunctor.obj Z) (y : (U j).toFunctor.obj Z),
      (U i).ι.app Z x = (U j).ι.app Z y → (φ i).app Z x = (φ j).app Z y) :
    ∃! ψ : F ⟶ Q, ∀ i, (U i).ι ≫ ψ = φ i :=
  glueHom _ _ (familyImage_sieveOfSection_mem_of_isZariskiCover B S hS U hU) hQ φ hφ

end ZariskiCover

end AlgebraicGeometry.Space
