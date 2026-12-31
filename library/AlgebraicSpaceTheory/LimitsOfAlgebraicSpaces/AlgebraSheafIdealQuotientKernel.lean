/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/AlgebraSheafIdealQuotientKernel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.AlgebraSheafIdealQuotient

/-!
# The kernel of the quotient of a sheaf of rings by a sheaf of ideals

Let `O` be a sheaf of commutative rings on a site and `I` a sheaf of ideals of `O`. The sections of
`O` that the quotient map `O ⟶ O/I` kills are those of `I`. The same holds for an algebra sheaf on
an algebraic space.

## Main results

* `DCAG.Sites.mem_of_toQuotientRingSheaf_app_eq_zero`: a section of `O` which the quotient map
  `O ⟶ O/I` maps to zero lies in `I`.

## References

* [Stacks Project, Tag 082A](https://stacks.math.columbia.edu/tag/082A)
* [Stacks Project, Tag 03DW](https://stacks.math.columbia.edu/tag/03DW)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe v₁ u₁ u

namespace DCAG.Sites

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
    [HasWeakSheafify J CommRingCat.{u}] [J.WEqualsLocallyBijective CommRingCat.{u}]
    {O : Sheaf J CommRingCat.{u}}

/-- A section of `O` which the quotient map `O ⟶ O/I` maps to zero lies in `I`. -/
theorem mem_of_toQuotientRingSheaf_app_eq_zero (I : IdealSubsheaf O) (X : Cᵒᵖ)
    (a : O.obj.obj X) (ha : ((toQuotientRingSheaf I).hom.app X).hom a = 0) :
    a ∈ I.obj X := by
  have hz : ((toSheafify J (quotientPresheaf I)).app X).hom
        ((toQuotientPresheaf I).app X a) =
      ((toSheafify J (quotientPresheaf I)).app X).hom 0 := by
    rw [map_zero]
    exact ha
  have hsieve := Presheaf.equalizerSieve_mem J (toSheafify J (quotientPresheaf I))
    ((toQuotientPresheaf I).app X a) 0 hz
  refine I.isSheaf a (J.superset_covering ?_ hsieve)
  intro Y g hg
  have hg' : (quotientPresheaf I).map g.op ((toQuotientPresheaf I).app X a) =
      (quotientPresheaf I).map g.op 0 := hg
  have hmem : O.obj.map g.op a ∈ sectionIdeal I (op Y) := by
    refine Ideal.Quotient.eq_zero_iff_mem.1 ?_
    refine Eq.trans ?_ (map_zero ((quotientPresheaf I).map g.op).hom)
    exact hg'
  exact hmem

/-- The quotient map `O ⟶ O/I` kills exactly the sections of `I`. -/
theorem toQuotientRingSheaf_app_eq_zero_iff (I : IdealSubsheaf O) (X : Cᵒᵖ)
    (a : O.obj.obj X) :
    ((toQuotientRingSheaf I).hom.app X).hom a = 0 ↔ a ∈ I.obj X := by
  refine ⟨mem_of_toQuotientRingSheaf_app_eq_zero I X a, fun ha ↦ ?_⟩
  have h0 : ((toQuotientPresheaf I).app X).hom a = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 ha
  change ((toSheafify J (quotientPresheaf I)).app X).hom
    (((toQuotientPresheaf I).app X).hom a) = 0
  rw [h0, map_zero]

end DCAG.Sites

namespace AlgebraicGeometry.Space.AlgebraSheaf

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hF : IsAlgebraicSpace B S hS F}

/-- The quotient morphism `A ⟶ A/I` maps a section of `A` to zero if and only if it lies in `I`. -/
theorem toIdealQuotient_app_eq_zero_iff (A : AlgebraSheaf.{u, u} B S hS F hF) (I : A.IdealSheaf)
    (U : (SmallEtale B S hS F)ᵒᵖ) (a : A.right.obj.obj U) :
    ((A.toIdealQuotient I).right.hom.app U).hom a = 0 ↔ a ∈ I.obj U :=
  DCAG.Sites.toQuotientRingSheaf_app_eq_zero_iff.{u, u + 1, u} I U a

end AlgebraicGeometry.Space.AlgebraSheaf

end
