/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/DescendingTypesOfMorphismsGeneralBase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.AffineFpqcFamilyEffective
public import SchemeTheory.Descent.FamilyEffectivityLargeIndex

/-!
# Descending types of morphisms

Let `P` be a property of morphisms of schemes which is stable under base change and under nonempty
finite disjoint unions.  If descent data with component in `P` are effective for surjective flat
morphisms of affine schemes, then descent data with components in `P` are effective for all fpqc
coverings.

## Main results

* `AlgebraicGeometry.DescentData.isFamilyEffective_fpqc_of_forall_affine`: the statement above.

## References

* [Stacks Project, Tag 01LH](https://stacks.math.columbia.edu/tag/01LH)
* [Stacks Project, Tag 02W0](https://stacks.math.columbia.edu/tag/02W0)
* [Stacks Project, Tag 02W3](https://stacks.math.columbia.edu/tag/02W3)
-/

@[expose] public section

noncomputable section

universe u v

namespace AlgebraicGeometry

open CategoryTheory CategoryTheory.Limits MorphismOfSchemeFamilies

namespace DescentData

variable {P : MorphismProperty Scheme.{u}}

/-- Let `P` be a property of morphisms of schemes which is stable under base change and under
nonempty finite disjoint unions. If descent data with component in `P` are effective for surjective
flat morphisms of affine schemes, then descent data with components in `P` are effective for all
fpqc coverings. -/
@[stacks 02W3 "for τ = fpqc"]
theorem isFamilyEffective_fpqc_of_forall_affine [P.IsStableUnderBaseChange]
    (hcoprod : ∀ {J : Type u} [Finite J] [Nonempty J] {Y Z : J → Scheme.{u}}
      (g : ∀ j, Y j ⟶ Z j), (∀ j, P (g j)) → P (Limits.Sigma.map g))
    (haffine : ∀ {A T : Scheme.{u}} [IsAffine A] [IsAffine T] (a : A ⟶ T),
      Surjective a → Flat a → ∀ E : DescentDatum a, P (E.obj ()).hom → E.IsEffective)
    {I : Type v} {S : Scheme.{u}} {X : I → Scheme.{u}} (f : ∀ i, X i ⟶ S)
    (hf : Presieve.ofArrows X f ∈ Scheme.fpqcPrecoverage S)
    (D : DescentData f) (hP : ∀ i, P (D.obj i).hom) :
    D.IsFamilyEffective := by
  refine isFamilyEffective_of_forall_reindex f hf D fun J m hm ↦ ?_
  let 𝒰 : PreZeroHypercover.{u} S := ⟨J, fun j ↦ X (m j), fun j ↦ f (m j)⟩
  refine (nonempty_chart_of_restrictBase_isFamilyEffective (𝒰 := 𝒰) hm (D.reindex m)
    fun U ↦ ?_).elim fun C ↦ C.isFamilyEffective
  have : IsAffine U.1.toScheme := U.2
  exact isFamilyEffective_affineBase_fpqc_of_affineSingleton hcoprod haffine
    (PreZeroHypercover.restrictBase 𝒰 U.1)
    (PreZeroHypercover.mem_fpqcPrecoverage_restrictBase 𝒰 U.1 hm) _
    fun j ↦ restrictBase_prop_obj 𝒰 U.1 (D.reindex m) j (hP (m j))

end DescentData

end AlgebraicGeometry

end

end
