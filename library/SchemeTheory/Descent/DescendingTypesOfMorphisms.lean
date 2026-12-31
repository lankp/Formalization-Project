/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/DescendingTypesOfMorphisms.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import SchemeTheory.Descent.EffectivityAlongCoproduct
public import SchemeTheory.Descent.EffectivityAlongFpqcCovering
public import SchemeTheory.Descent.FamilyEffectivityComparison

/-!
# Descending types of morphisms over an affine base

Let `P` be a property of morphisms of schemes which is stable under base change and under nonempty
finite disjoint unions.  If descent data with component in `P` are effective for surjective flat
morphisms of affine schemes, then descent data with components in `P` are effective for all fpqc
coverings of affine schemes.

## Main results

* `AlgebraicGeometry.DescentData.isFamilyEffective_of_finiteAffine`: finite coverings by affine
  schemes.
* `AlgebraicGeometry.DescentData.isFamilyEffective_affineBase_fpqc_of_affineSingleton`: fpqc
  coverings of an affine scheme.

## References

* [Stacks Project, Tag 022E](https://stacks.math.columbia.edu/tag/022E)
* [Stacks Project, Tag 023X](https://stacks.math.columbia.edu/tag/023X)
* [Stacks Project, Tag 02W3](https://stacks.math.columbia.edu/tag/02W3)
* [Stacks Project, Tag 03XA](https://stacks.math.columbia.edu/tag/03XA)
-/

@[expose] public section

noncomputable section

universe u v

namespace AlgebraicGeometry

open CategoryTheory CategoryTheory.Limits

namespace DescentData

/-- A descent datum for an empty family is effective. -/
theorem isFamilyEffective_of_isEmpty {ι : Type v} [IsEmpty ι] {S : Scheme.{u}}
    {X : ι → Scheme.{u}} {f : ∀ i, X i ⟶ S} (D : DescentData f) : D.IsFamilyEffective :=
  ⟨Over.mk (𝟙 S), ⟨{ hom := { hom := fun i ↦ isEmptyElim i, comm := fun i ↦ isEmptyElim i }
                     inv := { hom := fun i ↦ isEmptyElim i, comm := fun i ↦ isEmptyElim i }
                     hom_inv_id := DescentData.hom_ext fun i ↦ isEmptyElim i
                     inv_hom_id := DescentData.hom_ext fun i ↦ isEmptyElim i }⟩⟩

/-- Let `P` be stable under base change and nonempty finite disjoint unions. If descent data with
component in `P` are effective for surjective morphisms of affine schemes with the property `Q`,
then a descent datum with components in `P` is effective for a finite family of affine schemes
over an affine scheme such that the morphism from the disjoint union is surjective and has `Q`. -/
theorem isFamilyEffective_of_finiteAffine
    {P Q : MorphismProperty Scheme.{u}} [P.IsStableUnderBaseChange]
    (hcoprod : ∀ {J : Type u} [Finite J] [Nonempty J] {Y Z : J → Scheme.{u}}
      (g : ∀ j, Y j ⟶ Z j), (∀ j, P (g j)) → P (Limits.Sigma.map g))
    (haffine : ∀ {A T : Scheme.{u}} [IsAffine A] [IsAffine T] (a : A ⟶ T),
      Surjective a → Q a → ∀ E : DescentDatum a, P (E.obj ()).hom → E.IsEffective)
    {S : Scheme.{u}} [IsAffine S] {𝒱 : PreZeroHypercover.{u} S} [Finite 𝒱.I₀]
    (haff : ∀ k, IsAffine (𝒱.X k)) (hsurj : Surjective (Sigma.desc 𝒱.f))
    (hQ : Q (Sigma.desc 𝒱.f)) (E : DescentData 𝒱.f) (hP : ∀ k, P (E.obj k).hom) :
    E.IsFamilyEffective := by
  rcases isEmpty_or_nonempty 𝒱.I₀ with _ | _
  · exact isFamilyEffective_of_isEmpty E
  have : ∀ k, IsAffine (𝒱.X k) := haff
  have : IsAffine (∐ 𝒱.X) := inferInstance
  refine isFamilyEffective_of_coproduct 𝒱.f (isFamilyEffective_of_isEffective
    (haffine (Sigma.desc 𝒱.f) hsurj hQ _ ?_))
  have : IsIso ((familyCoproductEquivalence 𝒱.f).objIso E).hom.left :=
    inferInstanceAs (IsIso ((Over.forget _).mapIso
      ((familyCoproductEquivalence 𝒱.f).objIso E)).hom)
  rw [← Over.w ((familyCoproductEquivalence 𝒱.f).objIso E).hom,
    P.cancel_left_of_respectsIso]
  exact hcoprod _ hP

/-- Let `P` be stable under base change and nonempty finite disjoint unions. If descent data with
component in `P` are effective for surjective flat morphisms of affine schemes, then descent data
with components in `P` are effective for fpqc coverings of an affine scheme. -/
@[stacks 02W3 "affine base"]
theorem isFamilyEffective_affineBase_fpqc_of_affineSingleton
    {P : MorphismProperty Scheme.{u}} [P.IsStableUnderBaseChange]
    (hcoprod : ∀ {J : Type u} [Finite J] [Nonempty J] {Y Z : J → Scheme.{u}}
      (g : ∀ j, Y j ⟶ Z j), (∀ j, P (g j)) → P (Limits.Sigma.map g))
    (haffine : ∀ {A T : Scheme.{u}} [IsAffine A] [IsAffine T] (a : A ⟶ T),
      Surjective a → Flat a → ∀ E : DescentDatum a, P (E.obj ()).hom → E.IsEffective)
    {S : Scheme.{u}} [IsAffine S] (𝒰 : PreZeroHypercover.{u} S)
    (h𝒰 : 𝒰.presieve₀ ∈ Scheme.fpqcPrecoverage S)
    (D : DescentData 𝒰.f) (hP : ∀ i, P (D.obj i).hom) :
    D.IsFamilyEffective :=
  isFamilyEffective_of_finiteAffineFlat h𝒰
    (fun _ hfin haff hflat hcov E hE ↦
      have := hfin
      have := hflat
      isFamilyEffective_of_finiteAffine hcoprod haffine haff
        (Surjective.sigmaDesc_of_union_range_eq_univ (Set.iUnion_eq_univ_iff.mpr
          ((Scheme.ofArrows_mem_precoverage_iff _).1 hcov.2).1))
        inferInstance E hE) D hP

end DescentData

end AlgebraicGeometry

end

end
