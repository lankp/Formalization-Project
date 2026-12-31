/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChowLemma/CoproductUniversallyClosed.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.CoproductQuasiCompactMorphism
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.CoproductZariskiCover

/-!
# Universally closed morphisms from finite coproducts of algebraic spaces

## Main results

* `AlgebraicGeometry.Space.universallyClosed_of_isColimit_cofan`: a morphism from a finite
  coproduct is universally closed if its restrictions to the summands are.

## References

* [Stacks Project, Tag 03HI](https://stacks.math.columbia.edu/tag/03HI)
* [Stacks Project, Tag 03ZM](https://stacks.math.columbia.edu/tag/03ZM)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Every point of a coproduct of algebraic spaces comes from a summand. -/
theorem exists_pointsMap_cofan_eq {I : Type u}
    {F : I → Sheaf (BigFppfOver.topology B S hS) (Type u)}
    {P : Sheaf (BigFppfOver.topology B S hS) (Type u)}
    (ι : ∀ i, F i ⟶ P) (hP : IsColimit (Cofan.mk P ι))
    (hF : ∀ i, IsAlgebraicSpace B S hS (F i).obj) (hPalg : IsAlgebraicSpace B S hS P.obj)
    (y : points B S hS P.obj) : ∃ i, ∃ x, pointsMap B S hS (F i).obj (ι i).hom x = y := by
  have hc := isZariskiCover_range_cofan_inj ι hP hF
  obtain ⟨i, z, rfl⟩ := Set.iUnion_eq_univ_iff.1
    ((isZariskiCover_iff_iUnion_points B S hS P.obj hPalg I _ hc.1).1 hc) y
  have : Mono (ι i).hom := Sheaf.mono_hom_cofan_inj ι hP i
  obtain ⟨x, rfl⟩ := pointsMap_surjective_of_isIso B S hS (Subfunctor.toRange (ι i).hom) z
  exact ⟨i, x, by rw [← Function.comp_apply (f := pointsMap _ _ _ _ _), ← pointsMap_comp,
    Subfunctor.toRange_ι]⟩

/-- A morphism from a finite coproduct of algebraic spaces is closed on points if its restrictions
to the summands are. -/
theorem isClosedMorphism_of_isColimit_cofan {I : Type u} [Finite I]
    {F : I → Sheaf (BigFppfOver.topology B S hS) (Type u)}
    {P : Sheaf (BigFppfOver.topology B S hS) (Type u)}
    (ι : ∀ i, F i ⟶ P) (hP : IsColimit (Cofan.mk P ι))
    (hF : ∀ i, IsAlgebraicSpace B S hS (F i).obj)
    {Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (m : P.obj ⟶ Z)
    (hm : ∀ i, IsClosedMorphism B S hS ((ι i).hom ≫ m)) :
    IsClosedMorphism B S hS m := by
  have hPalg : IsAlgebraicSpace B S hS P.obj :=
    isAlgebraicSpace_finiteCoproduct B S hS (fun i ↦ (F i).obj) hF P ι hP
  intro C hC
  have himg : pointsMap B S hS P.obj m '' C =
      ⋃ i, pointsMap B S hS (F i).obj ((ι i).hom ≫ m) ''
        (pointsMap B S hS (F i).obj (ι i).hom ⁻¹' C) := by
    have h (i) := pointsMap_comp B S hS (F i).obj (ι i).hom m
    simp only [h, Set.image_comp, Set.image_preimage_eq_inter_range, ← Set.image_iUnion,
      ← Set.inter_iUnion]
    have hu : ⋃ i, Set.range (pointsMap B S hS (F i).obj (ι i).hom) = Set.univ :=
      Set.iUnion_eq_univ_iff.2 (exists_pointsMap_cofan_eq B S hS ι hP hF hPalg)
    rw [hu, Set.inter_univ]
  rw [himg]
  exact isClosed_iUnion_of_finite fun i ↦
    hm i _ (hC.preimage (continuous_pointsMap B S hS (ι i).hom))

/-- A morphism from a finite coproduct of algebraic spaces to an algebraic space is universally
closed if its restrictions to the summands are. -/
theorem universallyClosed_of_isColimit_cofan {I : Type u} [Finite I]
    {F : I → Sheaf (BigFppfOver.topology B S hS) (Type u)}
    {P : Sheaf (BigFppfOver.topology B S hS) (Type u)}
    (ι : ∀ i, F i ⟶ P) (hP : IsColimit (Cofan.mk P ι))
    (hF : ∀ i, IsAlgebraicSpace B S hS (F i).obj)
    {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hY : IsAlgebraicSpace B S hS Y) (f : P.obj ⟶ Y)
    (hf : ∀ i, UniversallyClosed B S hS ((ι i).hom ≫ f)) :
    UniversallyClosed B S hS f := by
  have hPalg : IsAlgebraicSpace B S hS P.obj :=
    isAlgebraicSpace_finiteCoproduct B S hS (fun i ↦ (F i).obj) hF P ι hP
  intro Z hZ g
  have h := isAlgebraicSpace_pullback B S hS g f hZ hPalg hY
  have h' (i) := isAlgebraicSpace_pullback B S hS g ((ι i).hom ≫ f) hZ (hF i) hY
  refine isClosedMorphism_of_isColimit_cofan B S hS _
    (nonempty_isColimit_cofanPullbackInj B S hS ι hP g f h h').some h' _ fun i ↦ ?_
  have he : cofanPullbackInj B S hS ι g f i ≫ pullback.fst g f = pullback.fst _ _ := by
    simp [cofanPullbackInj]
  exact he ▸ hf i Z hZ g

/-- A separated morphism from a finite coproduct of algebraic spaces to an algebraic space is proper
if its restrictions to the summands are. -/
theorem isProper_of_isColimit_cofan_of_isSeparated {I : Type u} [Finite I]
    {F : I → Sheaf (BigFppfOver.topology B S hS) (Type u)}
    {P : Sheaf (BigFppfOver.topology B S hS) (Type u)}
    (ι : ∀ i, F i ⟶ P) (hP : IsColimit (Cofan.mk P ι))
    (hF : ∀ i, IsAlgebraicSpace B S hS (F i).obj)
    {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hY : IsAlgebraicSpace B S hS Y) (f : P.obj ⟶ Y)
    (hsep : IsSeparated B S hS f) (hf : ∀ i, IsProper B S hS ((ι i).hom ≫ f)) :
    IsProper B S hS f :=
  ⟨hsep,
    isFiniteType_of_isColimit_cofan B S hS ι hP hF hY f fun i ↦ (hf i).2.1,
    universallyClosed_of_isColimit_cofan B S hS ι hP hF hY f fun i ↦ (hf i).2.2⟩

end AlgebraicGeometry.Space

end
