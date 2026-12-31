/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/InfinitaryExtensive.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Categories.Limits.VanKampenCoproducts

/-!
# Coproducts of sheaves of types are stable under pullback

A coproduct of types, of presheaves of types or of sheaves of types is a van Kampen colimit, for
every `w`-small index type, where `w` is the universe of the values. Hence it is stable under
pullback.

## Main results

* `CategoryTheory.Limits.Types.isVanKampenColimit_of_isColimit_discrete`: coproducts of types.
* `CategoryTheory.isVanKampenColimit_of_isColimit_discrete_presheaf`: coproducts of presheaves of
  types.
* `CategoryTheory.Sheaf.isVanKampenColimit_of_isColimit_discrete`: coproducts of sheaves of types.
* `CategoryTheory.Sheaf.nonempty_isColimit_cofanMk_of_isPullback`: if `G` is the coproduct of the
  `Fᵢ`, then a sheaf over `G` is the coproduct of its fibre products with the `Fᵢ`.

## References

* [Stacks Project, Tag 02WQ](https://stacks.math.columbia.edu/tag/02WQ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w v' v u

namespace CategoryTheory.Limits.Types

/-- A coproduct of types is a van Kampen colimit. -/
theorem isVanKampenColimit_of_isColimit_discrete {I : Type v'} [Small.{w} I]
    {F : Discrete I ⥤ Type w} {c : Cocone F} (hc : IsColimit c) : IsVanKampenColimit c := by
  refine (IsVanKampenColimit.whiskerEquivalence_iff
    (Discrete.equivalence (equivShrink.{w} I)).symm).mp ?_
  exact _root_.CategoryTheory.isVanKampenColimit_of_isColimit_discreteTypes
    ((IsColimit.whiskerEquivalenceEquiv (Discrete.equivalence (equivShrink.{w} I)).symm) hc)

end CategoryTheory.Limits.Types

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- A coproduct of presheaves of types is a van Kampen colimit. -/
theorem isVanKampenColimit_of_isColimit_discrete_presheaf {I : Type v'} [Small.{w} I]
    (F : Discrete I ⥤ C ⥤ Type w) (c : Cocone F) (hc : IsColimit c) : IsVanKampenColimit c :=
  isVanKampenColimit_of_evaluation F c fun x ↦
    Types.isVanKampenColimit_of_isColimit_discrete
      (isColimitOfPreserves ((evaluation C (Type w)).obj x) hc)

/-- A coproduct of sheaves of types is a van Kampen colimit. In particular it is stable under
pullback. -/
theorem Sheaf.isVanKampenColimit_of_isColimit_discrete (J : GrothendieckTopology C)
    [HasSheafify J (Type w)] {I : Type v'} [Small.{w} I] {F : Discrete I ⥤ Sheaf J (Type w)}
    {c : Cocone F} (hc : IsColimit c) : IsVanKampenColimit c := by
  let adj := sheafificationAdjunction J (Type w)
  have : PreservesColimitsOfSize.{w, w} (presheafToSheaf J (Type w)) :=
    adj.leftAdjoint_preservesColimits
  refine (IsVanKampenColimit.precompose_isIso_iff
    (Functor.isoWhiskerLeft F (asIso adj.counit) ≪≫ F.rightUnitor).hom).mp ?_
  refine ((isVanKampenColimit_of_isColimit_discrete_presheaf _ _
    (colimit.isColimit (F ⋙ sheafToPresheaf J (Type w)))).map_reflective adj).of_iso
    (IsColimit.uniqueUpToIso ?_ ?_)
  · exact isColimitOfPreserves (presheafToSheaf J (Type w)) (colimit.isColimit _)
  · exact (IsColimit.precomposeHomEquiv _ _).symm hc

/-- If the sheaf of types `G` is the coproduct of the `Fᵢ`, if `t : A ⟶ G` is a morphism, and if
`Aᵢ` is the fibre product of `A` and `Fᵢ` over `G`, then `A` is the coproduct of the `Aᵢ`. -/
theorem Sheaf.nonempty_isColimit_cofanMk_of_isPullback (J : GrothendieckTopology C)
    [HasSheafify J (Type w)] {I : Type v'} [Small.{w} I] {Fᵢ : I → Sheaf J (Type w)}
    {G : Sheaf J (Type w)} (ι : ∀ i, Fᵢ i ⟶ G) (hcoprod : IsColimit (Cofan.mk G ι))
    {A : Sheaf J (Type w)} (t : A ⟶ G) {Aᵢ : I → Sheaf J (Type w)} (p : ∀ i, Aᵢ i ⟶ A)
    (q : ∀ i, Aᵢ i ⟶ Fᵢ i) (hpb : ∀ i, IsPullback (p i) (q i) t (ι i)) :
    Nonempty (IsColimit (Cofan.mk A p)) :=
  (Sheaf.isVanKampenColimit_of_isColimit_discrete J hcoprod).isUniversal (Cofan.mk A p)
    (Discrete.natTrans fun i ↦ q i.as) t
    (NatTrans.ext (funext fun ⟨i⟩ ↦ (hpb i).w.symm))
    (NatTrans.Equifibered.of_discrete _) fun j ↦ hpb j.as

end CategoryTheory
