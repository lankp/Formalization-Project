/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/SheafComposeColimits.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.Sites.LocallyBijective

/-!
# Colimits and composition of a sheaf with a functor

If a functor `F : A ⥤ B` preserves colimits and sheafification, then composition with `F`
preserves colimits of sheaves. The universe lift of abelian groups preserves sheafification.

## Main results

* `CategoryTheory.preservesColimitsOfShape_sheafCompose`: composition with `F` preserves colimits
  of sheaves.
* `DCAG.Sheaves.UniverseLift.isLocallyInjective_uliftFunctor` and
  `DCAG.Sheaves.UniverseLift.isLocallySurjective_uliftFunctor`: the universe lift preserves
  locally injective and locally surjective morphisms of abelian presheaves.
* `AddCommGrpCat.preservesSheafification_uliftFunctor`: the universe lift preserves sheafification.

## References

* [Stacks Project, Tag 00W1](https://stacks.math.columbia.edu/tag/00W1)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w w' u v m t

namespace CategoryTheory

section SheafCompose

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  {A B : Type*} [Category* A] [Category* B] (F : A ⥤ B)
  [HasWeakSheafify J A] [HasWeakSheafify J B] [J.HasSheafCompose F]
  [J.PreservesSheafification F]

/-- Composition of sheaves with a functor that preserves colimits of shape `K` and sheafification
preserves colimits of shape `K`. -/
theorem preservesColimitsOfShape_sheafCompose (K : Type w) [Category.{w'} K]
    [HasColimitsOfShape K (Cᵒᵖ ⥤ A)]
    [PreservesColimitsOfShape K ((Functor.whiskeringRight Cᵒᵖ A B).obj F)] :
    PreservesColimitsOfShape K (sheafCompose J F) := by
  have hstep : PreservesColimitsOfShape K (presheafToSheaf J A ⋙ sheafCompose J F) :=
    preservesColimitsOfShape_of_natIso
      (sheafComposeNatIso J F (sheafificationAdjunction J A) (sheafificationAdjunction J B))
  refine ⟨fun {D} ↦ ⟨fun {c} hc ↦ ?_⟩⟩
  let D' := D ⋙ sheafToPresheaf J A
  let e : D' ⋙ presheafToSheaf J A ≅ D :=
    Functor.isoWhiskerLeft D (asIso (sheafificationAdjunction J A).counit)
  let c₂ : Cocone D :=
    (Cocone.precompose e.inv).obj ((presheafToSheaf J A).mapCocone (colimit.cocone D'))
  have hc₂ : IsColimit c₂ :=
    (IsColimit.precomposeInvEquiv e _).symm
      (isColimitOfPreserves (presheafToSheaf J A) (colimit.isColimit D'))
  have hGc₂ : IsColimit ((sheafCompose J F).mapCocone c₂) := by
    refine ((IsColimit.precomposeInvEquiv
      (Functor.isoWhiskerRight e (sheafCompose J F)) _).symm
      (isColimitOfPreserves (presheafToSheaf J A ⋙ sheafCompose J F)
        (colimit.isColimit D'))).ofIsoColimit ?_
    refine Cocone.ext (Iso.refl _) fun j ↦ ?_
    simp [c₂]
  exact ⟨hGc₂.ofIsoColimit ((Cocone.functoriality D (sheafCompose J F)).mapIso
    (hc₂.uniqueUpToIso hc))⟩

end SheafCompose

end CategoryTheory

namespace DCAG.Sheaves.UniverseLift

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- The universe lift of abelian groups preserves locally injective morphisms of abelian presheaves.
-/
theorem isLocallyInjective_uliftFunctor {P Q : Cᵒᵖ ⥤ AddCommGrpCat.{m}} (f : P ⟶ Q)
    [Presheaf.IsLocallyInjective J f] :
    Presheaf.IsLocallyInjective J (Functor.whiskerRight f AddCommGrpCat.uliftFunctor.{t, m}) where
  equalizerSieve_mem x y h := by
    have he : Presheaf.equalizerSieve (F := P ⋙ AddCommGrpCat.uliftFunctor.{t, m}) x y =
        Presheaf.equalizerSieve x.down y.down := by
      ext V i
      simp only [Presheaf.equalizerSieve_apply]
      exact ⟨fun h ↦ congrArg ULift.down h, fun h ↦ ULift.ext h⟩
    rw [he]
    exact Presheaf.equalizerSieve_mem J f x.down y.down (congrArg ULift.down h)

/-- The universe lift of abelian groups preserves locally surjective morphisms of abelian
presheaves. -/
theorem isLocallySurjective_uliftFunctor {P Q : Cᵒᵖ ⥤ AddCommGrpCat.{m}} (f : P ⟶ Q)
    [Presheaf.IsLocallySurjective J f] :
    Presheaf.IsLocallySurjective J (Functor.whiskerRight f AddCommGrpCat.uliftFunctor.{t, m}) where
  imageSieve_mem {X} s := by
    have he : Presheaf.imageSieve (Functor.whiskerRight f AddCommGrpCat.uliftFunctor.{t, m}) s =
        Presheaf.imageSieve f s.down := by
      ext V i
      simp only [Presheaf.imageSieve_apply]
      exact ⟨fun ⟨x, hx⟩ ↦ ⟨x.down, congrArg ULift.down hx⟩,
        fun ⟨x, hx⟩ ↦ ⟨ULift.up x, ULift.ext hx⟩⟩
    rw [he]
    exact Presheaf.imageSieve_mem J f (U := Opposite.op X) s.down

end DCAG.Sheaves.UniverseLift

namespace AddCommGrpCat

open DCAG.Sheaves.UniverseLift

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [J.WEqualsLocallyBijective AddCommGrpCat.{m}] [J.WEqualsLocallyBijective AddCommGrpCat.{max t m}]

/-- The universe lift of abelian groups preserves sheafification. -/
instance preservesSheafification_uliftFunctor :
    J.PreservesSheafification AddCommGrpCat.uliftFunctor.{t, m} where
  le P Q f hf := by
    obtain ⟨_, _⟩ := (J.W_iff_isLocallyBijective f).1 hf
    exact (J.W_iff_isLocallyBijective (Functor.whiskerRight f AddCommGrpCat.uliftFunctor.{t, m})).2
      ⟨isLocallyInjective_uliftFunctor f, isLocallySurjective_uliftFunctor f⟩

end AddCommGrpCat
