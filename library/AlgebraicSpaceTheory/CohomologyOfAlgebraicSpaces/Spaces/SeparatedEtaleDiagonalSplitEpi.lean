/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SeparatedEtaleDiagonalSplitEpi.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SeparatedEtaleDiagonalSplitUnit

/-!
# The counit of a separated étale morphism splits

Let `f : X ⟶ Y` be a separated étale morphism of algebraic spaces. The morphism `f^*f_*ℱ ⟶ ℱ` is a
split epimorphism for every `𝒪_X`-module `ℱ`. The splitting is extension by zero across the diagonal
`Δ` of `f`.

## References

* [Stacks Project, Tag 0HAP](https://stacks.math.columbia.edu/tag/0HAP)
-/

@[expose] public section

open CategoryTheory Opposite

universe u

attribute [local instance] AlgebraicGeometry.Space.isContinuous_smallBaseChange

namespace DCAG.Adjunction

/-- If `s ≫ t` is the identity after conjugation by an isomorphism, then it is the identity. -/
theorem eq_id_of_comp_iso {C : Type*} [CategoryTheory.Category C] {P Q N : C} (Θ : P ≅ Q)
    (s : P ⟶ N) (t : N ⟶ P) (h : Θ.inv ≫ s ≫ t ≫ Θ.hom = 𝟙 Q) : s ≫ t = 𝟙 P := by
  have h' : (s ≫ t) ≫ Θ.hom = Θ.hom :=
    (Category.assoc s t Θ.hom).trans ((Θ.inv_comp_eq.mp h).trans (Category.comp_id _))
  calc s ≫ t = ((s ≫ t) ≫ Θ.hom) ≫ Θ.inv := by
        rw [Category.assoc, Θ.hom_inv_id, Category.comp_id]
    _ = 𝟙 P := by rw [h', Θ.hom_inv_id]

end DCAG.Adjunction

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The functor of charts `V ↦ V ×_{X ×_Y X} X` -/

section Continuity

variable {X Y : AlgebraicSpaces B S hS}

/-- For an étale representable `g : X ⟶ Y`, the functor `V ↦ V ×_Y X` from the small étale site of
`Y` to itself is continuous. -/
theorem isContinuous_smallBaseChange_comp_smallEtalePostcomp (g : X ⟶ Y)
    (hg : IsEtale B S hS g.hom) (hrep : yoneda.relativelyRepresentable g.hom) :
    (smallBaseChange B S hS g hrep ⋙ smallEtalePostcomp B S hS g hg).IsContinuous
      (SmallEtale.topology B S hS Y.1) (SmallEtale.topology B S hS Y.1) :=
  Functor.isContinuous_comp _ _ _ (SmallEtale.topology B S hS X.1) _

end Continuity

attribute [local instance] isContinuous_smallBaseChange_comp_smallEtalePostcomp

variable {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (het : IsEtale B S hS f.hom)
  (hsep : IsSeparated B S hS f.hom)
  (M : Modules.{u, u} B S hS (selfFibreSquare B S hS f).1 (selfFibreSquare B S hS f).2)

/-- The restriction of functions along `V ×_{X ×_Y X} X ⟶ V`, for the étale charts `V` of `X ×_Y X`.
-/
noncomputable def diagonalChartSharp :
    smallEtaleRingSheaf B S hS (selfFibreSquare B S hS f).1 (selfFibreSquare B S hS f).2 ⟶
      ((smallBaseChange B S hS (selfFibreDiagonal B S hS f)
              (relativelyRepresentable_selfFibreDiagonal B S hS f hsep) ⋙
            smallEtalePostcomp B S hS (selfFibreDiagonal B S hS f)
              (isEtale_selfFibreDiagonal B S hS f het)).sheafPushforwardContinuous RingCat.{u}
          (SmallEtale.topology B S hS (selfFibreSquare B S hS f).1)
          (SmallEtale.topology B S hS (selfFibreSquare B S hS f).1)).obj
        (smallEtaleRingSheaf B S hS (selfFibreSquare B S hS f).1
          (selfFibreSquare B S hS f).2) where
  hom := Functor.whiskerRight (NatTrans.op (smallEtalePostcompBaseChangeAdjunction B S hS
      (selfFibreDiagonal B S hS f) (isEtale_selfFibreDiagonal B S hS f het)
      (relativelyRepresentable_selfFibreDiagonal B S hS f hsep)).counit)
    (smallEtaleRingSheaf B S hS (selfFibreSquare B S hS f).1
      (selfFibreSquare B S hS f).2).obj

/-- The morphism of sheaves of rings `diagonalChartSharp` is the composite of those of the base
change of charts and of the restriction to `X`. -/
theorem smallBaseChangeSharp_comp_etaleRestrictionRingMap :
    smallBaseChangeSharp B S hS (selfFibreDiagonal B S hS f)
          (relativelyRepresentable_selfFibreDiagonal B S hS f hsep) ≫
        ((smallBaseChange B S hS (selfFibreDiagonal B S hS f)
            (relativelyRepresentable_selfFibreDiagonal B S hS f hsep)).sheafPushforwardContinuous
          RingCat.{u} (SmallEtale.topology B S hS (selfFibreSquare B S hS f).1)
            (SmallEtale.topology B S hS X.1)).map
          (etaleRestrictionSharp B S hS (selfFibreDiagonal B S hS f)
            (isEtale_selfFibreDiagonal B S hS f het)) =
      diagonalChartSharp B S hS f het hsep :=
  Sheaf.hom_ext (smallBaseChangeSharp_counit B S hS (selfFibreDiagonal B S hS f)
    (isEtale_selfFibreDiagonal B S hS f het)
    (relativelyRepresentable_selfFibreDiagonal B S hS f hsep)).symm

/-- The functor `Δ_*Δ^*` is the restriction along the functor `V ↦ V ×_{X ×_Y X} X` of charts. -/
noncomputable def diagonalPushforwardRestrictIso :
    SheafOfModules.pushforward.{u} (etaleRestrictionSharp B S hS
          (selfFibreDiagonal B S hS f) (isEtale_selfFibreDiagonal B S hS f het)) ⋙
        SheafOfModules.pushforward.{u} (smallBaseChangeSharp B S hS
          (selfFibreDiagonal B S hS f)
          (relativelyRepresentable_selfFibreDiagonal B S hS f hsep)) ≅
      SheafOfModules.pushforward.{u} (diagonalChartSharp B S hS f het hsep) :=
  SheafOfModules.pushforwardComp _ _ ≪≫
    SheafOfModules.pushforwardCongr
      (smallBaseChangeSharp_comp_etaleRestrictionRingMap B S hS f het hsep)

/-- The module `Δ_*Δ^*ℳ` is the restriction of `ℳ` along the functor `V ↦ V ×_{X ×_Y X} X` of
charts. -/
noncomputable def diagonalPushforwardRestrictIsoApp :
    diagonalPushforwardRestrict B S hS f het hsep M ≅
      (SheafOfModules.pushforward.{u} (diagonalChartSharp B S hS f het hsep)).obj M :=
  (diagonalPushforwardRestrictIso B S hS f het hsep).app M

/-! ### The splitting of the unit -/

/-- Extension by zero followed by the unit `ℳ ⟶ Δ_*Δ^*ℳ` is the identity of the restriction of `ℳ`
along `V ↦ V ×_{X ×_Y X} X`. -/
theorem diagonalExtendByZeroHom_comp_unit_chart :
    (diagonalPushforwardRestrictIsoApp B S hS f het hsep M).inv ≫
      (diagonalExtendByZeroHom B S hS f het hsep M ≫
        ((diagonalSmallBaseChangeAdjunction B S hS f het hsep).unit.app M ≫
          (diagonalPushforwardRestrictIsoApp B S hS f het hsep M).hom)) = 𝟙 _ := by
  ext V x
  exact diagonalExtendByZero_res B S hS f het hsep M V.unop _

/-- Extension by zero followed by the unit `ℳ ⟶ Δ_*Δ^*ℳ` is the identity. -/
theorem diagonalExtendByZeroHom_comp_unit :
    diagonalExtendByZeroHom B S hS f het hsep M ≫
      (diagonalSmallBaseChangeAdjunction B S hS f het hsep).unit.app M = 𝟙 _ := by
  refine DCAG.Adjunction.eq_id_of_comp_iso
    (diagonalPushforwardRestrictIsoApp B S hS f het hsep M) _ _ ?_
  exact diagonalExtendByZeroHom_comp_unit_chart B S hS f het hsep M

/-- The unit `ℳ ⟶ Δ_*Δ^*ℳ` is a split epimorphism. -/
noncomputable def splitEpiDiagonalChartUnit :
    SplitEpi ((diagonalSmallBaseChangeAdjunction B S hS f het hsep).unit.app M) where
  section_ := diagonalExtendByZeroHom B S hS f het hsep M
  id := diagonalExtendByZeroHom_comp_unit B S hS f het hsep M

/-! ### The splitting of the counit -/

/-- For a separated étale morphism `f : X ⟶ Y` and an `𝒪_X`-module `ℱ`, the counit `f^*f_*ℱ ⟶ ℱ` is
a split epimorphism. -/
@[stacks 0HAP]
noncomputable def counitSplitEpiOfSeparatedEtale (F : Modules.{u, u} B S hS X.1 X.2) :
    SplitEpi ((modulePullbackAdjunction B S hS f).counit.app F) :=
  counitSplitEpiOfSplitEpiChartUnit B S hS f het hsep F
    (splitEpiDiagonalChartUnit B S hS f het hsep _)

end AlgebraicGeometry.Space
