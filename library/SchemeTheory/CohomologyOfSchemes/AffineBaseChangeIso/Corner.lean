/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AffineBaseChangeIso/Corner.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import Preliminaries.ModulesOnSites.Differentials
public import SchemeTheory.CohomologyOfSchemes.AffineBaseChangeIso.Pasting
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Affine

/-!
# Base change morphisms and isomorphisms of squares

* `DCAG.AlgebraicGeometry.AffineBaseChangeIso.isIso_baseChangeNatTrans_of_isIso`: the base change
  morphism is an isomorphism for a square whose horizontal morphisms are isomorphisms.
* `DCAG.AlgebraicGeometry.AffineBaseChangeIso.isIso_baseChangeNatTrans_of_cornerIso`: for isomorphic
  squares, one base change morphism is an isomorphism if the other is.

## References

* [Stacks Project, Tag 02KG](https://stacks.math.columbia.edu/tag/02KG)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open CategoryTheory.TwoSquare
open AlgebraicGeometry

universe u

/-- The mate of a square of right adjoints on an object, as a composite of three morphisms. -/
theorem DCAG.CategoryTheory.mateEquiv_symm_app {C D E F : Type*} [Category C] [Category D]
    [Category E] [Category F] {G : C ⥤ E} {H : D ⥤ F} {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : E ⥤ F}
    {R₂ : F ⥤ E} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (α : TwoSquare R₁ H G R₂) (c : C) :
    ((mateEquiv adj₁ adj₂).symm α).app c =
      L₂.map (G.map (adj₁.unit.app c)) ≫ L₂.map (α.app (L₁.obj c)) ≫
        adj₂.counit.app (H.obj (L₁.obj c)) := by
  simp [mateEquiv]

namespace DCAG.AlgebraicGeometry.AffineBaseChangeIso

/-- The inverse image along an isomorphism of schemes is an equivalence. -/
lemma isEquivalence_pullback {X Y : Scheme.{u}} (h : X ⟶ Y) [IsIso h] :
    (Scheme.Modules.pullback h).IsEquivalence := by
  have : (Scheme.Modules.restrictFunctor h).IsEquivalence :=
    inferInstanceAs (DCAG.AlgebraicGeometry.CoherenceCriteria.restrictEquiv
      (asIso h).symm).functor.IsEquivalence
  exact Functor.isEquivalence_of_iso (Scheme.Modules.restrictFunctorIsoPullback h)

section Model

variable {X' X S' S : Scheme.{u}} {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}

/-- The base change morphism on a module, as a composite of three morphisms. -/
theorem baseChangeNatTrans_app (w : g' ≫ f = f' ≫ g) (F : X.Modules) :
    (AffinePushforward.baseChangeNatTrans w).app F =
      (Scheme.Modules.pullback g).map ((Scheme.Modules.pushforward f).map
          ((Scheme.Modules.pullbackPushforwardAdjunction g').unit.app F)) ≫
        (Scheme.Modules.pullback g).map
          ((AffinePushforward.pushforwardSquareIso w).hom.app
            ((Scheme.Modules.pullback g').obj F)) ≫
        (Scheme.Modules.pullbackPushforwardAdjunction g).counit.app
          ((Scheme.Modules.pushforward f').obj ((Scheme.Modules.pullback g').obj F)) := by
  rw [AffinePushforward.baseChangeNatTrans_eq w]
  exact DCAG.CategoryTheory.mateEquiv_symm_app (Scheme.Modules.pullbackPushforwardAdjunction g')
    (Scheme.Modules.pullbackPushforwardAdjunction g)
    (TwoSquare.mk _ _ _ _ (AffinePushforward.pushforwardSquareIso w).hom) F

/-- If the two horizontal morphisms of a commutative square are isomorphisms, the base change
morphism is an isomorphism on every module. -/
theorem isIso_baseChangeNatTrans_of_isIso (w : g' ≫ f = f' ≫ g) [IsIso g'] [IsIso g]
    (F : X.Modules) : IsIso ((AffinePushforward.baseChangeNatTrans w).app F) := by
  have := isEquivalence_pullback g'
  have := isEquivalence_pullback g
  rw [baseChangeNatTrans_app]
  have a1 : IsIso ((Scheme.Modules.pullback g).map ((Scheme.Modules.pushforward f).map
      ((Scheme.Modules.pullbackPushforwardAdjunction g').unit.app F))) := by
    have : IsIso ((Scheme.Modules.pullbackPushforwardAdjunction g').unit.app F) :=
      NatIso.isIso_app_of_isIso _ _
    exact Functor.map_isIso _ _
  have a2 : IsIso ((Scheme.Modules.pullback g).map
      ((AffinePushforward.pushforwardSquareIso w).hom.app
        ((Scheme.Modules.pullback g').obj F))) := Functor.map_isIso _ _
  have a3 : IsIso ((Scheme.Modules.pullbackPushforwardAdjunction g).counit.app
      ((Scheme.Modules.pushforward f').obj ((Scheme.Modules.pullback g').obj F))) :=
    NatIso.isIso_app_of_isIso _ _
  exact IsIso.comp_isIso' a1 (IsIso.comp_isIso' a2 a3)

end Model

section Transport

variable {X'₁ X₁ S'₁ S₁ X'₂ X₂ S'₂ S₂ : Scheme.{u}}
  {g'₁ : X'₁ ⟶ X₁} {f'₁ : X'₁ ⟶ S'₁} {f₁ : X₁ ⟶ S₁} {g₁ : S'₁ ⟶ S₁}
  {g'₂ : X'₂ ⟶ X₂} {f'₂ : X'₂ ⟶ S'₂} {f₂ : X₂ ⟶ S₂} {g₂ : S'₂ ⟶ S₂}

/-- If the base change morphism of a square is an isomorphism on a module, so is that of its
composite with a square whose horizontal morphisms are isomorphisms. -/
lemma isIso_baseChangeNatTrans_pasteLeft (w₂ : g'₂ ≫ f₂ = f'₂ ≫ g₂) {a : X'₁ ⟶ X'₂}
    {c : S'₁ ⟶ S'₂} [IsIso a] [IsIso c] (wa : a ≫ f'₂ = f'₁ ≫ c) (M : X₂.Modules)
    (H : IsIso ((AffinePushforward.baseChangeNatTrans w₂).app M)) :
    IsIso ((AffinePushforward.baseChangeNatTrans (comp_square w₂ wa)).app M) := by
  rw [baseChangeNatTrans_comp_square_app w₂ wa]
  have b1 : IsIso ((Scheme.Modules.pullbackComp c g₂).inv.app
      ((Scheme.Modules.pushforward f₂).obj M)) := inferInstance
  have b2 : IsIso ((Scheme.Modules.pullback c).map
      ((AffinePushforward.baseChangeNatTrans w₂).app M)) := Functor.map_isIso _ _
  have b3 : IsIso ((AffinePushforward.baseChangeNatTrans wa).app
      ((Scheme.Modules.pullback g'₂).obj M)) := isIso_baseChangeNatTrans_of_isIso _ _
  have b4 : IsIso ((Scheme.Modules.pushforward f'₁).map
      ((Scheme.Modules.pullbackComp a g'₂).hom.app M)) := Functor.map_isIso _ _
  exact IsIso.comp_isIso' b1 (IsIso.comp_isIso' b2 (IsIso.comp_isIso' b3 b4))

/-- Let two commutative squares be isomorphic by isomorphisms `a`, `b`, `c`, `d` of their corners.
If the base change morphism of the second is an isomorphism on `b^* F`, that of the first is an
isomorphism on `F`. -/
theorem isIso_baseChangeNatTrans_of_cornerIso (w₁ : g'₁ ≫ f₁ = f'₁ ≫ g₁)
    (w₂ : g'₂ ≫ f₂ = f'₂ ≫ g₂) {a : X'₁ ⟶ X'₂} {b : X₂ ⟶ X₁} {c : S'₁ ⟶ S'₂} {d : S₂ ⟶ S₁}
    [IsIso a] [IsIso b] [IsIso c] [IsIso d]
    (wa : a ≫ f'₂ = f'₁ ≫ c) (wb : b ≫ f₁ = f₂ ≫ d)
    (hg' : (a ≫ g'₂) ≫ b = g'₁) (hg : (c ≫ g₂) ≫ d = g₁) (F : X₁.Modules)
    (H : IsIso ((AffinePushforward.baseChangeNatTrans w₂).app
      ((Scheme.Modules.pullback b).obj F))) :
    IsIso ((AffinePushforward.baseChangeNatTrans w₁).app F) := by
  have hin := isIso_baseChangeNatTrans_pasteLeft w₂ wa ((Scheme.Modules.pullback b).obj F) H
  have hout : IsIso ((AffinePushforward.baseChangeNatTrans
      (comp_square wb (comp_square w₂ wa))).app F) := by
    rw [baseChangeNatTrans_comp_square_app wb (comp_square w₂ wa)]
    have b1 : IsIso ((Scheme.Modules.pullbackComp (c ≫ g₂) d).inv.app
        ((Scheme.Modules.pushforward f₁).obj F)) := inferInstance
    have b2 : IsIso ((Scheme.Modules.pullback (c ≫ g₂)).map
        ((AffinePushforward.baseChangeNatTrans wb).app F)) := by
      have : IsIso ((AffinePushforward.baseChangeNatTrans wb).app F) :=
        isIso_baseChangeNatTrans_of_isIso _ _
      exact Functor.map_isIso _ _
    have b4 : IsIso ((Scheme.Modules.pushforward f'₁).map
        ((Scheme.Modules.pullbackComp (a ≫ g'₂) b).hom.app F)) := Functor.map_isIso _ _
    exact IsIso.comp_isIso' b1 (IsIso.comp_isIso' b2 (IsIso.comp_isIso' hin b4))
  subst hg'
  subst hg
  exact hout

end Transport

end DCAG.AlgebraicGeometry.AffineBaseChangeIso

end
