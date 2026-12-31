/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/HypercohomologyEdge/KInjectiveSectionsComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.DerivedCategories.AdjunctionCounitHomology
public import Preliminaries.DerivedCategories.LeftExactHomologyComparison
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationLocality
public import Preliminaries.CohomologyOnSites.HypercohomologyEdge.EdgeMorphism
import Preliminaries.CohomologyOnSites.HypercohomologyEdge.EdgeMorphismComposition
public import Preliminaries.CohomologyOnSites.HypercohomologyEdge.HomologyComparisonCounit

/-!
# The edge morphism at a K-injective complex and the comparison for the forgetful functor

Let `(C, O)` be a ringed site, `U` an object of `C` and `I` a K-injective complex of `O`-modules.
Then `H^q(U, I)` is the cohomology of the complex of sections `Γ(U, I)`, and the edge morphism is
the comparison `H^q(Γ(U, I)) ⟶ Γ(U, H^q(I))`, which is the value at `U` of the comparison for the
forgetful functor from sheaves to presheaves of modules.

## Main results

* `DCAG.Cohomology.HypercohomologyEdge.isIso_evaluation_map_homologyComparison_forget`: if the edge
  morphism at `I` over `U` is an isomorphism, then so is the comparison for the forgetful functor
  over `U`.
* `DCAG.Cohomology.HypercohomologyEdge.isIso_homologyComparison_of_isIso_evaluation`: a local
  criterion for the comparison for a left exact functor between categories of sheaves of modules.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace DCAG.Cohomology.HypercohomologyEdge

universe u v wRing wModule g

attribute [local instance] HasDerivedCategory.standard

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Sheaf J RingCat.{wRing})
  [HasSheafify J AddCommGrpCat.{wModule}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{wModule}]
  [IsGrothendieckAbelian.{g} (SheafOfModules.{wModule} O)]

attribute [local instance] evaluation_additive sheafification_additive
  sheafification_preservesFiniteColimits

omit [IsGrothendieckAbelian.{g} (SheafOfModules.{wModule} O)] in
/-- Sheafification of presheaves of `O`-modules is left adjoint to the forgetful functor. -/
abbrev sheafificationForgetAdjunction :
    PresheafOfModules.sheafification (𝟙 O.obj) ⊣ SheafOfModules.forget.{wModule} O :=
  PresheafOfModules.sheafificationAdjunction (𝟙 O.obj)

omit [IsGrothendieckAbelian.{g} (SheafOfModules.{wModule} O)] in
/-- The sheafification of a sheaf of modules is this sheaf. -/
lemma isIso_sheafificationForgetAdjunction_counit :
    IsIso (sheafificationForgetAdjunction.{u, v, wRing, wModule} O).counit :=
  NatIso.isIso_of_isIso_app _

/-- If the edge morphism `H^q(U, I) ⟶ Γ(U, H^q(I))` is an isomorphism for a K-injective complex `I`,
then so is the unit of sheafification at the presheaf of cohomology of `I`, over `U`. -/
private lemma isIso_evaluation_map_unit_app_homology (U : C) (q : ℤ)
    (I : CochainComplex (SheafOfModules.{wModule} O) ℤ) (hI : I.IsKInjective)
    (h : IsIso ((hypercohomologyEdge O U q).app
      (DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I)))) :
    IsIso ((PresheafOfModules.evaluation O.obj (op U)).map
      ((sheafificationForgetAdjunction O).unit.app
        ((((SheafOfModules.forget.{wModule} O).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj I).homology q))) := by
  rw [isIso_hypercohomologyEdge_app_iff, cohomologyPresheafUnit_app] at h
  have hα := (Functor.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective
    (homotopySectionsPresheaf O)
    (HomologyComparison.exists_quasiIso_isKInjective_sheafOfModules O)).2 DerivedCategory.Qh
    (derivedSectionsPresheaf O) ((homotopySectionsPresheaf O).totalRightDerivedUnit
      DerivedCategory.Qh
      (HomotopyCategory.quasiIso (SheafOfModules.{wModule} O) (ComplexShape.up ℤ))) I hI
  let e := (DerivedCategory.homologyFunctor (PresheafOfModules.{wModule} O.obj) q).mapIso
      (@asIso _ _ _ _ _ hα).symm ≪≫
    (DerivedCategory.homologyFunctorFactorsh (PresheafOfModules.{wModule} O.obj) q).app _ ≪≫
    (HomotopyCategory.homologyFunctorFactors (PresheafOfModules.{wModule} O.obj)
      (ComplexShape.up ℤ) q).app
        (((SheafOfModules.forget.{wModule} O).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)
  have := (NatTrans.isIso_app_iff_of_iso (Functor.whiskerRight
    (sheafificationForgetAdjunction O).unit
    (PresheafOfModules.evaluation O.obj (op U))) e).1 h
  exact this

/-- If the edge morphism `H^q(U, I) ⟶ Γ(U, H^q(I))` is an isomorphism for a K-injective complex `I`,
then so is, over `U`, the comparison for the forgetful functor from sheaves to presheaves of
modules, from the presheaf of cohomology of `I` to its cohomology sheaf. -/
theorem isIso_evaluation_map_homologyComparison_forget
    (U : C) (q : ℤ) (I : CochainComplex (SheafOfModules.{wModule} O) ℤ) (hI : I.IsKInjective)
    (h : IsIso ((hypercohomologyEdge O U q).app
      (DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I)))) :
    IsIso ((PresheafOfModules.evaluation O.obj (op U)).map
      (HomologyComparison.homologyComparison (SheafOfModules.forget.{wModule} O) I q)) := by
  let c : ((PresheafOfModules.sheafification (𝟙 O.obj)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (((SheafOfModules.forget.{wModule} O).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj I) ≅ I :=
    HomologicalComplex.Hom.isoOfComponents
      (fun i ↦ asIso ((sheafificationForgetAdjunction O).counit.app (I.X i)))
      (fun i j _ ↦ ((sheafificationForgetAdjunction O).counit.naturality (I.d i j)).symm)
  have := isIso_evaluation_map_unit_app_homology O U q I hI h
  have := Functor.isIso_homologyComparison_of_preservesFiniteLimits_rightExactHomologyComparison
    (PresheafOfModules.sheafification (𝟙 O.obj))
    (((SheafOfModules.forget.{wModule} O).mapHomologicalComplex (ComplexShape.up ℤ)).obj I) q
  rw [Adjunction.homologyComparison_eq_unit_comp_adjunctionCounitHomology
    (sheafificationForgetAdjunction O) q c.hom (fun _ ↦ rfl), Functor.map_comp]
  infer_instance

section Sheafification

variable {O}

omit [IsGrothendieckAbelian.{g} (SheafOfModules.{wModule} O)] in
/-- The sheafification of the comparison for the forgetful functor, from the presheaf of cohomology
of a complex of sheaves of modules to its cohomology sheaf, is an isomorphism. -/
instance isIso_sheafification_map_homologyComparison_forget
    (I : CochainComplex (SheafOfModules.{wModule} O) ℤ) (q : ℤ) :
    IsIso ((PresheafOfModules.sheafification (𝟙 O.obj)).map
      (HomologyComparison.homologyComparison (SheafOfModules.forget.{wModule} O) I q)) := by
  have hc : IsIso (sheafificationForgetAdjunction O).counit :=
    isIso_sheafificationForgetAdjunction_counit O
  let e : SheafOfModules.forget.{wModule} O ⋙ PresheafOfModules.sheafification (𝟙 O.obj) ≅
      𝟭 _ := @asIso _ _ _ _ (sheafificationForgetAdjunction O).counit hc
  have := HomologyComparison.isIso_homologyComparison_of_exact
    (PresheafOfModules.sheafification (𝟙 O.obj))
    (((SheafOfModules.forget.{wModule} O).mapHomologicalComplex (ComplexShape.up ℤ)).obj I) q
  have := HomologyComparison.isIso_homologyComparison_of_exact
    (𝟭 (SheafOfModules.{wModule} O)) I q
  exact (HomologyComparison.isIso_map_homologyComparison_iff_leftExactHomologyComparison
    (SheafOfModules.forget.{wModule} O) (PresheafOfModules.sheafification (𝟙 O.obj)) (𝟭 _) e I
    q).2 inferInstance

end Sheafification

section Pushforward

universe u' v'

variable {C' : Type u'} [Category.{v'} C'] {J' : GrothendieckTopology C'}
  {O₀ : Sheaf J RingCat.{wModule}} {O' : Sheaf J' RingCat.{wModule}}
  [HasSheafify J' AddCommGrpCat.{wModule}] [J'.WEqualsLocallyBijective AddCommGrpCat.{wModule}]

/-- The comparison for the forgetful functor is an isomorphism over `W` if and only if the
comparison for the functor of sections over `W`, with values in abelian groups, is one. -/
theorem isIso_evaluation_map_homologyComparison_forget_iff
    {R : Sheaf J RingCat.{wModule}}
    (I : CochainComplex (SheafOfModules.{wModule} R) ℤ) (q : ℤ) (W : C) :
    IsIso ((PresheafOfModules.evaluation R.obj (op W)).map
        (HomologyComparison.homologyComparison (SheafOfModules.forget.{wModule} R) I q)) ↔
      IsIso (HomologyComparison.homologyComparison
        (SheafOfModules.evaluation R (op W) ⋙ forget₂ _ AddCommGrpCat.{wModule}) I q) := by
  have := HomologyComparison.isIso_homologyComparison_of_exact
    (PresheafOfModules.evaluation R.obj (op W) ⋙ forget₂ _ AddCommGrpCat.{wModule})
    (((SheafOfModules.forget.{wModule} R).mapHomologicalComplex (ComplexShape.up ℤ)).obj I) q
  have h := HomologyComparison.isIso_map_homologyComparison_iff_leftExactHomologyComparison
    (SheafOfModules.forget.{wModule} R)
    (PresheafOfModules.evaluation R.obj (op W) ⋙ forget₂ _ AddCommGrpCat.{wModule})
    (SheafOfModules.evaluation R (op W) ⋙ forget₂ _ AddCommGrpCat.{wModule}) (Iso.refl _) I q
  rw [← h, Functor.comp_map]
  exact ⟨fun _ ↦ inferInstance, fun _ ↦ isIso_of_reflects_iso _
    (forget₂ (ModuleCat.{wModule} (R.obj.obj (op W))) AddCommGrpCat.{wModule})⟩

/-- Let `G` be a left exact functor from the sheaves of modules over `O₀` to those over `O'`. For
the members `W` of a class of objects that covers the target, let the sections of `G(M)` over `W` be
those of `M` over an object `u(W)`, as abelian groups and naturally in `M`. If the comparison for
the forgetful functor at `I` is an isomorphism over every `u(W)`, then the comparison
`H^q(G I) ⟶ G(H^q I)` is an isomorphism. -/
theorem isIso_homologyComparison_of_isIso_evaluation
    (G : SheafOfModules.{wModule} O₀ ⥤ SheafOfModules.{wModule} O') [G.Additive]
    [PreservesFiniteLimits G]
    (I : CochainComplex (SheafOfModules.{wModule} O₀) ℤ) (q : ℤ) {B : ObjectProperty C'}
    (hB : J'.HasEnoughObjects B) (u : ∀ ⦃W : C'⦄, B W → C)
    (e : ∀ ⦃W : C'⦄ (hW : B W), G ⋙ SheafOfModules.evaluation O' (op W) ⋙
        forget₂ _ AddCommGrpCat.{wModule} ≅
      SheafOfModules.evaluation O₀ (op (u hW)) ⋙ forget₂ _ AddCommGrpCat.{wModule})
    (h : ∀ ⦃W : C'⦄ (hW : B W), IsIso ((PresheafOfModules.evaluation O₀.obj (op (u hW))).map
      (HomologyComparison.homologyComparison (SheafOfModules.forget.{wModule} O₀) I q))) :
    IsIso (HomologyComparison.homologyComparison G I q) := by
  let F := SheafOfModules.forget.{wModule} O'
  have hf : ∀ ⦃W : C'⦄, B W → IsIso ((PresheafOfModules.evaluation O'.obj (op W)).map
      (HomologyComparison.homologyComparison (G ⋙ F) I q)) := fun W hW ↦ by
    have := HomologyComparison.isIso_homologyComparison_of_exact
      (PresheafOfModules.evaluation O'.obj (op W) ⋙ forget₂ _ AddCommGrpCat.{wModule})
      (((G ⋙ F).mapHomologicalComplex (ComplexShape.up ℤ)).obj I) q
    have h' := (HomologyComparison.isIso_map_homologyComparison_iff_leftExactHomologyComparison
      (G ⋙ F) (PresheafOfModules.evaluation O'.obj (op W) ⋙ forget₂ _ AddCommGrpCat.{wModule})
      _ (e hW) I q).2
        ((isIso_evaluation_map_homologyComparison_forget_iff I q
          (u hW)).1 (h hW))
    rw [Functor.comp_map] at h'
    exact isIso_of_reflects_iso _
      (forget₂ (ModuleCat.{wModule} (O'.obj.obj (op W))) AddCommGrpCat.{wModule})
  have hL := PresheafOfModules.isIso_sheafification_map_of_isIso_evaluation hB _ hf
  rw [HomologyComparison.homologyComparison_comp, Functor.map_comp] at hL
  have hL' := (isIso_comp_left_iff _ _).1 hL
  have hc : IsIso (sheafificationForgetAdjunction O').counit :=
    isIso_sheafificationForgetAdjunction_counit O'
  exact (NatIso.isIso_map_iff
    (@asIso _ _ _ _ (sheafificationForgetAdjunction O').counit hc) _).1 hL'

end Pushforward

end DCAG.Cohomology.HypercohomologyEdge
