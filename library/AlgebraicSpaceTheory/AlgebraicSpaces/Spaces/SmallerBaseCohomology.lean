/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallerBaseCohomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RelocalizeModules
public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Quot.TwistedEulerCharacteristic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleIsoCongr
public import Preliminaries.CohomologyOnSites.Modules.SiteEquivalenceCohomology

/-!
# Cohomology of an algebraic space over a smaller base

Let `h : W ⟶ S` be a morphism of the site, `Y` an algebraic space over `S` with a morphism
`φ : Y ⟶ h_W`, and `Y'` the same space over `W`.  The small étale sites of `Y` and `Y'` are
equivalent, so modules and their cohomology are the same.  If `W` is affine, this respects the
module structure over `Γ(W, 𝒪_W)`.

## Main definitions

* `Space.spaceOverSmallerBase`: the algebraic space `Y'` over `W`.
* `Space.smallerBaseSmallEtaleEquivalence`: the equivalence of the small étale sites.
* `Space.smallerBaseModulesEquivalence`: the equivalence of the categories of modules.
* `Space.smallerBaseCohomologyIso`: the isomorphism of the cohomology modules over `Γ(W, 𝒪_W)`.

## Main results

* `Space.relocalizeSpaceOverSmallerBaseIso_hom_comp`: the isomorphism of `Λ Y'` and `Y` is one over
  `W`.

## References

* [Stacks Project, Tag 03I5](https://stacks.math.columbia.edu/tag/03I5)
* [Stacks Project, Tag 04SG](https://stacks.math.columbia.edu/tag/04SG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u m

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (W S : Scheme.{u}) (hW : B.Contains W) (hS : B.Contains S)
  (h : B.obj hW ⟶ B.obj hS) (Y : AlgebraicSpaces B S hS) (φ : Y.1 ⟶ yoneda.obj (Over.mk h))

/-- The algebraic space over `W` given by an algebraic space `Y` over `S` and a morphism
`φ : Y ⟶ h_W`. -/
def spaceOverSmallerBase : AlgebraicSpaces B W hW :=
  (spacesOverSmallerBaseEquivalence B W S hW hS h).inverse.obj ⟨Over.mk φ, Y.2⟩

/-- The isomorphism of `Λ Y'` and `Y`. -/
def relocalizeSpaceOverSmallerBaseIso :
    (OverShriek.relocalizePresheafFunctor h).obj (spaceOverSmallerBase B W S hW hS h Y φ).1 ≅
      Y.1 :=
  ((smallerBasePresheafForgetIso B W S hW hS h).app
      (spaceOverSmallerBase B W S hW hS h Y φ).1).symm ≪≫
    (Over.forget _).mapIso ((ObjectProperty.ι _).mapIso
      ((spacesOverSmallerBaseEquivalence B W S hW hS h).counitIso.app ⟨Over.mk φ, Y.2⟩))

/-- The isomorphism of `Λ Y'` and `Y` is one over `W`. -/
theorem relocalizeSpaceOverSmallerBaseIso_hom_comp :
    (relocalizeSpaceOverSmallerBaseIso B W S hW hS h Y φ).hom ≫ φ =
      OverShriek.relocalizeToYoneda h (spaceOverSmallerBase B W S hW hS h Y φ).1 := by
  have hw := Over.w ((ObjectProperty.ι _).map
      ((spacesOverSmallerBaseEquivalence B W S hW hS h).counitIso.hom.app ⟨Over.mk φ, Y.2⟩))
  rw [← relocalizeToYoneda_eq B W S hW hS h (spaceOverSmallerBase B W S hW hS h Y φ)]
  simp only [relocalizeSpaceOverSmallerBaseIso]
  exact congrArg (fun k ↦ (smallerBasePresheafForgetIso B W S hW hS h).inv.app
    (spaceOverSmallerBase B W S hW hS h Y φ).1 ≫ k) hw

/-- The equivalence of the small étale sites of `Y'` and `Y`. -/
def smallerBaseSmallEtaleEquivalence :
    SmallEtale B W hW (spaceOverSmallerBase B W S hW hS h Y φ).1 ≌ SmallEtale B S hS Y.1 :=
  (SmallEtale.relocalize B hW hS h _ (spaceOverSmallerBase B W S hW hS h Y φ).2).trans
    (SmallEtale.congr B S hS (relocalizeSpaceOverSmallerBaseIso B W S hW hS h Y φ))

/-- The equivalence of the small étale sites is continuous. -/
instance smallerBaseSmallEtaleEquivalence_functor_isContinuous :
    (smallerBaseSmallEtaleEquivalence B W S hW hS h Y φ).functor.IsContinuous
      (SmallEtale.topology B W hW (spaceOverSmallerBase B W S hW hS h Y φ).1)
      (SmallEtale.topology B S hS Y.1) :=
  have := SmallEtale.congr_functor_isContinuous B S hS
    (relocalizeSpaceOverSmallerBaseIso B W S hW hS h Y φ)
  Functor.isContinuous_comp _ _ _
    (SmallEtale.topology B S hS
      ((OverShriek.relocalizePresheafFunctor h).obj (spaceOverSmallerBase B W S hW hS h Y φ).1)) _

/-- The inverse equivalence of the small étale sites is continuous. -/
instance smallerBaseSmallEtaleEquivalence_inverse_isContinuous :
    (smallerBaseSmallEtaleEquivalence B W S hW hS h Y φ).inverse.IsContinuous
      (SmallEtale.topology B S hS Y.1)
      (SmallEtale.topology B W hW (spaceOverSmallerBase B W S hW hS h Y φ).1) :=
  have : (SmallEtale.congr B S hS
      (relocalizeSpaceOverSmallerBaseIso B W S hW hS h Y φ)).inverse.IsContinuous
      (SmallEtale.topology B S hS Y.1)
      (SmallEtale.topology B S hS
        ((OverShriek.relocalizePresheafFunctor h).obj
          (spaceOverSmallerBase B W S hW hS h Y φ).1)) :=
    Functor.isContinuous_iff_coverPreserving.2 (SmallEtale.congr_inverse_coverPreserving B S hS _)
  Functor.isContinuous_comp _ _ _
    (SmallEtale.topology B S hS
      ((OverShriek.relocalizePresheafFunctor h).obj (spaceOverSmallerBase B W S hW hS h Y φ).1)) _

/-- The equivalence of the modules on `Y` and on `Y'`. -/
def smallerBaseModulesEquivalence :
    Modules.{u, m} B S hS Y.1 Y.2 ≌
      Modules.{u, m} B W hW (spaceOverSmallerBase B W S hW hS h Y φ).1
        (spaceOverSmallerBase B W S hW hS h Y φ).2 :=
  DCAG.SheafOfModules.reindexEquivalence (J := SmallEtale.topology B S hS Y.1)
    (J' := SmallEtale.topology B W hW _)
    (smallerBaseSmallEtaleEquivalence B W S hW hS h Y φ)
    (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O)

/-- For a chart `U` of a presheaf `F` over `W` the morphism `h_U ⟶ Λ F ⟶ h_W` is the structure
morphism of `U`. -/
private theorem relocalizeChart_hom_comp_relocalizeToYoneda (F : (BigFppfOver B W hW)ᵒᵖ ⥤ Type u)
    (A : CostructuredArrow yoneda F) :
    ((OverShriek.relocalizeChart h F).obj A).hom ≫ OverShriek.relocalizeToYoneda h F =
      yoneda.map (relocalizeOverHom B W S hW hS h A.left) := by
  ext V k
  exact Over.OverMorphism.ext rfl

/-- For a chart `U` of `Y'` the morphism `U ⟶ Y ⟶ h_W` is the structure morphism of `U`. -/
theorem chartToScheme_smallerBaseSmallEtaleEquivalence_functor_obj
    (U : SmallEtale B W hW (spaceOverSmallerBase B W S hW hS h Y φ).1) :
    chartToScheme B S hS Y.1 φ
        ((smallerBaseSmallEtaleEquivalence B W S hW hS h Y φ).functor.obj U) =
      relocalizeOverHom B W S hW hS h
        ((SmallEtale.toOver B W hW (spaceOverSmallerBase B W S hW hS h Y φ).1).obj U) := by
  apply Yoneda.fullyFaithful.map_injective
  rw [chartToScheme, Functor.FullyFaithful.map_preimage]
  have hU := relocalizeChart_hom_comp_relocalizeToYoneda B W S hW hS h _ U.obj
  rw [← relocalizeSpaceOverSmallerBaseIso_hom_comp B W S hW hS h Y φ] at hU
  exact (Category.assoc _ _ _).trans hU

/-- The restriction `Γ(Y, 𝒪_Y) ⟶ Γ(Y', 𝒪_(Y'))`. -/
abbrev smallerBaseGlobalSectionRingHom :
    DCAG.Cohomology.SiteModules.GlobalSectionRing
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O)) →+*
      DCAG.Cohomology.SiteModules.GlobalSectionRing
        ((DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B W hW (spaceOverSmallerBase B W S hW hS h Y φ).1
            (spaceOverSmallerBase B W S hW hS h Y φ).2).O)) :=
  DCAG.Cohomology.SiteModules.reindexGlobalSectionRingHom (J := SmallEtale.topology B S hS Y.1)
    (J' := SmallEtale.topology B W hW _)
    (smallerBaseSmallEtaleEquivalence B W S hW hS h Y φ)
    (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O)

/-- The cohomology of a module on `Y` is that of the corresponding module on `Y'`, as modules over
`Γ(Y, 𝒪_Y)`. -/
def smallerBaseGlobalModuleCohomologyIso (M : Modules.{u, max (u + 1) m} B S hS Y.1 Y.2) (i : ℕ) :
    (DCAG.Cohomology.SiteModules.globalModuleCohomology.{u + 1, u, u, m}
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O)) i).obj
          M ≅
      (ModuleCat.restrictScalars (smallerBaseGlobalSectionRingHom B W S hW hS h Y φ)).obj
        ((DCAG.Cohomology.SiteModules.globalModuleCohomology.{u + 1, u, u, m}
          ((DCAG.SheafOfModules.Tensor.ringSheaf
            (smallEtaleRingedSite B W hW (spaceOverSmallerBase B W S hW hS h Y φ).1
              (spaceOverSmallerBase B W S hW hS h Y φ).2).O)) i).obj
          ((smallerBaseModulesEquivalence.{u, max (u + 1) m} B W S hW hS h Y φ).functor.obj M)) :=
  DCAG.Cohomology.SiteModules.reindexGlobalModuleCohomologyIso.{u + 1, u, u, m}
    (J := SmallEtale.topology B S hS Y.1)
    (J' := SmallEtale.topology B W hW _)
    (smallerBaseSmallEtaleEquivalence B W S hW hS h Y φ)
    (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O) M i

section Affine

variable (A : Type u) [CommRing A] (hA : B.Contains (Spec (.of A))) (g : B.obj hA ⟶ B.obj hS)
  (φA : Y.1 ⟶ yoneda.obj (Over.mk g))

/-- The ring homomorphism `A ⟶ Γ(Y, 𝒪_Y)` given by `φ : Y ⟶ Spec A`. -/
abbrev smallerBaseRingHom :
    A →+* DCAG.Cohomology.SiteModules.GlobalSectionRing
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O)) :=
  (globalSectionsRingHom B S hS Y.1 Y.2 φA).comp (Scheme.ΓSpecIso (.of A)).inv.hom

/-- The composite `A ⟶ Γ(Y, 𝒪_Y) ⟶ Γ(Y', 𝒪_(Y'))` is given by the structure morphism of `Y'`. -/
theorem reindexGlobalSectionRingHom_comp_smallerBaseRingHom :
    (smallerBaseGlobalSectionRingHom B _ S hA hS g Y φA).comp
      (smallerBaseRingHom B S hS Y A hA g φA) =
    baseRingHom A B hA (spaceOverSmallerBase B _ S hA hS g Y φA).1
      (spaceOverSmallerBase B _ S hA hS g Y φA).2 := by
  ext a U
  change (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map (chartToScheme B S hS Y.1 φA
      ((smallerBaseSmallEtaleEquivalence B _ S hA hS g Y φA).functor.obj U.unop))).op).hom
        ((Scheme.ΓSpecIso (.of A)).inv.hom a) = _
  refine (congrArg (fun (k : _ ⟶ Over.mk g) ↦
      (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map k).op).hom
        ((Scheme.ΓSpecIso (.of A)).inv.hom a))
    (chartToScheme_smallerBaseSmallEtaleEquivalence_functor_obj B _ S hA hS g Y φA
      (U.unop : SmallEtale B (Spec (.of A)) hA
        (spaceOverSmallerBase B _ S hA hS g Y φA).1))).trans ?_
  rfl

/-- The cohomology of a module on `Y`, an `A`-module by `φ : Y ⟶ Spec A`, is the cohomology over
`Spec A` of the corresponding module on `Y'`. -/
def smallerBaseCohomologyIso (M : Modules.{u, max (u + 1) m} B S hS Y.1 Y.2) (i : ℕ) :
    (ModuleCat.restrictScalars (smallerBaseRingHom B S hS Y A hA g φA)).obj
        ((DCAG.Cohomology.SiteModules.globalModuleCohomology.{u + 1, u, u, m}
          ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O)) i).obj
            M) ≅
      cohomologyOverBase.{u, m} A B hA (spaceOverSmallerBase B _ S hA hS g Y φA).1
        (spaceOverSmallerBase B _ S hA hS g Y φA).2
        ((smallerBaseModulesEquivalence.{u, max (u + 1) m} B _ S hA hS g Y φA).functor.obj M) i :=
  (ModuleCat.restrictScalars (smallerBaseRingHom B S hS Y A hA g φA)).mapIso
      (smallerBaseGlobalModuleCohomologyIso.{u, m} B _ S hA hS g Y φA M i) ≪≫
    (ModuleCat.restrictScalarsComp'App (smallerBaseRingHom B S hS Y A hA g φA)
      (smallerBaseGlobalSectionRingHom B _ S hA hS g Y φA) _
      (reindexGlobalSectionRingHom_comp_smallerBaseRingHom B S hS Y A hA g φA).symm _).symm

end Affine

end AlgebraicGeometry.Space
