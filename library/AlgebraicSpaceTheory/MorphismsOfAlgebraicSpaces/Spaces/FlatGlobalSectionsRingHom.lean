/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FlatGlobalSectionsRingHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, statements and docstrings revised.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Affine
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Flat
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GlobalFunctionsPullbackChart
public import Preliminaries.SitesAndSheaves.GlobalSections.CommRing

/-!
# Global functions of a representable algebraic space

## Main definitions

* `AlgebraicGeometry.Space.etaleChartOfIso`: the étale chart that an isomorphism with a scheme
  gives.
* `AlgebraicGeometry.Space.globalSectionsChartEval`: the value of a global function on an étale
  chart.

## Main results

* `AlgebraicGeometry.Space.isTerminalEtaleChartOfIso`: this chart is terminal in the small étale
  site.
* `AlgebraicGeometry.Space.bijective_globalSectionsChartEval_of_isTerminal`: the global functions
  are the functions on a terminal étale chart.

## References

* [Stacks Project, Tag 03ED](https://stacks.math.columbia.edu/tag/03ED)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

attribute [local instance] AlgebraicGeometry.RingedSite.globalSectionsCommRing

noncomputable section

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The étale chart of a presheaf that an isomorphism with an object of the site gives. -/
def etaleChartOfIso {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {T : BigFppfOver B S hS}
    (e : F ≅ yoneda.obj T) : SmallEtale B S hS F :=
  ⟨CostructuredArrow.mk e.inv, by
    have hId : MorphismProperty.ContainsIdentities
        (@Etale.{u} : MorphismProperty Scheme.{u}) :=
      MorphismProperty.IsMultiplicative.toContainsIdentities
    have hIso : MorphismProperty.RespectsIso
        (@Etale.{u} : MorphismProperty Scheme.{u}) :=
      MorphismProperty.IsStableUnderBaseChange.respectsIso
    have hId' : MorphismProperty.ContainsIdentities
        (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS)) :=
      MorphismProperty.ContainsIdentities.inverseImage (BigFppfOver.toScheme B S hS)
    have hIso' : MorphismProperty.RespectsIso
        (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS)) :=
      MorphismProperty.RespectsIso.inverseImage _ (BigFppfOver.toScheme B S hS)
    exact MorphismProperty.presheaf_of_isIso _ e.inv⟩

/-- The étale chart that an isomorphism with an object of the site gives is terminal in the small
étale site. -/
def isTerminalEtaleChartOfIso {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {T : BigFppfOver B S hS}
    (e : F ≅ yoneda.obj T) : IsTerminal (etaleChartOfIso B S hS e) := by
  have hw : ∀ A : SmallEtale B S hS F,
      yoneda.map (yoneda.preimage (A.obj.hom ≫ e.hom)) ≫ e.inv = A.obj.hom := by
    intro A
    rw [Functor.map_preimage, Category.assoc, e.hom_inv_id, Category.comp_id]
  have huniq : ∀ (A : SmallEtale B S hS F) (k₁ k₂ : A.obj.left ⟶ T),
      yoneda.map k₁ ≫ e.inv = A.obj.hom → yoneda.map k₂ ≫ e.inv = A.obj.hom → k₁ = k₂ := by
    intro A k₁ k₂ h₁ h₂
    refine yoneda.map_injective ?_
    rw [← Category.comp_id (yoneda.map k₁), ← e.inv_hom_id, ← Category.assoc, h₁, ← h₂,
      Category.assoc, e.inv_hom_id, Category.comp_id]
  exact IsTerminal.ofUniqueHom
    (fun A ↦ ObjectProperty.homMk (CostructuredArrow.homMk
      (yoneda.preimage (A.obj.hom ≫ e.hom)) (hw A)))
    (fun A m ↦ ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _
      (huniq A m.hom.left (yoneda.preimage (A.obj.hom ≫ e.hom))
        (CostructuredArrow.w m.hom) (hw A))))

/-- The value of a global function of an algebraic space on an étale chart, as a homomorphism of
rings. -/
def globalSectionsChartEval (X : AlgebraicSpaces B S hS) (V : SmallEtale B S hS X.1) :
    RingCat.sectionsSubring (structureRingSheaf B S hS X).obj →+*
      Γ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS X.1).obj V), ⊤) :=
  (Pi.evalRingHom (fun j ↦ ToType ((structureRingSheaf B S hS X).obj.obj j)) (op V)).comp
    (RingCat.sectionsSubring (structureRingSheaf B S hS X).obj).subtype

/-- Taking the value on a terminal étale chart is a bijection from the global functions. -/
theorem bijective_globalSectionsChartEval_of_isTerminal (X : AlgebraicSpaces B S hS)
    {V : SmallEtale B S hS X.1} (hV : IsTerminal V) :
    Function.Bijective (globalSectionsChartEval B S hS X V) := by
  let F := (structureRingSheaf B S hS X).obj ⋙ forget RingCat.{u}
  have key : ∀ (a : RingCat.sectionsSubring (structureRingSheaf B S hS X).obj)
      (U : (SmallEtale B S hS X.1)ᵒᵖ),
      F.map (hV.from U.unop).op (a.1 (op V)) = a.1 U :=
    fun a U ↦ (a.2 : Functor.sections F a.1) (hV.from U.unop).op
  have hext : ∀ {U : (SmallEtale B S hS X.1)ᵒᵖ} (f f' : op V ⟶ U), f = f' :=
    fun f f' ↦ Quiver.Hom.unop_inj (hV.hom_ext _ _)
  have hsec : ∀ x : ToType ((structureRingSheaf B S hS X).obj.obj (op V)),
      Functor.sections F (fun U ↦ F.map (hV.from U.unop).op x) := by
    intro x U U' f
    change F.map f (F.map (hV.from U.unop).op x) = _
    rw [← Functor.map_comp_apply, hext ((hV.from U.unop).op ≫ f) (hV.from U'.unop).op]
  refine ⟨fun a b hab ↦ Subtype.ext <| funext fun U ↦ ?_, fun x ↦
    ⟨⟨fun U ↦ F.map (hV.from U.unop).op x, hsec x⟩, ?_⟩⟩
  · rw [← key a U, ← key b U]
    exact congrArg _ hab
  · change F.map (hV.from V).op x = x
    rw [hext (hV.from V).op (𝟙 (op V))]
    exact F.map_id_apply _ x

end AlgebraicGeometry.Space

end

end
