/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ProperFlatGlobalFunctions.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.FieldExtensionDescent.StructureMorphismBaseChange
public import AlgebraicSpaceTheory.Bootstrap.Spaces.CoveringAlgebraic
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardExact

/-!
# Properties of the structure morphism of an algebraic space on étale charts

## Main results

* `AlgebraicGeometry.Space.holdsOnEveryEtaleChart_structure_chart`: a property which the structure
  morphism of $X$ has on étale charts holds for the structure morphisms of the charts.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) {A : Type u} [CommRing A] {hA : B.Contains (Spec (.of A))}
  {X : (BigFppfOver B (Spec (.of A)) hA)ᵒᵖ ⥤ Type u}

/-- Let $X$ be an algebraic space over $\operatorname{Spec} A$ whose structure morphism has the
property $P$ on every étale chart. Then the structure morphism of each étale chart of $X$ has the
property $P$. -/
theorem holdsOnEveryEtaleChart_structure_chart (P : MorphismProperty Scheme.{u})
    (f : X ⟶ yoneda.obj (Over.mk (𝟙 (B.obj hA))))
    (hf : HoldsOnEveryEtaleChart B (Spec (.of A)) hA P f) {U : BigFppfOver B (Spec (.of A)) hA}
    (a : yoneda.obj U ⟶ X)
    (ha : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B (Spec (.of A)) hA)).presheaf a) :
    P (B.inclusion.map U.hom) :=
  hf U (Over.mk (𝟙 (B.obj hA))) a (𝟙 _) (Over.homMk U.hom (by simp)) ha
    (presheaf_inverseImage_id_yoneda B (Spec (.of A)) hA _ (fun q _ ↦ by
      have : IsIso q := ‹_›
      exact (inferInstance : Etale q)) _)
    ((isTerminalYonedaTerminalObj B _ hA).hom_ext _ _)

end AlgebraicGeometry.Space
