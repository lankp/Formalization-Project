/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FinitePresentationCancellation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Preliminaries.Topology.Sober.Defs
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Comp
public import SchemeTheory.MorphismsOfSchemes.Syntomic.OpenImmersion
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartLocality
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Descent.EtaleLocal.FinitePresentationLocalAtSource
public import SchemeTheory.MorphismsOfSchemes.FinitePresentation.Basic

/-!
# Cancellation for morphisms locally of finite presentation

Let `X ⟶ Y ⟶ Z` be morphisms of algebraic spaces. If the composite is locally of finite presentation
and `Y ⟶ Z` is locally of finite type, then `X ⟶ Y` is locally of finite presentation.

## References

* [Stacks Project, Tag 02FV](https://stacks.math.columbia.edu/tag/02FV)
* [Stacks Project, Tag 02X1](https://stacks.math.columbia.edu/tag/02X1)
* [Stacks Project, Tag 03MJ](https://stacks.math.columbia.edu/tag/03MJ)
* [Stacks Project, Tag 04R3](https://stacks.math.columbia.edu/tag/04R3)
* [Stacks Project, Tag 05WT](https://stacks.math.columbia.edu/tag/05WT)
-/

@[expose] public section

open CategoryTheory

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let `P` and `Q` be properties of morphisms of schemes such that `P` is étale local on source and
target, and `u` has `P` if `u ≫ v` has `P` and `v` has `Q`. The same implication holds for morphisms
of algebraic spaces, where a property is meant on every étale chart. -/
theorem holdsOnEveryEtaleChart_of_comp_of
    (P Q : MorphismProperty Scheme.{u})
    (hP : IsEtaleLocalOnSourceAndTarget P)
    (hcancel : ∀ {X Y Z : Scheme.{u}} (u : X ⟶ Y) (v : Y ⟶ Z), P (u ≫ v) → Q v → P u)
    {F G H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) (hG : IsAlgebraicSpace B S hS G)
    (hH : IsAlgebraicSpace B S hS H)
    (f : F ⟶ G) (g : G ⟶ H)
    (hfg : HoldsOnEveryEtaleChart B S hS P (f ≫ g))
    (hg : HoldsOnEveryEtaleChart B S hS Q g) :
    HoldsOnEveryEtaleChart B S hS P f := by
  obtain ⟨W, c, hcSurj, hcEtale⟩ := hH.exists_atlas
  obtain ⟨V, b, k, hbk, hbSurj, hbEtale⟩ :=
    exists_surjective_etale_presentation_lift B S hS hG hH g W c hcSurj hcEtale
  obtain ⟨U, a, h, hah, haSurj, haEtale⟩ :=
    exists_surjective_etale_presentation_lift B S hS hF hG f V b hbSurj hbEtale
  have hsq : yoneda.map (h ≫ k) ≫ c = a ≫ f ≫ g := by
    rw [Functor.map_comp, Category.assoc, ← hbk, ← Category.assoc, ← hah, Category.assoc]
  have hcomp : P ((BigFppfOver.toScheme B S hS).map (h ≫ k)) :=
    hfg U W a c (h ≫ k) haEtale hcEtale hsq
  have hQk : Q ((BigFppfOver.toScheme B S hS).map k) :=
    hg V W b c k hbEtale hcEtale hbk.symm
  have hPh : P ((BigFppfOver.toScheme B S hS).map h) :=
    hcancel _ ((BigFppfOver.toScheme B S hS).map k)
      (by simpa only [Functor.map_comp] using hcomp) hQk
  exact (holdsOnEveryEtaleChart_iff_surjectiveChart B S hS P hP hF hG f).mpr
    ⟨U, V, a, b, h, haEtale, hbEtale, haSurj, hah.symm, hPh⟩

/-- Let `f : F ⟶ G` and `g : G ⟶ H` be morphisms of algebraic spaces. If `f ≫ g` is locally of
finite presentation and `g` is locally of finite type, then `f` is locally of finite presentation.
-/
@[stacks 05WT]
theorem isLocallyOfFinitePresentation_of_comp
    {F G H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) (hG : IsAlgebraicSpace B S hS G)
    (hH : IsAlgebraicSpace B S hS H)
    (f : F ⟶ G) (g : G ⟶ H)
    (hfg : IsLocallyOfFinitePresentation B S hS (f ≫ g))
    (hg : IsLocallyOfFiniteType B S hS g) :
    IsLocallyOfFinitePresentation B S hS f :=
  holdsOnEveryEtaleChart_of_comp_of B S hS
    (@AlgebraicGeometry.LocallyOfFinitePresentation.{u} : MorphismProperty Scheme.{u})
    (@AlgebraicGeometry.LocallyOfFiniteType.{u} : MorphismProperty Scheme.{u})
    LocallyOfFinitePresentation.isEtaleLocalOnSourceAndTarget
    (fun u v huv hv ↦ @locallyOfFinitePresentation_of_comp _ _ _ u v huv hv)
    hF hG hH f g hfg hg

end AlgebraicGeometry.Space

end
