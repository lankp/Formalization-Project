/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Devissage/Complete/AlgebraComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Flat.CompleteDevissage
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import SchemeTheory.CohomologyOfSchemes.CoherentDevissage.Support
public import SchemeTheory.MoreOnFlatness.Devissage.Complete
public import SchemeTheory.MoreOnFlatness.Devissage.OneStep
public import SchemeTheory.MoreOnFlatness.Smooth.GeometricallyIrreducibleFibres
public import SchemeTheory.MorphismsOfSchemes.Support.PullbackSkyscraper
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic

/-!
# The rings of a one-step dévissage

The schemes of a one-step dévissage are affine. Its conditions are translated into conditions on the
rings of global sections.

## Main results

* `AlgebraicGeometry.OneStepDevissage.surjective_i_appTop`,
  `AlgebraicGeometry.OneStepDevissage.finitePresentation_i_appTop`: the closed immersion is a
  surjection of finite presentation
* `AlgebraicGeometry.OneStepDevissage.finite_π_appTop`: the finite morphism is a finite ring map
* `AlgebraicGeometry.OneStepDevissage.algebraSmooth_g_appTop`,
  `AlgebraicGeometry.OneStepDevissage.geometricallyIrreducible_specMap_algebraMap`: the smooth
  morphism is a smooth algebra with geometrically irreducible fibres
* `AlgebraicGeometry.OneStepDevissage.map_isPrime_g_appTop`: a prime of the base generates a prime
  ideal of this algebra
* `AlgebraicGeometry.OneStepDevissage.finite_sections_closedModule`: the module has finite global
  sections

## References

* [Stacks Project, Tag 05H4](https://stacks.math.columbia.edu/tag/05H4)
* [Stacks Project, Tag 05HX](https://stacks.math.columbia.edu/tag/05HX)
* [Stacks Project, Tag 05I0](https://stacks.math.columbia.edu/tag/05I0)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- Geometric irreducibility of a morphism of schemes is invariant under isomorphisms. -/
instance geometricallyIrreducible_respectsIso :
    MorphismProperty.RespectsIso @GeometricallyIrreducible := by
  rw [GeometricallyIrreducible.eq_geometrically, geometrically_eq_universally]
  exact MorphismProperty.universally_respectsIso _

/-- If a morphism of affine schemes has geometrically irreducible fibres, then so has the spectrum
of its map on global sections. -/
lemma geometricallyIrreducible_specMap_appTop {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
    (g : X ⟶ Y) (hg : GeometricallyIrreducible g) :
    GeometricallyIrreducible (Spec.map g.appTop) := by
  have h : Spec.map g.appTop = X.isoSpec.inv ≫ g ≫ Y.isoSpec.hom := by
    rw [← Scheme.isoSpec_hom_naturality]; simp
  rw [h]
  exact MorphismProperty.RespectsIso.precomp _ X.isoSpec.inv _
    (MorphismProperty.RespectsIso.postcomp _ Y.isoSpec.hom _ hg)

namespace Scheme.Modules

/-- An isomorphism of modules on a scheme restricts to a linear equivalence of the sections
over any open. -/
def sectionsLinearEquiv {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N) (U : X.Opens) :
    Γ(M, U) ≃ₗ[Γ(X, U)] Γ(N, U) where
  toFun := e.hom.app U
  map_add' _ _ := map_add _ _ _
  map_smul' r x := Hom.app_smul e.hom r x
  invFun := e.inv.app U
  left_inv x := by
    rw [← ConcreteCategory.comp_apply, ← Hom.comp_app, e.hom_inv_id, Hom.id_app]
    simp
  right_inv x := by
    rw [← ConcreteCategory.comp_apply, ← Hom.comp_app, e.inv_hom_id, Hom.id_app]
    simp

end Scheme.Modules

namespace OneStepDevissage

variable {X S : Scheme.{u}} {f : X ⟶ S} {F : X.Modules} {s : S}
  [LocallyOfFiniteType f] [F.IsQuasicoherent] [F.IsFiniteType]

variable (D : OneStepDevissage f F s)

/-- The closed immersion of a one-step dévissage is surjective on functions. -/
lemma surjective_i_appTop : Function.Surjective (D.i.appTop).hom := by
  have := D.affine_X
  have := D.affine_Z
  have := D.closed_immersion
  exact (IsClosedImmersion.isAffine_surjective_of_isAffine (f := D.i)).2

/-- The closed immersion of a one-step dévissage is of finite presentation on functions. -/
lemma finitePresentation_i_appTop : (D.i.appTop).hom.FinitePresentation := by
  have := D.affine_X
  have := D.affine_Z
  exact (HasRingHomProperty.iff_of_isAffine
    (P := @LocallyOfFinitePresentation)).1 D.finite_presentation.1

/-- The finite morphism of a one-step dévissage is a finite ring map on functions. -/
lemma finite_π_appTop : (D.π.appTop).hom.Finite := by
  have := D.affine_Y
  have := D.affine_Z
  have := D.finite
  exact Scheme.Hom.finite_appTop D.π

/-- The structure morphism of the smooth scheme of a one-step dévissage is a smooth ring map
on functions. -/
lemma smooth_g_appTop : (D.g.appTop).hom.Smooth := by
  have := D.affine_Y
  have := D.affine_S
  have := D.smooth
  exact (HasRingHomProperty.iff_of_isAffine (P := @Smooth)).1 ‹_›

/-- The functions on the smooth scheme of a one-step dévissage form a smooth algebra over the
functions on the base. -/
lemma algebraSmooth_g_appTop :
    letI := (D.g.appTop).hom.toAlgebra
    Algebra.Smooth Γ(S, ⊤) Γ(D.Y, ⊤) := by
  let _ := (D.g.appTop).hom.toAlgebra
  exact RingHom.smooth_algebraMap.1 D.smooth_g_appTop

/-- The algebra of the smooth scheme of a one-step dévissage has geometrically irreducible fibres.
-/
lemma geometricallyIrreducible_specMap_algebraMap :
    letI := (D.g.appTop).hom.toAlgebra
    GeometricallyIrreducible
      (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, ⊤) Γ(D.Y, ⊤)))) := by
  have := D.affine_Y
  have := D.affine_S
  exact geometricallyIrreducible_specMap_appTop D.g D.geometrically_irreducible

/-- A prime ideal of the base generates a prime ideal of the algebra of the smooth scheme of a
one-step dévissage. -/
lemma map_isPrime_g_appTop (r : Ideal Γ(S, ⊤)) [r.IsPrime] :
    letI := (D.g.appTop).hom.toAlgebra
    (Ideal.map (algebraMap Γ(S, ⊤) Γ(D.Y, ⊤)) r).IsPrime := by
  let _ := (D.g.appTop).hom.toAlgebra
  have := D.algebraSmooth_g_appTop
  have := D.geometricallyIrreducible_specMap_algebraMap
  exact Ideal.isPrime_map_of_smooth_of_geometricallyIrreducible Γ(S, ⊤) Γ(D.Y, ⊤) r

/-- The three maps of a one-step dévissage commute on functions. -/
lemma appTop_over_base : f.appTop ≫ D.i.appTop = D.g.appTop ≫ D.π.appTop := by
  rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, D.over_base]

/-- The module on the closed subscheme of a one-step dévissage has finite global sections. -/
instance finite_sections_closedModule : Module.Finite Γ(D.Z, ⊤) Γ(D.G, ⊤) := by
  have := D.affine_Z
  have := D.quasi_coherent_G
  have := D.finite_type_G
  exact DCAG.AlgebraicGeometry.CoherentFinite.finite_sections D.G (isAffineOpen_top D.Z)

/-- The global sections of the module of a one-step dévissage are those of the module on the closed
subscheme. -/
def closedSectionsLinearEquiv :
    Γ(F, ⊤) ≃ₗ[Γ(X, ⊤)] Γ((Scheme.Modules.pushforward D.i).obj D.G, (⊤ : X.Opens)) :=
  Scheme.Modules.sectionsLinearEquiv D.module_iso ⊤

end OneStepDevissage

end AlgebraicGeometry

end
