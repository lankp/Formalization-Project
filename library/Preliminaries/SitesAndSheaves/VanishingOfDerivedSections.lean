/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/VanishingOfDerivedSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.SectionsExact.Basic
public import Preliminaries.CohomologyOnSites.HypercohomologyEdge.EdgeMorphismOnARingedSite
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.CohomologyOnSites.Cech.RightDerivedSheafToPresheaf
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Preliminaries.MoreOnAlgebra.CyclesShortComplex
public import Preliminaries.DerivedCategories.HomotopyCategory.Adjunction
public import Preliminaries.Hypercoverings.Sites.CechNerveHomology
public import Preliminaries.CohomologyOnSites.DerivedPushforward.Existence
public import Preliminaries.CohomologyOnSites.LowerShriek.DerivedExistence
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.Pullback
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardExact
public import Preliminaries.ModulesOnSites.Sheaf.SliceRestrictionColimits
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CohomologyOnSites.PseudoCoherent.LocalNature
public import Preliminaries.ModulesOnSites.ExtensionByZeroUnitSections
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom
public import Preliminaries.Injectives.KInjective.FunctorialResolution
public import Preliminaries.Injectives.Spaltenstein.RightDerivedFunctor
public import Preliminaries.CohomologyOnSites.UnboundedDerivedFunctor.LeftTExactness
public import Preliminaries.SitesAndSheaves.VanishingOnCovering
public import Preliminaries.MoreOnAlgebra.DerivedCategory.IsZero

/-!
# A complex of abelian sheaves with no cohomology over a covering family is zero

Let `(C, J)` be a site and let `K` be an object of the unbounded derived category of abelian
sheaves on it. Suppose the derived sections `RΓ(y, K)` vanish for every `y` in a family of
objects covering every object of the site. Then `K = 0`.

This is the sheaf-theoretic half of the vanishing arguments of **Stacks 0H13** and **Stacks
0H14**: *"because every object of that site admits a covering by objects of this kind, the
cohomology sheaves vanish, hence the complex is zero"*. The hypothesis there is the vanishing of
cohomology **over objects**, i.e. of the right derived functors of sections, whereas
`library/Preliminaries/SitesAndSheaves/VanishingOnCovering.lean` turns only the vanishing of the
*sections of the cohomology sheaves* into the vanishing of the complex. The step between the two
is what this file supplies.

## How the two are bridged

The passage is *not* through the hypercohomology edge morphism `H^q(y, K) ⟶ Γ(y, H^q(K))`, which
is not an epimorphism in general: its image is the bottom step of the filtration of `H^q(y, K)`
coming from the spectral sequence of Stacks 0BKV, so its vanishing says nothing about
`Γ(y, H^q(K))`. It goes through the projection from cycles instead.

Represent `K` by a K-injective complex `I`, which is possible because the abelian sheaves form a
Grothendieck abelian category (Stacks 079P, through
`DCAG.Cohomology.Localization.enoughKInjectives`). Then `RΓ(y, K)` is the complex of sections
`Γ(y, I)`, because the unit of an unbounded right derived functor is invertible on a K-injective
complex. So the hypothesis says that each complex of abelian groups `Γ(y, I)` is acyclic, i.e.
that over `y` every cycle of `I` is a boundary. Sections over an object are left exact, so they
commute with cycles, and the projection `Z^q(I) ⟶ H^q(I)` therefore becomes the zero morphism on
sections over `y`: it factors through the `q`-th homology of `Γ(y, I)`, which is zero. A
morphism of sheaves whose sections vanish on a covering family is zero, and the projection from
cycles is an epimorphism, so `H^q(I) = 0`.

## Main results

* `CategoryTheory.Sheaf.hom_eq_zero_of_isCoveringFamily`: a morphism of sheaves is zero as soon
  as its sections over the objects of a covering family are zero.
* `DCAG.Cohomology.DerivedSectionsVanishing.map_homologyπ_eq_zero`: a left exact additive
  functor annihilates the projection from cycles in the degrees where it kills the homology of
  the image complex.

## References

* [Stacks Project, Tag 079P](https://stacks.math.columbia.edu/tag/079P)
* [Stacks Project, Tag 0BKV](https://stacks.math.columbia.edu/tag/0BKV)
* [Stacks Project, Tag 0H13](https://stacks.math.columbia.edu/tag/0H13)
* [Stacks Project, Tag 0H14](https://stacks.math.columbia.edu/tag/0H14)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.Cohomology.DerivedLowerShriek

universe w v₁ u₁ v₂ u₂

namespace CategoryTheory.Sheaf

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  {A : Type u₂} [Category.{v₂} A] [HasZeroMorphisms A]

/-- A morphism of sheaves whose sections over the sources of one covering presieve of `X` vanish
has vanishing sections over `X` itself.

Two morphisms out of the sections over `X` that agree after restriction along every arrow of a
covering presieve are equal, because a sheaf is separated for that presieve; apply this to the
morphism in question and to the zero morphism, whose restrictions agree by naturality. -/
theorem hom_app_eq_zero_of_covering {F G : Sheaf J A} (φ : F ⟶ G) {X : C} (R : Presieve X)
    (hR : Sieve.generate R ∈ J X)
    (h : ∀ ⦃Y : C⦄ ⦃f : Y ⟶ X⦄, R f → φ.hom.app (op Y) = 0) :
    φ.hom.app (op X) = 0 := by
  have hsep : Presieve.IsSeparatedFor (G.obj ⋙ coyoneda.obj (op (F.obj.obj (op X)))) R := by
    rw [Presieve.isSeparatedFor_iff_generate]
    exact (G.property _ _ hR).isSeparatedFor
  refine hsep.ext fun {Y} {f} hf => ?_
  have hnat : F.obj.map f.op ≫ φ.hom.app (op Y) = φ.hom.app (op X) ≫ G.obj.map f.op :=
    φ.hom.naturality f.op
  have hcomp : φ.hom.app (op X) ≫ G.obj.map f.op = 0 := by
    rw [← hnat, h hf, comp_zero]
  simp [Functor.comp_map, hcomp]

/-- A morphism of sheaves whose sections over the objects of a covering family vanish is
zero. -/
theorem hom_eq_zero_of_isCoveringFamily {F G : Sheaf J A} (φ : F ⟶ G) {P : ObjectProperty C}
    (hP : J.IsCoveringFamily P) (h : ∀ Y : C, P Y → φ.hom.app (op Y) = 0) :
    φ = 0 := by
  rw [Sheaf.hom_ext_iff]
  ext X
  obtain ⟨R, hR, hRP⟩ := hP X.unop
  have hX : φ.hom.app (op X.unop) = 0 :=
    hom_app_eq_zero_of_covering φ R hR fun {Y} {_} hf => h Y (hRP hf)
  simpa using hX

end CategoryTheory.Sheaf

namespace DCAG.Cohomology.DerivedSectionsVanishing

open DCAG.Cohomology.HypercohomologyEdge.HomologyComparison

section Comparison

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] {B : Type u₂} [Category.{v₂} B] [Abelian B]
  (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F]

/-- **A left exact additive functor kills the projection from cycles in the degrees where it
kills the homology of the image complex.** If the `q`-th homology of the complex `F K` vanishes,
then `F` carries the projection `Z^q(K) ⟶ H^q(K)` to the zero morphism: that projection, read
through the comparison on cycles — invertible because `F` is left exact — is the projection from
the cycles of `F K` followed by the comparison on homology, and the first factor has a zero
target. -/
theorem map_homologyπ_eq_zero (K : CochainComplex A ℤ) (q : ℤ)
    (h : IsZero (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).homology q)) :
    F.map (K.homologyπ q) = 0 := by
  have key : cyclesComparison F K q ≫ F.map (K.homologyπ q) =
      cyclesComparison F K q ≫ 0 := by
    rw [comp_zero, ← homologyπ_comp_homologyComparison F K q,
      h.eq_of_tgt (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).homologyπ q) 0,
      zero_comp]
  exact (cancel_epi (cyclesComparison F K q)).1 key

end Comparison

end DCAG.Cohomology.DerivedSectionsVanishing

end
