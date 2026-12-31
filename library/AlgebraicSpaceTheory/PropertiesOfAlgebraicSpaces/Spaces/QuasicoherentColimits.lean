/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasicoherentColimits.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Limits.Shapes.CombinedProducts
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.CategoryTheory.ObjectProperty.Kernels
public import Preliminaries.ModulesOnSites.Colimits
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentCokernels

/-!
# Colimits of quasi-coherent modules

A property of objects of a preadditive category that is closed under coproducts and cokernels is
closed under colimits. In particular quasi-coherent modules on a site are closed under colimits as
soon as they are closed under direct sums and cokernels.

## Main results

* `CategoryTheory.ObjectProperty.isClosedUnderColimitsOfShape_of_coproducts`: a property closed
  under coproducts and cokernels is closed under colimits.
* `SheafOfModules.isClosedUnderColimitsOfShape_isQuasicoherentOnSite_of_coproducts`: the case of
  quasi-coherent modules on a site.

## References

* [Stacks Project, Tag 03M1](https://stacks.math.columbia.edu/tag/03M1)
* [Stacks Project, Tag 0GNB](https://stacks.math.columbia.edu/tag/0GNB)
* [Stacks Project, Tag 002P](https://stacks.math.columbia.edu/tag/002P)
* [Stacks Project, Tag 077V](https://stacks.math.columbia.edu/tag/077V)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive

universe u v r m w w'

namespace CategoryTheory.ObjectProperty

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCokernels C] (P : ObjectProperty C)
  [P.IsClosedUnderIsomorphisms] [P.IsClosedUnderCokernels]

/-- Let `P` be a property of objects of a preadditive category that is closed under isomorphisms,
cokernels and the coproducts indexed by the objects and by the morphisms of a small category `K`.
Then `P` is closed under colimits of shape `K`. -/
theorem isClosedUnderColimitsOfShape_of_small (K : Type w) [SmallCategory K]
    [HasColimitsOfShape (Discrete K) C]
    [HasColimitsOfShape (Discrete (Σ p : K × K, p.1 ⟶ p.2)) C]
    [P.IsClosedUnderColimitsOfShape (Discrete K)]
    [P.IsClosedUnderColimitsOfShape (Discrete (Σ p : K × K, p.1 ⟶ p.2))] :
    P.IsClosedUnderColimitsOfShape K := by
  have : HasCoequalizers C := hasCoequalizers_of_hasCokernels
  refine IsClosedUnderColimitsOfShape.mk' ?_
  rintro _ ⟨D, hD⟩
  have h1 : P (∐ fun f : Σ p : K × K, p.1 ⟶ p.2 ↦ D.obj f.1.1) :=
    P.prop_colimit (Discrete.functor _) fun _ ↦ hD _
  have h2 : P (∐ fun k ↦ D.obj k) := P.prop_colimit (Discrete.functor _) fun _ ↦ hD _
  set s : (∐ fun f : Σ p : K × K, p.1 ⟶ p.2 ↦ D.obj f.1.1) ⟶ (∐ fun k ↦ D.obj k) :=
    Sigma.desc fun f ↦ D.map f.2 ≫ colimit.ι (Discrete.functor D.obj) ⟨f.1.2⟩ with hsdef
  set t : (∐ fun f : Σ p : K × K, p.1 ⟶ p.2 ↦ D.obj f.1.1) ⟶ (∐ fun k ↦ D.obj k) :=
    Sigma.desc fun f ↦ colimit.ι (Discrete.functor D.obj) ⟨f.1.1⟩ with htdef
  have h3 : P (cokernel (s - t)) := P.prop_cokernel _ h1 h2
  have e1 : colimit D ≅ coequalizer s t :=
    colimit.isoColimitCocone (colimitCoconeOfCoequalizerAndCoproduct D)
  have e2 : coequalizer s t ≅ cokernel (s - t) :=
    IsColimit.coconePointUniqueUpToIso (coequalizerIsCoequalizer s t)
      (isColimitCoforkOfCokernelCofork (cokernelIsCokernel (s - t)))
  exact P.prop_of_iso (e1.trans e2).symm h3

/-- A property of objects of a preadditive category that is closed under isomorphisms, cokernels and
coproducts is closed under colimits. -/
theorem isClosedUnderColimitsOfShape_of_coproducts (K : Type w) [Category.{w'} K]
    [HasCoproducts.{max w w'} C]
    (hsum : ∀ I : Type (max w w'), P.IsClosedUnderColimitsOfShape (Discrete I)) :
    P.IsClosedUnderColimitsOfShape K := by
  have h1 := hsum (AsSmall.{w} K)
  have h2 := hsum (Σ p : AsSmall.{w} K × AsSmall.{w} K, p.1 ⟶ p.2)
  have h3 := isClosedUnderColimitsOfShape_of_small P (AsSmall.{w} K)
  exact IsClosedUnderColimitsOfShape.of_equivalence (AsSmall.equiv.symm (C := K))

end CategoryTheory.ObjectProperty

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{r}}
  [HasWeakSheafify J AddCommGrpCat.{m}] [J.WEqualsLocallyBijective AddCommGrpCat.{m}]

variable (R) in
/-- Quasi-coherent modules on a site are closed under colimits of shape `K` as soon as they are
closed under direct sums and cokernels. -/
theorem isClosedUnderColimitsOfShape_isQuasicoherentOnSite_of_coproducts
    (K : Type w) [Category.{w'} K]
    [HasCoproducts.{max w w'} (SheafOfModules.{m} R)]
    (hsum : ∀ I : Type (max w w'),
      (isQuasicoherentOnSite.{u, v, r, m} R).IsClosedUnderColimitsOfShape (Discrete I))
    (hcoker : (isQuasicoherentOnSite.{u, v, r, m} R).IsClosedUnderCokernels) :
    (isQuasicoherentOnSite.{u, v, r, m} R).IsClosedUnderColimitsOfShape K :=
  have := hcoker
  ObjectProperty.isClosedUnderColimitsOfShape_of_coproducts _ K hsum

end SheafOfModules

end
