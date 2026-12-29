/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/ModulesOnACategory/CartesianEnlargementOfSubcomplexes.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.ModulesOnACategory.CartesianEnlargement
public import Preliminaries.CohomologyOnSites.ModulesOnACategory.DerivedBaseChangeOfSections
public import Preliminaries.MoreOnAlgebra.DerivedCategory.SubcomplexEnlargement.BoundedSubcomplexes
public import Preliminaries.MoreOnAlgebra.DerivedCategory.SubcomplexEnlargement.DerivedBaseChangeHomology
public import Preliminaries.MoreOnAlgebra.DerivedCategory.SubcomplexEnlargement.UnionOfSubcomplexes
public import Preliminaries.MoreOnAlgebra.DerivedCategory.SubcomplexEnlargement.CompatibleEnlargements

/-!
# The sections of an iterated enlargement, over one object of the site

Let `C` be a category, regarded as a site with the chaotic topology, and let `O` be a presheaf of
rings on `C`. The enlargement claim behind conclusion (1) of Stacks 0GYZ enlarges a small
subcomplex `S^• ⊆ F^•` in stages `S^• = G_0^• ⊆ G_1^• ⊆ ⋯` and takes `H^•` to be their union;
`QuasiCoherentEquivalence.exists_iterated_enlargement_containing_sections` runs that iteration.
What has then to be checked of `H^•` is a statement about its *sections*: for every morphism
`U → V` of `C` the comparison `H^•(V) ⊗^L_{O(V)} O(U) ⟶ H^•(U)` is an isomorphism in `D(O(U))`.

This file supplies the step that turns the union into a colimit of sections: over each object of
`C` the complex of sections of `H^•` is the filtered colimit of the complexes of sections of the
stages. That is what makes
`DCAG.SubcomplexEnlargement.derivedBaseChangeHomology_preservesFilteredColimits_ulift` and
`DCAG.SubcomplexEnlargement.isIso_colimMap_of_stagewise` applicable to the comparison at `H^•`.

## Main definitions

* `DCAG.ModulesOnACategory.QuasiCoherentEquivalence.sectionsComplexFunctor`: evaluation at an
  object of `C`, on complexes of `O`-modules.
* `DCAG.ModulesOnACategory.QuasiCoherentEquivalence.stageSectionsMap` and
  `DCAG.ModulesOnACategory.QuasiCoherentEquivalence.unionSectionsMap`: the maps of the chain and
  the maps into the union, over an object of `C`.

## Main results

* `DCAG.ModulesOnACategory.QuasiCoherentEquivalence.mono_sectionsComplexFunctor_map`: taking
  sections preserves monomorphisms of complexes of `O`-modules.

* `DCAG.ModulesOnACategory.QuasiCoherentEquivalence.comp_stageMap_eq`: the stages of an iterated
  enlargement factor through one another compatibly with their maps into the union.

## Implementation notes

The iteration returns the maps `k_n : G_n^• ⟶ H^•` into the union and the maps
`p_n : G_n^• ⟶ G_{n+1}^•` of the chain separately, compatibly with the inclusions
`γ_n : G_n^• ⟶ F^•`; that `p_n` followed by `k_{n+1}` is `k_n` is not among them, and is obtained
by cancelling the monomorphism `H^• ⟶ F^•`. That identity is the compatibility hypothesis of
`DCAG.SubcomplexEnlargement.isColimit_familyCocone_sequence`, whose other hypothesis, that the
degreewise images of the stages exhaust the union, is returned by the iteration verbatim.

The evaluated maps are named rather than written out, because the index `q` of the chain occurs in
`DCAG.SubcomplexEnlargement.sequenceRangeFamily_monotone` only inside its hypothesis and so is
not inferable from a placeholder. Evaluation at an object of `C` is exact and commutes with the
formation of complexes, so beyond naming nothing has to be transported.

The colimit is indexed by `ULift ℕ` rather than `ℕ`, as it must be: the shape of a colimit in
`ModuleCat.{max u v r w}` lives in `Type (max u v r w)`.

The diagram whose colimit is taken is the one of the degreewise *images* of the stages, not the one
of the stages themselves. `stageSectionsRangeIso` identifies the two stagewise, the maps into the
union being monomorphisms, so the comparison map of sections at a stage transports to its image by
conjugation; what is next needed of the union, that the comparison at it is the colimit of the
comparisons at the stages, is to be obtained that way. Restating the colimit over the diagram of
the stages instead was tried and abandoned: it asks for `Mono` of a leg of an arbitrary cocone,
which reaches the category of complexes by a different path from the one
`DCAG.SubcomplexEnlargement.toRangeFamily_isIso` wants.

Two instance facts cost a build each and are worth knowing. `toRangeFamily_isIso` is a *file-local*
instance where it is proved, so outside that file it has to be applied by hand. And applying it by
hand through a `haveI` whose type is written out does not work: the `IsIso (toRangeFamily …)` so
ascribed and the one `asIso` elaborates print identically and are not the same term, so the
instance is not found. Passing it positionally, `@asIso _ _ _ _ f (toRangeFamily_isIso _)`, lets
the map be elaborated once and ends it.

## References

* [Stacks Project, Tag 0GYZ](https://stacks.math.columbia.edu/tag/0GYZ)
* [Stacks Project, Tag 0GYI](https://stacks.math.columbia.edu/tag/0GYI)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace DCAG.ModulesOnACategory.QuasiCoherentEquivalence

universe w u v r

variable {C : Type u} [Category.{v} C]

/-- Evaluation at an object of `C`, on complexes of `O`-modules: the complex of sections. -/
public abbrev sectionsComplexFunctor (O : Cᵒᵖ ⥤ RingCat.{r}) (V : Cᵒᵖ) :
    CochainComplex (PresheafOfModules.{max u v r w} O) ℤ ⥤
      CochainComplex (ModuleCat.{max u v r w} (O.obj V)) ℤ :=
  (PresheafOfModules.evaluation.{max u v r w} O V).mapHomologicalComplex (ComplexShape.up ℤ)

variable {O : Cᵒᵖ ⥤ RingCat.{r}}

/-- **Taking sections preserves monomorphisms of complexes.** A monomorphism of complexes of
`O`-modules is degreewise a monomorphism, evaluation of a complex in one degree preserving finite
limits, and evaluation of a presheaf of modules over an object of `C` preserves them too; so the
induced map of complexes of sections is again a monomorphism.

This is what makes the degreewise images of the stages of an iterated enlargement isomorphic to the
stages themselves, through `DCAG.SubcomplexEnlargement.toRangeFamily_isIso`, and hence what lets
the comparison maps of the stages be transported to the diagram whose colimit is the union. -/
public lemma mono_sectionsComplexFunctor_map
    {P Q : CochainComplex (PresheafOfModules.{max u v r w} O) ℤ} (φ : P ⟶ Q) [Mono φ] (V : Cᵒᵖ) :
    Mono ((sectionsComplexFunctor.{w} O V).map φ) := by
  refine HomologicalComplex.mono_of_mono_f _ (fun i => ?_)
  have : Mono (φ.f i) :=
    inferInstanceAs (Mono ((HomologicalComplex.eval (PresheafOfModules.{max u v r w} O)
      (ComplexShape.up ℤ) i).map φ))
  exact inferInstanceAs
    (Mono ((PresheafOfModules.evaluation.{max u v r w} O V).map (φ.f i)))

/-- **The stages of an iterated enlargement factor through one another.** The iteration returns
the maps of the chain and the maps into the union separately, each compatible with the inclusions
into the ambient complex; composing a step of the chain with the next map into the union gives the
previous one, because the inclusion of the union is a monomorphism. -/
public lemma comp_stageMap_eq {F H : CochainComplex (PresheafOfModules.{max u v r w} O) ℤ}
    {G : ℕ → CochainComplex (PresheafOfModules.{max u v r w} O) ℤ}
    (h : H ⟶ F) [Mono h] (γ : ∀ n, G n ⟶ F) (p : ∀ n, G n ⟶ G (n + 1)) (k : ∀ n, G n ⟶ H)
    (hp : ∀ n, p n ≫ γ (n + 1) = γ n) (hk : ∀ n, k n ≫ h = γ n) (n : ℕ) :
    p n ≫ k (n + 1) = k n := by
  rw [← cancel_mono h, Category.assoc, hk (n + 1), hp n, hk n]

section Stages

variable {F H : CochainComplex (PresheafOfModules.{max u v r w} O) ℤ}
  {G : ℕ → CochainComplex (PresheafOfModules.{max u v r w} O) ℤ}

/-- A step of the chain of stages, over an object of `C`. -/
public abbrev stageSectionsMap (p : ∀ n, G n ⟶ G (n + 1)) (V : Cᵒᵖ) (n : ℕ) :
    (sectionsComplexFunctor.{w} O V).obj (G n) ⟶ (sectionsComplexFunctor.{w} O V).obj (G (n + 1)) :=
  (sectionsComplexFunctor.{w} O V).map (p n)

/-- The map of a stage into the union, over an object of `C`. -/
public abbrev unionSectionsMap (k : ∀ n, G n ⟶ H) (V : Cᵒᵖ) (n : ℕ) :
    (sectionsComplexFunctor.{w} O V).obj (G n) ⟶ (sectionsComplexFunctor.{w} O V).obj H :=
  (sectionsComplexFunctor.{w} O V).map (k n)

/-- **The maps of the stages into the union are monomorphisms over each object of `C`.** A stage
maps into the union compatibly with the inclusions into the ambient complex, so it is a
monomorphism as soon as its inclusion is, and `mono_sectionsComplexFunctor_map` carries that to the
sections.

That the inclusions `γ_n` of the stages are monomorphisms is a hypothesis here rather than a
consequence of the rest: only the ranges of the composites enter the union, so nothing in the
chain forces it. It is among the conclusions of
`exists_iterated_enlargement_containing_sections`, `BoundedSubcomplex` carrying the monomorphy of
its inclusion. -/
public lemma mono_unionSectionsMap {H' : CochainComplex (PresheafOfModules.{max u v r w} O) ℤ}
    (h : H' ⟶ F) (γ : ∀ n, G n ⟶ F) (k : ∀ n, G n ⟶ H') (hγ : ∀ n, Mono (γ n))
    (hk : ∀ n, k n ≫ h = γ n) (V : Cᵒᵖ) (n : ℕ) :
    Mono (unionSectionsMap.{w} k V n) := by
  have := hγ n
  have : Mono (k n) := mono_of_mono_fac (hk n)
  exact mono_sectionsComplexFunctor_map.{w} (k n) V

variable (h : H ⟶ F) [Mono h] (γ : ∀ n, G n ⟶ F) (p : ∀ n, G n ⟶ G (n + 1)) (k : ∀ n, G n ⟶ H)
  (hp : ∀ n, p n ≫ γ (n + 1) = γ n) (hk : ∀ n, k n ≫ h = γ n)

include hp hk

/-- The stages factor through one another over each object of `C`. -/
public lemma comp_unionSectionsMap_eq (V : Cᵒᵖ) (n : ℕ) :
    stageSectionsMap.{w} p V n ≫ unionSectionsMap.{w} k V (n + 1) = unionSectionsMap.{w} k V n := by
  rw [← Functor.map_comp, comp_stageMap_eq.{w} h γ p k hp hk n]

end Stages

end DCAG.ModulesOnACategory.QuasiCoherentEquivalence

end
