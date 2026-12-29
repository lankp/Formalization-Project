/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/CechNerveHomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicTopology.CechNerve
public import Mathlib.AlgebraicTopology.ExtraDegeneracy
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.CategoryTheory.Adjunction.Whiskering
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.CategoryTheory.Sites.Localization
public import Mathlib.CategoryTheory.Sites.Subsheaf
public import Preliminaries.Tags.StacksAttribute

/-!
# Homology of the Čech nerve of a locally surjective morphism of presheaves of sets

Let `C` be a site, `J` a Grothendieck topology on it, and `f : F ⟶ G` a morphism of presheaves
of sets on `C` which is *locally surjective*, i.e. surjective after sheafification.  Let `K` be
the simplicial presheaf whose `n`-th term is the `(n + 1)`-st fibre product of `F` over `G`,
that is Mathlib's `CategoryTheory.Arrow.cechNerve`.  Applying the free abelian sheaf functor
degreewise and taking the associated alternating face map complex gives the homology sheaves
`H_n(K)`.  This file proves that `H_n(K) = 0` for `n > 0` and that the augmentation identifies
`H_0(K)` with the free abelian sheaf `**Z**_G^♯` on the target.

## Main definitions

* `CategoryTheory.Presheaf.freeAbelian` and `CategoryTheory.Presheaf.freeAbelianSheaf` are the
  free abelian presheaf and free abelian sheaf functors `ℱ ↦ **Z**_ℱ`, `ℱ ↦ **Z**_ℱ^♯`, together
  with their adjunctions `CategoryTheory.Presheaf.freeAbelianAdj`,
  `CategoryTheory.Presheaf.freeAbelianSheafAdj`.
* `CategoryTheory.SimplicialObject.freeAbelianSheafComplexFunctor`,
  `CategoryTheory.SimplicialObject.sheafHomologyFunctor` and
  `CategoryTheory.SimplicialObject.sheafHomology` are the complex `s(**Z**_K^♯)` of a simplicial
  presheaf of sets and its homology sheaves (Stacks Project, Tag 01GB).
* `AlgebraicTopology.AlternatingFaceMapComplex.arrowMkεIsoOfIso` and
  `AlgebraicTopology.AlternatingFaceMapComplex.arrowMkεMapIso` transport the augmentation `ε`
  along an isomorphism of augmented simplicial objects, resp. along an additive functor.

## Main results

* `CategoryTheory.Presheaf.isIso_freeAbelianSheaf_map_of_W`: the free abelian sheaf functor
  inverts the morphisms of presheaves of sets which become isomorphisms after sheafification.

## Implementation notes

The universe `w` of the presheaves of sets is kept independent of the universes `u`, `v` of the
site: nothing here fixes `w = max u v`.  Consequently the sheafification of *type*-valued
presheaves is never used (Mathlib only provides it for `Type (max u v)`); the only sheafification
hypothesis is the one the statement needs, `HasSheafify J AddCommGrpCat.{w}`, and it already
carries left exactness of `presheafToSheaf` as part of its definition, which is what makes the
comparison between presheaf homology and sheaf homology work.

Degree-zero homology is identified with `**Z**_G^♯` by `HomologicalComplex.homologyMap` of the
augmentation followed by `HomologicalComplex.singleObjHomologySelfIso`, because that form makes
the comparison with the quasi-isomorphism statement immediate.  The alternative presentation,
`HomologicalComplex.homologyι` followed by a `HomologicalComplex.descOpcycles` out of
`HomologicalComplex.opcycles`, is proved equal to it in
`cechNerveSheafHomologyZeroAugmentation_eq_homologyι_descOpcycles`.

In that comparison the degree-zero augmentation is taken as a *variable* `k` together with a
hypothesis `hk` pinning it down, rather than written out.  This is forced, not cosmetic: the
spelled-out term `(freeAbelianSheaf J).map (WidePullback.base _)` only has the type required of
an argument of `descOpcycles` after semireducible unfolding of
`SimplicialObject.freeAbelianSheafComplexFunctor`, so every `rw` whose motive abstracts it is
rejected by the type-correctness check at `implicit` transparency.  With `k` a local hypothesis
all the intermediate terms are typed syntactically as required.  For the same reason `hk` is
stated as an equation of morphisms into `**Z**_G^♯` itself —
postcomposed with `HomologicalComplex.singleObjXSelf` — rather than into the degree-zero term of
the complex concentrated there.

## References

* [Stacks Project, Tag 01GB](https://stacks.math.columbia.edu/tag/01GB)
* [Stacks Project, Tag 01GC](https://stacks.math.columbia.edu/tag/01GC)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe t w' w v' v u' u

namespace CategoryTheory.Presheaf

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

/-- The free abelian presheaf functor `ℱ ↦ **Z**_ℱ`: apply the free abelian group functor
sectionwise. -/
noncomputable abbrev freeAbelian : (Cᵒᵖ ⥤ Type w) ⥤ (Cᵒᵖ ⥤ AddCommGrpCat.{w}) :=
  (Functor.whiskeringRight Cᵒᵖ (Type w) AddCommGrpCat.{w}).obj AddCommGrpCat.free

/-- The underlying presheaf of sets of a presheaf of abelian groups. -/
@[sga "4 I 5.8.0" "special case"]
noncomputable abbrev forgetAbelian : (Cᵒᵖ ⥤ AddCommGrpCat.{w}) ⥤ (Cᵒᵖ ⥤ Type w) :=
  (Functor.whiskeringRight Cᵒᵖ AddCommGrpCat.{w} (Type w)).obj (forget AddCommGrpCat.{w})

/-- The free abelian presheaf functor is left adjoint to the underlying-presheaf-of-sets
functor. -/
@[sga "4 I 5.8.2" "special case"]
noncomputable def freeAbelianAdj :
    (freeAbelian : (Cᵒᵖ ⥤ Type w) ⥤ (Cᵒᵖ ⥤ AddCommGrpCat.{w})) ⊣ forgetAbelian :=
  AddCommGrpCat.adj.whiskerRight Cᵒᵖ

variable [HasSheafify J AddCommGrpCat.{w}]

/-- The free abelian sheaf functor `ℱ ↦ **Z**_ℱ^♯`. -/
noncomputable def freeAbelianSheaf : (Cᵒᵖ ⥤ Type w) ⥤ Sheaf J AddCommGrpCat.{w} :=
  freeAbelian ⋙ presheafToSheaf J AddCommGrpCat.{w}

/-- The free abelian sheaf functor is left adjoint to the functor taking a sheaf of abelian
groups to its underlying presheaf of sets. -/
noncomputable def freeAbelianSheafAdj :
    freeAbelianSheaf.{w} J ⊣ sheafToPresheaf J AddCommGrpCat.{w} ⋙ forgetAbelian :=
  freeAbelianAdj.comp (sheafificationAdjunction J AddCommGrpCat.{w})

/-- The free abelian sheaf functor inverts the morphisms of presheaves of sets which become
isomorphisms after sheafification. -/
lemma isIso_freeAbelianSheaf_map_of_W {F G : Cᵒᵖ ⥤ Type w} (f : F ⟶ G) (hf : J.W f) :
    IsIso ((freeAbelianSheaf J).map f) := by
  refine isIso_of_coyoneda_map_bijective _ (fun S ↦ ?_)
  have hS : IsSheaf J ((sheafToPresheaf J AddCommGrpCat.{w} ⋙ forgetAbelian).obj S) :=
    ((sheafCompose J (forget AddCommGrpCat.{w})).obj S).property
  have key : (fun (g : (freeAbelianSheaf J).obj G ⟶ S) ↦ (freeAbelianSheaf J).map f ≫ g) =
      ((freeAbelianSheafAdj J).homEquiv F S).symm ∘ (fun h ↦ f ≫ h) ∘
        ((freeAbelianSheafAdj J).homEquiv G S) := by
    funext g
    simp only [Function.comp_apply, ← (freeAbelianSheafAdj J).homEquiv_naturality_left,
      Equiv.symm_apply_apply]
  rw [key]
  exact ((freeAbelianSheafAdj J).homEquiv F S).symm.bijective.comp
    ((hf _ hS).comp ((freeAbelianSheafAdj J).homEquiv G S).bijective)

end CategoryTheory.Presheaf
