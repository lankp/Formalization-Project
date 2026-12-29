/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/PullbackToposUnitorCoherence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedPullback.PullbackTensorAlongASiteMorphism
public import Preliminaries.ModulesOnSites.TensorUnit
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree

/-! # The module-level comparison behind the comparison of total tensor complexes

Let `f : (Sh(C), 𝒪_C) ⟶ (Sh(D), 𝒪_D)` be a morphism of ringed topoi presented by a functor `f.u`
of the underlying sites which is a morphism of sites, and let `f^*` be the pullback of sheaves of
modules attached to that presentation (`AlgebraicGeometry.RingedToposSiteHom.pullbackTopos`). The
comparison of total tensor complexes

`f^*Tot(K ⊗_{𝒪_D} L) ≅ Tot(f^*K ⊗_{𝒪_C} f^*L)`

of `DCAG.Sheaves.DerivedPullback.pullbackToposTensorTotalIso` is assembled from three
isomorphisms. This file extracts the **module-level** comparison

`f^*(A ⊗_{𝒪_D} B) ≅ f^*A ⊗_{𝒪_C} f^*B`

out of which it is built — the comparison of **Stacks 03EL** for the four-field pullback of
Stacks 03D6, transported along the identification of the two pullbacks — and proves that the
comparison of total complexes acts on the summand of bidegree `(p, q)` by it, as
`DCAG.Sheaves.DerivedPullback.ι_pullbackTensorTotalIso_hom` does for the four-field pullback.

## Main definitions

* `DCAG.Sheaves.DerivedPullback.pullbackTensorComparisonHom`: the comparison of Stacks 03EL
  `f^*(F ⊗_{𝒪_D} G) ⟶ f^*F ⊗_{𝒪_C} f^*G` for a morphism of ringed topoi, with its source and
  target ascribed so that it can be composed; see the implementation notes.

## Main results

* `DCAG.Sheaves.DerivedPullback.pullbackTensorComparisonHom_comp`: **the universal property of
  the comparison of Stacks 03EL, as a composition formula.** For every `N` and every
  `k : f^*F ⊗_{𝒪_C} f^*G ⟶ N`, the comparison followed by `k` is the preimage of `k` under the
  chain of bijections of Stacks 03EL.  The chain being injective, this turns any identity whose
  left-hand side begins with the comparison into an identity of morphisms out of
  `f^*F ⊗_{𝒪_C} f^*G`, with the comparison eliminated.
  `pullbackTensorHomEquiv_pullbackTensorComparisonHom` is the
  underlying fact that the chain carries the comparison to the identity, restated so that both
  sides are spelled one way.

## Implementation notes

**Three spellings of the structure sheaf of the source, and what they cost.** The composite that
the summandwise formula is about crosses three spellings of the sheaf of rings over which the
sheaves of `𝒪_C`-modules are taken: `AlgebraicGeometry.RingedTopos.ringSheaf X`, which is the
codomain of `AlgebraicGeometry.RingedToposSiteHom.pullbackTopos`;
`DCAG.SheafOfModules.Tensor.ringSheaf X.O`, over which
`DCAG.Sheaves.RingedToposModules.pullbackModules` and the comparison of Stacks 03EL are
stated; and `DCAG.SheafOfModules.Tensor.ringSheaf X.O`, over which the tensor bifunctor of
Tag 06YM and the whole derived development are stated. All three are
`(sheafCompose _ (forget₂ CommRingCat RingCat)).obj X.O` with a different `HasSheafCompose`
instance named, so they are equal by proof irrelevance; but they are not syntactically equal, and
that has two consequences, both of which shape this file.

*`rw` and `simp` stop working across a seam carrying two spellings.* A composite `(a ≫ b) ≫ c`
in which `b`'s target and `c`'s source are two spellings of the same object is a term in which
`rw [Category.assoc]` reports that it cannot find the pattern `(?f ≫ ?g) ≫ ?h`: matching it
means deciding the equality of the two spellings of the seam, and deciding that means unfolding
the sheaf tensor product. The two cures used here are to restate an imported lemma once in the
spelling of the goal — `ι_pullbackTensorTotalIso_hom'` — and to supply the reassociations in term
position with every argument written out, through the generic `comp_comp_of_comp_eq`, where
associativity is applied at objects that are variables.

*The kernel has a budget too.* Composing `pullbackToposTensorMap f hmos (K.X p) (L.X q)`, whose
target is `(f^*(K^p)) ⊗ (f^*(L^q))`, directly with the summand inclusion of the total complex of
the pullbacks, whose source is `((f^*K)^p) ⊗ ((f^*L)^q)`, produces an equation the *kernel*
cannot check inside its step limit — the elaborator accepts it and the declaration is then
rejected after the proof is complete. `pullbackToposTensorMapDeg` is the composite declared once
at the second spelling, which absorbs the definitional equality into a declared type.

## References

* [Stacks Project, Tag 03EL](https://stacks.math.columbia.edu/tag/03EL)
* [Stacks Project, Tag 03D6](https://stacks.math.columbia.edu/tag/03D6)
* [Stacks Project, Tag 03D7](https://stacks.math.columbia.edu/tag/03D7)
* [Stacks Project, Tag 07A4](https://stacks.math.columbia.edu/tag/07A4)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.SheafOfModules.Tensor (sheafTensor)
open DCAG.Sheaves.RingedToposModules
open DCAG.Sheaves.DerivedPullback.KFlatPullback

namespace DCAG.Sheaves.DerivedPullback

/-! ## The universal property of the comparison of Stacks 03EL -/

section Comparison

universe v₂ u₂ w₂ v₃ u₃ w₃

variable {X : RingedTopos.{v₂, u₂, w₂}} {Y : RingedTopos.{v₃, u₃, w₃}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w₂} RingCat.{w₂})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w₃} RingCat.{w₃})]
  [X.J.HasSheafCompose (forget RingCat.{w₂})] [Y.J.HasSheafCompose (forget RingCat.{w₃})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w₂})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w₃})]
  [HasWeakSheafify X.J AddCommGrpCat.{w₂}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w₂}]
  [HasWeakSheafify Y.J AddCommGrpCat.{w₃}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w₃}]
  (g : DCAG.Sheaves.RingedToposModules.RingedToposHom X Y)
  (F G : SheafOfModules.{w₃} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))

/-- **The comparison `f^*(F ⊗_{𝒪_D} G) ⟶ f^*F ⊗_{𝒪_C} f^*G` of Stacks 03EL, with its source and
target ascribed**, namely as the preimage of the identity under the chain of bijections
`DCAG.SheafOfModules.pullbackTensorHomEquiv`.

This is `(DCAG.SheafOfModules.pullbackTensorIso g).hom.app (F, G)` — see
`pullbackTensorComparisonHom_eq` — and the ascription is the only difference. It is forced rather
than chosen: the target of `Iso.hom.app` is obtained by composing the product of the
pullback functors with `Functor.uncurry.obj (sheafTensor X.O)`, while the expressions composed
with it use the native object `((sheafTensor X.O).obj _).obj _`. These
are definitionally equal only at *default* transparency, so a goal carrying both is not
type-correct at `implicit` transparency; `Equiv.apply_symm_apply` applied to the second form in a
goal written in the first does not merely fail to rewrite, it exhausts the unifier's recursion
budget.  Declaring the morphism once at the second spelling absorbs that definitional equality
into a declared type. -/
def pullbackTensorComparisonHom :
    (g.pullbackModules).obj
        (((sheafTensor.{u₃, v₃, w₃, w₃, w₃} Y.O).obj F).obj G) ⟶
      ((sheafTensor.{u₂, v₂, w₂, w₂, w₂} X.O).obj
          ((g.pullbackModules).obj F)).obj ((g.pullbackModules).obj G) :=
  (DCAG.SheafOfModules.pullbackTensorHomEquiv g F G
      (((sheafTensor.{u₂, v₂, w₂, w₂, w₂} X.O).obj
          ((g.pullbackModules).obj F)).obj ((g.pullbackModules).obj G))).symm
    (𝟙 (((sheafTensor.{u₂, v₂, w₂, w₂, w₂} X.O).obj
          ((g.pullbackModules).obj F)).obj ((g.pullbackModules).obj G)))

/-- **The chain of bijections of Stacks 03EL carries the comparison to the identity.**  This is
`DCAG.SheafOfModules.pullbackTensorIso_hom_app` with both sides of the chain spelled the same
way, which is what makes it usable by `rw`. -/
lemma pullbackTensorHomEquiv_pullbackTensorComparisonHom :
    DCAG.SheafOfModules.pullbackTensorHomEquiv g F G
        (((sheafTensor.{u₂, v₂, w₂, w₂, w₂} X.O).obj
          ((g.pullbackModules).obj F)).obj ((g.pullbackModules).obj G))
      (pullbackTensorComparisonHom g F G) = 𝟙 _ :=
  Equiv.apply_symm_apply _ _

/-- **The universal property of the comparison of Stacks 03EL, as a composition formula:** for
every sheaf of `𝒪_C`-modules `N` and every `k : f^*F ⊗_{𝒪_C} f^*G ⟶ N`, the comparison followed
by `k` is the preimage of `k` under the chain of bijections of Stacks 03EL.

`DCAG.SheafOfModules.pullbackTensorIso` is produced by
`CategoryTheory.Functor.natIsoOfHomEquiv` out of `DCAG.SheafOfModules.pullbackTensorHomEquiv`,
which characterises it as the morphism the chain carries to the identity. This formula says that
*every* morphism out of `f^*(F ⊗ G)` which factors through the comparison is determined by its
second factor: the chain of bijections being injective, an identity whose left-hand side is a
composite starting with the comparison is equivalent to an identity of morphisms
`f^*F ⊗_{𝒪_C} f^*G ⟶ N`, with the comparison eliminated. -/
lemma pullbackTensorComparisonHom_comp
    {N : SheafOfModules.{w₂} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)}
    (k : ((sheafTensor.{u₂, v₂, w₂, w₂, w₂} X.O).obj
          ((g.pullbackModules).obj F)).obj ((g.pullbackModules).obj G) ⟶ N) :
    pullbackTensorComparisonHom g F G ≫ k =
      (DCAG.SheafOfModules.pullbackTensorHomEquiv g F G N).symm k := by
  apply (DCAG.SheafOfModules.pullbackTensorHomEquiv g F G N).injective
  exact ((DCAG.SheafOfModules.pullbackTensorHomEquiv_naturality g F G
    (pullbackTensorComparisonHom g F G) k).trans
      ((congrArg (fun morphism => morphism ≫ k)
        (pullbackTensorHomEquiv_pullbackTensorComparisonHom g F G)).trans
          (Category.id_comp k))).trans
    ((DCAG.SheafOfModules.pullbackTensorHomEquiv g F G N).apply_symm_apply k).symm

end Comparison

end DCAG.Sheaves.DerivedPullback

end
