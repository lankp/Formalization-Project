/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/InfinitaryExtensive.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.CategoryTheory.Limits.VanKampen
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Preliminaries.Categories.Limits.VanKampenCoproducts
public import Preliminaries.Tags.StacksAttribute

/-!
# Coproducts of sheaves of types are stable under pullback at any index type

Mathlib knows that a category of sheaves of types is `CategoryTheory.FinitaryExtensive`
(`CategoryTheory.SheafOfTypes.finitary_extensive`), which makes a *binary* sheaf coproduct
stable under pullback. This file removes the finiteness restriction: an arbitrary coproduct of
sheaves of types is a van Kampen colimit, so pulling it back along any morphism of sheaves
decomposes the source as a coproduct again.

This is the fact that lets a representable sheaf be split along an arbitrary coproduct of
subfunctors, which is what the algebraicity of a coproduct of algebraic spaces (Stacks 02WQ)
and the glueing of algebraic spaces along an open covering (Stacks 02WR) both need.

## Main results

* `CategoryTheory.Limits.Types.isVanKampenColimit_of_isColimit_discrete`: a colimit cofan of
  types is van Kampen, at an arbitrary index type.
* `CategoryTheory.isVanKampenColimit_of_isColimit_discrete_presheaf`: the same for presheaves
  of types.
* `CategoryTheory.Sheaf.isVanKampenColimit_of_isColimit_discrete`: the same for sheaves of
  types.
* `CategoryTheory.Sheaf.nonempty_isColimit_cofanMk_of_isPullback` and
  `CategoryTheory.Sheaf.isColimitCofanMkPullback` are the forms the geometric applications
  use: if `G` is the coproduct of the `Fᵢ` and `t : A ⟶ G` is any morphism of sheaves, then
  `A` is the coproduct of the pullbacks `Fᵢ ×_G A`. The first takes the pullback squares as
  arguments, so it does not ask for pullbacks to exist in the sheaf category and does not
  commit the caller to a particular choice of them.

## Implementation notes

The type-level step is element chasing, and both halves of it go through one characterisation
of a colimit cofan of types: a cofan is a colimit exactly when every element of the vertex is
the image of exactly one element of exactly one summand. Pullback squares of types are read on
elements the same way, through `CategoryTheory.Limits.PullbackCone.isLimitEquivBijective`.

Passing from types to presheaves is `CategoryTheory.isVanKampenColimit_of_evaluation`, and
passing from presheaves to sheaves is `CategoryTheory.IsVanKampenColimit.map_reflective`
applied to `CategoryTheory.sheafificationAdjunction`, exactly as Mathlib's
`CategoryTheory.finitaryExtensive_of_reflective` does in the binary case; the instances asked
for by that lemma are supplied by left exactness of sheafification.

The index type carries `Small.{w} I`, `w` being the universe of the values of the sheaves.
That is not an artefact: the proof compares the given cofan with the coproduct of the underlying
diagram of presheaves, and a coproduct of `Type w`-valued presheaves indexed by `I` lands in
`Type w` only when `I` is `w`-small. Nor can smallness be derived from the colimit hypothesis,
since a cofan of initial objects with initial vertex is a colimit cofan for an index type of
any size. A caller holding a larger index type must reindex along
`CategoryTheory.Discrete.equivalence (equivShrink I)` and use
`CategoryTheory.IsVanKampenColimit.whiskerEquivalence_iff`; that reindexing is done once, in
`CategoryTheory.Limits.Types.isVanKampenColimit_of_isColimit_discrete`, so every statement
below it asks only for `Small.{w} I`.

## References

* [Stacks Project, Tag 02WQ](https://stacks.math.columbia.edu/tag/02WQ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w v' v u

namespace CategoryTheory.Limits.Types

section VanKampen

/-- **An arbitrary colimit cofan of types is a van Kampen colimit.** Mathlib's
`CategoryTheory.FinitaryExtensive.isVanKampen_finiteCoproducts` gives this for a finite index
type; there is no finiteness hypothesis here, only the smallness that a coproduct of
`Type w`-valued objects needs in order to land in `Type w` again. -/
theorem isVanKampenColimit_of_isColimit_discrete {I : Type v'} [Small.{w} I]
    {F : Discrete I ⥤ Type w} {c : Cocone F} (hc : IsColimit c) : IsVanKampenColimit c := by
  refine (IsVanKampenColimit.whiskerEquivalence_iff
    (Discrete.equivalence (equivShrink.{w} I)).symm).mp ?_
  exact _root_.CategoryTheory.isVanKampenColimit_of_isColimit_discreteTypes
    ((IsColimit.whiskerEquivalenceEquiv (Discrete.equivalence (equivShrink.{w} I)).symm) hc)

end VanKampen

end CategoryTheory.Limits.Types

namespace CategoryTheory

/-! ### Van Kampen descent for coproducts of presheaves and of sheaves -/

variable {C : Type u} [Category.{v} C]

/-- **An arbitrary colimit cofan of presheaves of types is a van Kampen colimit.** -/
theorem isVanKampenColimit_of_isColimit_discrete_presheaf {I : Type v'} [Small.{w} I]
    (F : Discrete I ⥤ C ⥤ Type w) (c : Cocone F) (hc : IsColimit c) : IsVanKampenColimit c :=
  isVanKampenColimit_of_evaluation F c fun x ↦
    Types.isVanKampenColimit_of_isColimit_discrete
      (isColimitOfPreserves ((evaluation C (Type w)).obj x) hc)

/-- **An arbitrary colimit cofan of sheaves of types is a van Kampen colimit**, hence in
particular a universal one: it stays a colimit after pullback along any morphism of sheaves.
Mathlib's `CategoryTheory.SheafOfTypes.finitary_extensive` gives this for a binary coproduct;
there is no finiteness hypothesis here. -/
theorem Sheaf.isVanKampenColimit_of_isColimit_discrete (J : GrothendieckTopology C)
    [HasSheafify J (Type w)] {I : Type v'} [Small.{w} I] {F : Discrete I ⥤ Sheaf J (Type w)}
    {c : Cocone F} (hc : IsColimit c) : IsVanKampenColimit c := by
  let adj := sheafificationAdjunction J (Type w)
  have : PreservesColimitsOfSize.{w, w} (presheafToSheaf J (Type w)) :=
    adj.leftAdjoint_preservesColimits
  refine (IsVanKampenColimit.precompose_isIso_iff
    (Functor.isoWhiskerLeft F (asIso adj.counit) ≪≫ F.rightUnitor).hom).mp ?_
  refine ((isVanKampenColimit_of_isColimit_discrete_presheaf _ _
    (colimit.isColimit (F ⋙ sheafToPresheaf J (Type w)))).map_reflective adj).of_iso
    (IsColimit.uniqueUpToIso ?_ ?_)
  · exact isColimitOfPreserves (presheafToSheaf J (Type w)) (colimit.isColimit _)
  · exact (IsColimit.precomposeHomEquiv _ _).symm hc

/-- **A family of pullback squares over a coproduct of sheaves of types exhibits the source as
a coproduct.** If `G` is the coproduct of the family `Fᵢ`, if `t : A ⟶ G` is any morphism of
sheaves, and if each `Aᵢ` sits in a pullback square over `t` and `ι i`, then `A` is the
coproduct of the `Aᵢ`. The squares are supplied, so no pullbacks need exist in the sheaf
category. -/
theorem Sheaf.nonempty_isColimit_cofanMk_of_isPullback (J : GrothendieckTopology C)
    [HasSheafify J (Type w)] {I : Type v'} [Small.{w} I] {Fᵢ : I → Sheaf J (Type w)}
    {G : Sheaf J (Type w)} (ι : ∀ i, Fᵢ i ⟶ G) (hcoprod : IsColimit (Cofan.mk G ι))
    {A : Sheaf J (Type w)} (t : A ⟶ G) {Aᵢ : I → Sheaf J (Type w)} (p : ∀ i, Aᵢ i ⟶ A)
    (q : ∀ i, Aᵢ i ⟶ Fᵢ i) (hpb : ∀ i, IsPullback (p i) (q i) t (ι i)) :
    Nonempty (IsColimit (Cofan.mk A p)) :=
  (Sheaf.isVanKampenColimit_of_isColimit_discrete J hcoprod).isUniversal (Cofan.mk A p)
    (Discrete.natTrans fun i ↦ q i.as) t
    (NatTrans.ext (funext fun ⟨i⟩ ↦ (hpb i).w.symm))
    (NatTrans.Equifibered.of_discrete _) fun j ↦ hpb j.as

end CategoryTheory

end
