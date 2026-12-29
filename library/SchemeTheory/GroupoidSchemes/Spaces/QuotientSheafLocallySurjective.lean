/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuotientSheafLocallySurjective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import SchemeTheory.GroupoidSchemes.Relations.PreRelations
public import SchemeTheory.GroupoidSchemes.Spaces.QuotientSheaf

/-!
# Local surjectivity of the maps out of and between quotient sheaves

The quotient sheaf `U/R` of a pre-relation is the sheafification of a pointwise coequalizer,
so the canonical projection from the functor of points of `U` is a surjection of sheaves. This
file records that, and draws the consequence for a morphism of pre-relations: if the induced
map on the functors of points of the two bases is a surjection of sheaves, then so is the
induced map of quotient sheaves.

Specialised to the restriction `j' : R' → U' ×_S U'` of a pre-relation `j : R → U ×_S U`
along `g : U' → U`, this is the second half of Groupoids, Lemma **045Z**: *if `g` defines a
surjection `h_{U'} → h_U` of sheaves in the `τ`-topology, then `U'/R' → U/R` is surjective.*
The first half of that lemma — injectivity of `U'/R' → U/R`, which holds with no hypothesis on
`g` — is **not** proved here; see the implementation notes.

## Implementation notes

The argument is the source's own, and it is formal. The projection onto the quotient sheaf is
locally surjective for *any* topology by
`DCAG.Groupoids.isLocallySurjective_toQuotientSheaf`, and local surjectivity is stable under
composition and is inherited by the second factor of a locally surjective composite. The square
`DCAG.Groupoids.toQuotientSheaf_comp_quotientSheafMap` turns the hypothesis on the bases into
the conclusion by exactly that last step.

Presheaves of sets are taken in `Type u`, the universe of morphisms of `S`-schemes, and the
site at `C : Type u` with `Category.{u} C`; the big and small Zariski, étale, fppf, smooth and
syntomic sites of schemes in universe `u` all satisfy this, so no site of interest is
excluded.

**The injectivity half of 045Z is not here, and it is not a short step.** It rests on Groupoids,
Lemma **045Y** — that two `T`-valued points of `U` agree in `(U/R)(T)` exactly when they are
`τ`-locally related by `R` — and nothing in this development describes a *section* of a quotient
sheaf: `SchemeTheory.GroupoidSchemes.Spaces.QuotientSheaf` proves only the universal property.
Supplying 045Y needs a local description of `toSheafify` applied to a pointwise coequalizer of
presheaves of types, which is absent here and in Mathlib. The surjectivity half proved below is
independent of it, which is why it can be separated out at all.

The hypothesis is taken as local surjectivity of the map on functors of points, which is the
source's primary formulation ("if `g` defines a surjection `h_{U'} → h_U` of sheaves in the
`τ`-topology"). The source's parenthetical sufficient condition — that `{g : U' → U}` be a
`τ`-covering, by Sites, Lemma **00WT** — is not discharged here, because it needs the comparison
between coverings of the site of schemes and the Grothendieck topology `J`, which is a property
of the presentation `F` and not of the quotient-sheaf construction.

No Stacks tag attribute is placed on anything in this file, for 045Z or for 02VG or 02VF.
Tag **045Z** belongs to Groupoids, Chapter 39; the declarations are left unregistered here —
and in any case only one of that tag's two conclusions is proved here, so the tag would not
be earned by this file alone.

## References

* [Stacks Project, Tag 045Z](https://stacks.math.columbia.edu/tag/045Z)
* [Stacks Project, Tag 045Y](https://stacks.math.columbia.edu/tag/045Y)
* [Stacks Project, Tag 02VG](https://stacks.math.columbia.edu/tag/02VG)
* [Stacks Project, Tag 02V8](https://stacks.math.columbia.edu/tag/02V8)
* [Stacks Project, Tag 00WT](https://stacks.math.columbia.edu/tag/00WT)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.Groupoids

variable {S : Scheme.{u}} {C : Type u} [Category.{u} C]

section Restrict

variable {R U U' : Over S} (j : PreRelation R U) (g : U' ⟶ U)

/-- The second projection out of the restriction of a pre-relation along `g` is a morphism of
pre-relations over `g`, on source maps. -/
theorem restrict_pullback_snd_source :
    pullback.snd (prod.map g g) j ≫ j.source =
      (AlgebraicGeometry.PreRelation.restrict j g).source ≫ g := by
  dsimp only [PreRelation.source, AlgebraicGeometry.PreRelation.restrict]
  rw [← Category.assoc, ← pullback.condition, Category.assoc, prod.map_snd, Category.assoc]

/-- The second projection out of the restriction of a pre-relation along `g` is a morphism of
pre-relations over `g`, on target maps. -/
theorem restrict_pullback_snd_target :
    pullback.snd (prod.map g g) j ≫ j.target =
      (AlgebraicGeometry.PreRelation.restrict j g).target ≫ g := by
  dsimp only [PreRelation.target, AlgebraicGeometry.PreRelation.restrict]
  rw [← Category.assoc, ← pullback.condition, Category.assoc, prod.map_fst, Category.assoc]

end Restrict

end DCAG.Groupoids

end
