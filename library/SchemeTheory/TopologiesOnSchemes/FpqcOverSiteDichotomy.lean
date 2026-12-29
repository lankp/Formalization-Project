/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/FpqcOverSiteDichotomy.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.IsSheafFor
public import SchemeTheory.Descent.QuasiCoherent.PullbackSections

/-!
# Base change for the pullback-sections presheaf

The presheaf of Tag 03DS attached to a module `F` on a scheme `S` sends a scheme `T` over `S` to
`Γ(T, T.hom⁺ F)`.  If `X` is a scheme over `S`, every scheme over `X` is in particular a scheme
over `S`, and the resulting presheaf on `Over X.left` is the presheaf of Tag 03DS attached to the
base change `X.hom⁺ F` of `F` to `X.left`.  This file proves that, and deduces that the sheaf
condition for a covering family of `X` in `Over S` is the sheaf condition for the corresponding
family in `Over X.left` for the base-changed module.

This is the reduction "without loss of generality `X = S`" that both halves of Tag 03DT need: the
Zariski half and the single faithfully flat morphism of affines both concern covering families of
one object of the site, and after this reduction that object may be taken to be the base.
Combined with Stacks 01BG (`DCAG.Modules.isQuasicoherent_pullback`) the base-changed module is
again quasi-coherent, so the reduction stays inside the quasi-coherent world.

## Main definitions

* `DCAG.Sites.topUnitMap` is the map on global sections induced by the unit of the
  pullback--pushforward adjunction followed by a comparison map; it is the shape of
  `AlgebraicGeometry.pullbackSectionsMap`.

## Implementation notes

Every statement here is about `AlgebraicGeometry.PullbackSectionsPresheaf`, the structure that
packages a functor on `(Over S)ᵒᵖ` together with identifications of its values with
`Γ(T, T.hom⁺ F)` under which its maps are `AlgebraicGeometry.pullbackSectionsMap`.  Working with
the structure rather than with `AlgebraicGeometry.quasiCoherentPresheafFunctor` costs nothing and
removes the quasi-coherence hypothesis from the statements, which is not used by any of them.

Two technical points recur.  First, `Γ((Scheme.Modules.pushforward j).obj N, ⊤)` and `Γ(N, ⊤)` are
definitionally equal, but only after unfolding `AlgebraicGeometry.Scheme.Modules.pushforward`;
consequently `rw` fails on any composite in which the identification is implicit, because its
motive check runs at `implicit` transparency.  Every lemma about `DCAG.Sites.topUnitMap` is
therefore proved by rewriting the underlying morphism *of modules* — where no such identification
occurs — and concluding by `rfl`.  Second, the comparison map for a morphism `n` of `Over X.left`
depends on `n` only through `n.left` and `CategoryTheory.Over.w n`; the proof of
`DCAG.Sites.pullbackSectionsMap_baseChange` substitutes the latter, which is possible only after
the structure morphism of the source has been exposed as a variable, and that is why the lemma is
stated for `CategoryTheory.Over.mk` and `CategoryTheory.Over.homMk`.

## References

* [Stacks Project, Tag 01BG](https://stacks.math.columbia.edu/tag/01BG)
* [Stacks Project, Tag 03DS](https://stacks.math.columbia.edu/tag/03DS)
* [Stacks Project, Tag 03DT](https://stacks.math.columbia.edu/tag/03DT)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace DCAG.Sites

section Modules

variable {T T₁ T₂ : Scheme.{u}}

/-- The map on global sections attached to a morphism `j : T₁ ⟶ T₂` of schemes, a module `M` on
`T₂`, a module `N` on `T₁` and a comparison `j⁺ M ⟶ N`: the unit of the pullback--pushforward
adjunction, taken on global sections.  This is the shape of
`AlgebraicGeometry.pullbackSectionsMap`, which is the case where `N` is a pullback of a module on
a common base and the comparison is the canonical one. -/
noncomputable def topUnitMap (j : T₁ ⟶ T₂) {M : T₂.Modules} {N : T₁.Modules}
    (a : (Scheme.Modules.pullback j).obj M ⟶ N) : Γ(M, ⊤) ⟶ Γ(N, ⊤) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app M ≫
    (Scheme.Modules.pushforward j).map a).app ⊤

end Modules

section BaseChange

variable {S : Scheme.{u}} (F : S.Modules) (X : Over S)

/-- `AlgebraicGeometry.pullbackSectionsMap` is an instance of `DCAG.Sites.topUnitMap`. -/
lemma pullbackSectionsMap_eq_topUnitMap {A B : Over S} (g : A ⟶ B) :
    pullbackSectionsMap F g =
      topUnitMap g.left ((Scheme.Modules.pullbackComp g.left B.hom).hom.app F ≫
        (Scheme.Modules.pullbackCongr (Over.w g)).hom.app F) := by
  rw [topUnitMap, pullbackSectionsMap]
  exact congrArg _ (((Scheme.Modules.pullback A.hom).obj F).presheaf.map_id _)

end BaseChange

end DCAG.Sites

end
