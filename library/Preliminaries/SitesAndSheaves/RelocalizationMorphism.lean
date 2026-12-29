/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/RelocalizationMorphism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.LocallyCartesianClosed.Over
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoi
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over

/-! # Relocalizing a morphism of topoi: the morphism `f_c : E/U ⟶ D/V`

Let `f : E ⟶ D` be a morphism of topoi, let `V` be an object of `D`, let `U` be an object of `E`
and let `c : U ⟶ f⁻¹V`.  Stacks 04IN assembles, out of results already in the theory, the
commutative diagram of topoi

```
  E/U --j_U--> E
   |f_c        |f
  D/V --j_V--> D
```

together with three further assertions: that `f_c` factors as `f' ∘ j_{U/f⁻¹V}`, where `f'` is
the morphism of Stacks 04H1 (03CF) and `j_{U/f⁻¹V}` is the relocalization morphism of
Stacks 03EH; that

```
  (f_c)⁻¹(H --φ--> V) = (f⁻¹H ×_{f⁻¹φ, f⁻¹V, c} U ⟶ U) ;
```

and that these morphisms are compatible with further data `b : V' ⟶ V`, `a : U' ⟶ U`,
`c' : U' ⟶ f⁻¹V'` satisfying `c' ≫ f⁻¹b = a ≫ c`.

Stacks states the lemma for a morphism of *sites*, so that `U` and `V` are objects of the two
sites and `E/U`, `D/V` are the topoi `Sh(C/U)`, `Sh(D/V)` identified with the slices
`Sh(C)/h_U^#`, `Sh(D)/h_V^#` by Stacks 00Y1.  As in Stacks 04H1 (and for the same reason: the
statement is about topoi and does not refer to the underlying sites, Remark 03CJ) everything
below is proved for an arbitrary morphism of topoi and arbitrary objects `U`, `V` of the two
topoi, working in the slices `E/U` and `D/V` directly; the case of a morphism of sites is the
case `U = h_U^#`, `V = h_V^#`, so no identification is needed and no instance of 00Y1 is used.

The factorization `f_c = f' ∘ j_{U/f⁻¹V}` is how `f_c` is *defined* here, so it holds by
construction, as does the description of `(f_c)⁻¹`; that is faithful to Stacks, whose proof says
"this lemma proves itself".  The two squares are the substance, and they are proved the way
Stacks proves them: the first by combining the square of Stacks 04H1 with the identification
`j_{U/f⁻¹V}⁻¹ ∘ j_{f⁻¹V}⁻¹ = j_U⁻¹` (`toOverCompPullbackIso`, itself just uniqueness of right
adjoints applied to `Over.map c ⋙ Over.forget (f⁻¹V) = Over.forget U`), the second by the formal
pullback computation, which here becomes a Beck–Chevalley isomorphism for `Over.post` together
with `Over.pullbackComp` and the hypothesis `c' ≫ f⁻¹b = a ≫ c`.

## Main results

* `CategoryTheory.Over.pullbackCongr`: base change along equal morphisms agrees.
* `CategoryTheory.Over.postPullbackIso`: Beck–Chevalley for slices — if `F` preserves pullbacks
  then `Over.pullback g ⋙ Over.post F ≅ Over.post F ⋙ Over.pullback (F.map g)`.

As in `MorphismOfTopoi.overLocalization` and Stacks 04H0 and 04IR, the pushforward of a
localization morphism is taken as data: a general category with pullbacks need not have a right
adjoint to `Over.pullback a` (in a topos it does).

Tags covered: 04IN.
-/

@[expose] public section

namespace CategoryTheory

open Limits MonoidalCategory CartesianMonoidalCategory

universe v v' u u'

variable {E : Type u} [Category.{v} E] {D : Type u'} [Category.{v'} D]

set_option backward.isDefEq.respectTransparency false in
/-- **Beck–Chevalley for slice categories.** If `F : E ⥤ D` preserves pullbacks then base change
commutes with `Over.post F`:
```
  Over.pullback g ⋙ Over.post F ≅ Over.post F ⋙ Over.pullback (F.map g) .
```
Concretely, `F` carries the fibre product `T ×_Y X` to the fibre product `F T ×_{F Y} F X`.

This is the "formal" step in the proof of Stacks 04IN: it is where the left exactness of the
inverse image `f⁻¹` of a morphism of topoi is used. -/
noncomputable def Over.postPullbackIso (F : E ⥤ D) [HasPullbacks E] [HasPullbacks D]
    [PreservesLimitsOfShape WalkingCospan F] {X Y : E} (g : X ⟶ Y) :
    Over.pullback g ⋙ Over.post F ≅ Over.post F ⋙ Over.pullback (F.map g) :=
  NatIso.ofComponents
    (fun T => Over.isoMk (PreservesPullback.iso F T.hom g)
      (by dsimp [Over.post]; simp [pullbackComparison_comp_snd]))
    (fun {T T'} _ => Over.OverMorphism.ext (by
      dsimp [Over.post]
      apply pullback.hom_ext <;> simp [pullbackComparison_comp_snd]))

/-- Base change along equal morphisms is the same functor.  Stated through uniqueness of right
adjoints rather than `eqToIso`, since `Over.pullback` carries a `HasPullbacksAlong` instance that
depends on the morphism, whereas `Over.map` does not. -/
noncomputable def Over.pullbackCongr [HasPullbacks E] {X Y : E} {g g' : X ⟶ Y} (h : g = g') :
    Over.pullback g ≅ Over.pullback g' :=
  Adjunction.rightAdjointUniq (congrArg Over.map h ▸ Over.mapPullbackAdj g)
    (Over.mapPullbackAdj g')

end CategoryTheory
