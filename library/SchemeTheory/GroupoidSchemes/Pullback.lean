/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/GroupScheme/Pullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import SchemeTheory.GroupoidSchemes.Basic

/-!
# Quasi-coherent modules on a groupoid scheme, and pullback along a morphism

For a groupoid scheme with object scheme `U` and arrow scheme `R`, a quasi-coherent module is
a quasi-coherent module `F` on `U` together with a morphism `α : t^* F ⟶ s^* F` subject to a
cocycle condition on the scheme of composable arrows and a normalization along the identity
section. A morphism of groupoid schemes induces a pullback operation on such data.

## Main definitions

* `DCAG.Groupoids.GroupoidScheme.Hom` is a morphism of groupoid schemes.
* `DCAG.Groupoids.GroupoidScheme.QuasicoherentModule` is a quasi-coherent module equipped
  with a groupoid descent morphism satisfying the cocycle and identity conditions, and
  `DCAG.Groupoids.GroupoidScheme.QuasicoherentModule.Hom` is a morphism of such.

## Main results

* `DCAG.Groupoids.GroupoidScheme.pullbackDescent_naturality` says that a morphism of
  quasi-coherent modules on `H` pulls back to a morphism intertwining the pulled-back descent
  morphisms.

## Implementation notes

Pullbacks of modules form a pseudofunctor rather than a strictly functorial operation.
Consequently `reindexHom` inserts the canonical comparison isomorphisms between iterated
pullback and pullback along a composite, and the cocycle and identity laws use these
comparisons together with transport along the defining equations of a groupoid scheme. Thus they
state the displayed diagrams of the source without treating canonically isomorphic pullbacks as
definitionally equal.

## References

* [Stacks Project, Tag 0231](https://stacks.math.columbia.edu/tag/0231)
* [Stacks Project, Tag 03LI](https://stacks.math.columbia.edu/tag/03LI)
* [Stacks Project, Tag 03LJ](https://stacks.math.columbia.edu/tag/03LJ)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.Groupoids

namespace GroupoidScheme

/-- Composition of two composable generalized arrows of a groupoid scheme. -/
@[implicit_reducible]
noncomputable def compose {S : Scheme.{u}} (G : GroupoidScheme S) {T : Over S}
    (f g : T ⟶ G.arrows) (w : f ≫ G.source = g ≫ G.target) : T ⟶ G.arrows :=
  pullback.lift f g w ≫ G.comp

/-- A morphism of groupoid schemes. -/
@[stacks 0231 "part (2): morphisms of groupoid schemes"]
structure Hom {S : Scheme.{u}} (G H : GroupoidScheme S) where
  /-- The map on objects. -/
  mapObjects : G.objects ⟶ H.objects
  /-- The map on arrows. -/
  mapArrows : G.arrows ⟶ H.arrows
  map_source : mapArrows ≫ H.source = G.source ≫ mapObjects
  map_target : mapArrows ≫ H.target = G.target ≫ mapObjects
  map_identity : mapObjects ≫ H.identity = G.identity ≫ mapArrows
  map_comp : ∀ (T : Over S) (f g : T ⟶ G.arrows)
      (w : f ≫ G.source = g ≫ G.target)
      (w' : (f ≫ mapArrows) ≫ H.source = (g ≫ mapArrows) ≫ H.target),
    G.compose f g w ≫ mapArrows = H.compose (f ≫ mapArrows) (g ≫ mapArrows) w'

namespace Hom

variable {S : Scheme.{u}} {G H : GroupoidScheme S}

/-- Compatibility with the source maps, on underlying schemes. -/
theorem map_source_left (f : Hom G H) :
    f.mapArrows.left ≫ H.source.left = G.source.left ≫ f.mapObjects.left := by
  rw [← Over.comp_left, ← Over.comp_left, f.map_source]

/-- Compatibility with the target maps, on underlying schemes. -/
theorem map_target_left (f : Hom G H) :
    f.mapArrows.left ≫ H.target.left = G.target.left ≫ f.mapObjects.left := by
  rw [← Over.comp_left, ← Over.comp_left, f.map_target]

end Hom

end GroupoidScheme

end DCAG.Groupoids

end
