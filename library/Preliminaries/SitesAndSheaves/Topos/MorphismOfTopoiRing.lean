/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Topos/MorphismOfTopoiRing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.ToposCommRingImageAdjunction
public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsEpiFullyFaithful
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.SitesAndSheaves.Sheaf.HasSheafComposeForgetRing
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoi

/-!
# The commutative-ring image functors of a morphism of topoi

A morphism of topoi `f : Sh(C) → Sh(D)` carries sheaves of commutative rings along both of its
image functors, and the geometric adjunction `f⁻¹ ⊣ f_*` lifts to them. This is the
commutative-ring case of Stacks 00YV.

The two functors transport a sheaf of commutative rings along a finite-product-preserving functor
of sheaves of sets: `f_*` preserves finite products because it is a right adjoint, `f⁻¹` because it
is left exact.

Each image functor leaves the underlying sheaf of sets alone — it only carries the ring operations
over — so the underlying sheaf of sets of `f.pushforwardRing.obj O` *is* `f_*` of the underlying
sheaf of sets of `O` (`MorphismOfTopoi.pushforwardRing_forget`, by `rfl`). That is what makes the
comparisons with the geometric adjunction statable, and it makes the composition comparison
`MorphismOfTopoi.pushforwardRingCompIso` the identity on underlying sheaves of sets.

## Main definitions

* `MorphismOfTopoi.inverseImageRing` and `MorphismOfTopoi.pushforwardRing`: the inverse image and
  the direct image of sheaves of commutative rings along a morphism of topoi.
* `MorphismOfTopoi.ringAdjunction`: the adjunction `f⁻¹ ⊣ f_*` between them, the commutative-ring
  case of Stacks 00YV.

## Implementation notes

`DCAG.instHasSheafComposeForgetRingCat` and `DCAG.instHasSheafComposeForget₂CommRingCatRingCat`
discharge, for every site and at every universe of sections, the two `HasSheafCompose` hypotheses
that the ring-level files assume. Neither needs a size condition relating the universe of the
sections to the universes of the site: the first because `forget RingCat` is corepresentable by the
free ring on one generator, so the sheaf condition for the underlying presheaf of types is one
instance of the sheaf condition itself; the second because `forget₂ CommRingCat RingCat` creates
limits of every size. The three site universes and the two universes of sections are therefore
independent here, as they are in `MorphismOfTopoi`.

The universes of `inverseImageCommRingFunctor` and its siblings are given explicitly at every call.
Those declarations take four `HasSheafCompose` instance arguments whose universes of sections are
not determined until the morphism of topoi is elaborated; left to search, the instances are
discharged with those universes still unknown, the morphism is never elaborated, and every universe
defaults to `0`.

The two composition comparisons are built by hand rather than as `Iso.refl`. Transporting the ring
operations along `f_* ⋙ g_*` in one step and along `f_*` then `g_*` in two gives the same
operations (`DCAG.Sheaves.ToposPushforward.ringAddObj_comp` and its siblings) but not the same
*term*: the two use different `PreservesFiniteProducts` instances, so the ring structures are equal
and not definitionally equal. `compApp` is therefore the identity on sections, with those four
lemmas as its `RingHom` axioms.

## References

* [Stacks Project, Tag 00YV](https://stacks.math.columbia.edu/tag/00YV)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward

universe w w' w'' v v' v'' u u' u''

namespace MorphismOfTopoi

section Images

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  (f : MorphismOfTopoi (Sheaf J (Type w)) (Sheaf K (Type w')))

/-- The inverse image of sheaves of commutative rings along a morphism of topoi: the geometric
inverse image `f⁻¹` of the underlying sheaf of sets, with all the ring operations carried along. -/
noncomputable def inverseImageRing : Sheaf K CommRingCat.{w'} ⥤ Sheaf J CommRingCat.{w} :=
  inverseImageCommRingFunctor.{w, w', v, u, v', u'} f

/-- The direct image of sheaves of commutative rings along a morphism of topoi: the geometric
direct image `f_*` of the underlying sheaf of sets, with all the ring operations carried along. -/
noncomputable def pushforwardRing : Sheaf J CommRingCat.{w} ⥤ Sheaf K CommRingCat.{w'} :=
  pushforwardCommRingFunctor.{w, w', v, u, v', u'} f

/-- The ring-level direct image acts on a morphism as the geometric direct image acts on its
underlying morphism of sheaves of sets. -/
lemma pushforwardRing_map_forget {O O' : Sheaf J CommRingCat.{w}} (a : O ⟶ O') :
    (sheafCompose K (forget CommRingCat.{w'})).map (f.pushforwardRing.map a) =
      f.pushforward.map ((sheafCompose J (forget CommRingCat.{w})).map a) := by
  exact underlyingRingSheaf_map_pullbackCommRingSheafMap.{w', w, v', u', v, u} K f.pushforward a

/-- The inverse image of sheaves of commutative rings along a morphism of topoi is left adjoint to
the direct image. -/
noncomputable def ringAdjunction : f.inverseImageRing ⊣ f.pushforwardRing :=
  commRingImageAdjunction.{w, w', v, u, v', u'} f

end Images

end MorphismOfTopoi

end
