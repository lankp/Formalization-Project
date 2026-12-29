/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmplePullbackPart1/Restriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.AmplePullback.TensorPowerTensor
public import SchemeTheory.PropertiesOfSchemes.NonvanishingPullback.Nonvanishing

/-!
# Global sections of a module restricted to an open subscheme

`Γ(U.ι^* G, ⊤) ≅ Γ(G, U)` for `U : X.Opens` and `G : X.Modules`, where the restriction is the
module pullback along the open immersion of `U`.

`library/SchemeTheory/PropertiesOfSchemes/AmpleQuasiAffinePullback/Basic.lean` lists this comparison
as the
third of the four inputs needed for part (1) of [Stacks, Tag 0892], saying that
`DCAG.NonvanishingPullback.pullbackGlobalSection` is the forward map for an arbitrary morphism
and that "the inverse for an open immersion is what turns the ampleness that
`DCAG.RelativeAmple.IsRelativelyAmple` asserts on the subscheme `f⁻¹V` into sections of
`L ^⊗ n` over the open `f⁻¹V` of `X`". **It is already available**: it is three existing facts
composed, two of which hold by `rfl`.

## Main definitions

* `DCAG.AmplePullbackPart1.restrictIsoPullback`: the restriction of `G` along `U.ι` in Mathlib's
  `AlgebraicGeometry.Scheme.Modules.restrictFunctor` sense is isomorphic to the module pullback
  `RingedSpaceModuleAdjunction.modulePullback U.ι.toLRSHom.toShHom`.
* `DCAG.AmplePullbackPart1.restrictGlobalSectionsIso`: **the comparison.** The global sections
  of the restriction of `G` to `U` are the sections of `G` over the image of the ambient open of
  `U`, which is `U`.
* `DCAG.AmplePullbackPart1.sectionOfRestrictGlobalSection`: the comparison composed with the
  transport along `AlgebraicGeometry.Scheme.Opens.ι_image_top`, giving a section of `G` over `U`
  on the nose. This is the map a consumer wants.

## Implementation notes

**Why the comparison is not stated with `Γ(G, U)` on the right.** The two sides of
`AlgebraicGeometry.Scheme.Opens.ι_image_top`, `U.ι ''ᵁ ⊤` and `U`, are equal opens of `X` but not
the same term, so `Γ(G, U.ι ''ᵁ ⊤)` and `Γ(G, U)` are modules over the two spellings
`Γ(X, U.ι ''ᵁ ⊤)` and `Γ(X, U)` of one ring. An `Iso` between them would not typecheck: it would
have to live in two different instances of `ModuleCat`. The transport across that equality is
therefore a `G.presheaf.map (eqToHom _).op`, a semilinear map and not a morphism of either
`ModuleCat`, and it is kept separate in
`DCAG.AmplePullbackPart1.sectionOfRestrictGlobalSection`. This is the same device
`DCAG.AmpleQuasiAffinePullback.exists_isAffineOpen_basicOpen_of_isQuasiAffine` uses for the
structure sheaf.

**The isomorphism of modules is evaluated at `⊤` by hand.** `Γ(-, ⊤)` is not set up as a functor
on `U.toScheme.Modules` in this repository, and there is no `IsIso` instance for
`AlgebraicGeometry.Scheme.Modules.Hom.app` of an isomorphism, so the two cancellation equations
are discharged from `Hom.comp_app` and `Hom.id_app`, both `rfl` in Mathlib.

## What this does *not* give

The nonvanishing locus of the resulting section over `U` is not compared with the nonvanishing
locus of the section of the restriction it came from. `DCAG.Ample.nonvanishingLocus` is defined
for *global* sections only, so there is nothing yet to compare it to; that bookkeeping, and not
this comparison, is what the assembly of part (1) still owes besides [Stacks, Tag 01PW]. No tag
is attached.

## References

* [Stacks Project, Tag 0892](https://stacks.math.columbia.edu/tag/0892)
* [Stacks Project, Tag 01PW](https://stacks.math.columbia.edu/tag/01PW)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open RingedSpaceModuleAdjunction

universe u

namespace DCAG.AmplePullbackPart1

variable {X : Scheme.{u}} (U : X.Opens) (G : X.Modules)

/-- **Restriction along the open immersion of `U` is the module pullback along it.** Mathlib's
`AlgebraicGeometry.Scheme.Modules.restrictFunctorIsoPullback` at `G`, with the target read in the
repository's spelling by `DCAG.AmplePullbackPart1.modulePullback_obj_eq_pullback_obj`. -/
def restrictIsoPullback :
    (Scheme.Modules.restrictFunctor U.ι).obj G ≅ (modulePullback U.ι.toLRSHom.toShHom).obj G :=
  (Scheme.Modules.restrictFunctorIsoPullback U.ι).app G

/-- **`Γ(U.ι^* G, ⊤) ≅ Γ(G, U.ι ''ᵁ ⊤)`**, the third of the four inputs
`library/SchemeTheory/PropertiesOfSchemes/AmpleQuasiAffinePullback/Basic.lean` lists as needed for
part (1)
of [Stacks, Tag 0892].

The right-hand side is `Γ(G, U)` after `AlgebraicGeometry.Scheme.Opens.ι_image_top`; see
`DCAG.AmplePullbackPart1.sectionOfRestrictGlobalSection` for the composite, and the module
documentation for why the equality of opens cannot be absorbed into this isomorphism. -/
def restrictGlobalSectionsIso :
    Γ((modulePullback U.ι.toLRSHom.toShHom).obj G, (⊤ : U.toScheme.Opens)) ≅
      Γ(G, U.ι ''ᵁ (⊤ : U.toScheme.Opens)) where
  hom := Scheme.Modules.Hom.app (restrictIsoPullback U G).inv ⊤
  inv := Scheme.Modules.Hom.app (restrictIsoPullback U G).hom ⊤
  hom_inv_id :=
    congrArg (fun φ => Scheme.Modules.Hom.app φ ⊤) (restrictIsoPullback U G).inv_hom_id
  inv_hom_id :=
    congrArg (fun φ => Scheme.Modules.Hom.app φ ⊤) (restrictIsoPullback U G).hom_inv_id

/-- **A global section of the restriction of `G` to `U`, read as a section of `G` over `U`.**
`DCAG.AmplePullbackPart1.restrictGlobalSectionsIso` followed by the restriction map of `G`
along `AlgebraicGeometry.Scheme.Opens.ι_image_top`, which is an isomorphism of modules over two
spellings of one ring and so is taken as a plain presheaf transport. -/
def sectionOfRestrictGlobalSection
    (s : Γ((modulePullback U.ι.toLRSHom.toShHom).obj G, (⊤ : U.toScheme.Opens))) : Γ(G, U) :=
  ConcreteCategory.hom (G.presheaf.map (eqToHom U.ι_image_top.symm).op)
    (ConcreteCategory.hom (restrictGlobalSectionsIso U G).hom s)

end DCAG.AmplePullbackPart1

end
