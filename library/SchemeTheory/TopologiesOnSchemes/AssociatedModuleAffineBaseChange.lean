/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/AssociatedModuleAffineBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Schemes.PullbackSections.Affine
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentBasicOpen.Basic
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme
public import SchemeTheory.Descent.Topologies.AssociatedModuleOnSite
public import SchemeTheory.TopologiesOnSchemes.FpqcOverSiteDichotomy

/-!
# The associated module of Tag 03DU is cartesian on affine objects

Let `S` be a scheme and `F` a quasi-coherent `𝒪_S`-module.  Tag 03DS attaches to `F` the
abelian presheaf `T ↦ Γ(T, T.hom⁺ F)` on the schemes over `S`, and Tag 03DU turns its
restriction along a site `C ⥤ Over S` into the *associated module* `Fᵃ` over the structure
sheaf of the site, whose sections over an object are the global sections of the pullback of `F`
to the underlying scheme (`DCAG.Sites.associatedPresheaf`,
`DCAG.Sites.siteAssociatedModule`).  The restriction map of `Fᵃ` along a morphism of the site
is `AlgebraicGeometry.pullbackSectionsMap`, semilinear over the restriction map of global
functions by `AlgebraicGeometry.pullbackSectionsMap_smul`.

This file proves that *between affine objects that restriction map is a base change*: for a
morphism `g : X ⟶ Y` of schemes over `S` whose two underlying schemes are affine,

`Γ(X.left, 𝒪) ⊗_{Γ(Y.left, 𝒪)} Fᵃ(Y) ≅ Fᵃ(X)`,

normalised by sending `1 ⊗ m` to the restriction of `m`.  This is the base change clause of
Descent, Proposition 03DX(2) for a module *in the image of* `(-)ᵃ`, and it is the one clause of
Tag 03DX that needs no descent: it is Tag 02KH in degree zero between two affine schemes, which
is `AlgebraicGeometry.affinePullbackSectionsBaseChangeIso`.  What is *not* proved here — and
what the rest of Tag 03DX is — is that every quasi-coherent module on the site is isomorphic to
some `Fᵃ`; see the implementation notes.

## Main definitions

* `DCAG.Sites.pullbackSectionsComparison` is the canonical isomorphism
  `g.left⁺ (Y.hom⁺ F) ≅ X.hom⁺ F` of modules on the scheme underlying `X`, assembled from the
  composition and congruence isomorphisms of the pullback pseudofunctor.
* `DCAG.Sites.affineAssociatedBaseChangeIso` is the base change isomorphism
  `Γ(X.left, 𝒪) ⊗_{Γ(Y.left, 𝒪)} Γ(Y.hom⁺ F, ⊤) ≅ Γ(X.hom⁺ F, ⊤)` for `X.left` and `Y.left`
  affine, in the `CategoryTheory.ModuleCat.extendScalars` form.

## Main results

* `DCAG.Sites.pullbackSectionsMap_eq_comp`: the restriction map of the associated presheaf is
  the unit of `g.left⁺ ⊣ (g.left)_*` on global sections followed by
  `DCAG.Sites.pullbackSectionsComparison` on global sections.
* `DCAG.Sites.pullbackSectionsComparison_pullbackSection`: the same identification as an
  equation between sections.

## Implementation notes

The ring map the base change is taken along is `g.left.appLE ⊤ ⊤ h`, with
`h : ⊤ ≤ g.left ⁻¹ᵁ ⊤` an explicit argument, rather than
`AlgebraicGeometry.Scheme.Hom.appTop`.  The two are *equal* —
`AlgebraicGeometry.Scheme.Hom.appLE_eq_app` proves `g.left.appLE ⊤ ⊤ h = g.left.appTop`, the
two opens being definitionally equal — but not definitionally equal, because `appLE` carries an
application of `CategoryTheory.Functor.map` to an identity morphism which only
`CategoryTheory.Functor.map_id` removes.  Stating the isomorphism at `appLE` is what lets it be
`AlgebraicGeometry.affinePullbackSectionsBaseChangeIso` composed with an isomorphism and no
transport along that equation; a consumer wanting the `appTop` form transports once.

The statements are in the `ModuleCat.extendScalars` form of
`affinePullbackSectionsBaseChangeIso` and not in the bare `TensorProduct` form of
`AlgebraicGeometry.Space.sectionsBaseChange`.  The two carriers are definitionally equal: the
`Module Γ(Y.left, 𝒪) Γ(X.left, 𝒪)` instance that `CategoryTheory.ModuleCat.restrictScalars`
produces is `Module.compHom`, which is the `Algebra.toModule` of `RingHom.toAlgebra` by `rfl`.
But the `Semiring Γ(X.left, 𝒪)` instance reached through `CommRingCat` and the one reached
through `CommRing.toCommSemiring` are different *terms*, so no rewrite crosses the boundary, and
the one defeq check that does cross it exhausts the default recursion depth at these concrete
sheaf-section types.  Translating to the bare form is therefore left to the consumer, which has
to pin its scalar structures anyway — exactly as
`DCAG.AlgebraicGeometry.SectionsBaseChange.isBaseChange_appTop_pullbackSections` does.

`AlgebraicGeometry.sectionsLinearEquivOfIso` is used to read
`DCAG.Sites.pullbackSectionsComparison` on sections, rather than
`CategoryTheory.SheafOfModules.evaluation`: the latter lands in modules over the `RingCat`-valued
`AlgebraicGeometry.Scheme.ringCatSheaf`, whose `Semiring` instance is not the one
`CategoryTheory.ModuleCat.of Γ(X.left, ⊤) _` carries, and composing the two isomorphisms then
forces exactly the defeq check described above.

No `@[stacks]` attribute is claimed.  Tag 03DX(2) is an equivalence of categories; what is here
is the base change clause of its object half, restricted to the image of `(-)ᵃ`.  Neither full
faithfulness (Tag 0GN7) nor essential surjectivity — which is where Tag 023T, effective descent
for quasi-coherent modules, enters — is proved.  Note that the source's proof of Tag 03DX cites
Tags 03DV, 0GN7, 023T, 03DL and 03EM, and does *not* cite Tag 03DW: the cohomology comparison of
Tag 03DW is a later proposition and is not an input to Tag 03DX.

## References

* [Stacks Project, Tag 03DS](https://stacks.math.columbia.edu/tag/03DS)
* [Stacks Project, Tag 03DU](https://stacks.math.columbia.edu/tag/03DU)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 02KH](https://stacks.math.columbia.edu/tag/02KH)
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry
open scoped ChangeOfRings

universe u

namespace DCAG.Sites

variable {S : Scheme.{u}} (F : S.Modules) {X Y : Over S} (g : X ⟶ Y)

/-! ### The comparison isomorphism of the two pullbacks -/

/-- The canonical isomorphism `g.left⁺ (Y.hom⁺ F) ≅ X.hom⁺ F` of modules on the scheme
underlying `X`, for a morphism `g : X ⟶ Y` of schemes over `S`: the composition isomorphism of
the pullback pseudofunctor followed by the congruence isomorphism for the commuting triangle
`CategoryTheory.Over.w g`.

This is the isomorphism implicit in `AlgebraicGeometry.pullbackSectionsMap`, which is the unit
of `g.left⁺ ⊣ (g.left)_*` on global sections followed by it; see
`DCAG.Sites.pullbackSectionsMap_eq_comp`. -/
noncomputable def pullbackSectionsComparison :
    (Scheme.Modules.pullback g.left).obj ((Scheme.Modules.pullback Y.hom).obj F) ≅
      (Scheme.Modules.pullback X.hom).obj F :=
  (Scheme.Modules.pullbackComp g.left Y.hom).app F ≪≫
    (Scheme.Modules.pullbackCongr (Over.w g)).app F

/-- **The restriction map of Tag 03DU, factored.**  The pullback map on global sections of
Tag 03DS is the unit of `g.left⁺ ⊣ (g.left)_*` on global sections, followed by
`DCAG.Sites.pullbackSectionsComparison` on global sections. -/
theorem pullbackSectionsMap_eq_comp :
    pullbackSectionsMap F g =
      (((Scheme.Modules.pullbackPushforwardAdjunction g.left).unit.app
          ((Scheme.Modules.pullback Y.hom).obj F)).app ⊤) ≫
        (pullbackSectionsComparison F g).hom.app ⊤ := by
  rw [pullbackSectionsMap_eq_topUnitMap, topUnitMap, Scheme.Modules.Hom.comp_app,
    Scheme.Modules.pushforward_map_app]
  rfl

/-- **The restriction map of Tag 03DU is the pulling back of a section.**  Reading
`DCAG.Sites.pullbackSectionsComparison` on global sections and applying it to the pullback of
a global section along `g.left` gives the restriction map of the associated presheaf. -/
theorem pullbackSectionsComparison_pullbackSection
    (h : (⊤ : X.left.Opens) ≤ g.left ⁻¹ᵁ (⊤ : Y.left.Opens))
    (m : Γ((Scheme.Modules.pullback Y.hom).obj F, ⊤)) :
    sectionsLinearEquivOfIso (pullbackSectionsComparison F g) ⊤
        (Scheme.Modules.pullbackSection g.left
          ((Scheme.Modules.pullback Y.hom).obj F) ⊤ ⊤ h m) =
      pullbackSectionsMap F g m :=
  have hk := congrArg (fun φ => (ConcreteCategory.hom φ) m) (pullbackSectionsMap_eq_comp F g)
  (congrArg (ConcreteCategory.hom ((pullbackSectionsComparison F g).hom.app ⊤))
    (Scheme.Modules.pullbackSection_top g.left ((Scheme.Modules.pullback Y.hom).obj F) h m)).trans
    hk.symm

end DCAG.Sites

end
