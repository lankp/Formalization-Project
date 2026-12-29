/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/StrictlyPerfectRestrictionOfLE.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
public import Preliminaries.CohomologyOfSheaves.Homology.StrictlyPerfectRestriction

/-!
# Restriction of sheaves of modules along an inclusion of opens, and its exactness

Let `(X, O_X)` be a ringed space and let `V ≤ U` be opens of `X`. This file constructs the
restriction functor from `O_{X|U}`-modules to `O_{X|V}`-modules, together with the
comparison isomorphism identifying "restrict to `U`, then to `V`" with "restrict to `V`",
and proves that restriction along an open embedding — in particular both of these
restriction functors — is exact.

## Main definitions

* `DCAG.SheafOfModules.restrictSheafOfRingsHomOfLE`,
  `DCAG.SheafOfModules.pushforwardSheafOfRingsHom`,
  `DCAG.SheafOfModules.pushforwardSheafOfRingsHomOfLE`: the comparison morphisms of
  sheaves of rings that the three pushforward functors below are taken along.

## Main results

* `DCAG.SheafOfModules.preservesFiniteLimits_pushforward`: the pushforward of sheaves of
  modules along *any* continuous functor of sites is left exact.
* `DCAG.SheafOfModules.restrictSheafOfModulesAdj`,
  `DCAG.SheafOfModules.restrictSheafOfModulesOfLEAdj`: restriction along an open embedding
  of spaces, and restriction along `V ≤ U`, are left adjoints.
* `DCAG.SheafOfModules.preservesFiniteColimits_restrictSheafOfModules` and
  `..._restrictSheafOfModulesOfLE`: hence both are right exact, so exact, so
  `Functor.PreservesHomology` holds for them by instance search.
* `StrictlyPerfect.isZero_homology_restrictComplex`,
  `StrictlyPerfect.isZero_homology_restrictComplexOfLE`,
  `StrictlyPerfect.isIso_homologyMap_restrictComplexOfLE`: the consequences used by the
  local arguments — restriction preserves vanishing of a cohomology sheaf, and preserves
  the property of inducing an isomorphism on one.

## Implementation notes

**The comparison is cheap because `Opens Z` is a poset.** `SheafOfModules.pushforwardComp`
is `Iso.refl`, so restricting to `U` and then along `V ≤ U` is *definitionally* the
pushforward along the composite functor of sites `Opens V ⥤ Opens U ⥤ Opens Z`. That
composite and `Opens V ⥤ Opens Z` are two functors with the *same* source and target, so
`SheafOfModules.pushforwardCongr₂` applies, and the natural isomorphism it wants is
objectwise `eqToIso` with naturality by `Subsingleton.elim`: the images
`ι_U '' (g '' O)` and `ι_V '' O` are equal sets, and `Opens Z` is thin. Nothing has to be
transported through a homeomorphism of subspaces. For the same reason every equation of
morphisms of sheaves of rings below reduces, after `← Functor.map_comp`, to
`Subsingleton.elim` in `Opens Z` — the proofs never inspect a section.

**Left exactness is proved on presheaves, right exactness by an adjunction.** Limits of
sheaves of modules are computed on the underlying presheaves of modules, and there on the
underlying presheaves of abelian groups, where the pushforward is precomposition; since
`SheafOfModules.forget` and `PresheafOfModules.toPresheaf` reflect isomorphisms, this gives
left exactness of `SheafOfModules.pushforward φ` for an arbitrary `φ`. Colimits are *not*
computed on presheaves, so right exactness is obtained instead from
`SheafOfModules.pushforwardPushforwardAdj` applied to `IsOpenMap.adjunction`, the adjunction
between taking images and taking preimages of opens; its two hypotheses are the equations
described above. Mathlib's own `SheafOfModules.pullbackPushforwardAdjunction` is not usable
here: the `IsRightAdjoint` instance it rests on is stated for sites that are *small in the
ring universe*, which would force the space universe to equal the ring universe.

**Universes.** Everything here is polymorphic in three independent universes: the space
`Z : TopCat.{t}` (resp. `X : RingedSpace.{r, t}`, whose *first* universe is the ring one),
the sheaf of rings `RingCat.{r}`, and the modules `SheafOfModules.{w}`. In particular
`StrictlyPerfect.OXMod.{r, w, t}` takes three universes — ring, module, carrier, in that
order — so a bare `OXMod.{r}` sets the *ring* universe and leaves the module and carrier
ones to be inferred; all three are written out below. No universe is
narrowed anywhere in this file, and the sheafification instances that force
`RingedSpace.{r, r}` at Stacks 08C6 are not used: the exactness proofs need none of them.

## References

* [Stacks Project, Tag 08C6](https://stacks.math.columbia.edu/tag/08C6)
* [Stacks Project, Tag 08CB](https://stacks.math.columbia.edu/tag/08CB)
* [Stacks Project, Tag 08DN](https://stacks.math.columbia.edu/tag/08DN)
* [Stacks Project, Cohomology, Section 46](https://stacks.math.columbia.edu/tag/08C3)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Topology Opposite

universe w r t v₁ v₂ u₁ u₂

namespace DCAG.SheafOfModules

section LeftExact

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {Fun : C ⥤ D}
  {S : Sheaf J RingCat.{r}} {Rg : Sheaf K RingCat.{r}} [Functor.IsContinuous Fun J K]
  (φ : S ⟶ (Fun.sheafPushforwardContinuous RingCat.{r} J K).obj Rg)

/-- The pushforward of presheaves of modules along a functor of sites is left exact:
on underlying presheaves of abelian groups it is precomposition, and limits of presheaves
of modules are computed on those. -/
instance preservesFiniteLimits_presheafPushforward :
    PreservesFiniteLimits (PresheafOfModules.pushforward.{w} φ.hom) := by
  have : PreservesFiniteLimits (PresheafOfModules.toPresheaf.{w}
      ((sheafToPresheaf K RingCat.{r}).obj Rg) ⋙
      (Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ _).obj Fun.op) :=
    Limits.comp_preservesFiniteLimits _ _
  have : PreservesFiniteLimits
      (PresheafOfModules.pushforward.{w} φ.hom ⋙ PresheafOfModules.toPresheaf S.obj) :=
    Limits.preservesFiniteLimits_of_natIso
      (PresheafOfModules.pushforwardCompToPresheaf φ.hom).symm
  exact ⟨fun _ _ _ => Limits.preservesLimitsOfShape_of_reflects_of_preserves _
    (PresheafOfModules.toPresheaf S.obj)⟩

/-- The pushforward of sheaves of modules along a continuous functor of sites is left exact:
limits of sheaves of modules are computed on the underlying presheaves of modules, where
the pushforward is `preservesFiniteLimits_presheafPushforward`. -/
instance preservesFiniteLimits_pushforward :
    PreservesFiniteLimits (_root_.SheafOfModules.pushforward.{w} φ) := by
  have h0 : PreservesFiniteLimits (PresheafOfModules.pushforward.{w} φ.hom) :=
    preservesFiniteLimits_presheafPushforward φ
  have : PreservesFiniteLimits (_root_.SheafOfModules.forget.{w} Rg ⋙
      PresheafOfModules.pushforward.{w} φ.hom) :=
    Limits.comp_preservesFiniteLimits _ _
  have : PreservesFiniteLimits
      (_root_.SheafOfModules.pushforward.{w} φ ⋙ _root_.SheafOfModules.forget.{w} S) :=
    Limits.preservesFiniteLimits_of_natIso
      (Iso.refl (_root_.SheafOfModules.forget.{w} Rg ⋙
        PresheafOfModules.pushforward.{w} φ.hom))
  exact ⟨fun _ _ _ => Limits.preservesLimitsOfShape_of_reflects_of_preserves _
    (_root_.SheafOfModules.forget.{w} S)⟩

end LeftExact

section RightExact

variable {Y Z : TopCat.{t}} {f : Z ⟶ Y} (hf : IsOpenEmbedding f)
  (R : Sheaf (Opens.grothendieckTopology Y) RingCat.{r})

/-- The unit-side comparison of sheaves of rings for the adjunction between restriction
along an open embedding and the pushforward of sheaves of modules. -/
def pushforwardSheafOfRingsHom :
    letI : Functor.IsContinuous (Opens.map f) (Opens.grothendieckTopology Y)
        (Opens.grothendieckTopology Z) := inferInstance
    R ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat.{r}
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology Z)).obj
      (restrictSheafOfRings hf R) :=
  ObjectProperty.homMk
    (Functor.whiskerRight (NatTrans.op hf.isOpenMap.adjunction.counit) R.obj)

/-- Restriction along an open embedding is a left adjoint: its right adjoint is the
pushforward along the preimage functor of opens. -/
def restrictSheafOfModulesAdj :
    letI : Functor.IsContinuous (Opens.map f) (Opens.grothendieckTopology Y)
        (Opens.grothendieckTopology Z) := inferInstance
    letI := hf.functor_isContinuous
    restrictSheafOfModules.{w} hf R ⊣
      _root_.SheafOfModules.pushforward.{w} (pushforwardSheafOfRingsHom hf R) := by
  letI i1 : Functor.IsContinuous (Opens.map f) (Opens.grothendieckTopology Y)
      (Opens.grothendieckTopology Z) := inferInstance
  letI i2 : Functor.IsContinuous hf.functor (Opens.grothendieckTopology Z)
      (Opens.grothendieckTopology Y) := hf.functor_isContinuous
  refine _root_.SheafOfModules.pushforwardPushforwardAdj hf.isOpenMap.adjunction
    (𝟙 (restrictSheafOfRings hf R)) (pushforwardSheafOfRingsHom hf R) ?_ ?_
  · exact NatTrans.ext (funext fun _ => (Category.comp_id _).symm)
  · refine NatTrans.ext (funext fun W => ?_)
    change 𝟙 _ ≫ R.obj.map _ ≫ R.obj.map _ = 𝟙 _
    rw [Category.id_comp, ← Functor.map_comp]
    convert R.obj.map_id (hf.functor.op.obj W) using 2

/-- Restriction of sheaves of modules along an open embedding preserves finite limits. -/
lemma preservesFiniteLimits_restrictSheafOfModules :
    PreservesFiniteLimits (restrictSheafOfModules.{w} hf R) := by
  let i2 : Functor.IsContinuous hf.functor (Opens.grothendieckTopology Z)
      (Opens.grothendieckTopology Y) := hf.functor_isContinuous
  exact preservesFiniteLimits_pushforward (𝟙 (restrictSheafOfRings hf R))

/-- Restriction of sheaves of modules along an open embedding preserves finite colimits. -/
lemma preservesFiniteColimits_restrictSheafOfModules :
    PreservesFiniteColimits (restrictSheafOfModules.{w} hf R) :=
  ⟨fun _ _ _ =>
    (restrictSheafOfModulesAdj.{w} hf R).leftAdjoint_preservesColimits.preservesColimitsOfShape⟩

end RightExact

end DCAG.SheafOfModules

namespace StrictlyPerfect

open DCAG.SheafOfModules

variable {X : RingedSpace.{r, t}} {V U : Opens X.carrier}

/-! ### Exactness -/

/-- Restriction of `O_X`-modules to an open `U` preserves finite limits. -/
lemma preservesFiniteLimits_restrictModules (U : Opens X.carrier) :
    PreservesFiniteLimits (restrictModules.{w} X U) :=
  preservesFiniteLimits_restrictSheafOfModules U.isOpenEmbedding (structureSheafOfRings X)

/-- Restriction of `O_X`-modules to an open `U` preserves finite colimits. -/
lemma preservesFiniteColimits_restrictModules (U : Opens X.carrier) :
    PreservesFiniteColimits (restrictModules.{w} X U) :=
  preservesFiniteColimits_restrictSheafOfModules U.isOpenEmbedding (structureSheafOfRings X)

/-- Restriction to an open is exact, so it preserves the vanishing of a cohomology
sheaf. -/
lemma isZero_homology_restrictComplex [CategoryWithHomology (OXMod.{r, w, t} X)]
    [CategoryWithHomology (OXMod.{r, w, t} (X.restrict U.isOpenEmbedding))]
    (E : CochainComplex (OXMod.{r, w, t} X) ℤ) (i : ℤ) (hE : IsZero (E.homology i)) :
    IsZero ((restrictComplex.{w} E U).homology i) := by
  have h1 := preservesFiniteLimits_restrictModules.{w} (X := X) U
  have h2 := preservesFiniteColimits_restrictModules.{w} (X := X) U
  rw [← HomologicalComplex.exactAt_iff_isZero_homology]
  exact ((HomologicalComplex.exactAt_iff_isZero_homology E i).2 hE).map
    (restrictModules.{w} X U)

end StrictlyPerfect

end
