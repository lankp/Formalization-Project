/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/OpenImmersion/DerivedRestrictUnit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.OpenImmersion.DerivedRestrictAdjunction
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.PushforwardAndRestriction
public import Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall
public import Preliminaries.DerivedCategories.DerivedGlobalSections

/-!
# The restriction unit of Tag 08DF is the unit of the derived adjunction `j^* ⊣ Rj_*`

[Stacks, Tag 08DF] is stated for an open subspace `U` of a *ringed space*, through the
restriction and direct-image functors `jStar U O` and `jPush U O` of
`library/Preliminaries/SheavesOnSpaces/OpenImmersion/ModuleExtensionByZero.lean`, and it is
parametric in
an arbitrary right derived functor `(Rj, αj)` of `jPush U O`. Its conclusion is about the map
`derivedPushforwardRestrictionUnit O U Rj αj`, constructed by descending the underived unit of
`j^* ⊣ j_*` along the localization `Qh`. The consumer — the generation step
`DCAG.Duality.OpenImmersion.isWeakTriangulatedGenerator_biprod_of_openImmersion` of
`Scheme/DualityForSchemes/OpenImmersion/DerivedRestrictAdjunction.lean` — speaks of
an open immersion of *schemes*, through `AlgebraicGeometry.Scheme.Modules.restrictFunctor` and
`DCAG.Duality.derivedPushforward`, and its hypothesis `hunit` is about the unit of the
adjunction `derivedRestrictPushforwardAdjunction`. This file identifies the two.

The identification is in two halves.

The first is abstract and is the content: for an adjunction `adj : F ⊣ G` of additive functors
between abelian categories with `F` exact, a right derived functor `(RG, β)` of `G`, and
K-injective resolutions in the target, the natural transformation obtained by descending the
degreewise unit of `adj` along `Qh` **is** the unit of
`DCAG.SmallDerivedCategory.derivedAdjunction`. Both are preimages under
`Localization.fullyFaithfulWhiskeringLeft`, so it suffices to compare them after whiskering with
`Qh`, where the derived unit is pinned down by
`DCAG.SmallDerivedCategory.derivedAdjunction_unit_app_Qh`; what remains is the identity
`homotopyAdjunction_unit_eq`, which says that the unit of the homotopy-category adjunction is the
degreewise unit, in the spelling Tag 08DF uses.

The second half is the crossing between the two spellings of a sheaf of modules on an open
subscheme. The categories agree definitionally:
`resRing U Y.ringCatSheaf = U.toScheme.ringCatSheaf` holds by `rfl`, hence so does
`SheafOfModules (resRing U Y.ringCatSheaf) = U.toScheme.Modules`. The *functors* do not: Mathlib's
`restrictFunctor U.ι` is `SheafOfModules.pushforward` along `U.ι.opensFunctor` for the structural
ring morphism built from `U.ι.appIso`, while `jStar U O` uses the identity ring morphism, and
`Scheme.Opens.ι_appIso` is proved by `ext1; simp` rather than by `rfl`. So the two are equal but
not definitionally equal; `jStar_eq_restrictFunctor` proves the equality, `jPush_eq_pushforward` is
`rfl`, and `restrictAdjunction_unit_heq` transports the unit across using that
`SheafOfModules.pushforwardPushforwardAdj` depends on its two ring morphisms only through their
values. `isIso_descendedUnit_app_of_eq` then substitutes those equalities and reduces to Tag 08DF.

## Implementation notes

No `HasDerivedCategory.standard` appears in any statement here: every derived category is an
instance argument, inherited from Tag 08DF and from `derivedRestrictPushforwardAdjunction`, both of
which were restated at a free model. This is what makes the results usable at the locally small
model of `library/Preliminaries/MoreOnAlgebra/DerivedCategory/LocallySmall.lean`, the only model at
which the
compact-generation statements of [Stacks, Tag 09IS] and [Stacks, Tag 0A9A] have content.

The three-spellings crossing forces positional instance arguments in two places: the
`CohomologySupportedOn` hypothesis of the two scheme-level statements names the
`HasDerivedCategory` instance explicitly, because instance search does not cross `Y.Modules`
against `SheafOfModules Y.ringCatSheaf`; and the appeal to Tag 08DF inside
`isIso_descendedUnit_app_of_eq` passes all six of its instance arguments by hand. Both are the
device recorded for this crossing; no `set_option` is used.

The gap to `hunit` is not a model problem and not a crossing: Tag 08DF's hypothesis is
`CohomologySupportedOn O T E`, while `hunit` asks for right orthogonality to the shifts of the
Koszul object, and the passage from the second to the first is [Stacks, Tag 09IR]. The
implication `(2) ⇒ (1)` of 09IR is proved and tagged, as
`DCAG.Koszul.Truncation.isIso_unit_of_hom_koszulObject_eq_zero` of
`Scheme/DualityForSchemes/KoszulOrthogonality/AffineSituation.lean`
(registered for 09IR, implication (2) to (1)), and it bypasses the passage described
above: it concludes
the invertibility of the unit of `derivedRestrictPushforwardAdjunction` from right orthogonality
to the shifts of the Koszul object, with no `CohomologySupportedOn` anywhere in it, and
`CategoryTheory.Adjunction.isIso_restrictFullyFaithful_unit_app_iff` carries that to the lifted
unit `hunit` names. What it asks instead of `CohomologySupportedOn` is that the
object lie in `D_QCoh`, and it is stated on
`Spec A` with `j` the open complement of a finite sequence. So what is left of the gap is the two
restrictions of that statement — the affine base and the Koszul-complement shape of `j` — and not
the tag.

## References

* [The Stacks Project, Tag 08DF](https://stacks.math.columbia.edu/tag/08DF)
* [The Stacks Project, Tag 09IR](https://stacks.math.columbia.edu/tag/09IR)
* [The Stacks Project, Tag 0A9A](https://stacks.math.columbia.edu/tag/0A9A)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor
open AlgebraicGeometry TopologicalSpace ExtensionByZeroModules

universe w u v₁ v₂ u₁ u₂

namespace DCAG.SmallDerivedCategory

variable {C₁ : Type*} [Category* C₁] [Abelian C₁]
  {C₂ : Type*} [Category* C₂] [Abelian C₂]
  {F : C₁ ⥤ C₂} {G : C₂ ⥤ C₁} [F.Additive] [G.Additive]

/-- The functor induced on homotopy categories by the identity functor is the identity. -/
def mapHomotopyCategoryIdIso (C : Type*) [Category* C] [Preadditive C] :
    (𝟭 C).mapHomotopyCategory (ComplexShape.up ℤ) ≅
      𝟭 (HomotopyCategory C (ComplexShape.up ℤ)) :=
  CategoryTheory.Quotient.natIsoLift _
    (isoWhiskerRight (Functor.mapHomologicalComplexIdIso _ (ComplexShape.up ℤ))
      (HomotopyCategory.quotient _ _))

end DCAG.SmallDerivedCategory

namespace DCAG.Duality.OpenImmersion

section Schemes

variable {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j]
  [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w} Y.Modules]

/-- **The subcategory lift costs nothing.** For strictly full subcategories `A ⊆ D(𝒪_Y)` and
`B ⊆ D(𝒪_X)` preserved by `j^*` and `Rj_*`, the unit of the restricted adjunction is invertible
at an object of `A` exactly when the unit of `j^* ⊣ Rj_*` is invertible at the underlying object:
the inclusion `A.ι` carries one to the other, and a fully faithful functor reflects
isomorphisms. -/
theorem isIso_liftDerivedRestrictPushforwardAdjunction_unit_app_iff
    (A : ObjectProperty (DerivedCategory Y.Modules))
    (B : ObjectProperty (DerivedCategory X.Modules))
    (hres : ∀ K : A.FullSubcategory, B ((derivedRestrict j).obj K.obj))
    (hpush : ∀ L : B.FullSubcategory,
      A ((DCAG.Duality.derivedPushforward j).obj L.obj))
    (E : A.FullSubcategory) :
    IsIso ((liftDerivedRestrictPushforwardAdjunction j A B hres hpush).unit.app E) ↔
      IsIso ((derivedRestrictPushforwardAdjunction j).unit.app E.obj) := by
  have h : A.ι.map ((liftDerivedRestrictPushforwardAdjunction j A B hres hpush).unit.app E) =
      (derivedRestrictPushforwardAdjunction j).unit.app E.obj := by
    unfold liftDerivedRestrictPushforwardAdjunction
    rw [Adjunction.map_restrictFullyFaithful_unit_app]
    simp [ObjectProperty.liftCompιIso]
  rw [← h]
  exact (isIso_iff_of_reflects_iso _ A.ι).symm

end Schemes

/-! ### The ringed-space spelling and the scheme spelling agree -/

section Crossing

/-- The sheaf-of-rings morphism built into Mathlib's `Scheme.Modules.restrictFunctor`, for the
inclusion of an open subscheme. -/
def restrictRingHom (Y : Scheme.{u}) (U : Y.Opens) :
    U.toScheme.ringCatSheaf ⟶
      (U.ι.opensFunctor.sheafPushforwardContinuous RingCat.{u}
        (Opens.grothendieckTopology U.toScheme) (Opens.grothendieckTopology Y)).obj
        Y.ringCatSheaf :=
  ⟨Functor.whiskerRight
    ({ app := fun V => (U.ι.appIso V.unop).inv } :
      U.toScheme.presheaf ⟶ U.ι.opensFunctor.op ⋙ Y.presheaf)
    (forget₂ CommRingCat RingCat)⟩

/-- Mathlib's restriction along the inclusion `U.ι` of an open subscheme is the pushforward of
sheaves of modules along `restrictRingHom Y U`. -/
lemma restrictFunctor_ι_eq (Y : Scheme.{u}) (U : Y.Opens) :
    Scheme.Modules.restrictFunctor U.ι =
      SheafOfModules.pushforward (restrictRingHom Y U) := rfl

/-- The ring morphism `restrictRingHom Y U` is the identity of `resRing U Y.ringCatSheaf`. -/
lemma restrictRingHom_eq_id (Y : Scheme.{u}) (U : Y.Opens) :
    restrictRingHom Y U = 𝟙 (resRing U Y.ringCatSheaf) := by
  refine Sheaf.hom_ext ?_
  ext V r
  simp only [restrictRingHom, Functor.whiskerRight_app, Scheme.Opens.ι_appIso, Iso.refl_inv]
  rfl

/-- `j^*` on a ringed space and Mathlib's restriction along the inclusion of an open subscheme
are the same functor. -/
theorem jStar_eq_restrictFunctor (Y : Scheme.{u}) (U : Y.Opens) :
    jStar U Y.ringCatSheaf = Scheme.Modules.restrictFunctor U.ι := by
  rw [restrictFunctor_ι_eq, restrictRingHom_eq_id]
  rfl

end Crossing

end DCAG.Duality.OpenImmersion

end
