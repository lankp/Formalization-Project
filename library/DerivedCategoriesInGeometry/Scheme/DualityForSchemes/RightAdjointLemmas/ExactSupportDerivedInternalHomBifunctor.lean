/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/RightAdjointLemmas/ExactSupportDerivedInternalHomBifunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointLemmas.ExactSupportKInjective
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointLemmas.ExactSupportPushforwardInternalHom
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointLemmas.ExactSupportSheafHomComplex
public import Preliminaries.Categories.Localization.ExtendFromResolutions
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedInternalHom
public import Preliminaries.CohomologyOnSites.InternalHom.FromTheStructureSheaf
public import Preliminaries.Injectives.KInjective.FunctorialResolution
import Preliminaries.Tags.StacksAttribute

/-!
# Derived internal Hom out of a pushforward along a closed quotient morphism

Let `i : Z ⟶ X` be a closed quotient morphism of ringed spaces, so that pushforward
`i_* : Mod(𝒪_Z) ⥤ Mod(𝒪_X)` is left adjoint to sheaf Hom with exact support
`ℰom(𝒪_Z, -) : Mod(𝒪_X) ⥤ Mod(𝒪_Z)`.  Pushforward is exact and so induces `Ri_*` directly,
while the right adjoint acquires a total right derived functor `R ℰom(𝒪_Z, -)`.  For an object
`M` of `D(𝒪_Z)` the derived internal Hom out of `Ri_* M` is then computed on `Z`:

`R ℰom_X(Ri_* M, -) ≅ Ri_* R ℰom_Z(M, R ℰom(𝒪_Z, -))`,

which is [Stacks, Tag 0E2I]; taking `M = 𝒪_Z` and using that the derived internal Hom out of the
structure sheaf is the identity functor gives `Ri_* R ℰom(𝒪_Z, -) ≅ R ℰom_X(Ri_* 𝒪_Z, -)`, which
is [Stacks, Tag 0A77].

The proof evaluates both sides on the class of a K-injective cochain complex `I` of
`𝒪_X`-modules and a cochain complex `M` of `𝒪_Z`-modules.  A K-injective target computes the
derived internal Hom, so the left-hand side is the class of `SheafHom^•_X(i_* M, I)`.  On the
right, `ℰom(𝒪_Z, -)` applied degreewise preserves K-injectivity by the adjoint criterion of
[Stacks, Tag 08BJ], so `R ℰom(𝒪_Z, I)` is the class of `ℰom^•(𝒪_Z, I)`, the derived internal Hom
on `Z` out of `M` into it is the class of `SheafHom^•_Z(M, ℰom^•(𝒪_Z, I))`, and `Ri_*` of that is
the class of its pushforward.  The complex-level identification

`i_* SheafHom^•_Z(M, ℰom^•(𝒪_Z, I)) ≅ SheafHom^•_X(i_* M, I)`

therefore identifies the two sides, and naturality in `I` among K-injective complexes extends the
identification along the chosen functorial K-injective resolution to an isomorphism of functors
on all of `D(𝒪_X)`.  An arbitrary object of `D(𝒪_Z)` is the class of a cochain complex up to
isomorphism, and both sides are functorial in that object, so the isomorphism transports.

All names below live in the namespace `RingedSpaceModuleAdjunction`, the ones depending on a
closed quotient morphism in `RingedSpaceModuleAdjunction.ClosedQuotientMorphismOfRingedSpaces`.

## Main definitions

* `sheafHomComplexHomMap` is the map of internal Hom complexes on a ringed space induced by
  precomposition and postcomposition, as a morphism between the canonical internal Hom complexes
  of the space.
* `ClosedQuotientMorphismOfRingedSpaces.derivedSheafHomPushforward` and
  `ClosedQuotientMorphismOfRingedSpaces.pushforwardDerivedSheafHomExactSupport` are the two sides
  of [Stacks, Tag 0E2I], as functors `D(𝒪_X) ⥤ D(𝒪_X)`.
* `ClosedQuotientMorphismOfRingedSpaces.PushforwardSheafHomComplex` is the complex-level
  identification `i_* SheafHom^•_Z(M, ℰom^•(𝒪_Z, I)) ≅ SheafHom^•_X(i_* M, I)` of
  [Stacks, Tag 0E2I], bundled with its naturality in `I`, and
  `ClosedQuotientMorphismOfRingedSpaces.pushforwardSheafHomComplex` constructs it from the
  underived identification
  `ClosedQuotientMorphismOfRingedSpaces.pushforwardInternalHom` of [Stacks, Tag 0E2I].
* `ClosedQuotientMorphismOfRingedSpaces.derivedSheafHomPushforwardModelIso` and
  `ClosedQuotientMorphismOfRingedSpaces.derivedSheafHomPushforwardObjModelIso` are the resulting
  identifications of the two sides at the class of a K-injective cochain complex, for a cochain
  complex and for an arbitrary object of `D(𝒪_Z)` respectively.
* `ClosedQuotientMorphismOfRingedSpaces.derivedSheafHomPushforwardNatIso` is the isomorphism of
  [Stacks, Tag 0E2I] and
  `ClosedQuotientMorphismOfRingedSpaces.derivedSheafHomExactSupportPushforwardNatIso` the
  isomorphism of [Stacks, Tag 0A77].

## Main results

* `derivedSheafHomComparison_naturality`, `derivedSheafHomComparison_naturality_target` and
  `derivedSheafHomComparison_naturality_source`: the K-injective model of the derived internal
  Hom on a ringed space is natural, in both variables and in each one alone.
* `ClosedQuotientMorphismOfRingedSpaces.derivedSheafHomPushforwardModelIso_natural`: the
  identification at a K-injective representative is natural in that representative, which is
  what lets it be extended to the whole derived category.
* `derivedSheafHomExactSupportPushforwardNatIso_app_isKInjective` (in the namespace
  `ClosedQuotientMorphismOfRingedSpaces`): the component of the isomorphism of
  [Stacks, Tag 0A77] at a K-injective class, written with
  the identification on K-injective representatives of `RingedSite.structureSheafComplex` — no
  chosen representative anywhere in the formula.

## Implementation notes

**The underived input.** Everything below rests on the underived identification
`Hom_{𝒪_X}(i_*N, -) ≅ i_* Hom_{𝒪_Z}(N, ℰom(𝒪_Z, -))` together with its naturality in `N`
expressed as precomposition on internal Hom sheaves, which is
`ClosedQuotientMorphismOfRingedSpaces.pushforwardInternalHom`; the complex-level identification
`PushforwardSheafHomComplex` is constructed from it by `pushforwardSheafHomComplex`, and that
is the only input to the derived statements beyond the K-injective machinery.  The structure
`PushforwardInternalHom` is still what the complex-level constructions of
`Scheme.DualityForSchemes.RightAdjointLemmas.ExactSupportSheafHomComplex` take as
a parameter, since nothing else about the underived identification is used there; here it is
always the canonical one.

The source displays the isomorphism of [Stacks, Tag 0E2I] "in `D(𝒪_Z)`", but both of its sides
are complexes of `𝒪_X`-modules — the inner derived internal Hom on `Z` is followed by a
pushforward — so the isomorphism recorded here is an isomorphism of functors with values in
`D(𝒪_X)`.

`DerivedCategory.Q` is essentially surjective but has no section, so passing from a cochain
complex of `𝒪_Z`-modules to an arbitrary object of `D(𝒪_Z)` uses the chosen preimage
`Functor.objPreimage` and the chosen isomorphism `Functor.objObjPreimageIso`.  Conjugating by the
latter is what `derivedSheafHomPushforwardRepresentative` and
`pushforwardDerivedSheafHomExactSupportRepresentative` do, and it is why the component formula
for an arbitrary object is stated in terms of `derivedSheafHomPushforwardObjModelIso`, which
carries the same conjugation.

That conjugation is removable when the object *is* the class of a named cochain complex, which
is what `derivedSheafHomPushforwardNatIso_app_cochain` says, and the input is the
source-naturality of the identification on K-injective representatives.  For a morphism of
complexes that is `derivedSheafHomPushforwardModelIso_natural_source`, six squares composed; for
a morphism of the derived category it is
`derivedSheafHomPushforwardModelIso_natural_source_derived`, which composes with a K-injective
resolution `ρ` of the target to make the morphism the class of a chain map
(`exists_Q_map_eq_of_isKInjective`) and then cancels the invertible contribution of `Qρ`.  The
chain is cut into several small declarations and its reassociations are written as terms: at
these types a `rw [← Category.assoc]` and a `show` across the folded and unfolded spellings of
the `Representative` isomorphisms each exhaust the heartbeat budget on their own.

The category of `𝒪_X`-modules carries two definitionally equal spellings: sheaf Hom with exact
support is stated over `structureSheafRing`, which reduces to `X.presheaf ⋙ forget₂ _ _`, and
the internal Hom complex over `DCAG.SheafOfModules.StructureSheafModules`, which unfolds to
`(sheafCompose _ (forget₂ _ _)).obj X.sheaf`; the ringed-site constructions the latter are read
off from are stated over `DCAG.SheafOfModules.Tensor.ringSheaf X.O`, which unfolds to
`⟨X.sheaf.obj ⋙ forget₂ _ _, _⟩`.  The three meet only once
`DCAG.SheafOfModules.Tensor.ringSheaf`, `sheafCompose` and
`AlgebraicGeometry.SheafedSpace.sheaf` are unfolded, so all three are made locally
`instance_reducible`, and the preservation of K-injectivity by sheaf Hom with exact support is
restated once in the second spelling so that instance search finds it there.  For the same reason
the maps of internal Hom complexes are bundled as `sheafHomComplexHomMap`, whose ascribed source
and target are the space-level internal Hom complexes: the ringed-site construction they unfold
to is not exposed, so a goal mixing the two spellings is not one `rw` can act on.

## References

* [Stacks Project, Tag 0A77](https://stacks.math.columbia.edu/tag/0A77)
* [Stacks Project, Tag 0E2I](https://stacks.math.columbia.edu/tag/0E2I)
* [Stacks Project, Tag 0A76](https://stacks.math.columbia.edu/tag/0A76)
* [Stacks Project, Tag 08DI](https://stacks.math.columbia.edu/tag/08DI)
* [Stacks Project, Tag 08BJ](https://stacks.math.columbia.edu/tag/08BJ)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

attribute [local instance] HasDerivedCategory.standard

attribute [local instance_reducible] CategoryTheory.sheafCompose
  AlgebraicGeometry.SheafedSpace.sheaf DCAG.SheafOfModules.Tensor.ringSheaf

universe u

namespace RingedSpaceModuleAdjunction

/-- One step of the verification that a composite of commuting squares commutes: if the first
square commutes and the rest of the composite does, then so does the whole. -/
private theorem comp_naturality_step {C : Type*} [Category C] {a a' b b' z : C}
    {f : a ⟶ a'} {u : a ⟶ b} {u' : a' ⟶ b'} {g : b ⟶ b'} {t' : b' ⟶ z} {t : b ⟶ z}
    (h₁ : f ≫ u' = u ≫ g) (h₂ : g ≫ t' = t) : f ≫ u' ≫ t' = u ≫ t := by
  rw [← Category.assoc, h₁, Category.assoc, h₂]

/-- A commuting square of forward maps of two isomorphisms gives the commuting square of their
inverses. -/
private theorem inv_comp_eq_of_comp_hom_eq {C : Type*} [Category C] {X Y X' Y' : C}
    {e : X ≅ Y} {e' : X' ≅ Y'} {f : X ⟶ X'} {g : Y ⟶ Y'} (h : f ≫ e'.hom = e.hom ≫ g) :
    g ≫ e'.inv = e.inv ≫ f := by
  rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]

/-- The map of internal Hom complexes on a ringed space induced by precomposition with
`g : A' ⟶ A` and postcomposition with `f : I ⟶ J`, as a morphism between the canonical internal
Hom complexes of the space. -/
def sheafHomComplexHomMap (W : AlgebraicGeometry.RingedSpace.{u, u})
    {A A' I J : CochainComplex (SheafOfModules.{u} (structureSheafRing W)) ℤ}
    (g : A' ⟶ A) (f : I ⟶ J) :
    (DCAG.SheafOfModules.sheafHomComplex W.sheaf A I).obj ⟶
      (DCAG.SheafOfModules.sheafHomComplex W.sheaf A' J).obj :=
  RingedSite.homMap (DCAG.SheafOfModules.ringedSite W.sheaf) g f

/-- **The K-injective model of the derived internal Hom on a ringed space is natural.** It
intertwines the maps induced on derived internal Hom with the maps of internal Hom complexes, in
the source and in the K-injective target at once. -/
theorem derivedSheafHomComparison_naturality (W : AlgebraicGeometry.RingedSpace.{u, u})
    {A A' I J : CochainComplex (SheafOfModules.{u} (structureSheafRing W)) ℤ}
    [I.IsKInjective] [J.IsKInjective] (g : A' ⟶ A) (f : I ⟶ J) :
    ((DCAG.SheafOfModules.derivedSheafHom W.sheaf).map
            (DerivedCategory.Q.map g).op).app (DerivedCategory.Q.obj I) ≫
        ((DCAG.SheafOfModules.derivedSheafHom W.sheaf).obj
            (op (DerivedCategory.Q.obj A'))).map (DerivedCategory.Q.map f) ≫
          (DCAG.SheafOfModules.derivedSheafHomComparison W.sheaf A' J).hom =
      (DCAG.SheafOfModules.derivedSheafHomComparison W.sheaf A I).hom ≫
        DerivedCategory.Q.map (sheafHomComplexHomMap W g f) :=
  RingedSite.derivedSheafHomComparison_naturality
    (DCAG.SheafOfModules.ringedSite W.sheaf) g f

/-- The K-injective model of the derived internal Hom on a ringed space is natural in its
target: a morphism `f : I ⟶ J` of K-injective cochain complexes acts on `RSheafHom(A, -)` by
postcomposition with `f` on internal Hom complexes. -/
theorem derivedSheafHomComparison_naturality_target (W : AlgebraicGeometry.RingedSpace.{u, u})
    (A : CochainComplex (SheafOfModules.{u} (structureSheafRing W)) ℤ)
    {I J : CochainComplex (SheafOfModules.{u} (structureSheafRing W)) ℤ}
    [I.IsKInjective] [J.IsKInjective] (f : I ⟶ J) :
    ((DCAG.SheafOfModules.derivedSheafHom W.sheaf).obj
          (op (DerivedCategory.Q.obj A))).map (DerivedCategory.Q.map f) ≫
        (DCAG.SheafOfModules.derivedSheafHomComparison W.sheaf A J).hom =
      (DCAG.SheafOfModules.derivedSheafHomComparison W.sheaf A I).hom ≫
        DerivedCategory.Q.map (sheafHomComplexHomMap W (𝟙 A) f) := by
  simpa only [CategoryTheory.Functor.map_id, op_id, NatTrans.id_app, Category.id_comp]
    using derivedSheafHomComparison_naturality W (𝟙 A) f

namespace ClosedQuotientMorphismOfRingedSpaces

variable (S : ClosedQuotientMorphismOfRingedSpaces.{u})

/-- Sheaf Hom with exact support carries a K-injective cochain complex of `𝒪_X`-modules to a
K-injective cochain complex of `𝒪_Z`-modules, read in the vocabulary of the internal Hom
complex: the category of `𝒪_Z`-modules appears there as
`DCAG.SheafOfModules.StructureSheafModules S.Z.sheaf`. -/
instance isKInjective_sheafHomExactSupport_structureSheafModules
    (I : CochainComplex (SheafOfModules.{u} (structureSheafRing S.X)) ℤ) [I.IsKInjective] :
    CochainComplex.IsKInjective
      (C := DCAG.SheafOfModules.StructureSheafModules S.Z.sheaf)
      ((S.sheafHomExactSupport.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) :=
  S.isKInjective_sheafHomExactSupport I

/-- The functor `K ↦ RSheafHom_X(Ri_* M, K)` on `D(𝒪_X)`: the derived internal Hom out of the
derived pushforward of an object `M` of `D(𝒪_Z)`. -/
abbrev derivedSheafHomPushforward
    (M : DerivedCategory (SheafOfModules.{u} (structureSheafRing S.Z))) :
    DerivedCategory (SheafOfModules.{u} (structureSheafRing S.X)) ⥤
      DerivedCategory (SheafOfModules.{u} (structureSheafRing S.X)) :=
  (DCAG.SheafOfModules.derivedSheafHom S.X.sheaf).obj
    (op ((modulePushforward S.i).mapDerivedCategory.obj M))

/-- The functor `K ↦ Ri_* RSheafHom_Z(M, R ℰom(𝒪_Z, K))` on `D(𝒪_X)`: derived sheaf Hom with
exact support, then the derived internal Hom out of `M` on `Z`, then derived pushforward. -/
abbrev pushforwardDerivedSheafHomExactSupport
    (M : DerivedCategory (SheafOfModules.{u} (structureSheafRing S.Z))) :
    DerivedCategory (SheafOfModules.{u} (structureSheafRing S.X)) ⥤
      DerivedCategory (SheafOfModules.{u} (structureSheafRing S.X)) :=
  S.derivedSheafHomExactSupport ⋙
    (DCAG.SheafOfModules.derivedSheafHom S.Z.sheaf).obj (op M) ⋙
      (modulePushforward S.i).mapDerivedCategory

/-- The comparison of `RSheafHom_X(Ri_* M, -)` with its value at the chosen cochain complex
representing `M`, induced by the chosen isomorphism of `M` with the class of that complex. -/
def derivedSheafHomPushforwardRepresentative
    (M : DerivedCategory (SheafOfModules.{u} (structureSheafRing S.Z))) :
    S.derivedSheafHomPushforward M ≅
      S.derivedSheafHomPushforward (DerivedCategory.Q.obj (DerivedCategory.Q.objPreimage M)) :=
  (DCAG.SheafOfModules.derivedSheafHom S.X.sheaf).mapIso
    (Iso.op ((modulePushforward S.i).mapDerivedCategory.mapIso
      (DerivedCategory.Q.objObjPreimageIso M)))

/-- The comparison of `Ri_* RSheafHom_Z(M, R ℰom(𝒪_Z, -))` with its value at the chosen cochain
complex representing `M`, induced by the chosen isomorphism of `M` with the class of that
complex. -/
def pushforwardDerivedSheafHomExactSupportRepresentative
    (M : DerivedCategory (SheafOfModules.{u} (structureSheafRing S.Z))) :
    S.pushforwardDerivedSheafHomExactSupport M ≅
      S.pushforwardDerivedSheafHomExactSupport
        (DerivedCategory.Q.obj (DerivedCategory.Q.objPreimage M)) :=
  Functor.isoWhiskerLeft S.derivedSheafHomExactSupport
    (Functor.isoWhiskerRight
      ((DCAG.SheafOfModules.derivedSheafHom S.Z.sheaf).mapIso
        (Iso.op (DerivedCategory.Q.objObjPreimageIso M)))
      (modulePushforward S.i).mapDerivedCategory)

/-- The complex-level form of [Stacks, Tag 0E2I]: an isomorphism of complexes of `𝒪_X`-modules
`i_* SheafHom^•_Z(M, ℰom^•(𝒪_Z, I)) ≅ SheafHom^•_X(i_* M, I)`, natural in the target complex
`I`. -/
structure PushforwardSheafHomComplex where
  /-- The isomorphism `i_* SheafHom^•_Z(M, ℰom^•(𝒪_Z, I)) ≅ SheafHom^•_X(i_* M, I)`. -/
  iso : ∀ (M : CochainComplex (SheafOfModules.{u} (structureSheafRing S.Z)) ℤ)
      (I : CochainComplex (SheafOfModules.{u} (structureSheafRing S.X)) ℤ),
    ((modulePushforward S.i).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (DCAG.SheafOfModules.sheafHomComplex S.Z.sheaf M
          ((S.sheafHomExactSupport.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)).obj ≅
      (DCAG.SheafOfModules.sheafHomComplex S.X.sheaf
        (((modulePushforward S.i).mapHomologicalComplex (ComplexShape.up ℤ)).obj M) I).obj
  /-- The isomorphism is natural in the target complex: postcomposition with `f : I ⟶ J` on `Z`,
  after sheaf Hom with exact support and then pushed forward, is postcomposition with `f` on
  `X`. -/
  natural_right : ∀ (M : CochainComplex (SheafOfModules.{u} (structureSheafRing S.Z)) ℤ)
      {I J : CochainComplex (SheafOfModules.{u} (structureSheafRing S.X)) ℤ} (f : I ⟶ J),
    ((modulePushforward S.i).mapHomologicalComplex (ComplexShape.up ℤ)).map
          (sheafHomComplexHomMap S.Z (𝟙 M)
            ((S.sheafHomExactSupport.mapHomologicalComplex (ComplexShape.up ℤ)).map f)) ≫
        (iso M J).hom =
      (iso M I).hom ≫
        sheafHomComplexHomMap S.X
          (𝟙 (((modulePushforward S.i).mapHomologicalComplex (ComplexShape.up ℤ)).obj M)) f

/-- **The complex-level form of [Stacks, Tag 0E2I] follows from the underived form.** The
isomorphism is the comparison of the realization of `SheafHom^•_X(i_* M, I)` by
`i_* SheafHom^•_Z(M, ℰom^•(𝒪_Z, I))`, which the underived identification provides, with the
canonical internal Hom complex; its naturality in the target complex is the naturality of that
comparison. -/
def pushforwardSheafHomComplex : S.PushforwardSheafHomComplex where
  iso M I :=
    pushforwardSheafHomComplexIso S.pushforwardInternalHom
      (DCAG.SheafOfModules.sheafHomComplexComparison _) M I
  natural_right := fun M {_ _} f =>
    pushforwardSheafHomComplexIso_natural_right_homMap S.pushforwardInternalHom _ M f

/-- **Stacks 0E2I on K-injective representatives.** For a cochain complex `M` of `𝒪_Z`-modules
and a K-injective cochain complex `I` of `𝒪_X`-modules, both `RSheafHom_X(Ri_* M, I)` and
`Ri_* RSheafHom_Z(M, R ℰom(𝒪_Z, I))` are the class of a complex, and the complex-level
identification derived from `h` identifies the two. -/
def derivedSheafHomPushforwardModelIso
    (M : CochainComplex (SheafOfModules.{u} (structureSheafRing S.Z)) ℤ)
    (I : CochainComplex (SheafOfModules.{u} (structureSheafRing S.X)) ℤ) [I.IsKInjective] :
    (S.derivedSheafHomPushforward (DerivedCategory.Q.obj M)).obj (DerivedCategory.Q.obj I) ≅
      (S.pushforwardDerivedSheafHomExactSupport (DerivedCategory.Q.obj M)).obj
        (DerivedCategory.Q.obj I) :=
  ((DCAG.SheafOfModules.derivedSheafHom S.X.sheaf).mapIso
        ((modulePushforward S.i).mapDerivedCategoryFactors.app M).symm.op).app
      (DerivedCategory.Q.obj I) ≪≫
    DCAG.SheafOfModules.derivedSheafHomComparison S.X.sheaf
        (((modulePushforward S.i).mapHomologicalComplex (ComplexShape.up ℤ)).obj M) I ≪≫
      (DerivedCategory.Q.mapIso ((pushforwardSheafHomComplex S).iso M I)).symm ≪≫
        ((modulePushforward S.i).mapDerivedCategoryFactors.app
            (DCAG.SheafOfModules.sheafHomComplex S.Z.sheaf M
              ((S.sheafHomExactSupport.mapHomologicalComplex
                (ComplexShape.up ℤ)).obj I)).obj).symm ≪≫
          (modulePushforward S.i).mapDerivedCategory.mapIso
              (DCAG.SheafOfModules.derivedSheafHomComparison S.Z.sheaf M
                ((S.sheafHomExactSupport.mapHomologicalComplex
                  (ComplexShape.up ℤ)).obj I)).symm ≪≫
            (modulePushforward S.i).mapDerivedCategory.mapIso
              (((DCAG.SheafOfModules.derivedSheafHom S.Z.sheaf).obj
                  (op (DerivedCategory.Q.obj M))).mapIso
                (S.derivedSheafHomExactSupportKInjectiveIso I).symm)

/-- Naturality of the identification on K-injective representatives in the target complex: the
six identifications it is composed of are each natural in that complex. -/
theorem derivedSheafHomPushforwardModelIso_natural
    (M : CochainComplex (SheafOfModules.{u} (structureSheafRing S.Z)) ℤ)
    {I J : CochainComplex (SheafOfModules.{u} (structureSheafRing S.X)) ℤ}
    [I.IsKInjective] [J.IsKInjective] (f : I ⟶ J) :
    (S.derivedSheafHomPushforward (DerivedCategory.Q.obj M)).map (DerivedCategory.Q.map f) ≫
        (derivedSheafHomPushforwardModelIso S M J).hom =
      (derivedSheafHomPushforwardModelIso S M I).hom ≫
        (S.pushforwardDerivedSheafHomExactSupport (DerivedCategory.Q.obj M)).map
          (DerivedCategory.Q.map f) := by
  have h1 := ((DCAG.SheafOfModules.derivedSheafHom S.X.sheaf).map
    ((modulePushforward S.i).mapDerivedCategoryFactors.app M).symm.op.hom).naturality
      (DerivedCategory.Q.map f)
  have h2 := derivedSheafHomComparison_naturality_target S.X
    (((modulePushforward S.i).mapHomologicalComplex (ComplexShape.up ℤ)).obj M) f
  have h3c := inv_comp_eq_of_comp_hom_eq ((pushforwardSheafHomComplex S).natural_right M f)
  have h4 := (modulePushforward S.i).mapDerivedCategoryFactors.inv.naturality
    (sheafHomComplexHomMap S.Z (𝟙 M)
      ((S.sheafHomExactSupport.mapHomologicalComplex (ComplexShape.up ℤ)).map f))
  have h5i := inv_comp_eq_of_comp_hom_eq (derivedSheafHomComparison_naturality_target S.Z M
    ((S.sheafHomExactSupport.mapHomologicalComplex (ComplexShape.up ℤ)).map f))
  have h6i := inv_comp_eq_of_comp_hom_eq (S.derivedSheafHomExactSupportKInjectiveIso_natural f)
  have h3 := congrArg (fun φ => DerivedCategory.Q.map φ) h3c
  have h5 := congrArg (fun φ => (modulePushforward S.i).mapDerivedCategory.map φ) h5i
  have h6 := congrArg (fun φ => (modulePushforward S.i).mapDerivedCategory.map
    (((DCAG.SheafOfModules.derivedSheafHom S.Z.sheaf).obj
      (op (DerivedCategory.Q.obj M))).map φ)) h6i
  simp only [Functor.map_comp] at h3 h5 h6
  dsimp only [derivedSheafHomPushforwardModelIso, derivedSheafHomPushforward,
    pushforwardDerivedSheafHomExactSupport, Iso.trans_hom, Iso.symm_hom, Iso.app_hom,
    Iso.app_inv, Functor.mapIso_hom, Functor.mapIso_inv, Iso.op_hom, Functor.comp_map]
  simp only [Category.assoc]
  exact comp_naturality_step h1 (comp_naturality_step h2 (comp_naturality_step h3
    (comp_naturality_step h4 (comp_naturality_step h5 h6))))

/-- The identifications on K-injective representatives assemble into an isomorphism of functors
on the whole derived category, whose components at K-injective complexes are the given ones. -/
theorem exists_derivedSheafHomPushforwardCochainNatIso
    (M : CochainComplex (SheafOfModules.{u} (structureSheafRing S.Z)) ℤ) :
    ∃ e : S.derivedSheafHomPushforward (DerivedCategory.Q.obj M) ≅
        S.pushforwardDerivedSheafHomExactSupport (DerivedCategory.Q.obj M),
      ∀ (I : CochainComplex (SheafOfModules.{u} (structureSheafRing S.X)) ℤ) (hI : I.IsKInjective),
        e.hom.app (DerivedCategory.Q.obj I) =
          (@derivedSheafHomPushforwardModelIso S M I hI).hom := by
  have hiso (c : CochainComplex (SheafOfModules.{u} (structureSheafRing S.X)) ℤ) :
      IsIso (DerivedCategory.Q.map
        ((DCAG.Injectives.kInjectiveResolutionInclusion
          (SheafOfModules.{u} (structureSheafRing S.X))).app c)) := by
    rw [DerivedCategory.isIso_Q_map_iff_quasiIso]
    infer_instance
  exact exists_natIso_of_isoOnResolutions DerivedCategory.Q
    (HomologicalComplex.quasiIso (SheafOfModules.{u} (structureSheafRing S.X)) (ComplexShape.up ℤ))
    (DCAG.Injectives.kInjectiveResolutionFunctor (SheafOfModules.{u} (structureSheafRing S.X)))
    (DCAG.Injectives.kInjectiveResolutionInclusion (SheafOfModules.{u} (structureSheafRing S.X)))
    (fun I => I.IsKInjective)
    (fun c => DCAG.Injectives.kInjectiveResolutionFunctor_obj_isKInjective
      (SheafOfModules.{u} (structureSheafRing S.X)) c)
    _ _ (fun c hc => @derivedSheafHomPushforwardModelIso S M c hc)
    (fun hc hc' g => @derivedSheafHomPushforwardModelIso_natural S M _ _ hc hc' g)

/-- **Stacks 0E2I for a cochain complex on the closed subspace.** For a cochain complex `M` of
`𝒪_Z`-modules, the derived internal Hom out of `Ri_* M` on `X` is derived sheaf Hom with exact
support followed by the derived internal Hom out of `M` on `Z` followed by derived
pushforward. -/
def derivedSheafHomPushforwardCochainNatIso
    (M : CochainComplex (SheafOfModules.{u} (structureSheafRing S.Z)) ℤ) :
    S.derivedSheafHomPushforward (DerivedCategory.Q.obj M) ≅
      S.pushforwardDerivedSheafHomExactSupport (DerivedCategory.Q.obj M) :=
  (exists_derivedSheafHomPushforwardCochainNatIso S M).choose

/-- **Stacks Project, Tag 0E2I.** For every object `M` of `D(𝒪_Z)`, the derived internal Hom out
of the derived pushforward `Ri_* M` is derived sheaf Hom with exact support, followed by the
derived internal Hom out of `M` on `Z`, followed by derived pushforward:
`R ℰom_X(Ri_* M, -) ≅ Ri_* R ℰom_Z(M, R ℰom(𝒪_Z, -))`. -/
@[stacks 0E2I "the derived isomorphism, as an isomorphism of functors on D(O_X)"]
def derivedSheafHomPushforwardNatIso
    (M : DerivedCategory (SheafOfModules.{u} (structureSheafRing S.Z))) :
    (DCAG.SheafOfModules.derivedSheafHom S.X.sheaf).obj
        (op ((modulePushforward S.i).mapDerivedCategory.obj M)) ≅
      S.derivedSheafHomExactSupport ⋙
        (DCAG.SheafOfModules.derivedSheafHom S.Z.sheaf).obj (op M) ⋙
          (modulePushforward S.i).mapDerivedCategory :=
  S.derivedSheafHomPushforwardRepresentative M ≪≫
    derivedSheafHomPushforwardCochainNatIso S (DerivedCategory.Q.objPreimage M) ≪≫
      (S.pushforwardDerivedSheafHomExactSupportRepresentative M).symm

/-- **Stacks Project, Tag 0A77.** Derived sheaf Hom with exact support followed by derived
pushforward is the derived internal Hom out of the derived pushforward of the structure sheaf of
the closed subspace: `Ri_* R ℰom(𝒪_Z, -) ≅ R ℰom_X(Ri_* 𝒪_Z, -)`. -/
@[stacks 0A77 "via the derived internal Hom bifunctor"]
def derivedSheafHomExactSupportPushforwardNatIso :
    S.derivedSheafHomExactSupport ⋙ (modulePushforward S.i).mapDerivedCategory ≅
      (DCAG.SheafOfModules.derivedSheafHom S.X.sheaf).obj
        (op ((modulePushforward S.i).mapDerivedCategory.obj
          (RingedSite.derivedStructureSheaf (DCAG.SheafOfModules.ringedSite S.Z.sheaf)))) :=
  (Functor.isoWhiskerLeft S.derivedSheafHomExactSupport
      (Functor.leftUnitor (modulePushforward S.i).mapDerivedCategory)).symm ≪≫
    (Functor.isoWhiskerLeft S.derivedSheafHomExactSupport
        (Functor.isoWhiskerRight
          (RingedSite.derivedStructureSheafHomNatIso
            (DCAG.SheafOfModules.ringedSite S.Z.sheaf))
          (modulePushforward S.i).mapDerivedCategory)).symm ≪≫
      (derivedSheafHomPushforwardNatIso S
        (RingedSite.derivedStructureSheaf
          (DCAG.SheafOfModules.ringedSite S.Z.sheaf))).symm

end ClosedQuotientMorphismOfRingedSpaces

end RingedSpaceModuleAdjunction

end
