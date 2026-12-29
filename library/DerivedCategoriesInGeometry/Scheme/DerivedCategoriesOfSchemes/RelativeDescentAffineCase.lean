/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/RelativeDescentAffineCase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedEquivalenceStandard
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentAffineBase
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentAffineSections
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentStandardModel
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeTorAmplitudeRestriction
public import Preliminaries.MoreOnAlgebra.RelativelyPerfect.ColimitHom
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsSelfIso

/-!
# The affine case of Tag 0DI7 over an affine open of the base

Let `V₀` be an affine open of `X₀` contained in the preimage of an affine open `W₀ ⊆ S₀`, the
situation of `AlgebraicGeometry.RelativeDescentSituation.IsAffineOpenOverAffine`. Over such a
`V₀` the restricted relative descent situation of Stacks 0DI6 is a filtered system of affine
schemes whose rings are `Γ(Vᵢ) = Rᵢ ⊗_{R₀} A₀` with `R₀ = Γ(W₀)`, `Rᵢ = Γ(g_i^{-1}W₀)` and
`A₀ = Γ(V₀)`, and `R = colim Rᵢ`; that is exactly the system the ring-theoretic Tag 0DHX
consumes. This file deduces Tag 0DI7 for the restriction to `V₀` from Tag 0DHX read over that
system, and assembles the hypothesis `haffine` of the reduction
`restrictHomDescent_family_of_isAffineOpen_over_affine_of_sup` for a family of second
arguments.

The translation between the system of morphism sets in `D(𝒪_{Vᵢ})` and the system of morphism
sets over the rings `Γ(Vᵢ)` is carried by `AffineDerivedHomEquiv` and its naturality predicate
`AffineDerivedHomEquiv.IsNatural`, which are hypotheses of the results below. They are the two
inputs the Stacks proof reads off Tags 06Z0, 08E5 and 0DHY and off the affine comparison square.
The first is reduced here to a single comparison of *objects* over `V₀`:
`affineDerivedHomEquivOfBaseIso` builds an `AffineDerivedHomEquiv` from identifications of the
derived pullbacks of `K₀|_{V₀}` and `L₀|_{V₀}` with the sheafifications of the avatars, the
passage from objects to morphism sets being Tag 06Z0 at
`CategoryTheory.HasDerivedCategory.standard` and the passage from `V₀` to the stages and to the
limit being the affine comparison square of [Stacks, Tag 08DW]. The second is the composition
cocycle of `AlgebraicGeometry.StandardModel.affinePullbackComparison` and remains a hypothesis.
Everything else — the colimit of the rings, the filteredness of the index, the flatness and
finite presentation of `R₀ ⟶ A₀`, and the shift bookkeeping which makes the family instantiation
work — is supplied here.

## Main definitions

* `AlgebraicGeometry.derivedTildeObj`, `AlgebraicGeometry.derivedPullbackIsoHomEquiv` and
  `AlgebraicGeometry.affineHomEquivOfIso`: derived sheafification read at a variable ring, the
  bijection on derived morphism sets induced by an isomorphism of schemes, and the resulting
  identification of the derived morphism sets of a scheme isomorphic to `Spec R` with those of
  `R`.
* `AlgebraicGeometry.RelativeDescentSituation.AffineDerivedHomEquiv`: the ring-level avatars of
  `K₀|_{V₀}` and `L₀|_{V₀}`, their pseudo-coherence and finite Tor dimension over `R₀`, and the
  bijections between the derived morphism sets over `Vᵢ` and over `Γ(Vᵢ)`, at a stage and at the
  limit.
* `AlgebraicGeometry.RelativeDescentSituation.AffineDerivedHomEquiv.IsNatural`: those bijections
  commute with the transition maps of the two systems and with their comparison maps to the
  limit.
* `AlgebraicGeometry.RelativeDescentSituation.AffineRingTranslation`: the two together.
* `AlgebraicGeometry.RelativeDescentSituation.stageSpecIso` and `limitSpecIso`: the stages and
  the limit of the restricted situation as the spectra of the algebras of Tag 0DHX.
* `AlgebraicGeometry.RelativeDescentSituation.stageAlgebraUnit` and `limitAlgebraUnit`: the units
  `A₀ ⟶ Rᵢ ⊗_{R₀} A₀` and `A₀ ⟶ R ⊗_{R₀} A₀` of those algebras.

## Main results

* `AlgebraicGeometry.RelativeDescentSituation.stageSpecIso_hom_comp` and
  `limitSpecIso_hom_comp`: `Vᵢ ⟶ V₀` and `V ⟶ V₀` are `Spec` of those units, one leg of the
  pushout squares of `isPushout_appTop_restrictToBasePreimage` and its limit analogue.
* `AlgebraicGeometry.RelativeDescentSituation.restrictHomDescent_of_affineDerivedHomEquiv`:
  **Tag 0DI7 for the restriction to an affine open over an affine open of the base, from Tag
  0DHX.** The surjectivity and the eventual injectivity of
  `PseudoCoherence.stageDerivedHom_descent` transported along a natural
  `AffineDerivedHomEquiv`.
* `AlgebraicGeometry.RelativeDescentSituation.restrictHomDescent_of_affineRingTranslation` and
  `restrictHomDescent_of_isAffineOpenOverAffine`: the same with the translation bundled, and
  with the affine open of the base produced by `IsAffineOpenOverAffine`.
* `AlgebraicGeometry.isQuasicoherent_homology_shift`: quasi-coherence of the cohomology sheaves
  is stable under shifting.

## Implementation notes

The hypotheses on `K₀` and `L₀` are those of Tag 0DI7 and are deliberately asymmetric: `K₀` is
pseudo-coherent, with no quasi-coherence asked of it, while `L₀` is required to lie in
`D_QCoh(𝒪_{X₀})` as well as to have finite Tor dimension over `S₀`. Quasi-coherence of `L₀` is
not a consequence of its Tor amplitude, and it is what makes the ring-level avatar of `L₀|_{V₀}`
exist at all, by the essential surjectivity clause of Tag 06Z0.

The index universe is identified with the universe of the schemes.
`PseudoCoherence.stageDerivedObj` and its morphism sets take three universes — the index, the
index category's morphisms and the rings — and
`PseudoCoherence.isColimit_mapCocone_commAlgCat_uliftFunctor`, the only route to the colimit
hypothesis of Tag 0DHX, has all three equal. The index category here is a preorder, so
its morphism universe is already its object universe; the remaining identification is the index
with the rings, which is why `D : RelativeDescentSituation.{u, u} I` for `I : Type u` throughout.

`AffineDerivedHomEquiv` carries the `Γ(W₀)`-algebra structure of `Γ(V₀)` in the types of its
fields rather than as a parameter: it is the one induced by `D.X₀.hom.resLE W₀ V₀`, the same one
`moduleFlat_appTop_resLE` and `algebraFinitePresentation_appTop_resLE` install, so the structure
is a self-contained statement and no transport is needed when its fields are fed to Tag 0DHX.

The morphism sets over the stages and over the limit are written as a value of
`AlgebraicGeometry.RelativeDescentSituation.homFunctor` and as the vertex of
`AlgebraicGeometry.RelativeDescentSituation.homCocone`. Those are definitionally the spelled-out
derived morphism sets, and the comparison between the derived pullbacks of the restricted
situation and the restrictions of the derived pullbacks is then not re-elaborated in the type of
every field. Spelling them out instead exceeds the heartbeat limit on the `structure`
declaration under the module system, where it elaborates in seconds at the accessor spelling.

Three ways of checking which `HasDerivedCategory` instance a statement here is at report success
while checking nothing, and all three were met in writing this file. The pretty-printer gives up
on the larger types, so counting occurrences in `#check` output under `pp.explicit` scores them
as zero. Filtering constant names for `HasDerivedCategory` misses the lower-case instance names
of the competing model, for which the filter must be `erivedCategory`. And the model-carrying
constant is `HasDerivedCategory.standard` at the root namespace, so a comparison against
`CategoryTheory.HasDerivedCategory.standard` matches nothing and reports every declaration as
off-model. What does work is extracting `Lean.Expr.getUsedConstants` from the declaration's type
and comparing against the root-level name; the bodies of imported theorems are not reachable
through `Lean.ConstantInfo.value?`, so the value half is carried by `#print axioms`.

`derivedTildeObj` exists so that the sheafifications appearing in the hypotheses of
`affineDerivedHomEquivOfSpecIso` are named at a *variable* ring. Every typeclass about
`AlgebraicGeometry.tilde.functor` is stated for a variable `R : CommRingCat`, whose coercion has
head `CommRingCat.carrier`, while `↑(CommRingCat.of A)` reduces to `A`; synthesis of
`(tilde.functor (CommRingCat.of A)).Additive` therefore finds nothing, and the stage and limit
algebras of Tag 0DHX are presented exactly that way.

The hypotheses on `K₀` and `L₀` are pseudo-coherence on `X₀` and finite Tor dimension relative
to `X₀ ⟶ S₀`; no affineness or flatness beyond the fields of the datum of Stacks 0DI6 is
assumed.

## References

* [Stacks Project, Tag 0DI7](https://stacks.math.columbia.edu/tag/0DI7)
* [Stacks Project, Tag 0DI6](https://stacks.math.columbia.edu/tag/0DI6)
* [Stacks Project, Tag 0DHX](https://stacks.math.columbia.edu/tag/0DHX)
* [Stacks Project, Tag 06Z0](https://stacks.math.columbia.edu/tag/06Z0)
* [Stacks Project, Tag 08DR](https://stacks.math.columbia.edu/tag/08DR)
* [Stacks Project, Tag 08DW](https://stacks.math.columbia.edu/tag/08DW)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open RingedSpaceModuleAdjunction
open DCAG.TorAmplitude
open scoped TensorProduct
open CochainComplex.DerivedExtensionScalars
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)

attribute [local instance 10000] HasDerivedCategory.standard

universe u

namespace AlgebraicGeometry

/-! ### The derived morphism sets of a scheme isomorphic to a spectrum -/

/-- The derived sheafification on `Spec R` of an object of `D(R)`. -/
def derivedTildeObj (R : CommRingCat.{u}) (M : DerivedCategory (ModuleCat.{u} R)) :
    DerivedCategory (SheafOfModules.{u} (structureSheafRing (Spec R).toRingedSpace)) :=
  (tilde.functor R).mapDerivedCategory.obj M

/-- **Quasi-coherence of the cohomology sheaves is stable under shifting.** The cohomology
sheaves of `E⟦m⟧` are those of `E`, reindexed by `m`. -/
theorem isQuasicoherent_homology_shift {X : Scheme.{u}} (E : DerivedCategory X.Modules)
    (hE : ∀ n : ℤ, ((DerivedCategory.homologyFunctor X.Modules n).obj E).IsQuasicoherent)
    (m n : ℤ) :
    ((DerivedCategory.homologyFunctor X.Modules n).obj (E⟦m⟧)).IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    (((DerivedCategory.homologyFunctor X.Modules 0).shiftIso m n (m + n) rfl).app E).symm
    (hE (m + n))

/-- Derived sheafification on `Spec R` carries an isomorphism of objects of `D(R)` to one of
their images. -/
def derivedTildeObjMapIso (R : CommRingCat.{u}) {M N : DerivedCategory (ModuleCat.{u} R)}
    (e : M ≅ N) : derivedTildeObj R M ≅ derivedTildeObj R N :=
  (tilde.functor R).mapDerivedCategory.mapIso e

end AlgebraicGeometry

namespace AlgebraicGeometry.RelativeDescentSituation

variable {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)] (D : RelativeDescentSituation.{u, u} I)

attribute [local implicit_reducible] restrict

/-! ### The translation of the system of derived morphism sets into the ring-level system -/

section Translation

variable (W₀ : (D.descent.system.obj (op D.descent.base)).Opens)
  (V₀ : D.X₀.left.Opens) (hV₀ : IsAffineOpen V₀) (hVW : V₀ ≤ D.X₀.hom ⁻¹ᵁ W₀)
  (K₀ L₀ : DerivedCategory (SheafOfModules.{u} (structureSheafRing D.X₀.left.toRingedSpace)))

/-- **The affine dictionary on `V₀`.** Objects `𝕂`, `𝕃` of `D(Γ(V₀))`, with `𝕂` pseudo-coherent
and `𝕃` of finite Tor dimension over `Γ(W₀)`, together with bijections between the morphism sets
`Hom_{D(𝒪_{Vᵢ})}(Lf_{i0}^*(K₀|_{V₀}), Lf_{i0}^*(L₀|_{V₀}))` and the morphism sets between the
extensions of scalars of `𝕂` and `𝕃` to `Γ(Vᵢ)`, at a stage and at the limit. -/
structure AffineDerivedHomEquiv where
  /-- The avatar of `K₀|_{V₀}` as an object of `D(Γ(V₀))`. -/
  moduleFst : DerivedCategory (ModuleCat.{u} Γ(V₀.toScheme, ⊤))
  /-- The avatar of `L₀|_{V₀}` as an object of `D(Γ(V₀))`. -/
  moduleSnd : DerivedCategory (ModuleCat.{u} Γ(V₀.toScheme, ⊤))
  /-- The avatar of `K₀|_{V₀}` is pseudo-coherent over `Γ(V₀)`. -/
  isPseudoCoherent_moduleFst : DCAG.PseudoCoherence.IsPseudoCoherent moduleFst
  /-- The avatar of `L₀|_{V₀}` has finite Tor dimension over `Γ(W₀)`. -/
  hasFiniteTorDimension_moduleSnd :
    letI : Algebra Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
      ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.toAlgebra
    HasFiniteTorDimensionCanonical Γ(W₀.toScheme, ⊤)
      ((ModuleCat.restrictScalars
        (algebraMap Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤))).mapDerivedCategory.obj moduleSnd)
  /-- At a stage, the derived morphism sets over `Vᵢ` and over `Γ(Vᵢ)` agree. -/
  stageEquiv :
    letI : Algebra Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
      ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.toAlgebra
    ∀ i : D.LaterIndex,
      ((D.restrict V₀ hV₀.isCompact).homFunctor
          ((derivedPullback V₀.ι.toLRSHom.toShHom).obj K₀)
          ((derivedPullback V₀.ι.toLRSHom.toShHom).obj L₀)).obj i ≃
      (PseudoCoherence.stageDerivedObj (D.baseRingAlgDiagram W₀) Γ(V₀.toScheme, ⊤) i moduleFst ⟶
        PseudoCoherence.stageDerivedObj (D.baseRingAlgDiagram W₀) Γ(V₀.toScheme, ⊤) i moduleSnd)
  /-- At the limit, the derived morphism sets over `V` and over `R ⊗_{R₀} Γ(V₀)` agree. -/
  limitEquiv :
    letI : Algebra Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
      ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.toAlgebra
    ((D.restrict V₀ hV₀.isCompact).homCocone
        ((derivedPullback V₀.ι.toLRSHom.toShHom).obj K₀)
        ((derivedPullback V₀.ι.toLRSHom.toShHom).obj L₀)).pt ≃
      (PseudoCoherence.limitDerivedObj (D.baseRingAlgCocone W₀) Γ(V₀.toScheme, ⊤) moduleFst ⟶
        PseudoCoherence.limitDerivedObj (D.baseRingAlgCocone W₀) Γ(V₀.toScheme, ⊤) moduleSnd)

/-- **The affine dictionary is a morphism of systems with their cocones.** The bijections of an
`AffineDerivedHomEquiv` carry the transition maps of the system of derived morphism sets over the
`Vᵢ` to the transition maps of extension of scalars, and the comparison maps to the limit to the
comparison maps over the colimit of the rings. This is the composition cocycle of
`AlgebraicGeometry.StandardModel.affinePullbackComparison`. -/
def AffineDerivedHomEquiv.IsNatural
    (a : D.AffineDerivedHomEquiv W₀ V₀ hV₀ hVW K₀ L₀) : Prop :=
  let : Algebra Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
    ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.toAlgebra
  (∀ {i j : D.LaterIndex} (f : i ⟶ j) (φ : _),
      a.stageEquiv j ((D.restrict V₀ hV₀.isCompact).homTransition
          ((derivedPullback V₀.ι.toLRSHom.toShHom).obj K₀)
          ((derivedPullback V₀.ι.toLRSHom.toShHom).obj L₀) (leOfHom f) φ) =
        PseudoCoherence.stageDerivedHomTransition (D.baseRingAlgDiagram W₀)
          Γ(V₀.toScheme, ⊤) f a.moduleFst a.moduleSnd (a.stageEquiv i φ)) ∧
    ∀ (i : D.LaterIndex) (φ : _),
      a.limitEquiv ((D.restrict V₀ hV₀.isCompact).homComparison
          ((derivedPullback V₀.ι.toLRSHom.toShHom).obj K₀)
          ((derivedPullback V₀.ι.toLRSHom.toShHom).obj L₀) i φ) =
        PseudoCoherence.stageDerivedHomComparison (D.baseRingAlgCocone W₀)
          Γ(V₀.toScheme, ⊤) i a.moduleFst a.moduleSnd (a.stageEquiv i φ)

/-- The affine dictionary on `V₀` together with its naturality. -/
def AffineRingTranslation : Prop :=
  ∃ a : D.AffineDerivedHomEquiv W₀ V₀ hV₀ hVW K₀ L₀, a.IsNatural

/-! ### The affine dictionary from the comparison of objects -/

/-- **`Vᵢ` is the spectrum of the stage algebra of Tag 0DHX.** `Vᵢ` is affine, and its ring of
sections is `Rᵢ ⊗_{R₀} A₀` by `stageAlgebraIsoSections`. -/
def stageSpecIso (hW₀ : IsAffineOpen W₀) (i : D.LaterIndex) :
    letI : Algebra Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
      ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.toAlgebra
    (D.restrict V₀ hV₀.isCompact).schemeAt i ≅
      Spec (CommRingCat.of (PseudoCoherence.stageAlgebra
        (D.baseRingAlgDiagram W₀) Γ(V₀.toScheme, ⊤) i)) :=
  let : Algebra Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
    ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.toAlgebra
  have : IsAffine ((D.restrict V₀ hV₀.isCompact).schemeAt i) :=
    D.isAffine_restrict_schemeAt V₀ hV₀ i
  Scheme.isoSpec _ ≪≫ Scheme.Spec.mapIso (D.stageAlgebraIsoSections W₀ V₀ hV₀ hVW hW₀ i).op

/-- **`V` is the spectrum of the algebra Tag 0DHX builds over the colimit.** `V` is affine, and
its ring of sections is `R ⊗_{R₀} A₀` by `limitAlgebraIsoSections`. -/
def limitSpecIso (hW₀ : IsAffineOpen W₀) :
    letI : Algebra Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
      ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.toAlgebra
    (D.restrict V₀ hV₀.isCompact).limitScheme ≅
      Spec (CommRingCat.of
        ((D.baseRingAlgCocone W₀).pt ⊗[Γ(W₀.toScheme, ⊤)] Γ(V₀.toScheme, ⊤))) :=
  let : Algebra Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
    ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.toAlgebra
  have : IsAffine ((D.restrict V₀ hV₀.isCompact).limitScheme) :=
    D.isAffine_restrict_limitScheme V₀ hV₀
  Scheme.isoSpec _ ≪≫ Scheme.Spec.mapIso (D.limitAlgebraIsoSections W₀ V₀ hV₀ hVW hW₀).op

/-- The unit `A₀ ⟶ Rᵢ ⊗_{R₀} A₀` of the stage algebra of Tag 0DHX, as a morphism of
`CommRingCat`. -/
def stageAlgebraUnit (i : D.LaterIndex) :
    letI : Algebra Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
      ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.toAlgebra
    Γ(V₀.toScheme, ⊤) ⟶ CommRingCat.of (PseudoCoherence.stageAlgebra
      (D.baseRingAlgDiagram W₀) Γ(V₀.toScheme, ⊤) i) :=
  let : Algebra Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
    ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.toAlgebra
  CommRingCat.ofHom
    (PseudoCoherence.baseToStageMap (D.baseRingAlgDiagram W₀) Γ(V₀.toScheme, ⊤) i)

/-- The unit `A₀ ⟶ R ⊗_{R₀} A₀` of the algebra Tag 0DHX builds over the colimit, as a morphism
of `CommRingCat`. -/
def limitAlgebraUnit :
    letI : Algebra Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
      ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.toAlgebra
    Γ(V₀.toScheme, ⊤) ⟶ CommRingCat.of
      ((D.baseRingAlgCocone W₀).pt ⊗[Γ(W₀.toScheme, ⊤)] Γ(V₀.toScheme, ⊤)) :=
  let : Algebra Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
    ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.toAlgebra
  CommRingCat.ofHom (PseudoCoherence.baseToLimitMap (D.baseRingAlgCocone W₀) Γ(V₀.toScheme, ⊤))

/-- The `Spec` of a unit `u`, read around `isoSpec` and a ring isomorphism `e` of sections, is the
map `f` followed by `isoSpec`, provided `u ≫ e.hom` is the map of sections of `f`. -/
private theorem isoSpec_trans_mapIso_hom_comp {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
    {A : CommRingCat.{u}} (e : A ≅ Γ(X, ⊤)) (u : Γ(Y, ⊤) ⟶ A) (f : X ⟶ Y)
    (h : u ≫ e.hom = f.appTop) :
    (Scheme.isoSpec X ≪≫ Scheme.Spec.mapIso e.op).hom ≫ Spec.map u =
      f ≫ (Scheme.isoSpec Y).hom := by
  rw [Iso.trans_hom, Category.assoc,
    show (Scheme.Spec.mapIso e.op).hom = Spec.map e.hom from rfl, ← Spec.map_comp, h,
    Scheme.isoSpec_hom_naturality]

/-- **The stage `Vᵢ ⟶ V₀` is `Spec` of the unit of the stage algebra.** The square commutes
because `stageAlgebraIsoSections` carries the unit `A₀ ⟶ Rᵢ ⊗_{R₀} A₀` of the tensor product to
the map of sections of `Vᵢ ⟶ V₀`, that being one leg of the pushout square. -/
theorem stageSpecIso_hom_comp (hW₀ : IsAffineOpen W₀) (i : D.LaterIndex) :
    letI : Algebra Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
      ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.toAlgebra
    haveI : IsAffine V₀.toScheme := hV₀
    (D.stageSpecIso W₀ V₀ hV₀ hVW hW₀ i).hom ≫
        Spec.map (D.stageAlgebraUnit W₀ V₀ hVW i) =
      (D.restrict V₀ hV₀.isCompact).toFixedStage i ≫ (Scheme.isoSpec V₀.toScheme).hom :=
  let : Algebra Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
    ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.toAlgebra
  have : IsAffine V₀.toScheme := hV₀
  have : IsAffine ((D.restrict V₀ hV₀.isCompact).schemeAt i) :=
    D.isAffine_restrict_schemeAt V₀ hV₀ i
  have : IsAffine (D.restrict V₀ hV₀.isCompact).X₀.left := D.isAffine_restrict_X₀ V₀ hV₀
  isoSpec_trans_mapIso_hom_comp _ _ _
    (IsPushout.inr_isoIsPushout_hom _ _ _
      (D.isPushout_appTop_restrictToBasePreimage W₀ V₀ hV₀ hVW hW₀ i))

/-- **The limit `V ⟶ V₀` is `Spec` of the unit of the colimit algebra.** The limit analogue of
`stageSpecIso_hom_comp`. -/
theorem limitSpecIso_hom_comp (hW₀ : IsAffineOpen W₀) :
    letI : Algebra Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
      ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.toAlgebra
    haveI : IsAffine V₀.toScheme := hV₀
    (D.limitSpecIso W₀ V₀ hV₀ hVW hW₀).hom ≫ Spec.map (D.limitAlgebraUnit W₀ V₀ hVW) =
      (D.restrict V₀ hV₀.isCompact).limitToFixedStage ≫ (Scheme.isoSpec V₀.toScheme).hom :=
  let : Algebra Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
    ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.toAlgebra
  have : IsAffine V₀.toScheme := hV₀
  have : IsAffine ((D.restrict V₀ hV₀.isCompact).limitScheme) :=
    D.isAffine_restrict_limitScheme V₀ hV₀
  have : IsAffine (D.restrict V₀ hV₀.isCompact).X₀.left := D.isAffine_restrict_X₀ V₀ hV₀
  isoSpec_trans_mapIso_hom_comp _ _ _
    (IsPushout.inr_isoIsPushout_hom _ _ _
      (D.isPushout_appTop_restrictToBasePreimageLimit W₀ V₀ hV₀ hVW hW₀))

/-! ### Tag 0DI7 over an affine open lying over an affine open of the base -/

/-- **Tag 0DI7 for the restriction to an affine open of `X₀` lying over an affine open of `S₀`.**
The system of rings `Rᵢ = Γ(g_i^{-1}W₀)` has colimit `R`, the index is filtered and `R₀ ⟶ A₀` is
flat of finite presentation, so Tag 0DHX applies to the avatars; the dictionary carries its
surjectivity and eventual injectivity back to the derived morphism sets over the `Vᵢ`. -/
theorem restrictHomDescent_of_affineDerivedHomEquiv (hW₀ : IsAffineOpen W₀)
    (a : D.AffineDerivedHomEquiv W₀ V₀ hV₀ hVW K₀ L₀) (ha : a.IsNatural) :
    D.RestrictHomDescent K₀ L₀ V₀ hV₀.isCompact :=
  let : Algebra Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
    ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.toAlgebra
  by
  have : Module.Flat Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
    D.moduleFlat_appTop_resLE W₀ V₀ hVW hW₀ hV₀
  have : Algebra.FinitePresentation Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
    D.algebraFinitePresentation_appTop_resLE W₀ V₀ hVW hW₀ hV₀
  have : IsFiltered D.LaterIndex := D.isFiltered_laterIndex
  have hc := PseudoCoherence.isColimit_mapCocone_commAlgCat_uliftFunctor
    (D.isColimitBaseRingAlgCocone W₀ hW₀)
  obtain ⟨htransition, hcomparison⟩ := ha
  refine ⟨fun ψ => ?_, fun i φ φ' hφ => ?_⟩
  · obtain ⟨i, φr, hφr⟩ := PseudoCoherence.exists_stageDerivedHom
      (D.baseRingAlgDiagram W₀) (D.baseRingAlgCocone W₀) hc Γ(V₀.toScheme, ⊤)
      a.moduleFst a.moduleSnd a.isPseudoCoherent_moduleFst
      a.hasFiniteTorDimension_moduleSnd (a.limitEquiv ψ)
    exact ⟨i, (a.stageEquiv i).symm φr, a.limitEquiv.injective
      ((hcomparison i _).trans
        ((congrArg _ ((a.stageEquiv i).apply_symm_apply φr)).trans hφr))⟩
  · obtain ⟨j, f, hf⟩ := PseudoCoherence.exists_stageDerivedHomTransition_eq
      (D.baseRingAlgDiagram W₀) (D.baseRingAlgCocone W₀) hc Γ(V₀.toScheme, ⊤)
      a.moduleFst a.moduleSnd a.isPseudoCoherent_moduleFst
      a.hasFiniteTorDimension_moduleSnd i (a.stageEquiv i φ) (a.stageEquiv i φ')
      (((hcomparison i φ).symm.trans (congrArg a.limitEquiv hφ)).trans (hcomparison i φ'))
    exact ⟨j, leOfHom f, (a.stageEquiv j).injective
      ((htransition f φ).trans (hf.trans (htransition f φ').symm))⟩

/-- **Tag 0DI7 for the restriction to an affine open of `X₀` lying over an affine open of `S₀`**,
with the dictionary bundled. -/
theorem restrictHomDescent_of_affineRingTranslation (hW₀ : IsAffineOpen W₀)
    (h : D.AffineRingTranslation W₀ V₀ hV₀ hVW K₀ L₀) :
    D.RestrictHomDescent K₀ L₀ V₀ hV₀.isCompact :=
  let ⟨a, ha⟩ := h
  D.restrictHomDescent_of_affineDerivedHomEquiv W₀ V₀ hV₀ hVW K₀ L₀ hW₀ a ha

end Translation

end AlgebraicGeometry.RelativeDescentSituation

end
