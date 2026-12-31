/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/RelativelyPerfectOpenLocality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectArrowIso
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.OpenImmersionRestriction
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.DerivedPullback
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Locality
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatRepresentative
public import SchemeTheory.TopologiesOnSchemes.InverseImageArrowOpenImmersion

/-!
# Relative perfectness is local on the source

Let `f : X ⟶ S` be a morphism of schemes.  An object `E` of `D(𝒪_X)` is `S`-perfect,
[Stacks, Tag 0DI0], if it is pseudo-coherent and locally has finite Tor dimension over `f⁻¹𝒪_S`.
Both conditions, and so relative perfectness, restrict along open immersions `U ⟶ X` and may be
checked on a covering of `X` by open immersions.

## Main definitions

* `AlgebraicGeometry.RingedSpace.isoOfRange`: an open immersion of ringed spaces is an isomorphism
  onto the open subspace given by its range.
* `AlgebraicGeometry.RingedSpace.openImmersionSquareModuleIso`,
  `AlgebraicGeometry.RingedSpace.derivedOpenImmersionSquareIso`: the isomorphism
  `ι^* ⋙ a_* ≅ b_* ⋙ ψ^*` for a square `ι ≫ b = a ≫ ψ` with `ι` and `ψ` open immersions and `U` the
  preimage of the range of `ψ`, and its derived version.
* `AlgebraicGeometry.Scheme.Hom.derivedScalarRestrictionOpenImmersionIso`: derived restriction of
  scalars to `f⁻¹𝒪_S` commutes with restriction along an open immersion.

## Main results

* `DCAG.Cohomology.TorAmplitude.locallyHasFiniteTorDimension_derivedPullback`: derived pullback
  preserves locally finite Tor dimension.
* `DCAG.Cohomology.TorAmplitude.locallyHasFiniteTorDimension_of_openImmersion_cover`,
  `AlgebraicGeometry.RingedSpace.isPseudoCoherent_of_openImmersion_cover`: locally finite Tor
  dimension and pseudo-coherence may be checked on a covering by open immersions.
* `AlgebraicGeometry.Scheme.Hom.isPerfectRelativeTo_comp_openImmersion`,
  `AlgebraicGeometry.Scheme.Hom.isPerfectRelativeTo_of_openImmersion_cover`: relative perfectness
  restricts along open immersions and may be checked on a covering by them.

## References

* [Stacks Project, Tag 0DI0](https://stacks.math.columbia.edu/tag/0DI0)
* [Stacks Project, Tag 08CG](https://stacks.math.columbia.edu/tag/08CG)
* [Stacks Project, Tag 09U7](https://stacks.math.columbia.edu/tag/09U7)
* [Stacks Project, Tag 09U8](https://stacks.math.columbia.edu/tag/09U8)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace StrictlyPerfect
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)

attribute [local instance 10000] HasDerivedCategory.standard

universe u

namespace DCAG.Cohomology.TorAmplitude

open _root_.DCAG.AlgebraicGeometry AlgebraicGeometry.RingedSpace

/-- The isomorphism `Lg^* ⋙ Lf^* ≅ Lk^*` for morphisms `f ≫ g = k` of ringed spaces. -/
def derivedPullbackFactorIso {X Y Z : AlgebraicGeometry.RingedSpace.{u, u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (k : X ⟶ Z) (h : f ≫ g = k) : derivedPullback g ⋙ derivedPullback f ≅ derivedPullback k :=
  DCAG.DerivedPullback.Composition.derivedPullbackCompIsoCanonical f g ≪≫
    eqToIso (congrArg (fun m : X ⟶ Z ↦ derivedPullback m) h)

/-- Finite Tor dimension is invariant under isomorphism. -/
theorem hasFiniteTorDimension_of_iso {X : AlgebraicGeometry.RingedSpace.{u, u}}
    {E E' : DerivedCategory (OXMod.{u, u} X)} (e : E ≅ E') (h : HasFiniteTorDimension X E) :
    HasFiniteTorDimension X E' := by
  obtain ⟨a, b, hab⟩ := h
  exact ⟨a, b, HasTorAmplitude.of_iso.{u, u + 1} hab e.symm⟩

/-- **An object of `D(𝒪_X)` locally has finite Tor dimension if and only if every point has an open
neighbourhood on which its restriction has finite Tor dimension.**  See also
[Stacks, Tag 08CG]. -/
theorem locallyHasFiniteTorDimension_iff_forall_mem {X : AlgebraicGeometry.RingedSpace.{u, u}}
    (E : DerivedCategory (OXMod.{u, u} X)) :
    LocallyHasFiniteTorDimension X E ↔ ∀ x : X.carrier, ∃ W : Opens X.carrier, x ∈ W ∧
      HasFiniteTorDimension (X.restrict W.isOpenEmbedding)
        ((derivedRestrictModules X W).obj E) := by
  refine ⟨fun ⟨I, U, hU, hfin⟩ x ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (show x ∈ iSup U by rw [hU]; trivial)
    exact ⟨U i, hi, hfin i⟩
  · choose W hxW hW using h
    exact ⟨X.carrier, W, le_antisymm le_top fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hxW x⟩, hW⟩

/-- Locally finite Tor dimension is invariant under isomorphism. -/
theorem locallyHasFiniteTorDimension_of_iso {X : AlgebraicGeometry.RingedSpace.{u, u}}
    {E E' : DerivedCategory (OXMod.{u, u} X)} (e : E ≅ E')
    (h : LocallyHasFiniteTorDimension X E) : LocallyHasFiniteTorDimension X E' := by
  rw [locallyHasFiniteTorDimension_iff_forall_mem] at h ⊢
  intro x
  obtain ⟨W, hxW, hW⟩ := h x
  exact ⟨W, hxW, hasFiniteTorDimension_of_iso ((derivedRestrictModules X W).mapIso e) hW⟩

/-- If `Ls^*E` has finite Tor dimension, so has each object isomorphic to `Lσ^*Ls^*E`. -/
private theorem hasFiniteTorDimension_of_derivedPullback_iso
    {A B D : AlgebraicGeometry.RingedSpace.{u, u}} (σ : A ⟶ B) (s : B ⟶ D)
    (E : DerivedCategory (OXMod.{u, u} D)) {F : DerivedCategory (OXMod.{u, u} A)}
    (e : F ≅ (derivedPullback σ).obj ((derivedPullback s).obj E))
    (h : HasFiniteTorDimension B ((derivedPullback s).obj E)) : HasFiniteTorDimension A F := by
  obtain ⟨a, b, hab⟩ := h
  exact ⟨a, b, HasTorAmplitude.of_iso.{u, u + 1}
    (Pullback.hasTorAmplitude_derivedPullback σ _ a b hab) e⟩

/-- If the inclusion of an open subspace `W` factors through `j : Y ⟶ X` and `Lj^*E` has finite Tor
dimension, then so has the restriction of `E` to `W`. -/
theorem hasFiniteTorDimension_restrict_of_factor {X Y : AlgebraicGeometry.RingedSpace.{u, u}}
    (W : Opens X.carrier) (σ : X.restrict W.isOpenEmbedding ⟶ Y) (j : Y ⟶ X)
    (hσ : σ ≫ j = X.ofRestrict W.isOpenEmbedding) (E : DerivedCategory (OXMod.{u, u} X))
    (h : HasFiniteTorDimension Y ((derivedPullback j).obj E)) :
    HasFiniteTorDimension (X.restrict W.isOpenEmbedding) ((derivedRestrictModules X W).obj E) :=
  hasFiniteTorDimension_of_derivedPullback_iso σ j E
    ((DCAG.Cohomology.DerivedOpenImmersion.derivedPullbackModuleRestrictionIso X W).symm.app E ≪≫
      ((derivedPullbackFactorIso σ j _ hσ).app E).symm) h

/-- If `p ≫ q = r ≫ s` and `Ls^*E` has finite Tor dimension, then `Lp^*Lq^*E` has finite Tor
dimension. -/
theorem hasFiniteTorDimension_derivedPullback_of_comm
    {A B C D : AlgebraicGeometry.RingedSpace.{u, u}}
    (p : A ⟶ C) (q : C ⟶ D) (r : A ⟶ B) (s : B ⟶ D) (hw : p ≫ q = r ≫ s)
    (E : DerivedCategory (OXMod.{u, u} D))
    (h : HasFiniteTorDimension B ((derivedPullback s).obj E)) :
    HasFiniteTorDimension A ((derivedPullback p).obj ((derivedPullback q).obj E)) :=
  hasFiniteTorDimension_of_derivedPullback_iso r s E
    ((derivedPullbackFactorIso p q _ hw).app E ≪≫
      ((derivedPullbackFactorIso r s _ rfl).app E).symm) h

/-- **Derived pullback along a morphism of ringed spaces preserves locally finite Tor dimension.**
See also [Stacks, Tag 09U7]. -/
theorem locallyHasFiniteTorDimension_derivedPullback {X Y : AlgebraicGeometry.RingedSpace.{u, u}}
    (g : X ⟶ Y) (E : DerivedCategory (OXMod.{u, u} Y)) (h : LocallyHasFiniteTorDimension Y E) :
    LocallyHasFiniteTorDimension X ((derivedPullback g).obj E) :=
  (locallyHasFiniteTorDimension_iff_forall_mem ((derivedPullback g).obj E)).2 fun x ↦ by
    obtain ⟨W, hxW, hW⟩ := (locallyHasFiniteTorDimension_iff_forall_mem E).1 h (g.hom.base x)
    refine ⟨(Opens.map g.hom.base).obj W, hxW, hasFiniteTorDimension_of_iso
      ((DCAG.Cohomology.DerivedOpenImmersion.derivedPullbackModuleRestrictionIso X _).app _) ?_⟩
    exact hasFiniteTorDimension_derivedPullback_of_comm _ g
      (DCAG.Cohomology.HigherDirectImage.restrictedMorphism g W) _
      (DCAG.Cohomology.HigherDirectImage.restrictedMorphism_comp_openSubspaceInclusion g W) E
      (hasFiniteTorDimension_of_iso
        ((DCAG.Cohomology.DerivedOpenImmersion.derivedPullbackModuleRestrictionIso Y W).symm.app E)
          hW)

/-- The image of an open of the source of an open immersion of ringed spaces, as an open of the
target. -/
def openImmersionImage {U X : AlgebraicGeometry.RingedSpace.{u, u}} (j : U ⟶ X)
    [AlgebraicGeometry.SheafedSpace.IsOpenImmersion j] (W : Opens U.carrier) : Opens X.carrier :=
  (AlgebraicGeometry.PresheafedSpace.IsOpenImmersion.base_open (f := j.hom)).isOpenMap.functor.obj W

/-- The range of the inclusion of the image of `W` under an open immersion `j` lies in the range of
`W ⟶ U ⟶ X`. -/
theorem range_ofRestrict_openImmersionImage_subset {U X : AlgebraicGeometry.RingedSpace.{u, u}}
    (j : U ⟶ X) [AlgebraicGeometry.SheafedSpace.IsOpenImmersion j] (W : Opens U.carrier) :
    Set.range (X.ofRestrict (openImmersionImage j W).isOpenEmbedding).hom.base ⊆
      Set.range (U.ofRestrict W.isOpenEmbedding ≫ j).hom.base := by
  rintro _ ⟨⟨z, hz⟩, rfl⟩
  obtain ⟨y, hy, rfl⟩ := hz
  exact ⟨⟨y, hy⟩, rfl⟩

/-- **Locally finite Tor dimension may be checked on a covering by open immersions.**  If the open
immersions `j k : U k ⟶ X` cover `X` and each `L(j k)^*E` locally has finite Tor dimension, then so
does `E`.  See also [Stacks, Tag 09U8]. -/
theorem locallyHasFiniteTorDimension_of_openImmersion_cover
    {X : AlgebraicGeometry.RingedSpace.{u, u}} {κ : Type*}
    (U : κ → AlgebraicGeometry.RingedSpace.{u, u}) (j : ∀ k, U k ⟶ X)
    [∀ k, AlgebraicGeometry.SheafedSpace.IsOpenImmersion (j k)]
    (hcov : ∀ x : X.carrier, ∃ k, x ∈ Set.range (j k).hom.base)
    (E : DerivedCategory (OXMod.{u, u} X))
    (h : ∀ k, LocallyHasFiniteTorDimension (U k) ((derivedPullback (j k)).obj E)) :
    LocallyHasFiniteTorDimension X E :=
  (locallyHasFiniteTorDimension_iff_forall_mem E).2 fun x ↦ by
    obtain ⟨k, y, rfl⟩ := hcov x
    obtain ⟨W, hyW, hW⟩ := (locallyHasFiniteTorDimension_iff_forall_mem _).1 (h k) y
    refine ⟨openImmersionImage (j k) W, ⟨y, hyW, rfl⟩, hasFiniteTorDimension_restrict_of_factor _
      (AlgebraicGeometry.RingedSpace.openImmersionLift ((U k).ofRestrict W.isOpenEmbedding ≫ j k)
        _ (range_ofRestrict_openImmersionImage_subset (j k) W))
      ((U k).ofRestrict W.isOpenEmbedding ≫ j k)
      (AlgebraicGeometry.RingedSpace.openImmersionLift_fac _ _ _) E ?_⟩
    exact hasFiniteTorDimension_of_iso
      ((DCAG.Cohomology.DerivedOpenImmersion.derivedPullbackModuleRestrictionIso (U k) W).symm.app _
        ≪≫
        (derivedPullbackFactorIso _ (j k) _ rfl).app E) hW

end DCAG.Cohomology.TorAmplitude

namespace AlgebraicGeometry.RingedSpace

open DCAG.Cohomology.TorAmplitude (derivedPullbackFactorIso openImmersionImage)

/-- The range of an open immersion of ringed spaces, as an open of the target. -/
abbrev openImmersionRange {U X : RingedSpace.{u, u}} (j : U ⟶ X)
    [SheafedSpace.IsOpenImmersion j] : Opens X.carrier :=
  openImmersionImage j ⊤

/-- The range of the inclusion of the range of `j` lies in the range of `j`. -/
theorem range_ofRestrict_openImmersionRange_subset {U X : RingedSpace.{u, u}} (j : U ⟶ X)
    [SheafedSpace.IsOpenImmersion j] :
    Set.range (X.ofRestrict (openImmersionRange j).isOpenEmbedding).hom.base ⊆
      Set.range j.hom.base := by
  rintro _ ⟨⟨z, hz⟩, rfl⟩
  obtain ⟨y, -, rfl⟩ := hz
  exact ⟨y, rfl⟩

/-- **Pseudo-coherence may be checked on a covering by open immersions.**  If the open immersions
`j k : U k ⟶ X` cover `X` and each `L(j k)^*E` is pseudo-coherent, then so is `E`. -/
theorem isPseudoCoherent_of_openImmersion_cover {X : RingedSpace.{u, u}} {κ : Type*}
    (U : κ → RingedSpace.{u, u}) (j : ∀ k, U k ⟶ X) [∀ k, SheafedSpace.IsOpenImmersion (j k)]
    (hcov : ∀ x : X.carrier, ∃ k, x ∈ Set.range (j k).hom.base)
    (E : DerivedCategory (OXMod.{u, u} X))
    (h : ∀ k, IsPseudoCoherent (X := U k) ((derivedPullback (j k)).obj E)) :
    IsPseudoCoherent (X := X) E :=
  (isPseudoCoherent_iff_forall E).2 fun m ↦ isPseudoCoherentFrom_of_local_restrict E m fun x ↦ by
    obtain ⟨k, y, rfl⟩ := hcov x
    refine ⟨openImmersionRange (j k), ⟨y, trivial, rfl⟩, ?_⟩
    have hpc := KFlatDerivedPullback.isPseudoCoherent_derivedPullback
      (openImmersionLift (j k) _ (range_ofRestrict_openImmersionRange_subset (j k))) _ (h k)
    have e := (derivedPullbackFactorIso _ (j k) _ (openImmersionLift_fac (j k)
        (X.ofRestrict (openImmersionRange (j k)).isOpenEmbedding)
        (range_ofRestrict_openImmersionRange_subset (j k)))).app E ≪≫
        (DCAG.Cohomology.DerivedOpenImmersion.derivedPullbackModuleRestrictionIso X
          (openImmersionRange (j k))).app E
    exact (IsPseudoCoherent.of_iso hpc e).isPseudoCoherentFrom m

open DCAG.Cohomology.HigherDirectImage (restrictedMorphism preimageOpen moduleRestriction
  restrictedMorphism_comp_openSubspaceInclusion modulePushforwardRestrictIso restrictToOpen
    openSubspaceInclusion)

section OpenImmersionSquare

/-- The inclusion of an open subspace is an open immersion. -/
local instance isOpenImmersion_ofRestrict_opens (Z : RingedSpace.{u, u}) (W : Opens Z.carrier) :
    SheafedSpace.IsOpenImmersion (Z.ofRestrict W.isOpenEmbedding) :=
  SheafedSpace.IsOpenImmersion.ofRestrict Z W.isOpenEmbedding

/-- The inclusion of an open subspace is an open immersion. -/
local instance isOpenImmersion_openSubspaceInclusion (Z : RingedSpace.{u, u})
    (W : Opens Z.carrier) : SheafedSpace.IsOpenImmersion (openSubspaceInclusion Z W) :=
  SheafedSpace.IsOpenImmersion.ofRestrict Z W.isOpenEmbedding

/-- Morphisms to the source of an open immersion `j` are determined by their composites with `j`. -/
theorem openImmersion_cancel {A Y Z : RingedSpace.{u, u}} (j : Y ⟶ Z)
    [SheafedSpace.IsOpenImmersion j] {g h : A ⟶ Y} (e : g ≫ j = h ≫ j) : g = h := by
  have : Mono j.hom := PresheafedSpace.IsOpenImmersion.mono j.hom
  exact InducedCategory.hom_ext ((cancel_mono j.hom).1 (congrArg (fun t ↦ t.hom) e))

/-- **An open immersion is an isomorphism onto the open subspace given by its range.** -/
def isoOfRange {Y Z : RingedSpace.{u, u}} (j : Y ⟶ Z) [SheafedSpace.IsOpenImmersion j]
    (W : Opens Z.carrier) (h : Set.range j.hom.base = W) : Y ≅ restrictToOpen Z W where
  hom := openImmersionLift (openSubspaceInclusion Z W) j (by
    rw [h]
    exact fun x hx ↦ ⟨⟨x, hx⟩, rfl⟩)
  inv := openImmersionLift j (openSubspaceInclusion Z W) (by
    rw [h]
    rintro _ ⟨⟨x, hx⟩, rfl⟩
    exact hx)
  hom_inv_id := openImmersion_cancel j (by simp)
  inv_hom_id := openImmersion_cancel (openSubspaceInclusion Z W) (by simp)

/-- The isomorphism of `Y` with the range `W` of `j`, followed by the inclusion of `W`, is `j`. -/
@[reassoc (attr := simp)]
theorem isoOfRange_hom_ofRestrict {Y Z : RingedSpace.{u, u}} (j : Y ⟶ Z)
    [SheafedSpace.IsOpenImmersion j] (W : Opens Z.carrier) (h : Set.range j.hom.base = W) :
    (isoOfRange j W h).hom ≫ openSubspaceInclusion Z W = j :=
  openImmersionLift_fac (openSubspaceInclusion Z W) j _

variable {U X P Q : RingedSpace.{u, u}} (a : U ⟶ P) (b : X ⟶ Q) (ι : U ⟶ X) (ψ : P ⟶ Q)
  [SheafedSpace.IsOpenImmersion ι] [SheafedSpace.IsOpenImmersion ψ] (hsq : ι ≫ b = a ≫ ψ)
  (W : Opens Q.carrier) (hψ : Set.range ψ.hom.base = W)
  (hι : Set.range ι.hom.base = (preimageOpen b W : Set X.carrier))

/-- If `e.hom ≫ r = t ≫ e'.hom` for isomorphisms `e` and `e'`, then `r ≫ e'.inv = e.inv ≫ t`. -/
private theorem comp_inv_eq_inv_comp_of_comm {A B C D : RingedSpace.{u, u}} (e : A ≅ B)
    (e' : C ≅ D) (r : B ⟶ D) (t : A ⟶ C) (h : e.hom ≫ r = t ≫ e'.hom) :
    r ≫ e'.inv = e.inv ≫ t := by
  rw [Iso.eq_inv_comp, ← Category.assoc, h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- If `inclB ≫ b = r ≫ incl`, `e ≫ inclB = ι` and `ι ≫ b = t ≫ ψ`, then
`(e ≫ r) ≫ incl = t ≫ ψ`. -/
private theorem comp_eq_of_fac {A B C D E F : RingedSpace.{u, u}} (e : A ⟶ B) (r : B ⟶ C)
    (incl : C ⟶ E) (inclB : B ⟶ D) (b : D ⟶ E) (ι : A ⟶ D) (t : A ⟶ F) (ψ : F ⟶ E)
    (hr : inclB ≫ b = r ≫ incl) (he : e ≫ inclB = ι) (hsq : ι ≫ b = t ≫ ψ) :
    (e ≫ r) ≫ incl = t ≫ ψ := by
  rw [Category.assoc, ← hr, ← Category.assoc, he, hsq]

include hsq in
/-- For a square `ι ≫ b = a ≫ ψ` with `ι` and `ψ` open immersions and the range of `ι` the preimage
of the range `W` of `ψ`, the morphism `b⁻¹(W) ⟶ W` given by `b` corresponds to `a`. -/
theorem restrictedMorphism_comp_isoOfRange_inv :
    restrictedMorphism b W ≫ (isoOfRange ψ W hψ).inv =
      (isoOfRange ι (preimageOpen b W) hι).inv ≫ a := by
  refine comp_inv_eq_inv_comp_of_comm _ _ _ _ (openImmersion_cancel (openSubspaceInclusion Q W) ?_)
  refine (comp_eq_of_fac _ _ _ _ b ι a ψ (restrictedMorphism_comp_openSubspaceInclusion b W)
    (isoOfRange_hom_ofRestrict ι _ hι) hsq).trans ?_
  exact (congrArg (fun t ↦ a ≫ t) (isoOfRange_hom_ofRestrict ψ W hψ)).symm.trans
    (Category.assoc _ _ _).symm

/-- **The isomorphism `ι^* ⋙ a_* ≅ b_* ⋙ ψ^*` of functors of modules** for a square `ι ≫ b = a ≫ ψ`
with `ι` and `ψ` open immersions and the range of `ι` the preimage of the range of `ψ`. -/
def openImmersionSquareModuleIso :
    modulePullback ι ⋙ modulePushforward a ≅ modulePushforward b ⋙ modulePullback ψ :=
  Functor.isoWhiskerRight (modulePullbackCongr (isoOfRange_hom_ofRestrict ι _ hι).symm ≪≫
      modulePullbackComp _ _) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight
      (modulePullbackIsoPushforwardInv (isoOfRange ι _ hι)) _ ≪≫
      modulePushforwardComp _ _ ≪≫
      eqToIso (congrArg modulePushforward
        (restrictedMorphism_comp_isoOfRange_inv a b ι ψ hsq W hψ hι).symm) ≪≫
      (modulePushforwardComp _ _).symm) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerRight
      (DCAG.Cohomology.RelativeMayerVietoris.modulePullbackOpenInclusionIso X _).symm _ ≪≫
      modulePushforwardRestrictIso b W ≪≫
      Functor.isoWhiskerLeft _
        (DCAG.Cohomology.RelativeMayerVietoris.modulePullbackOpenInclusionIso Q W)) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _
      (modulePullbackIsoPushforwardInv (isoOfRange ψ W hψ)).symm ≪≫
      (modulePullbackComp _ _).symm ≪≫
      modulePullbackCongr (isoOfRange_hom_ofRestrict ψ W hψ))

/-- Pullback along an open immersion of ringed spaces is left exact. -/
local instance preservesFiniteLimits_modulePullback_of_isOpenImmersion {Y Z : RingedSpace.{u, u}}
    (j : Y ⟶ Z) [SheafedSpace.IsOpenImmersion j] : PreservesFiniteLimits (modulePullback j) :=
  (modulePullback j).preservesFiniteLimits_of_preservesHomology

/-- **The isomorphism `D(a_*)(Lι^*E) ≅ Lψ^*(D(b_*)E)`** for a square `ι ≫ b = a ≫ ψ` with `ι` and
`ψ` open immersions, the range of `ι` the preimage of the range of `ψ`, and `a_*` and `b_*` exact.
-/
def derivedOpenImmersionSquareIso [(modulePushforward a).Additive]
    [PreservesFiniteLimits (modulePushforward a)] [PreservesFiniteColimits (modulePushforward a)]
    [(modulePushforward b).Additive]
    [PreservesFiniteLimits (modulePushforward b)] [PreservesFiniteColimits (modulePushforward b)]
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X))) :
    (modulePushforward a).mapDerivedCategory.obj ((derivedPullback ι).obj E) ≅
      (derivedPullback ψ).obj ((modulePushforward b).mapDerivedCategory.obj E) :=
  (modulePushforward a).mapDerivedCategory.mapIso
      ((DCAG.Cohomology.DerivedOpenImmersion.derivedPullbackOpenImmersionIso ι).app E) ≪≫
    DerivedCategory.mapDerivedCategoryObjSquareIso E (modulePullback ι) (modulePushforward a)
      (modulePushforward b) (modulePullback ψ)
      (openImmersionSquareModuleIso a b ι ψ hsq W hψ hι) ≪≫
    ((DCAG.Cohomology.DerivedOpenImmersion.derivedPullbackOpenImmersionIso ψ).app _).symm

end OpenImmersionSquare

end AlgebraicGeometry.RingedSpace

namespace AlgebraicGeometry.Scheme.Hom

open RingedSpace (openImmersionRange)

section OpenImmersion

variable {X S U : Scheme.{u}} (f : X ⟶ S) (ι : U ⟶ X) [IsOpenImmersion ι]

/-- The square `(ι, 𝟙 S)` from `ι ≫ f` to `f` in the arrow category of ringed spaces. -/
def openArrowHom : ringedArrow (ι ≫ f) ⟶ ringedArrow f :=
  Arrow.homMk (Scheme.forgetToRingedSpace.map ι) (𝟙 _) (by
    rw [Category.comp_id]
    exact (Scheme.forgetToRingedSpace.map_comp ι f).symm)

/-- **The morphism `(U, (ι ≫ f)⁻¹𝒪_S) ⟶ (X, f⁻¹𝒪_S)` of ringed spaces given by `ι`.** -/
def inverseImageOpenMap :
    RingedSpace.inverseImage S.toRingedSpace (ι ≫ f).base ⟶
      RingedSpace.inverseImage S.toRingedSpace f.base :=
  RingedSpace.inverseImageArrowMap (openArrowHom f ι)

/-- An open immersion of schemes is an open immersion of ringed spaces. -/
instance isOpenImmersion_forgetToRingedSpace_map :
    SheafedSpace.IsOpenImmersion (Scheme.forgetToRingedSpace.map ι) :=
  (inferInstance : IsOpenImmersion ι)

/-- The morphism `(U, (ι ≫ f)⁻¹𝒪_S) ⟶ (X, f⁻¹𝒪_S)` is an open immersion. -/
instance isOpenImmersion_inverseImageOpenMap :
    SheafedSpace.IsOpenImmersion (inverseImageOpenMap f ι) :=
  haveI : SheafedSpace.IsOpenImmersion (openArrowHom f ι).left :=
    isOpenImmersion_forgetToRingedSpace_map ι
  haveI : IsIso (openArrowHom f ι).right := (inferInstance : IsIso (𝟙 S.toRingedSpace))
  RingedSpace.isOpenImmersion_inverseImageArrowMap (openArrowHom f ι)

omit [IsOpenImmersion ι] in
/-- The composites `(U, 𝒪_U) ⟶ (X, 𝒪_X) ⟶ (X, f⁻¹𝒪_S)` and
`(U, 𝒪_U) ⟶ (U, (ι ≫ f)⁻¹𝒪_S) ⟶ (X, f⁻¹𝒪_S)` agree. -/
theorem forgetToRingedSpace_map_comp_arrowUnit :
    Scheme.forgetToRingedSpace.map ι ≫ arrowUnit f =
      arrowUnit (ι ≫ f) ≫ inverseImageOpenMap f ι :=
  RingedSpace.inverseImageArrowUnit.naturality (openArrowHom f ι)

/-- The range of `(U, (ι ≫ f)⁻¹𝒪_S) ⟶ (X, f⁻¹𝒪_S)`, as a set and as an open. -/
theorem range_inverseImageOpenMap :
    Set.range (inverseImageOpenMap f ι).hom.base = (openImmersionRange (inverseImageOpenMap f ι) :
      Set (RingedSpace.inverseImage S.toRingedSpace f.base).carrier) :=
  Set.image_univ.symm

/-- The range of `ι` is the preimage under `(X, 𝒪_X) ⟶ (X, f⁻¹𝒪_S)` of the range of
`(U, (ι ≫ f)⁻¹𝒪_S) ⟶ (X, f⁻¹𝒪_S)`. -/
theorem range_forgetToRingedSpace_map :
    Set.range (Scheme.forgetToRingedSpace.map ι).hom.base =
      (DCAG.Cohomology.HigherDirectImage.preimageOpen (arrowUnit f)
        (openImmersionRange (inverseImageOpenMap f ι)) : Set X.carrier) := by
  ext x
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, trivial, hy⟩, fun ⟨y, _, hy⟩ ↦ ⟨y, hy⟩⟩

/-- Pushforward along `(X, 𝒪_X) ⟶ (X, f⁻¹𝒪_S)` is additive. -/
local instance additive_modulePushforward_arrowUnit :
    (modulePushforward (arrowUnit f)).Additive :=
  inferInstanceAs (scalarRestriction f).Additive

/-- For an open immersion `ι : U ⟶ X`, derived pushforward along the morphisms from the structure
sheaves to the inverse images of `𝒪_S` commutes with derived pullback along `ι`. -/
def derivedPushforwardArrowUnitOpenImmersionIso
    (E : DerivedCategory (OXMod.{u, u} X.toRingedSpace)) :
    (modulePushforward (arrowUnit (ι ≫ f))).mapDerivedCategory.obj
        ((derivedPullback (Scheme.forgetToRingedSpace.map ι)).obj E) ≅
      (derivedPullback (inverseImageOpenMap f ι)).obj
        ((modulePushforward (arrowUnit f)).mapDerivedCategory.obj E) :=
  haveI : SheafedSpace.IsOpenImmersion (X := U.toRingedSpace) (Y := X.toRingedSpace)
      (Scheme.forgetToRingedSpace.map ι) := isOpenImmersion_forgetToRingedSpace_map ι
  RingedSpace.derivedOpenImmersionSquareIso (arrowUnit (ι ≫ f)) (arrowUnit f)
    (Scheme.forgetToRingedSpace.map ι) (inverseImageOpenMap f ι)
    (forgetToRingedSpace_map_comp_arrowUnit f ι) _ (range_inverseImageOpenMap f ι)
    (range_forgetToRingedSpace_map f ι) E

/-- **Derived restriction of scalars commutes with restriction along an open immersion**: the
isomorphism between derived restriction of scalars along `ι ≫ f` of `Lι^*E` and the derived pullback
to `(U, (ι ≫ f)⁻¹𝒪_S)` of derived restriction of scalars along `f` of `E`. -/
def derivedScalarRestrictionOpenImmersionIso
    (E : DerivedCategory (OXMod.{u, u} X.toRingedSpace)) :
    (derivedScalarRestriction (ι ≫ f)).obj ((derivedPullback ι.toLRSHom.toShHom).obj E) ≅
      (derivedPullback (inverseImageOpenMap f ι)).obj ((derivedScalarRestriction f).obj E) := by
  rw [derivedScalarRestriction_eq_mapDerivedCategory (ι ≫ f),
    derivedScalarRestriction_eq_mapDerivedCategory f]
  exact derivedPushforwardArrowUnitOpenImmersionIso f ι E

/-- **If `E` locally has finite Tor dimension over `f⁻¹𝒪_S`, then `Lι^*E` locally has finite Tor
dimension over `(ι ≫ f)⁻¹𝒪_S`**, for an open immersion `ι : U ⟶ X`. -/
theorem locallyHasFiniteTorDimension_derivedScalarRestriction_comp_openImmersion
    (E : DerivedCategory (OXMod.{u, u} X.toRingedSpace))
    (h : RingedSpace.LocallyHasFiniteTorDimension (RingedSpace.inverseImage S.toRingedSpace f.base)
      (RingedSpace.canonicalCertifiedDerivedSheafTensoringFamily.{u + 1, u} _)
      ((derivedScalarRestriction f).obj E)) :
    RingedSpace.LocallyHasFiniteTorDimension
      (RingedSpace.inverseImage S.toRingedSpace (ι ≫ f).base)
      (RingedSpace.canonicalCertifiedDerivedSheafTensoringFamily.{u + 1, u} _)
      ((derivedScalarRestriction (ι ≫ f)).obj ((derivedPullback ι.toLRSHom.toShHom).obj E)) :=
  DCAG.Cohomology.TorAmplitude.locallyHasFiniteTorDimension_of_iso
    (derivedScalarRestrictionOpenImmersionIso f ι E).symm
    (DCAG.Cohomology.TorAmplitude.locallyHasFiniteTorDimension_derivedPullback
      (inverseImageOpenMap f ι) _ h)

end OpenImmersion

/-- **Locally finite Tor dimension over the base may be checked on a covering by open immersions.**
If the open immersions `ι k : U k ⟶ X` cover `X` and each `L(ι k)^*E` locally has finite Tor
dimension over `(ι k ≫ f)⁻¹𝒪_S`, then `E` locally has finite Tor dimension over `f⁻¹𝒪_S`. -/
theorem locallyHasFiniteTorDimension_derivedScalarRestriction_of_openImmersion_cover
    {X S : Scheme.{u}}
    (f : X ⟶ S) {κ : Type*} (U : κ → Scheme.{u}) (ι : ∀ k, U k ⟶ X) [∀ k, IsOpenImmersion (ι k)]
    (hcov : ∀ x : X, ∃ k, x ∈ Set.range (ι k).base)
    (E : DerivedCategory (OXMod.{u, u} X.toRingedSpace))
    (h : ∀ k, RingedSpace.LocallyHasFiniteTorDimension
      (RingedSpace.inverseImage S.toRingedSpace (ι k ≫ f).base)
      (RingedSpace.canonicalCertifiedDerivedSheafTensoringFamily.{u + 1, u} _)
      ((derivedScalarRestriction (ι k ≫ f)).obj ((derivedPullback (ι k).toLRSHom.toShHom).obj E))) :
    RingedSpace.LocallyHasFiniteTorDimension (RingedSpace.inverseImage S.toRingedSpace f.base)
      (RingedSpace.canonicalCertifiedDerivedSheafTensoringFamily.{u + 1, u} _)
      ((derivedScalarRestriction f).obj E) :=
  DCAG.Cohomology.TorAmplitude.locallyHasFiniteTorDimension_of_openImmersion_cover
    (fun k ↦ RingedSpace.inverseImage S.toRingedSpace (ι k ≫ f).base)
    (fun k ↦ inverseImageOpenMap f (ι k)) hcov _
    (fun k ↦ DCAG.Cohomology.TorAmplitude.locallyHasFiniteTorDimension_of_iso
      (derivedScalarRestrictionOpenImmersionIso f (ι k) E) (h k))

section RelativelyPerfect

variable {X S : Scheme.{u}} (f : X ⟶ S) [Flat f] [LocallyOfFinitePresentation f]

/-- **Relative perfectness, [Stacks, Tag 0DI0], restricts along an open immersion** `ι : U ⟶ X`: if
`E` is `S`-perfect, then so is `Lι^*E`. -/
theorem isPerfectRelativeTo_comp_openImmersion {U : Scheme.{u}} (ι : U ⟶ X) [IsOpenImmersion ι]
    (E : DerivedCategory (OXMod.{u, u} X.toRingedSpace))
    (h : f.IsPerfectRelativeTo
      (RingedSpace.canonicalCertifiedDerivedSheafTensoringFamily.{u + 1, u} _) E) :
    (ι ≫ f).IsPerfectRelativeTo
      (RingedSpace.canonicalCertifiedDerivedSheafTensoringFamily.{u + 1, u} _)
      ((derivedPullback ι.toLRSHom.toShHom).obj E) :=
  ⟨RingedSpace.KFlatDerivedPullback.isPseudoCoherent_derivedPullback ι.toLRSHom.toShHom E h.1,
    locallyHasFiniteTorDimension_derivedScalarRestriction_comp_openImmersion f ι E h.2⟩

/-- **Relative perfectness restricts to an open subscheme.** -/
theorem isPerfectRelativeTo_opens_ι (V : X.Opens)
    (E : DerivedCategory (OXMod.{u, u} X.toRingedSpace))
    (h : f.IsPerfectRelativeTo
      (RingedSpace.canonicalCertifiedDerivedSheafTensoringFamily.{u + 1, u} _) E) :
    (V.ι ≫ f).IsPerfectRelativeTo
      (RingedSpace.canonicalCertifiedDerivedSheafTensoringFamily.{u + 1, u} _)
      ((derivedPullback V.ι.toLRSHom.toShHom).obj E) :=
  isPerfectRelativeTo_comp_openImmersion f V.ι E h

/-- **Relative perfectness, [Stacks, Tag 0DI0], is local on the source.**  If the open immersions
`ι k : U k ⟶ X` cover `X` and each `L(ι k)^*E` is `S`-perfect, then `E` is `S`-perfect. -/
theorem isPerfectRelativeTo_of_openImmersion_cover {κ : Type*} (U : κ → Scheme.{u})
    (ι : ∀ k, U k ⟶ X) [∀ k, IsOpenImmersion (ι k)]
    (hcov : ∀ x : X, ∃ k, x ∈ Set.range (ι k).base)
    (E : DerivedCategory (OXMod.{u, u} X.toRingedSpace))
    (h : ∀ k, (ι k ≫ f).IsPerfectRelativeTo
      (RingedSpace.canonicalCertifiedDerivedSheafTensoringFamily.{u + 1, u} _)
      ((derivedPullback (ι k).toLRSHom.toShHom).obj E)) :
    f.IsPerfectRelativeTo
      (RingedSpace.canonicalCertifiedDerivedSheafTensoringFamily.{u + 1, u} _) E :=
  have : ∀ k, SheafedSpace.IsOpenImmersion (ι k).toLRSHom.toShHom := fun k ↦
    (inferInstance : IsOpenImmersion (ι k))
  ⟨RingedSpace.isPseudoCoherent_of_openImmersion_cover (fun k ↦ (U k).toRingedSpace)
      (fun k ↦ (ι k).toLRSHom.toShHom) hcov E (fun k ↦ (h k).1),
    locallyHasFiniteTorDimension_derivedScalarRestriction_of_openImmersion_cover f U ι hcov E
      (fun k ↦ (h k).2)⟩

/-- **Relative perfectness may be checked on a covering by two open immersions.** -/
theorem isPerfectRelativeTo_of_two_openImmersions {U V : Scheme.{u}} (ιU : U ⟶ X)
    (ιV : V ⟶ X) [IsOpenImmersion ιU] [IsOpenImmersion ιV]
    (hcov : Set.range ιU.base ∪ Set.range ιV.base = Set.univ)
    (E : DerivedCategory (OXMod.{u, u} X.toRingedSpace))
    (hU : (ιU ≫ f).IsPerfectRelativeTo
      (RingedSpace.canonicalCertifiedDerivedSheafTensoringFamily.{u + 1, u} _)
      ((derivedPullback ιU.toLRSHom.toShHom).obj E))
    (hV : (ιV ≫ f).IsPerfectRelativeTo
      (RingedSpace.canonicalCertifiedDerivedSheafTensoringFamily.{u + 1, u} _)
      ((derivedPullback ιV.toLRSHom.toShHom).obj E)) :
    f.IsPerfectRelativeTo
      (RingedSpace.canonicalCertifiedDerivedSheafTensoringFamily.{u + 1, u} _) E := by
  have : ∀ b : Bool, IsOpenImmersion
      (Bool.rec (motive := fun b ↦ Bool.rec V U b ⟶ X) ιV ιU b) := fun b ↦ by
    cases b <;> assumption
  refine isPerfectRelativeTo_of_openImmersion_cover f (fun b ↦ Bool.rec V U b)
    (fun b ↦ Bool.rec (motive := fun b ↦ Bool.rec V U b ⟶ X) ιV ιU b) (fun x ↦ ?_) E
    (fun b ↦ by cases b <;> assumption)
  rcases hcov.superset (Set.mem_univ x) with hx | hx
  exacts [⟨true, hx⟩, ⟨false, hx⟩]

end RelativelyPerfect

end AlgebraicGeometry.Scheme.Hom

end
