/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/FiniteTypeII/ModuleFlatLocusFiniteType.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.LimitsOfSchemes.Descent.Finiteness.ClosedImmersionIntoFinitePresentation
public import SchemeTheory.Descent.Finiteness.PushforwardFinite
public import SchemeTheory.Descent.Parasitic.FinitePushforward
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.RingTheory.Localization.LocalizationLocalization
public import Mathlib.RingTheory.Localization.Module
public import SchemeTheory.Divisors.AssociatedPoints
public import SchemeTheory.Divisors.AssociatedPoints.AffineLocalization
public import SchemeTheory.Divisors.AssociatedPoints.PullbackStalk
public import Preliminaries.SheavesOfModules.RingedSpace.Flat
public import Preliminaries.CommutativeAlgebra.Flat.FlatAtPointCriteria
public import SchemeTheory.MoreOnFlatness.FiniteTypeII.ModuleFlatLocus
public import SchemeTheory.MoreOnMorphisms.RelativeFinitePresentation.FinitePushforward
public import SchemeTheory.MoreOnMorphisms.RelativeFinitePresentation.Affine
public import Mathlib.Algebra.Module.FinitePresentation
public import Preliminaries.MoreOnAlgebra.FinitePresentation.Relative
public import SchemeTheory.MoreOnMorphisms.FiniteSingletonFibre
public import SchemeTheory.MorphismsOfSchemes.Flat.WeaklyAssociatedLocallyFinite
public import SchemeTheory.MoreOnMorphisms.RelativeFinitePresentation.FinitePresentation
public import Preliminaries.MoreOnAlgebra.FinitePresentation.Transport
import Preliminaries.Tags.EgaSgaAttribute
public import SchemeTheory.MoreOnFlatness.Devissage.FlatnessTransfer

/-!
# The relative flat locus of a module of finite type over a morphism of finite type

Let `f : X ⟶ S` be a morphism of schemes locally of finite *type* and let `F` be a quasi-coherent
`𝒪_X`-module of finite type. If the weakly associated points of `S` are locally finite, the locus
where `F` is flat over `S` is still open; on it `F` is flat over `S` and finitely presented
*relative* to `S` in the sense of `AlgebraicGeometry.IsFinitelyPresentedRelative`. These are the
three assertions of Stacks 05IQ, the finite type version of Stacks 05IK.

## Main results

* `AlgebraicGeometry.isOpen_flatLocus_of_locallyOfFiniteType` is the openness assertion of
  Stacks 05IQ.

## Implementation notes

Everything here rests on `DCAG.Flatness.ExistsAwayFlatFinitePresentationOfFlatAtPrime`, the
affine content of Stacks 05IK, which is the theorem
`DCAG.Flatness.existsAwayFlatFinitePresentationOfFlatAtPrime`; it reaches the statements below
through Stacks 05IK in
`library/SchemeTheory/MoreOnFlatness/FiniteTypeII/ModuleFlatLocus.lean`.

The argument of the source is the embedding into affine space. The question is local on `X` and
`S`, so one may assume both affine; then `f` factors as a closed immersion `i : X ⟶ X'` followed
by a morphism `p : X' ⟶ S` locally of finite presentation
(`AlgebraicGeometry.exists_finitePresentation_closedImmersion`), and `i` is finite. The
pushforward `i_*F` is quasi-coherent and of finite type, and Stacks 05IK applies to it over `p`.
Since `i` is a closed immersion its fibres are singletons, so the stalk of `i_*F` at `i x` is
isomorphic to the stalk of `F` at `x`
(`AlgebraicGeometry.stalk_isomorphic_pushforward_pushforward_of_finite_singleton_fiber`), which
transports relative flatness between the two sides. Openness of the flat locus of `F` is then
openness of the flat locus of `i_*F` pulled back along `i`.

For the relative-finite-presentation assertion the same factorisation is used in the case where
`F` is flat over `S` at *every* point of `X`, which is the case the flat locus reduces to. Then
`i_*F` is flat over `S` at every point of `X'`: at a point of the image this is the stalk
comparison again, and off the image the stalk of `i_*F` vanishes, because the inverse image of
an open disjoint from the closed set `i(X)` is empty and a module of sections over the empty
open is trivial. So Stacks 05IK makes `i_*F` a module of finite presentation on all of `X'`,
Stacks 09T8 turns that into finite presentation relative to `S`, and Stacks 09T9 carries it
across the finite morphism `i` to `F`. The affine case globalises because relative finite
presentation is a condition on affine charts
(`AlgebraicGeometry.isFinitelyPresentedRelative_of_resLE`): the chart `f.resLE V W` of a
morphism of schemes at affine opens `W ≤ f ⁻¹ᵁ V` is a morphism of affine schemes, and a module
flat over `S` everywhere restricts to one flat over `V` everywhere.

One bookkeeping lemma is needed that the finite presentation case did not need. Relative
flatness at a point is unchanged by *post*composition with an open immersion of the target
(`flatOverAt_comp_open_iff`), because the stalk map of an open immersion is an isomorphism and
flatness over a ring is transported along a ring isomorphism compatible with the action
(`flat_iff_of_ringEquiv`). It is what identifies relative flatness over an affine open of the
base with relative flatness over the base itself.

## References

* [Stacks Project, Tag 05IQ](https://stacks.math.columbia.edu/tag/05IQ)
* [Stacks Project, Tag 05IK](https://stacks.math.columbia.edu/tag/05IK)
* [Stacks Project, Tag 09T8](https://stacks.math.columbia.edu/tag/09T8)
* [Stacks Project, Tag 09T9](https://stacks.math.columbia.edu/tag/09T9)
-/

@[expose] public section

open CategoryTheory DCAG.Divisors

universe u

namespace AlgebraicGeometry

noncomputable section

/-- Flatness over `S` transfers to flatness over `R` along a ring isomorphism `e : R ≃+* S`
through which the two actions on `M` agree. -/
private theorem flat_of_ringEquiv {R S M : Type u} [CommRing R] [CommRing S] [AddCommGroup M]
    (e : R ≃+* S) [Module S M] [Module R M] (hsmul : ∀ (r : R) (m : M), e r • m = r • m)
    [Module.Flat S M] : Module.Flat R M := by
  let _ : Algebra R S := e.toRingHom.toAlgebra
  have _ : Module.Flat R S :=
    (RingHom.flat_algebraMap_iff (R := R) (S := S)).mp (RingHom.Flat.of_bijective e.bijective)
  have _ : IsScalarTower R S M := IsScalarTower.of_algebraMap_smul hsmul
  exact Module.Flat.trans R S M

/-- **Flatness over a ring transported along a ring isomorphism.** If `e : R ≃+* S` and the two
actions on `M` agree through `e`, then `M` is flat over `R` exactly when it is flat over `S`. -/
private theorem flat_iff_of_ringEquiv {R S M : Type u} [CommRing R] [CommRing S] [AddCommGroup M]
    (e : R ≃+* S) [Module S M] [Module R M] (hsmul : ∀ (r : R) (m : M), e r • m = r • m) :
    Module.Flat R M ↔ Module.Flat S M := by
  have h' (s : S) (m : M) : e.symm s • m = s • m := by
    simpa using (hsmul (e.symm s) m).symm
  exact ⟨fun _ => flat_of_ringEquiv e.symm h', fun _ => flat_of_ringEquiv e hsmul⟩

/-- Relative flatness at a point is unchanged by composing the morphism with an open immersion
of the target. -/
private theorem flatOverAt_comp_open_iff {X Y S : Scheme.{u}} (f : X ⟶ Y) (j : Y ⟶ S)
    [IsOpenImmersion j] (F : X.Modules) (x : X) :
    IsFlatOverAt (f ≫ j).toLRSHom.toShHom F x ↔ IsFlatOverAt f.toLRSHom.toShHom F x := by
  let R := S.presheaf.stalk (j (f x))
  let A := Y.presheaf.stalk (f x)
  let M := TopCat.Presheaf.stalk F.val.presheaf x
  let e : R ≃+* A := (asIso (j.stalkMap (f x))).commRingCatIsoToRingEquiv
  let _ : Module (X.presheaf.stalk x) M := AlgebraicGeometry.Scheme.Modules.moduleStalk F x
  let _ : Module A M := Module.compHom _ (f.stalkMap x).hom
  let _ : Module R M := Module.compHom _ ((f ≫ j).stalkMap x).hom
  have hsmul (r : R) (m : M) : e r • m = r • m := by
    change (f.stalkMap x).hom ((j.stalkMap (f x)).hom r) • m = ((f ≫ j).stalkMap x).hom r • m
    rw [Scheme.Hom.stalkMap_comp]
    rfl
  change Module.Flat R M ↔ Module.Flat A M
  exact flat_iff_of_ringEquiv e hsmul

/-- Restricting a quasi-coherent module of finite type along an open immersion keeps both
properties. -/
private theorem restrict_isQuasicoherent_and_isFiniteType {X U : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType] :
    (F.restrict j).IsQuasicoherent ∧ (F.restrict j).IsFiniteType :=
  ⟨Scheme.Modules.isQuasicoherent_restrictFunctor j F,
    DCAG.AlgebraicGeometry.CoherentTFAE.isFiniteType_restrict j F⟩

/-- Relative flatness at a point is unchanged by passing to the pushforward along a closed
immersion `i` over which `f` factors as `i ≫ p`. -/
private theorem isFlatOverAt_pushforward_iff_of_isClosedImmersion {X Y S : Scheme.{u}}
    (i : X ⟶ Y) (p : Y ⟶ S) (f : X ⟶ S) (hcomp : i ≫ p = f) [IsClosedImmersion i]
    (F : X.Modules) [F.IsQuasicoherent] (x : X) :
    IsFlatOverAt f.toLRSHom.toShHom F x ↔
      IsFlatOverAt p.toLRSHom.toShHom ((Scheme.Modules.pushforward i).obj F) (i x) :=
  isFlatOverAt_pushforward_iff i p f hcomp F x (by
    rw [← Set.image_singleton, Set.preimage_image_eq _ i.isClosedEmbedding.injective])

/-- **The affine case of the openness assertion.** -/
private theorem isOpen_flatLocus_of_isAffine
    {X S : Scheme.{u}} [IsAffine X] [IsAffine S] (f : X ⟶ S) [LocallyOfFiniteType f]
    (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType]
    (hS : ∀ s : S, ∃ W : S.Opens, s ∈ W ∧
      (schemeWeaklyAssociatedPoints S ∩ (W : Set S)).Finite) :
    IsOpen (flatLocus f F) := by
  obtain ⟨X', p, i, hp, hi, hcomp⟩ := exists_finitePresentation_closedImmersion f
  have _ : LocallyOfFinitePresentation p := hp.1
  let F' := (Scheme.Modules.pushforward i).obj F
  have _ : F'.IsFiniteType := (isFiniteType_iff_pushforward_isFiniteType i F).mp inferInstance
  convert (isOpen_flatLocus p F' hS).preimage i.continuous using 1
  ext x
  exact isFlatOverAt_pushforward_iff_of_isClosedImmersion i p f hcomp F x

/-- **Stacks Project, Tag 05IQ (openness).** The locus where a quasi-coherent module of finite
type is flat over the target of a morphism locally of finite type is open, provided the weakly
associated points of the target are locally finite. -/
@[stacks 05IQ "openness of the relative flat locus", sga "3 VIB 13.1" "(i) U open"]
theorem isOpen_flatLocus_of_locallyOfFiniteType
    {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f]
    (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType]
    (hS : ∀ s : S, ∃ W : S.Opens, s ∈ W ∧
      (schemeWeaklyAssociatedPoints S ∩ (W : Set S)).Finite) :
    IsOpen (flatLocus f F) := by
  refine isOpen_iff_forall_mem_open.mpr fun x hx => ?_
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f x)) isOpen_univ
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVW⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxW (W.2.preimage f.continuous)
  let jX : Spec Γ(X, V) ⟶ X := hV.fromSpec
  let jS : Spec Γ(S, W) ⟶ S := hW.fromSpec
  let φ : Γ(S, W) ⟶ Γ(X, V) := f.appLE W V hVW
  let g : Spec Γ(X, V) ⟶ Spec Γ(S, W) := Spec.map φ
  have _ : IsOpenImmersion jX := hV.isOpenImmersion_fromSpec
  have _ : IsOpenImmersion jS := hW.isOpenImmersion_fromSpec
  let G := F.restrict jX
  have _ : LocallyOfFiniteType g :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2 (f.finiteType_appLE hW hV hVW)
  obtain ⟨_, _⟩ := restrict_isQuasicoherent_and_isFiniteType jX F
  have heq : flatLocus g G = jX ⁻¹' flatLocus f F := by
    ext y
    calc IsFlatOverAt g.toLRSHom.toShHom G y ↔
        IsFlatOverAt (g ≫ jS).toLRSHom.toShHom G y := (flatOverAt_comp_open_iff g jS G y).symm
      _ ↔ IsFlatOverAt (jX ≫ f).toLRSHom.toShHom G y := by
        rw [IsAffineOpen.SpecMap_appLE_fromSpec f hW hV hVW]
      _ ↔ IsFlatOverAt f.toLRSHom.toShHom F (jX y) := isFlatOverAt_restrict_iff jX f F y
  refine ⟨jX '' (flatLocus g G), Set.image_subset_iff.mpr heq.subset, ?_, ?_⟩
  · exact jX.isOpenEmbedding.isOpenMap _ (heq ▸ isOpen_flatLocus_of_isAffine g G
      (exists_finite_schemeWeaklyAssociatedPoints_inter_of_isOpenImmersion jS hS))
  · obtain ⟨y, rfl⟩ : x ∈ Set.range jX := by simpa only [jX, hV.range_fromSpec] using hxV
    exact ⟨y, heq.symm ▸ Set.mem_preimage.mpr hx, rfl⟩

end

end AlgebraicGeometry
