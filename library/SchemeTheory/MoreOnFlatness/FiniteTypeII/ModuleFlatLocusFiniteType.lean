/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/FiniteTypeII/ModuleFlatLocusFiniteType.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Flat.ClosedSubset.DirectedColimit
public import Preliminaries.MoreOnAlgebra.Flat.ClosedSubset.FlatAlongZeroLocus
public import SchemeTheory.Descent.Finiteness.PushforwardFinite
public import SchemeTheory.Descent.Parasitic.FinitePushforward
public import SchemeTheory.Divisors.AssociatedPoints.PullbackStalk
public import SchemeTheory.LimitsOfSchemes.FiniteTypeClosedInFinitePresentation.Glueing
public import SchemeTheory.MoreOnFlatness.Devissage.FlatnessTransfer
public import SchemeTheory.MoreOnFlatness.FiniteTypeII.ModuleFlatLocus
public import SchemeTheory.MorphismsOfSchemes.Flat.WeaklyAssociatedLocallyFinite
public import SchemeTheory.MorphismsOfSchemes.ImmersionsAndAffine.FinitePresentationOpenImmersion
public import SchemeTheory.Schemes.Points.ModuleStalkSpecialization

/-!
# Openness of the flat locus over a morphism locally of finite type

Let $f : X → S$ be locally of finite type and let $F$ be a quasi-coherent $\mathcal O_X$-module of
finite type. If the weakly associated points of $S$ are locally finite, then the set of the points
at which $F$ is flat over $S$ is open.

## Main results

* `AlgebraicGeometry.isOpen_flatLocus_of_locallyOfFiniteType`

## References

* [Stacks Project, Tag 05IQ](https://stacks.math.columbia.edu/tag/05IQ)
-/

@[expose] public section

open CategoryTheory DCAG.Divisors

universe u

namespace AlgebraicGeometry

noncomputable section

/-- The restriction of a quasi-coherent module of finite type along an open immersion is
quasi-coherent of finite type. -/
private theorem restrict_isQuasicoherent_and_isFiniteType {X U : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType] :
    (F.restrict j).IsQuasicoherent ∧ (F.restrict j).IsFiniteType :=
  ⟨Scheme.Modules.isQuasicoherent_restrictFunctor j F,
    DCAG.AlgebraicGeometry.CoherentTFAE.isFiniteType_restrict j F⟩

/-- A quasi-coherent module is flat over `S` at `x` if and only if its direct image along a closed
immersion `i` over `S` is flat over `S` at `i x`. -/
private theorem isFlatOverAt_pushforward_iff_of_isClosedImmersion {X Y S : Scheme.{u}}
    (i : X ⟶ Y) (p : Y ⟶ S) (f : X ⟶ S) (hcomp : i ≫ p = f) [IsClosedImmersion i]
    (F : X.Modules) [F.IsQuasicoherent] (x : X) :
    IsFlatOverAt f.toLRSHom.toShHom F x ↔
      IsFlatOverAt p.toLRSHom.toShHom ((Scheme.Modules.pushforward i).obj F) (i x) :=
  isFlatOverAt_pushforward_iff i p f hcomp F x (by
    rw [← Set.image_singleton, Set.preimage_image_eq _ i.isClosedEmbedding.injective])

/-- The main theorem for affine schemes. -/
private theorem isOpen_flatLocus_of_isAffine
    {X S : Scheme.{u}} [IsAffine X] [IsAffine S] (f : X ⟶ S) [LocallyOfFiniteType f]
    (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType]
    (hS : ∀ s : S, ∃ W : S.Opens, s ∈ W ∧
      (schemeWeaklyAssociatedPoints S ∩ (W : Set S)).Finite) :
    IsOpen (flatLocus f F) := by
  obtain ⟨X', p, i, hp, hi, hcomp⟩ := exists_finitePresentation_isClosedImmersion f
  have _ : LocallyOfFinitePresentation p := hp.1
  let F' := (Scheme.Modules.pushforward i).obj F
  have _ : F'.IsFiniteType := (isFiniteType_iff_pushforward_isFiniteType i F).mp inferInstance
  convert (isOpen_flatLocus p F' hS).preimage i.continuous using 1
  ext x
  exact isFlatOverAt_pushforward_iff_of_isClosedImmersion i p f hcomp F x

/-- Let `f : X ⟶ S` be locally of finite type and let `F` be a quasi-coherent module of finite type.
If the weakly associated points of `S` are locally finite, then the set of the points at which `F`
is flat over `S` is open. -/
@[stacks 05IQ "openness of the relative flat locus"]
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
        IsFlatOverAt (g ≫ jS).toLRSHom.toShHom G y := (isFlatOverAt_comp_iff_of_etale g jS G y).symm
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
