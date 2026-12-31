/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Smooth/LocusBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.CommutativeAlgebra.Module.LocallyFree.FiniteProjective
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.RelativeConormal
public import Preliminaries.CommutativeAlgebra.Catenary.Basic
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Preliminaries.CommutativeAlgebra.Smooth.LocusBaseChangeAtPrime
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The smooth locus of a base change

* `AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_preimage_of_isPullback`: let `f : X ⟶ S` be locally
  of finite presentation and `f'` its base change along `g : S' ⟶ S`. If `f` or `g` is flat, the
  smooth locus of `f'` is the inverse image of the smooth locus of `f`.

## References

* [Stacks Project, Tag 02V4](https://stacks.math.columbia.edu/tag/02V4)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

universe u

section Affine

variable {S X T P : Scheme.{u}} {f : X ⟶ S} {g : T ⟶ S} {a : P ⟶ X} {b : P ⟶ T}

/-- In a cartesian square of schemes, the intersection of the inverse images of affine opens of `X`
and `T` over an affine open of `S` is affine, and its ring of sections is the tensor product. -/
private lemma isAffineOpen_and_isPushout_appLE_of_isPullback (hp : IsPullback a b f g)
    {U : S.Opens} (hU : IsAffineOpen U) {V : X.Opens} (hV : IsAffineOpen V)
    {W : T.Opens} (hW : IsAffineOpen W) (hVU : V ≤ f ⁻¹ᵁ U) (hWU : W ≤ g ⁻¹ᵁ U) :
    IsAffineOpen (a ⁻¹ᵁ V ⊓ b ⁻¹ᵁ W) ∧
      IsPushout (f.appLE U V hVU) (g.appLE U W hWU)
        (a.appLE V (a ⁻¹ᵁ V ⊓ b ⁻¹ᵁ W) inf_le_left)
        (b.appLE W (a ⁻¹ᵁ V ⊓ b ⁻¹ᵁ W) inf_le_right) := by
  have _ : IsAffine U.toScheme := hU
  have _ : IsAffine V.toScheme := hV
  have _ : IsAffine W.toScheme := hW
  have hpb := Scheme.Hom.isPullback_resLE hp hWU hVU rfl
  have _ : IsAffine (a ⁻¹ᵁ V ⊓ b ⁻¹ᵁ W).toScheme := IsAffine.of_isPullback hpb
  exact ⟨‹IsAffine (a ⁻¹ᵁ V ⊓ b ⁻¹ᵁ W).toScheme›, (isPushout_appTop_of_isPullback hpb).of_iso
    U.topIso V.topIso W.topIso (a ⁻¹ᵁ V ⊓ b ⁻¹ᵁ W).topIso
    (arrowResLEAppIso f U V hVU).hom.w.symm
    (arrowResLEAppIso g U W hWU).hom.w.symm
    (arrowResLEAppIso a V _ inf_le_left).hom.w.symm
    (arrowResLEAppIso b W _ inf_le_right).hom.w.symm⟩

end Affine

variable {X S S' X' : Scheme.{u}}

/-- In a cartesian square with `f` locally of finite presentation, let `V`, `U` and `V'` be affine
opens of `S`, `X` and `S'` over `V`. If `𝒪(U)` or `𝒪(V')` is flat over `𝒪(V)`, a point over `U` and
`V'` is in the smooth locus of `f'` if and only if its image is in that of `f`. -/
private theorem mem_smoothLocus_iff_of_isPullback_of_flat_appLE {f : X ⟶ S} {g : S' ⟶ S}
    {f' : X' ⟶ S'} {g' : X' ⟶ X} [LocallyOfFinitePresentation f] [LocallyOfFinitePresentation f']
    (sq : IsPullback g' f' f g) {V : S.Opens} (hV : IsAffineOpen V) {U : X.Opens}
    (hU : IsAffineOpen U) {V' : S'.Opens} (hV' : IsAffineOpen V') (hUV : U ≤ f ⁻¹ᵁ V)
    (hV'V : V' ≤ g ⁻¹ᵁ V)
    (hflat : (f.appLE V U hUV).hom.Flat ∨ (g.appLE V V' hV'V).hom.Flat) {x' : X'}
    (hxU : g' x' ∈ U) (hxV' : f' x' ∈ V') :
    x' ∈ f'.smoothLocus ↔ g' x' ∈ f.smoothLocus := by
  obtain ⟨hU', hpo⟩ := isAffineOpen_and_isPushout_appLE_of_isPullback sq hV hU hV' hUV hV'V
  have hxU' : x' ∈ g' ⁻¹ᵁ U ⊓ f' ⁻¹ᵁ V' := ⟨hxU, hxV'⟩
  have hfpLE := f.finitePresentation_appLE hV hU hUV
  algebraize [(f.appLE V U hUV).hom, (g.appLE V V' hV'V).hom,
    (g'.appLE U (g' ⁻¹ᵁ U ⊓ f' ⁻¹ᵁ V') inf_le_left).hom,
    (f'.appLE V' (g' ⁻¹ᵁ U ⊓ f' ⁻¹ᵁ V') inf_le_right).hom]
  let _ : Algebra Γ(S, V) Γ(X', g' ⁻¹ᵁ U ⊓ f' ⁻¹ᵁ V') :=
    ((f'.appLE V' (g' ⁻¹ᵁ U ⊓ f' ⁻¹ᵁ V') inf_le_right).hom.comp (g.appLE V V' hV'V).hom).toAlgebra
  have : IsScalarTower Γ(S, V) Γ(S', V') Γ(X', g' ⁻¹ᵁ U ⊓ f' ⁻¹ᵁ V') :=
    IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower Γ(S, V) Γ(X, U) Γ(X', g' ⁻¹ᵁ U ⊓ f' ⁻¹ᵁ V') := by
    refine IsScalarTower.of_algebraMap_eq' ?_
    simp only [RingHom.algebraMap_toAlgebra]
    exact (congrArg CommRingCat.Hom.hom hpo.w).symm
  have : Algebra.IsPushout Γ(S, V) Γ(X, U) Γ(S', V') Γ(X', g' ⁻¹ᵁ U ⊓ f' ⁻¹ᵁ V') := by
    refine CommRingCat.isPushout_iff_isPushout.mp ?_
    simpa only [RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom] using hpo
  have : (hU'.primeIdealOf ⟨x', hxU'⟩).asIdeal.LiesOver (hU.primeIdealOf ⟨g' x', hxU⟩).asIdeal :=
    ⟨congr($(IsAffineOpen.comap_primeIdealOf_appLE U hU _ hU' inf_le_left hxU').1).symm⟩
  rw [Scheme.Hom.mem_smoothLocus, Scheme.Hom.mem_smoothLocus,
    AlgebraicGeometry.formallySmooth_stalkMap_iff V hV U hU hUV hxU,
    AlgebraicGeometry.formallySmooth_stalkMap_iff V' hV' _ hU' inf_le_right hxU']
  exact (Algebra.isSmoothAt_iff_isSmoothAt_of_isPushout_of_flat Γ(S, V) Γ(X, U) Γ(S', V')
    Γ(X', g' ⁻¹ᵁ U ⊓ f' ⁻¹ᵁ V')
    (hflat.imp RingHom.flat_algebraMap_iff.mp RingHom.flat_algebraMap_iff.mp)
    (hU.primeIdealOf ⟨g' x', hxU⟩).asIdeal (hU'.primeIdealOf ⟨x', hxU'⟩).asIdeal).symm

/-- **Stacks 02V4.** Let `f : X ⟶ S` be locally of finite presentation and `f'` its base change
along `g : S' ⟶ S`. If `f` or `g` is flat, the smooth locus of `f'` is the inverse image of the
smooth locus of `f`. -/
@[stacks 02V4,
  ega "IV 17.7.2" "(ii)",
  ega "IV 17.7.4" "(v)",
  ega "IV 17.7.1" "(ii) smooth",
  sga "1 II 4.13" "special case",
  sga "3 VIB 2.5" "special case",
  sga "3 VIB 3.10" "special case",
  sga "3 X 8.9" "partial"]
theorem Scheme.Hom.smoothLocus_eq_preimage_of_isPullback {f : X ⟶ S} {g : S' ⟶ S} {f' : X' ⟶ S'}
    {g' : X' ⟶ X} [LocallyOfFinitePresentation f] [LocallyOfFinitePresentation f']
    (sq : IsPullback g' f' f g) (hflat : Flat f ∨ Flat g) :
    f'.smoothLocus = g' ⁻¹ᵁ f.smoothLocus := by
  ext x'
  change x' ∈ f'.smoothLocus ↔ g' x' ∈ f.smoothLocus
  have hbase : g (f' x') = f (g' x') := by
    simpa only [Scheme.Hom.comp_apply] using (congrArg (fun k : X' ⟶ S ↦ k x') sq.w).symm
  obtain ⟨_, ⟨V, hV, rfl⟩, hfxV, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f (g' x'))) isOpen_univ
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUV⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hfxV (V.2.preimage f.continuous)
  have hfx'V : f' x' ∈ g ⁻¹' (V : Set S) := by rwa [Set.mem_preimage, hbase]
  obtain ⟨_, ⟨V', hV', rfl⟩, hfx'V', hV'V⟩ :=
    S'.isBasis_affineOpens.exists_subset_of_mem_open hfx'V (V.2.preimage g.continuous)
  exact mem_smoothLocus_iff_of_isPullback_of_flat_appLE sq hV hU hV' hUV hV'V
    (hflat.imp (fun h ↦ h.flat_appLE hV hU hUV) fun h ↦ h.flat_appLE hV hV' hV'V) hxU hfx'V'

end AlgebraicGeometry

end
