/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ClosedPushforward/Coherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Coherent
public import SchemeTheory.Divisors.CoherentPullback.Basic
public import SchemeTheory.LocalCohomology.CoherentPushforwardCriteria.ClosedImmersionCoherence
public import SchemeTheory.MorphismsOfSchemes.ClosedPushforward.Quasicoherent

/-!
# Coherent modules on a closed subscheme

Let `i : Z ⟶ X` be a closed immersion of locally Noetherian schemes with ideal `ℐ`.  The direct
image is an equivalence from the coherent `𝒪_Z`-modules to the coherent `𝒪_X`-modules annihilated by
`ℐ`.

## Main definitions

* `DCAG.ClosedImmersion.AnnihilatedByKer`: the property `ℐ M = 0` of a module `M`.
* `DCAG.ClosedImmersion.pushforwardCoh`: the direct image as a functor to the coherent modules
  annihilated by `ℐ`.

## Main results

* `DCAG.ClosedImmersion.pushforwardCoh_isEquivalence`: this functor is an equivalence.
* `AlgebraicGeometry.isCoherent_pushforward_of_isClosedImmersion`: the direct image of a coherent
  module is coherent.
* `AlgebraicGeometry.exists_isCoherent_pushforward_iso_of_smul_eq_zero`: a coherent module
  annihilated by `ℐ` is the direct image of a coherent module.

## References

* [Stacks Project, Tag 087T](https://stacks.math.columbia.edu/tag/087T)
* [Stacks Project, Tag 01QY](https://stacks.math.columbia.edu/tag/01QY)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open DCAG.AlgebraicGeometry.CoherentTFAE
open DCAG.AlgebraicGeometry.CoherentDevissage
open DCAG.AlgebraicGeometry.ClosedImmersionCoherence

universe u

namespace DCAG.ClosedImmersion

variable {Z X : Scheme.{u}} (i : Z ⟶ X)

/-- The ideal `ℐ` of the closed subscheme annihilates `M`: a function over an open `U` whose
restriction to `Z` is zero annihilates the sections of `M` over `U`. -/
def AnnihilatedByKer (M : X.Modules) : Prop :=
  ∀ (U : X.Opens) (a : Γ(X, U)), (i.app U).hom a = 0 → ∀ m : Γ(M, U), a • m = 0

/-- The ideal `ℐ` annihilates `M` if every point of an open `U` has an affine open neighbourhood in
`U` over which it does. -/
theorem annihilatedByKer_of_forall_exists_affineOpen [QuasiCompact i] (M : X.Modules)
    (h : ∀ (U : X.Opens) (x : X), x ∈ U → ∃ V : X.affineOpens, (V : X.Opens) ≤ U ∧
      x ∈ (V : X.Opens) ∧ ∀ a : Γ(X, (V : X.Opens)), a ∈ i.ker.ideal V →
        ∀ m : Γ(M, (V : X.Opens)), a • m = 0) :
    AnnihilatedByKer i M := by
  intro U a ha m
  refine M.isSheaf.section_ext (U := op U) (s := a • m) (t := 0) fun x hx => ?_
  obtain ⟨V, hVU, hxV, hV⟩ := h U x hx
  let g : op U ⟶ op (V : X.Opens) := (homOfLE hVU).op
  have ha' : (i.app (V : X.Opens)).hom ((X.presheaf.map g).hom a) = 0 := by
    simp only [NatTrans.naturality_apply, TopCat.Presheaf.pushforward_obj_obj,
      TopCat.Presheaf.pushforward_obj_map, ha, map_zero]
  have hz := hV ((X.presheaf.map g).hom a)
    (by rwa [i.ker_apply, RingHom.mem_ker]) ((M.val.map g).hom m)
  refine ⟨(V : X.Opens), hVU, hxV, ?_⟩
  change (M.val.map g).hom (a • m) = (M.val.map g).hom 0
  rw [map_zero]
  exact (M.val.map_smul g a m).trans hz

/-- The ideal `ℐ` annihilates `M` if and only if it does over every affine open. -/
theorem annihilatedByKer_iff_ker_ideal [QuasiCompact i] (M : X.Modules) :
    AnnihilatedByKer i M ↔ ∀ (U : X.affineOpens) (a : Γ(X, (U : X.Opens))),
      a ∈ i.ker.ideal U → ∀ m : Γ(M, (U : X.Opens)), a • m = 0 := by
  refine ⟨fun h U a ha => h (U : X.Opens) a (RingHom.mem_ker.mp (i.ideal_ker_le U ha)),
    fun h => annihilatedByKer_of_forall_exists_affineOpen i M fun U x hx => ?_⟩
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hx U.2
  exact ⟨⟨V, hV⟩, hVU, hxV, h ⟨V, hV⟩⟩

/-- The property of being coherent and annihilated by `ℐ`. -/
abbrev coherentAnnihilatedByKer : ObjectProperty X.Modules :=
  fun M => M.IsCoherent ∧ AnnihilatedByKer i M

variable [AlgebraicGeometry.IsClosedImmersion i]
  [IsLocallyNoetherian X] [IsLocallyNoetherian Z]

/-- **Stacks 087T.** The direct image along a closed immersion of locally Noetherian schemes, as a
functor from the coherent `𝒪_Z`-modules to the coherent `𝒪_X`-modules annihilated by `ℐ`. -/
@[stacks 087T "the induced functor"]
def pushforwardCoh :
    _root_.AlgebraicGeometry.SheafOfModules.CoherentModules Z.ringCatSheaf ⥤
      (coherentAnnihilatedByKer i).FullSubcategory :=
  ObjectProperty.lift _
    (ObjectProperty.ι (fun M : Z.Modules => M.IsCoherent) ⋙ Scheme.Modules.pushforward i)
    fun M => by
      have : M.obj.IsQuasicoherent := SheafOfModules.isQuasicoherent_of_isCoherent M.obj
      exact ⟨(isCoherent_pushforward_iff i M.obj).mpr M.property,
        (pushforward_essImage_iff i _).mp ((Scheme.Modules.pushforward i).obj_mem_essImage M.obj)⟩

/-- The functor `pushforwardCoh` is fully faithful. -/
def fullyFaithfulPushforwardCoh : (pushforwardCoh i).FullyFaithful :=
  Functor.FullyFaithful.ofCompFaithful (G := (coherentAnnihilatedByKer i).ι)
    (show (pushforwardCoh i ⋙ (coherentAnnihilatedByKer i).ι).FullyFaithful from
      (ObjectProperty.fullyFaithfulι _).comp (fullyFaithfulPushforward i))

/-- The functor `pushforwardCoh` is full. -/
instance pushforwardCoh_full : (pushforwardCoh i).Full :=
  (fullyFaithfulPushforwardCoh i).full

/-- The functor `pushforwardCoh` is faithful. -/
instance pushforwardCoh_faithful : (pushforwardCoh i).Faithful :=
  (fullyFaithfulPushforwardCoh i).faithful

/-- The functor `pushforwardCoh` is essentially surjective. -/
instance pushforwardCoh_essSurj : (pushforwardCoh i).EssSurj where
  mem_essImage N := by
    have hNc : N.obj.IsCoherent := N.property.1
    have hNq : N.obj.IsQuasicoherent := SheafOfModules.isQuasicoherent_of_isCoherent N.obj
    obtain ⟨G, ⟨e⟩⟩ := (pushforwardQcoh_essImage_iff i N.obj hNq).mpr N.property.2
    have : G.obj.IsQuasicoherent := G.property
    have e' : (Scheme.Modules.pushforward i).obj G.obj ≅ N.obj :=
      (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι.mapIso e
    exact ⟨⟨G.obj, (isCoherent_pushforward_iff i G.obj).mp (isCoherent_of_iso e')⟩,
      ⟨(coherentAnnihilatedByKer i).isoMk e'⟩⟩

/-- The functor `pushforwardCoh` is an equivalence. -/
instance pushforwardCoh_isEquivalence : (pushforwardCoh i).IsEquivalence where

end DCAG.ClosedImmersion

/-! ### Coherent modules killed by the ideal of a closed subscheme -/

namespace AlgebraicGeometry

variable {Z X : Scheme.{u}} (i : Z ⟶ X)

/-- **Stacks 087T.** The direct image of a coherent module along a closed immersion into a locally
Noetherian scheme is coherent. -/
@[stacks 087T "coherence of the direct image"]
theorem isCoherent_pushforward_of_isClosedImmersion
    [IsClosedImmersion i] [IsLocallyNoetherian X] (G : Z.Modules) [G.IsCoherent] :
    ((Scheme.Modules.pushforward i).obj G).IsCoherent :=
  have : IsLocallyNoetherian Z := AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian i
  have : G.IsQuasicoherent := SheafOfModules.isQuasicoherent_of_isCoherent G
  (isCoherent_pushforward_iff i G).mpr inferInstance

/-- **Stacks 087T.** A coherent module on `X` annihilated by the ideal of a closed immersion `i : Z
⟶ X` is the direct image of a coherent module on `Z`. -/
@[stacks 087T "essential surjectivity onto coherent modules"]
theorem exists_isCoherent_pushforward_iso_of_smul_eq_zero
    [IsClosedImmersion i] [IsLocallyNoetherian X] (M : X.Modules) [M.IsCoherent]
    (h : ∀ (U : X.Opens) (a : Γ(X, U)), (i.app U).hom a = 0 → ∀ m : Γ(M, U), a • m = 0) :
    ∃ G : Z.Modules, G.IsCoherent ∧
      Nonempty ((Scheme.Modules.pushforward i).obj G ≅ M) := by
  have : IsLocallyNoetherian Z := AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian i
  have : IsIso ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M) :=
    DCAG.ClosedImmersion.isIso_unit_app_of_smul_eq_zero i M h
  exact ⟨(Scheme.Modules.pullback i).obj M, isCoherent_pullback i M,
    ⟨(asIso ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M)).symm⟩⟩

end AlgebraicGeometry

end
