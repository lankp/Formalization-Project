/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.IntegralSpace
public import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Spaces.Chow.FlatGeneralizingMap
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Sober
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.BirationalGenericStalk
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FpqcOpenSubspaceDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Birational.Defs
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Birational.IsoOverOpen
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Regularity.Regular
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleCover
public import Preliminaries.Topology.Noetherian.GenericPointsDenseOpen
import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.FinitePresentationDescent
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.NoetherianPermanence
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Points.Maps
import SchemeTheory.Descent.FpqcHomSheafRefinement

/-!
# Properties of birational morphisms

Let $f \colon Y \to X$ be a proper birational morphism of Noetherian algebraic spaces.  Then $f$ is
surjective, its base changes along flat morphisms are proper and birational, and birational
morphisms compose and cancel.  If $X$ is integral and $Y$ is reduced, then $Y$ is integral, and its
generic point is the only point over the generic point of $X$.

## Main results

* `DCAG.AlgebraicSpace.IsBirationalHom.surjective_ptsMap`: surjectivity.
* `DCAG.AlgebraicSpace.IsBirationalHom.pullback_snd`: flat base change.
* `DCAG.AlgebraicSpace.IsBirationalHom.pullback_snd_of_isOpenImmersion`: restriction to an
  open subspace.
* `DCAG.AlgebraicSpace.IsBirationalHom.isIntegralSpace`,
  `DCAG.AlgebraicSpace.IsBirationalHom.ptsMap_eq_iff`: integral targets.
* `DCAG.AlgebraicSpace.IsBirationalHom.comp`,
  `DCAG.AlgebraicSpace.IsBirationalHom.of_comp`: composition and cancellation.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 8.4.
* [Stacks] The Stacks Project, Tags 04ZG and 0B7W.

## Tags

algebraic space, birational morphism, flat base change
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space TopologicalSpace

universe u

namespace DCAG.AlgebraicSpace

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}

/-- The inverse image of a set of points under a composite morphism. -/
private theorem preimage_ptsMap_comp {V : AlgebraicSpaces B S hS} (a : V ⟶ Y) (f : Y ⟶ X)
    (D : Set (Pts X)) : ptsMap (a ≫ f) ⁻¹' D = ptsMap a ⁻¹' (ptsMap f ⁻¹' D) :=
  Set.ext fun v ↦ by rw [Set.mem_preimage, BaseChange.ptsMap_comp_apply]; rfl

/-- The inverse image of a dense open subset under a flat morphism to a Noetherian algebraic space
is dense: a point of $X'$ maps to a specialization of the generic point $\eta$ of an irreducible
component of $|X|$, and the point has a generalization over $\eta$ (Stacks, Tag 0B7W). -/
theorem dense_preimage_ptsMap_of_isFlatHom {X' : AlgebraicSpaces B S hS}
    (hX : IsNoetherianSpace X) {c : X' ⟶ X} (hc : IsFlatHom c) {Ω : Set (Pts X)} (hΩ : IsOpen Ω)
    (hΩd : Dense Ω) : Dense (ptsMap c ⁻¹' Ω) := by
  have hXd := isDecentSpace_of_isNoetherianSpace hX
  have : NoetherianSpace (Pts X) :=
    noetherianSpace_of_isQuasiCompact_of_isLocallyNoetherian B S hS X.1 X.2 hX.1 hX.2.2
  have : QuasiSober (Pts X) := quasiSober_points_of_isDecentSpace B S hS X.2 hXd
  refine dense_iff_inter_open.2 fun N hN ⟨x', hx'⟩ ↦ ?_
  obtain ⟨η, hη⟩ := QuasiSober.sober
    (isIrreducible_irreducibleComponent (x := ptsMap c x')) isClosed_irreducibleComponent
  have hηΩ : η ∈ Ω := NoetherianSpace.mem_of_mem_genericPoints_of_dense hΩ hΩd
    (show closure {η} ∈ irreducibleComponents (Pts X) from
      hη.def ▸ irreducibleComponent_mem_irreducibleComponents _)
  obtain ⟨x'', hx'', rfl⟩ := generalizingMap_pointsMap_of_isFlat B S hS X'.2 X.2 hXd hc
    (hη.specializes mem_irreducibleComponent)
  exact ⟨x'', hx''.mem_open hN hx', hηΩ⟩

namespace IsBirationalHom

variable {f : Y ⟶ X}

/-- The inverse image of a dense subset under a birational morphism is dense. -/
theorem dense_preimage (h : IsBirationalHom f) {D : Set (Pts X)} (hD : Dense D) :
    Dense (ptsMap f ⁻¹' D) := by
  obtain ⟨U, hU, -, hUY, hf⟩ := h
  have hUo : IsOpen (ptsMap f ⁻¹' Set.range (pointsMap B S hS U.toFunctor U.ι)) :=
    (isOpen_range_pointsMap_of_isOpenImmersion B S hS U.ι hU.2).preimage
      (continuous_pointsMap B S hS f.hom)
  refine dense_iff_inter_open.2 fun N hN hN' ↦ ?_
  obtain ⟨_, ⟨y, hy, rfl⟩, hyD⟩ := hD.inter_open_nonempty _
    (isOpen_image_ptsMap hU hf (hN.inter hUo) Set.inter_subset_right)
    ((hUY.inter_open_nonempty N hN hN').image _)
  exact ⟨y, hy.1, hyD⟩

/-- **Lemma 8.4 (1), first claim** (`lem:birational-basic-restrict`).  A proper birational morphism
is surjective.

Source statement: Let $h \colon \widetilde{X} \to X$ be a proper birational morphism of Noetherian
algebraic spaces.  Then the following hold: [...] The morphism $h$ is surjective.

The spaces need not be Noetherian. -/
@[paper Lan26m "lem:birational-basic-restrict" "(surjectivity)"]
theorem surjective_ptsMap (h : IsBirationalHom f) (hf : IsProperHom f) :
    Function.Surjective (ptsMap f) := by
  obtain ⟨U, hU, hUX, -, hfU⟩ := h
  have hd : Dense (Set.range (ptsMap f)) :=
    hUX.mono (range_pointsMap_ι_subset_range_ptsMap hU hfU)
  exact Set.range_eq_univ.1
    ((BaseChange.isClosedMap_ptsMap_of_isProperHom f hf).isClosed_range.closure_eq ▸ hd.closure_eq)

/-- **Lemma 8.4 (4)** (`lem:birational-basic-flat`).  The base change of a proper birational
morphism of Noetherian algebraic spaces along a flat morphism is proper and birational.

Source statement: Let $c \colon X' \to X$ be a flat morphism of Noetherian algebraic spaces.  Then
the projection $\widetilde{X} \times_X X' \to X'$ is proper and birational.

The space $X'$ need not be Noetherian. -/
@[paper Lan26m "lem:birational-basic-flat"]
theorem pullback_snd {X' : AlgebraicSpaces B S hS} (h : IsBirationalHom f) (hf : IsProperHom f)
    (hX : IsNoetherianSpace X) (c : X' ⟶ X) (hc : IsFlatHom c) :
    IsProperHom (pullback.snd f c) ∧ IsBirationalHom (pullback.snd f c) := by
  refine ⟨BaseChange.isProperHom_snd hf, ?_⟩
  obtain ⟨U, hU, hUX, hUY, hfU⟩ := h
  have sq : IsPullback (pullback.fst f c).hom (pullback.snd f c).hom f.hom c.hom :=
    (IsPullback.of_hasPullback f c).map (ObjectProperty.ι _)
  have hUo := isOpen_range_pointsMap_of_isOpenImmersion B S hS U.ι hU.2
  have hr := range_pointsMap_preimage_ι c U
  refine ⟨U.preimage c.hom, isOpenSubspace_preimage B S hS c.hom U X.2 X'.2 hU, ?_, ?_,
    isIso_pullback_snd_of_isPullback sq hfU⟩
  · rw [hr]
    exact dense_preimage_ptsMap_of_isFlatHom hX hc hUo hUX
  · have hc' : IsFlatHom (pullback.fst f c) :=
      (isFlat_isStableUnderBaseChange B S hS).of_isPullback
        (IsPullback.of_hasPullback f c).flip hc
    rw [hr, ← preimage_ptsMap_comp, ← pullback.condition, preimage_ptsMap_comp]
    exact dense_preimage_ptsMap_of_isFlatHom
      (BaseChange.isNoetherianSpace_of_isProperHom f hX hf) hc'
      (hUo.preimage (continuous_pointsMap B S hS f.hom)) hUY

/-- **Lemma 8.4 (1), second claim** (`lem:birational-basic-restrict`).  The restriction of a proper
birational morphism to an open subspace is proper and birational.

Source statement: For every open subspace $X' \subseteq X$, the restriction
$\widetilde{X} \times_X X' \to X'$ of $h$ is proper and birational. -/
@[paper Lan26m "lem:birational-basic-restrict" "(open subspaces)"]
theorem pullback_snd_of_isOpenImmersion {X' : AlgebraicSpaces B S hS} (h : IsBirationalHom f)
    (hf : IsProperHom f) (hX : IsNoetherianSpace X) (c : X' ⟶ X)
    (hc : IsOpenImmersion B S hS c.hom) :
    IsProperHom (pullback.snd f c) ∧ IsBirationalHom (pullback.snd f c) :=
  h.pullback_snd hf hX c (isFlat_of_isEtale B S hS (isEtale_of_isOpenImmersion B S hS hc))

/-- If $X$ is irreducible, then so is the source of a birational morphism $Y \to X$. -/
theorem irreducibleSpace_pts (h : IsBirationalHom f) (hX : IrreducibleSpace (Pts X)) :
    IrreducibleSpace (Pts Y) := by
  obtain ⟨U, hU, hUX, hUY, hfU⟩ := h
  have h : IsPreirreducible (Set.univ : Set (Pts Y)) :=
    hUY.closure_eq ▸ (isPreirreducible_preimage_ptsMap hU hfU hX).closure
  obtain ⟨_, x, rfl⟩ := hUX.nonempty
  obtain ⟨y, -⟩ := range_pointsMap_ι_subset_range_ptsMap hU hfU ⟨x, rfl⟩
  exact { isPreirreducible_univ := h, toNonempty := ⟨y⟩ }

/-- **Lemma 8.4 (2), first claim** (`lem:birational-basic-integral`).  Let $Y \to X$ be a proper
birational morphism of Noetherian algebraic spaces.  If $X$ is integral and $Y$ is reduced, then $Y$
is integral.

Source statement: Suppose that $X$ is integral and $\widetilde{X}$ is reduced.  Then
$\widetilde{X}$ is integral. -/
@[paper Lan26m "lem:birational-basic-integral" "(integrality)"]
theorem isIntegralSpace (h : IsBirationalHom f) (hX : IsNoetherianSpace X) (hf : IsProperHom f)
    (hXi : IsIntegralSpace B S hS X.1)
    (hY : HasEtaleLocalProperty B S hS Y.1 (fun T : Scheme.{u} ↦ IsReduced T)) :
    IsIntegralSpace B S hS Y.1 :=
  ⟨hY, isDecentSpace_of_isNoetherianSpace (BaseChange.isNoetherianSpace_of_isProperHom f hX hf),
    h.irreducibleSpace_pts hXi.2.2⟩

/-- **Lemma 8.4 (2), second and third claims** (`lem:birational-basic-integral`).  Let $f \colon Y
\to X$ be a birational morphism to a Noetherian algebraic space, let $x$ be a generic point of $|X|$
and $y_0$ one of $|Y|$.  Then $y_0$ is the only point of $|Y|$ which maps to $x$.

Source statement: Suppose that $X$ is integral and $\widetilde{X}$ is reduced.  Then
$\widetilde{X}$ is integral and $|h|$ maps the generic point of $|\widetilde{X}|$ to the generic
point of $|X|$.  Moreover, no other point of $|\widetilde{X}|$ maps to the generic point of $|X|$.

Here $|Y|$ has a generic point because it is irreducible (`irreducibleSpace_pts`) and sober. -/
@[paper Lan26m "lem:birational-basic-integral" "(generic points)"]
theorem ptsMap_eq_iff (h : IsBirationalHom f) (hX : IsNoetherianSpace X) {x : Pts X}
    (hx : IsGenericPoint x Set.univ) {y₀ : Pts Y} (hy₀ : IsGenericPoint y₀ Set.univ) (y : Pts Y) :
    ptsMap f y = x ↔ y = y₀ := by
  have : T0Space (Pts X) :=
    t0Space_points_of_isDecentSpace B S hS X.2 (isDecentSpace_of_isNoetherianSpace hX)
  obtain ⟨U, hU, hUX, hUY, hfU⟩ := h
  have hUo := isOpen_range_pointsMap_of_isOpenImmersion B S hS U.ι hU.2
  have hxU : x ∈ Set.range (pointsMap B S hS U.toFunctor U.ι) := by
    obtain ⟨z, hz⟩ := hUX.nonempty_iff.2 ⟨x⟩
    exact (hx.specializes (Set.mem_univ z)).mem_open hUo hz
  obtain ⟨y₁, hy₁⟩ := range_pointsMap_ι_subset_range_ptsMap hU hfU hxU
  have h₀ : ptsMap f y₀ = x := by
    refine (Specializes.antisymm ?_ (hx.specializes (Set.mem_univ _))).eq
    exact hy₁ ▸ (hy₀.specializes (Set.mem_univ y₁)).map (continuous_pointsMap B S hS f.hom)
  refine ⟨fun hy ↦ injOn_ptsMap_preimage hU hfU ?_ ?_ (hy.trans h₀.symm), fun hy ↦ hy ▸ h₀⟩
  · exact Set.mem_preimage.2 (hy ▸ hxU)
  · exact Set.mem_preimage.2 (h₀ ▸ hxU)

/-- Let $f$ be birational and let $W$ be a dense open subset of $|Y|$.  Then there is a dense open
subset $\Omega$ of $|X|$ with $|f|^{-1}(\Omega) \subseteq W$ over which $f$ is an isomorphism:
the image of $|f|^{-1}(|U|) \cap W$, where $U$ is as in the definition. -/
theorem exists_isOpen_dense_preimage_subset (h : IsBirationalHom f) {W : Set (Pts Y)}
    (hW : IsOpen W) (hWd : Dense W) :
    ∃ Ω : Set (Pts X), IsOpen Ω ∧ Dense Ω ∧ ptsMap f ⁻¹' Ω ⊆ W ∧
      IsIso (pullback.snd f.hom (openSubspaceOfPoints B S hS X.1 Ω).ι) := by
  obtain ⟨U, hU, hUX, hUY, hfU⟩ := h
  let U' : Set (Pts Y) := ptsMap f ⁻¹' Set.range (pointsMap B S hS U.toFunctor U.ι) ∩ W
  have hU'o : IsOpen U' := ((isOpen_range_pointsMap_of_isOpenImmersion B S hS U.ι hU.2).preimage
    (continuous_pointsMap B S hS f.hom)).inter hW
  have hf : DenseRange (ptsMap f) := hUX.mono (range_pointsMap_ι_subset_range_ptsMap hU hfU)
  refine ⟨ptsMap f '' U', isOpen_image_ptsMap hU hfU hU'o Set.inter_subset_left,
    hf.dense_image (continuous_pointsMap B S hS f.hom) (hUY.inter_of_isOpen_right hWd hW), ?_,
    isIso_pullback_snd_of_le hfU (le_of_range_pointsMap_ι_subset B S hS hU ?_)⟩
  · rintro y ⟨y', hy', hyy'⟩
    have hy : ptsMap f y ∈ Set.range (pointsMap B S hS U.toFunctor U.ι) := hyy' ▸ hy'.1
    exact injOn_ptsMap_preimage hU hfU hy'.1 hy hyy' ▸ hy'.2
  · rw [range_pointsMap_ι_openSubspaceOfPoints]
    exact Set.image_subset_iff.2 Set.inter_subset_left

variable {V : AlgebraicSpaces B S hS} {a : V ⟶ Y}

/-- **Lemma 8.4 (3), first claim** (`lem:birational-basic-composite`).  The composite of two
birational morphisms is birational.

Source statement: If $a \colon V \to \widetilde{X}$ is a proper birational morphism of Noetherian
algebraic spaces, then $h \circ a$ is birational.

The morphisms need not be proper, and the spaces need not be Noetherian. -/
@[paper Lan26m "lem:birational-basic-composite" "(composition)"]
theorem comp (ha : IsBirationalHom a) (h : IsBirationalHom f) : IsBirationalHom (a ≫ f) := by
  have ha' := ha
  obtain ⟨Uₐ, hUₐ, hUₐY, -, haU⟩ := ha
  obtain ⟨Ω, hΩo, hΩd, hΩ, hfΩ⟩ := h.exists_isOpen_dense_preimage_subset
    (isOpen_range_pointsMap_of_isOpenImmersion B S hS Uₐ.ι hUₐ.2) hUₐY
  refine ⟨openSubspaceOfPoints B S hS X.1 Ω, isOpenSubspace_openSubspaceOfPoints B S hS X.2 _ hΩo,
    ?_, ?_, isIso_pullback_snd_comp (isIso_pullback_snd_of_le haU ?_) hfΩ⟩
  · rwa [range_pointsMap_ι_openSubspaceOfPoints]
  · rw [range_pointsMap_ι_openSubspaceOfPoints, preimage_ptsMap_comp]
    exact ha'.dense_preimage (h.dense_preimage hΩd)
  · rw [preimage_openSubspaceOfPoints']
    refine le_of_range_pointsMap_ι_subset B S hS hUₐ ?_
    rwa [range_pointsMap_ι_openSubspaceOfPoints]

/-- **Lemma 8.4 (3), second claim** (`lem:birational-basic-composite`).  Let $a \colon V \to Y$ and
$f \colon Y \to X$ be morphisms such that $f$ and $f \circ a$ are birational.  Then $a$ is
birational.

Source statement: Moreover, if $a_2 \colon V \to X_2$ and $h_2 \colon X_2 \to X$ are proper
morphisms of Noetherian algebraic spaces such that $h_2$ and $h_2 \circ a_2$ are birational, then
$a_2$ is birational.

The morphisms need not be proper, and the spaces need not be Noetherian. -/
@[paper Lan26m "lem:birational-basic-composite" "(cancellation)"]
theorem of_comp (h : IsBirationalHom f) (hc : IsBirationalHom (a ≫ f)) : IsBirationalHom a := by
  have h' := h
  have hc' := hc
  obtain ⟨U₂, hU₂, hU₂X, -, hfU₂⟩ := h
  obtain ⟨U₃, hU₃, hU₃X, -, hfU₃⟩ := hc
  have hU₂o := isOpen_range_pointsMap_of_isOpenImmersion B S hS U₂.ι hU₂.2
  have hU₃o := isOpen_range_pointsMap_of_isOpenImmersion B S hS U₃.ι hU₃.2
  let Ω : Set (Pts X) := Set.range (pointsMap B S hS U₂.toFunctor U₂.ι) ∩
    Set.range (pointsMap B S hS U₃.toFunctor U₃.ι)
  have hΩo : IsOpen Ω := hU₂o.inter hU₃o
  have hΩd : Dense Ω := hU₂X.inter_of_isOpen_right hU₃X hU₃o
  have hle₂ : openSubspaceOfPoints B S hS X.1 Ω ≤ U₂ :=
    le_of_range_pointsMap_ι_subset B S hS hU₂
      ((range_pointsMap_ι_openSubspaceOfPoints B S hS Ω).trans_subset Set.inter_subset_left)
  have hle₃ : openSubspaceOfPoints B S hS X.1 Ω ≤ U₃ :=
    le_of_range_pointsMap_ι_subset B S hS hU₃
      ((range_pointsMap_ι_openSubspaceOfPoints B S hS Ω).trans_subset Set.inter_subset_right)
  have hiso := isIso_pullback_snd_of_comp (isIso_pullback_snd_of_le hfU₂ hle₂)
    (isIso_pullback_snd_of_le hfU₃ hle₃)
  rw [preimage_openSubspaceOfPoints'] at hiso
  refine ⟨_, isOpenSubspace_openSubspaceOfPoints B S hS Y.2 _
    (hΩo.preimage (continuous_pointsMap B S hS f.hom)), ?_, ?_, hiso⟩
  · rw [range_pointsMap_ι_openSubspaceOfPoints]
    exact h'.dense_preimage hΩd
  · rw [range_pointsMap_ι_openSubspaceOfPoints, ← preimage_ptsMap_comp]
    exact hc'.dense_preimage hΩd

end IsBirationalHom

end DCAG.AlgebraicSpace
