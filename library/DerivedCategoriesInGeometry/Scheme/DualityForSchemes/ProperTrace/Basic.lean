/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

import SchemeTheory.Divisors.ReflexiveStalk.Basic
import SchemeTheory.Divisors.NormInvertible.Recognition
import SchemeTheory.Divisors.Meromorphic.TorsionSections
public import SchemeTheory.Descent.FlatBaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
import Preliminaries.CommutativeAlgebra.AffineBlowup.ModelComparison
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProperTrace.Defs
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.BaseChangeTrace
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.FlatBaseChangeBoundedBelow
public import Preliminaries.Tags.Attribute

/-!
# The trace map of a proper morphism: composition, flat base change and isomorphisms

## Main results

* `DCAG.Duality.bijective_pushforwardQCoh_map_comp_qcqsTrace`: the bijection
  $\operatorname{Hom}(L, f^!M) \to \operatorname{Hom}(\mathbf{R}f_*L, M)$ given by the trace.
* `DCAG.Duality.existsUnique_iso_qcqsTrace_comp`: the trace of a composite is the composite of the
  traces, along a unique isomorphism.
* `DCAG.Duality.exists_iso_pullbackQCoh_map_qcqsTrace`: the trace of a proper morphism is
  compatible with flat base change.
* `DCAG.Duality.isIso_pullbackQCoh_map_qcqsTrace`: the trace is an isomorphism over every open
  subset over which the morphism is one.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 9.8.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 001P, 07RB, 08IB, 0A9P, 0AA5, 0AA8, 0B6J.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace DCAG.Duality

section

variable {X Y : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X] [CompactSpace Y]
  [QuasiSeparatedSpace Y]

/-- **Reminder 9.7 (2)** (`remind:vanishing-dualizing`), the adjunction: the trace map induces a
bijection between the morphisms $L \to g^!M$ and the morphisms $\mathbf{R}g_*L \to M$.

Source statement: "The adjunction bijection
$\operatorname{Hom}(L, g^!M) \to \operatorname{Hom}(\mathbf{R}g_\ast L, M)$ is
$\varphi \mapsto \operatorname{Tr}_{g,M} \circ \mathbf{R}g_\ast\varphi$."

This is AxiomMath's `DCAG.Duality.twistedInverseImageAdjunction_homEquiv_symm_qcqs`
([Stacks, Tag 0AWG]). -/
@[paper Lan26m "remind:vanishing-dualizing" "(2, adjunction)"]
theorem bijective_pushforwardQCoh_map_comp_qcqsTrace (g : X ⟶ Y)
    (L : quasiCoherentDerivedCategory X) (M : quasiCoherentDerivedCategory Y) :
    Function.Bijective fun φ : L ⟶ (properShriek g).obj M ↦
      (pushforwardQCoh g).map φ ≫ (qcqsTrace g).app M := by
  convert ((twistedInverseImageAdjunction g
    (isQuasicoherent_homology_derivedPushforward_of_qcqs g)).homEquiv L M).symm.bijective using 2
  exact (twistedInverseImageAdjunction_homEquiv_symm_qcqs g L M _).symm

end

/-- **Lemma 9.8 (1)** (`lem:vanishing-trace`): the trace of a composite is the composite of the
traces, along a unique isomorphism $\psi \colon (h \circ g)^!M \to g^!h^!M$.

Source statement: "Let $g\colon Y^\prime \to Y$ be a proper morphism.  Then there exists a unique
isomorphism $\psi\colon (h \circ g)^!M \to g^!h^!M$ such that $\operatorname{Tr}_{h \circ g,M} =
\operatorname{Tr}_{h,M} \circ \mathbf{R}h_\ast(\operatorname{Tr}_{g,h^!M}) \circ
\mathbf{R}(h \circ g)_\ast\psi$."

The print has proper morphisms of Noetherian schemes and `M` bounded below; here the schemes are
quasi-compact and quasi-separated, and `M` is any object of $D_{qc}$.  The isomorphism
$\mathbf{R}(h \circ g)_* \cong \mathbf{R}h_* \circ \mathbf{R}g_*$, an equality in the print, is
written. -/
@[paper Lan26m "lem:vanishing-trace" "(1)"]
theorem existsUnique_iso_qcqsTrace_comp {X Y Z : Scheme.{u}} [CompactSpace X]
    [QuasiSeparatedSpace X] [CompactSpace Y] [QuasiSeparatedSpace Y] [CompactSpace Z]
    [QuasiSeparatedSpace Z] (g : X ⟶ Y) (h : Y ⟶ Z) (M : quasiCoherentDerivedCategory Z) :
    ∃! ψ : (properShriek (g ≫ h)).obj M ≅ (properShriek g).obj ((properShriek h).obj M),
      (qcqsTrace (g ≫ h)).app M = (pushforwardQCoh (g ≫ h)).map ψ.hom ≫
        (pushforwardQCohComp g h).inv.app _ ≫
          (pushforwardQCoh h).map ((qcqsTrace g).app ((properShriek h).obj M)) ≫
            (qcqsTrace h).app M := by
  let adj := twistedInverseImageAdjunction (g ≫ h)
    (isQuasicoherent_homology_derivedPushforward_of_qcqs (g ≫ h))
  let adj' := ((twistedInverseImageAdjunction g
    (isQuasicoherent_homology_derivedPushforward_of_qcqs g)).comp
      (twistedInverseImageAdjunction h
        (isQuasicoherent_homology_derivedPushforward_of_qcqs h))).ofNatIsoLeft
          (pushforwardQCohComp g h)
  have hc : adj'.counit.app M = (pushforwardQCohComp g h).inv.app _ ≫
      (pushforwardQCoh h).map ((qcqsTrace g).app ((properShriek h).obj M)) ≫
        (qcqsTrace h).app M := by
    simp [adj', Adjunction.ofNatIsoLeft_counit, Adjunction.comp_counit_app, qcqsTrace]
  refine ⟨(adj.rightAdjointUniq adj').app M, ?_, fun ψ hψ ↦ Iso.ext ?_⟩
  · rw [← hc]
    exact (Adjunction.rightAdjointUniq_hom_app_counit adj adj' M).symm
  · refine (adj'.homEquiv _ M).symm.injective ?_
    rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, hc]
    refine hψ.symm.trans ?_
    rw [← hc]
    exact (Adjunction.rightAdjointUniq_hom_app_counit adj adj' M).symm

section BaseChange

variable {W W' Y Y' : Scheme.{u}} [IsNoetherian W] [IsNoetherian W'] [IsNoetherian Y]
  [IsNoetherian Y'] {p' : Y' ⟶ Y} {h' : Y' ⟶ W'} {h : Y ⟶ W} {p : W' ⟶ W}

/-- The base change map along a flat morphism is an isomorphism ([Stacks, Tag 08IB]). -/
theorem isIso_baseChangeQCoh [Flat p] (sq : IsPullback p' h' h p)
    (L : quasiCoherentDerivedCategory Y) : IsIso (baseChangeQCoh sq L) := by
  have := isIso_quasiCoherentDerivedBaseChange_natTrans
    (isQuasicoherent_homology_derivedPushforward_of_qcqs p')
    (isQuasicoherent_homology_derivedPushforward_of_qcqs h)
    (isQuasicoherent_homology_derivedPushforward_of_qcqs h')
    (isQuasicoherent_homology_derivedPushforward_of_qcqs p) sq (torIndependent_of_flat_right h p)
  exact inferInstanceAs (IsIso (NatTrans.app _ L))

/-- **Lemma 9.8 (2)** (`lem:vanishing-trace`): the trace of a proper morphism `h` is compatible with
base change along a flat morphism `p`.

Source statement: "Let $p\colon W^\prime \to W$ be a flat morphism of Noetherian schemes.  Denote by
$p^\prime\colon Y \times_W W^\prime \to Y$ and $h^\prime\colon Y \times_W W^\prime \to W^\prime$ the
projections.  Write $\beta\colon \mathbf{L}p^\ast \circ \mathbf{R}h_\ast \to
\mathbf{R}(h^\prime)_\ast \circ \mathbf{L}(p^\prime)^\ast$ for the flat base change isomorphism.
Suppose that $p$ is an open immersion, or that $W$ and $W^\prime$ are affine.  Then there exists an
isomorphism
$\alpha\colon \mathbf{L}(p^\prime)^\ast h^!M \to (h^\prime)^!\mathbf{L}p^\ast M$ such that
$\mathbf{L}p^\ast\operatorname{Tr}_{h,M} = \operatorname{Tr}_{h^\prime,\mathbf{L}p^\ast M} \circ
\mathbf{R}(h^\prime)_\ast\alpha \circ \beta$."

The hypothesis that `p` is an open immersion or that `W` and `W'` are affine is not needed:
AxiomMath's `DCAG.Duality.isIso_twistedInverseImageBaseChangeMap_app_of_isProper_of_flat_right`
glues these two cases ([Stacks, Tags 0A9P and 0AA8 (3)]).  The formula for the traces is
`DCAG.Duality.map_trace_eq_baseChange_comp_trace_of_torIndependent` ([Stacks, Tag 0B6J]). -/
@[paper Lan26m "lem:vanishing-trace" "(2)"]
theorem exists_iso_pullbackQCoh_map_qcqsTrace [IsProper h] [Flat p] (sq : IsPullback p' h' h p)
    (M : quasiCoherentDerivedCategory W) (hM : DerivedCategoryB.IsBoundedBelow M.obj) :
    ∃ α : (pullbackQCoh p').obj ((properShriek h).obj M) ≅
        (properShriek h').obj ((pullbackQCoh p).obj M),
      (pullbackQCoh p).map ((qcqsTrace h).app M) =
        baseChangeQCoh sq ((properShriek h).obj M) ≫ (pushforwardQCoh h').map α.hom ≫
          (qcqsTrace h').app ((pullbackQCoh p).obj M) := by
  have hTor := torIndependent_of_flat_right h p
  have := isIso_twistedInverseImagePushforwardBaseChange_of_torIndependent sq hTor
  have := isIso_twistedInverseImageBaseChangeMap_app_of_isProper_of_flat_right sq M hM
  exact ⟨asIso ((twistedInverseImageBaseChangeMap p' h' h p
    (isQuasicoherent_homology_derivedPushforward_of_qcqs p')
    (isQuasicoherent_homology_derivedPushforward_of_qcqs h)
    (isQuasicoherent_homology_derivedPushforward_of_qcqs h')
    (isQuasicoherent_homology_derivedPushforward_of_qcqs p) sq).app M),
    map_trace_eq_baseChange_comp_trace_of_torIndependent sq hTor M⟩

end BaseChange

/-- The trace of an isomorphism is an isomorphism: $\mathbf{R}h_*$ is an equivalence
([Stacks, Tag 07RB]). -/
theorem isIso_qcqsTrace_app {X Y : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]
    [CompactSpace Y] [QuasiSeparatedSpace Y] (h : X ⟶ Y) [IsIso h]
    (M : quasiCoherentDerivedCategory Y) : IsIso ((qcqsTrace h).app M) := by
  have : (pushforwardQCoh h).IsEquivalence :=
    (quasiCoherentDerivedPushforwardEquivalenceOfIsIso h
      (isQuasicoherent_homology_derivedPushforward_of_qcqs h)
      (isQuasicoherent_homology_derivedPushforward_of_qcqs (inv h))
      (isQuasicoherent_homology_derivedPushforward_of_qcqs (𝟙 X))
      (isQuasicoherent_homology_derivedPushforward_of_qcqs (𝟙 Y))).isEquivalence_functor
  exact inferInstanceAs (IsIso ((twistedInverseImageAdjunction h
    (isQuasicoherent_homology_derivedPushforward_of_qcqs h)).counit.app M))

/-- **Lemma 9.8 (3)** (`lem:vanishing-trace`): over an open subset over which `h` is an isomorphism,
the trace is an isomorphism.

Source statement: "Suppose that $h$ is an isomorphism over an open subscheme $W_1 \subseteq W$.
Then $\operatorname{Tr}_{h,M}|_{W_1}$ is an isomorphism."

The restriction to $W_1$ is the pullback along the open immersion. -/
@[paper Lan26m "lem:vanishing-trace" "(3)"]
theorem isIso_pullbackQCoh_map_qcqsTrace {W Y : Scheme.{u}} [IsNoetherian W] [IsNoetherian Y]
    (h : Y ⟶ W) [IsProper h] (W₁ : W.Opens) [IsIso (h ∣_ W₁)]
    (M : quasiCoherentDerivedCategory W) (hM : DerivedCategoryB.IsBoundedBelow M.obj) :
    IsIso ((pullbackQCoh W₁.ι).map ((qcqsTrace h).app M)) := by
  have : IsNoetherian W₁.toScheme := isNoetherian_of_isOpenImmersion W₁.ι
  have : IsNoetherian (h ⁻¹ᵁ W₁).toScheme := isNoetherian_of_isOpenImmersion (h ⁻¹ᵁ W₁).ι
  have sq := (isPullback_morphismRestrict h W₁).flip
  obtain ⟨α, hα⟩ := exists_iso_pullbackQCoh_map_qcqsTrace sq M hM
  have := isIso_baseChangeQCoh sq ((properShriek h).obj M)
  have := isIso_qcqsTrace_app (h ∣_ W₁) ((pullbackQCoh W₁.ι).obj M)
  rw [hα]
  infer_instance

end DCAG.Duality
