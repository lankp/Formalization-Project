/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.CanonicalDivisor.Defs
public import Preliminaries.Tags.Attribute
public import SchemeTheory.MorphismsOfSchemes.Birational.StrictTransform.Basic
import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.RationalSection.Basic
import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.RationalSection.Transport
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ClosedImmersionUpperShriekDualizing
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.StalkMaps.Pushforward

/-!
# Canonical divisors defined by the same rational section: basic properties

## Main results

* `AlgebraicGeometry.canonicalDivisor_strictTransform`: $K_Y$ has at a strict transform the
  coefficient of $K_W$.
* `AlgebraicGeometry.canonicalDivisor_eq_of_adjunction`: the choice of the right adjoint.
* `AlgebraicGeometry.canonicalDivisor_id`: the identity.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definition 9.9 (1).
-/

public section

open CategoryTheory Order
open DCAG.Duality DCAG.ModuleSkyscraper
open AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace AlgebraicGeometry

variable {W Y : Scheme.{u}} [IsNoetherian W] [IsNoetherian Y] {G : quasiCoherentDerivedCategory Y}
  {ω : quasiCoherentDerivedCategory W}
  [IsNormal W] [IsNormal Y]

/-- If `s'` corresponds to `s` under a morphism $t \colon \mathbf{R}h_*G \to \omega$ which is an
isomorphism on the stalks over $U_h$, then the canonical divisor of `s'` has at a point `y` above
$U_h$ the coefficient of the canonical divisor of `s` at `h y`. -/
theorem divisor_apply_of_isTraceLift (h : Y ⟶ W) (hh : IsBirational h)
    (t : (pushforwardQCoh h).obj G ⟶ ω)
    (ht : ∀ w ∈ h.isoOpen, ∀ m, IsIso ((modulesStalkFunctor W w).map
      ((DerivedCategory.homologyFunctor W.Modules m).map t.hom)))
    (hω : IsDualizingComplex ω.obj) (hG : IsDualizingComplex G.obj)
    (s : RationalSection ω.obj) (s' : RationalSection G.obj)
    (hs : ∀ ζ : genericPoints Y, ∃ e : s'.degree ζ = s.degree ⟨h ζ.1, hh.bijOn.mapsTo ζ.2⟩,
      IsTraceLift h t ζ.1 _ (e ▸ s'.val ζ) (s.val ⟨h ζ.1, hh.bijOn.mapsTo ζ.2⟩))
    {y : Y} (hy : h y ∈ h.isoOpen) : s'.divisor hG y = s.divisor hω (h y) := by
  let ζ := Y.componentGenericPoint y
  have hζ : ζ.1 ⤳ y := Y.componentGenericPoint_specializes y
  have hU : h ζ.1 ∈ h.isoOpen := (hζ.map h.continuous).mem_open h.isoOpen.isOpen hy
  have := isIso_stalkMap_of_isIso_restrict h h.isoOpen hy
  obtain ⟨e, he⟩ := hs ζ
  obtain ⟨a, ha⟩ := exists_isTraceLift_iff h t hy (s.degree ⟨h ζ.1, hh.bijOn.mapsTo ζ.2⟩)
    (ht _ hy _)
  obtain ⟨b, hb⟩ := exists_isTraceLift_iff h t hU
    (s.degree ⟨h ζ.1, hh.bijOn.mapsTo ζ.2⟩) (ht _ hU _)
  refine RationalSection.divisor_apply_eq_divisor_apply h hω hG s s' hh.isMaximallyDominating hζ e
    a.hom b.hom a.toLinearEquiv.surjective (fun g ↦ ?_) ((hb _ _).1 he).symm
  obtain ⟨u, hu, hu'⟩ := (ha _ g).2 rfl
  refine ((hb _ _).1 ⟨specializationMap _ (hζ.map h.continuous) u, ?_, ?_⟩).symm
  · rw [← specializationMap_pushforwardStalkMap, hu]
  · rw [← specializationMap_map, hu']

/-- At a point `y` above $U_h$ the coefficient of $K_Y$ is the coefficient of $K_W$ at `h y`. -/
theorem canonicalDivisor_apply (h : Y ⟶ W) [IsProper h] (hh : IsBirational h)
    (hω : IsDualizingComplex ω.obj) (s : RationalSection ω.obj) {y : Y} (hy : h y ∈ h.isoOpen) :
    canonicalDivisor h hh hω s y = s.divisor hω (h y) :=
  divisor_apply_of_isTraceLift h hh _
    (fun _ hw m ↦ isIso_stalk_qcqsTrace h ω (isBoundedBelow_of_isDualizingComplex _ hω) hw m)
    hω _ s _ (existsUnique_rationalSection_properShriek h hh hω s).choose_spec.1 hy

/-- **Definition 9.9 (1)** (`def:pairs`), the coefficients at the strict transforms.

Source statement: "Since $\tau_\xi$ maps generators to generators, $K_Y$ has the same coefficient at
$h^{-1}_\ast P$ as $K_W$ at $P$." -/
@[paper Lan26m "def:pairs" "(1, strict transforms)"]
theorem canonicalDivisor_strictTransform (h : Y ⟶ W) [IsProper h] (hh : IsBirational h)
    (hω : IsDualizingComplex ω.obj) (s : RationalSection ω.obj) {w : W} (hw : coheight w = 1) :
    canonicalDivisor h hh hω s (strictTransform h hh hw) = s.divisor hω w := by
  rw [canonicalDivisor_apply h hh hω s (apply_strictTransform_mem_isoOpen h hh hw),
    apply_strictTransform]

/-- **Definition 9.9 (1)** (`def:pairs`), the identity.

Source statement: "In particular, if $h$ is the identity, then $K_Y = K_W$." -/
@[paper Lan26m "def:pairs" "(1, the identity)"]
theorem canonicalDivisor_id (hω : IsDualizingComplex ω.obj) (s : RationalSection ω.obj)
    (h1 : IsBirational (𝟙 W)) : canonicalDivisor (𝟙 W) h1 hω s = s.divisor hω := by
  ext y
  exact canonicalDivisor_apply (𝟙 W) h1 hω s
    ((𝟙 W : W ⟶ W).mem_isoOpen_iff.2 ⟨⊤, trivial, inferInstance⟩)

/-- Let `G` be isomorphic to $h^!\omega$, let `t` correspond to the trace of `h` under the
isomorphism `e`, and let `s'` correspond to `s` under `t`.  Then the canonical divisor of `s'` is
$K_Y$. -/
theorem canonicalDivisor_eq_of_iso (h : Y ⟶ W) [IsProper h] (hh : IsBirational h)
    (hω : IsDualizingComplex ω.obj) (s : RationalSection ω.obj)
    (t : (pushforwardQCoh h).obj G ⟶ ω) (e : G ≅ (properShriek h).obj ω)
    (he : t = (pushforwardQCoh h).map e.hom ≫ (qcqsTrace h).app ω)
    (hG : IsDualizingComplex G.obj) (s' : RationalSection G.obj)
    (hs' : ∀ ζ : genericPoints Y, ∃ e : s'.degree ζ = s.degree ⟨h ζ.1, hh.bijOn.mapsTo ζ.2⟩,
      IsTraceLift h t ζ.1 _ (e ▸ s'.val ζ) (s.val ⟨h ζ.1, hh.bijOn.mapsTo ζ.2⟩)) :
    s'.divisor hG = canonicalDivisor h hh hω s := by
  let e' : G.obj ≅ ((properShriek h).obj ω).obj := (ObjectProperty.ι _).mapIso e
  have h1 : s'.map e' = s.properShriek h hh hω := by
    refine (existsUnique_rationalSection_properShriek h hh hω s).unique (fun ζ ↦ ?_)
      (existsUnique_rationalSection_properShriek h hh hω s).choose_spec.1
    obtain ⟨d, u, hu, hu'⟩ := hs' ζ
    refine ⟨d, (modulesStalkFunctor W (h ζ.1)).map
      ((DerivedCategory.homologyFunctor W.Modules _).map ((pushforwardQCoh h).map e.hom).hom) u,
        ?_, ?_⟩
    · refine (ConcreteCategory.congr_hom
        (pushforwardStalkMap_naturality h e.hom ζ.1 _) u).trans ?_
      refine (congrArg _ hu).trans ?_
      have key (m : ℤ) (d : s'.degree ζ = m) :
          (modulesStalkFunctor Y ζ.1).map ((DerivedCategory.homologyFunctor Y.Modules m).map
            e.hom.hom) (d ▸ s'.val ζ) = d ▸ (s'.map e').val ζ := by
        subst d; rfl
      exact key _ d
    · subst he
      rw [← hu', ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp, Functor.map_comp]
      exact (ConcreteCategory.comp_apply _ _ _).symm
  rw [canonicalDivisor, ← h1, s'.divisor_map hG]

omit [IsNormal W] [IsNormal Y] in
/-- The value of any right adjoint of $\mathbf{R}h_*$ at a dualizing complex is a dualizing complex:
it is isomorphic to $h^!\omega$. -/
theorem isDualizingComplex_rightAdjoint_obj (h : Y ⟶ W) [IsProper h]
    {R : quasiCoherentDerivedCategory W ⥤ quasiCoherentDerivedCategory Y}
    (adj : pushforwardQCoh h ⊣ R) (hω : IsDualizingComplex ω.obj) :
    IsDualizingComplex (R.obj ω).obj :=
  isDualizingComplex_of_iso ((ObjectProperty.ι _).mapIso
    (((twistedInverseImageAdjunction h
      (isQuasicoherent_homology_derivedPushforward_of_qcqs h)).rightAdjointUniq adj).app ω))
    (isDualizingComplex_properShriek h ω hω)

/-- **Definition 9.9 (1)** (`def:pairs`), the choice of the right adjoint.

Source statement: "Two right adjoints of $\mathbf{R}h_\ast$ differ by a unique isomorphism
compatible with the counits.  It transports one choice of $(h^!\omega^\bullet_W, s_Y)$ to the other.
Thus, $K_Y$ does not depend on the choice of the right adjoint."

Here `R` is any right adjoint of $\mathbf{R}h_*$ on the derived categories with quasi-coherent
cohomology, and `s'` is the rational section of $R(\omega)$ which corresponds to `s` under the
counit at $\omega$, as $s_Y$ does under the trace.  The isomorphism is Mathlib's
`CategoryTheory.Adjunction.rightAdjointUniq`. -/
@[paper Lan26m "def:pairs" "(1, the choice of the right adjoint)"]
theorem canonicalDivisor_eq_of_adjunction (h : Y ⟶ W) [IsProper h] (hh : IsBirational h)
    (hω : IsDualizingComplex ω.obj) (s : RationalSection ω.obj)
    {R : quasiCoherentDerivedCategory W ⥤ quasiCoherentDerivedCategory Y}
    (adj : pushforwardQCoh h ⊣ R) (s' : RationalSection (R.obj ω).obj)
    (hs' : ∀ ζ : genericPoints Y, ∃ e : s'.degree ζ = s.degree ⟨h ζ.1, hh.bijOn.mapsTo ζ.2⟩,
      IsTraceLift h (adj.counit.app ω) ζ.1 _ (e ▸ s'.val ζ)
        (s.val ⟨h ζ.1, hh.bijOn.mapsTo ζ.2⟩)) :
    s'.divisor (isDualizingComplex_rightAdjoint_obj h adj hω) = canonicalDivisor h hh hω s := by
  let adj' := twistedInverseImageAdjunction h
    (isQuasicoherent_homology_derivedPushforward_of_qcqs h)
  exact canonicalDivisor_eq_of_iso h hh hω s _ ((adj.rightAdjointUniq adj').app ω)
    (Adjunction.rightAdjointUniq_hom_app_counit adj adj' ω).symm _ s' hs'

end AlgebraicGeometry
