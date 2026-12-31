/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Smooth/FormallySmoothScheme.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MoreOnMorphisms.Thickenings
public import SchemeTheory.MorphismsOfSchemes.FormallySmooth.Defs
public import SchemeTheory.MorphismsOfSchemes.Smooth.FormallySmoothCriterion
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Formally smooth morphisms of schemes

A morphism of schemes `f : X ⟶ S` is *formally smooth* when every morphism to `X` from the
closed subscheme of an affine first-order thickening extends, over `S`, to the whole
thickening. This file identifies that lifting property,
`AlgebraicGeometry.FormallySmooth`, with the ring-theoretic presentation
`DCAG.Smooth.FormallySmooth` already available, which lets the consequences proved there be
restated in the geometric vocabulary.

## Main results

* `DCAG.Smooth.isFirstOrderThickening_specMap`: a surjection of rings with square-zero
  kernel induces a first-order thickening of affine schemes.
* `DCAG.Smooth.formallySmoothScheme_iff`: the two presentations of formal smoothness agree,
  `AlgebraicGeometry.FormallySmooth f ↔ FormallySmooth f`. Both directions are proved.

## Implementation notes

The two presentations of formal smoothness quantify over the same data in different shapes.
`AlgebraicGeometry.FormallySmooth` takes a closed immersion `i : T ⟶ T'` of affine schemes
with square-zero kernel ideal sheaf, while `DCAG.Smooth.FormallySmooth` takes a surjection of
rings `φ : R ⟶ A` with square-zero kernel and uses `Spec.map φ`. Translating between them needs
two dictionaries:

* the closed-immersion dictionary, which is
  `AlgebraicGeometry.IsClosedImmersion.spec_of_surjective` one way and
  `AlgebraicGeometry.IsClosedImmersion.isAffine_surjective_of_isAffine` the other; and
* the ideal dictionary `DCAG.Smooth.ker_pow_eq_bot_iff_of_isAffine`, which identifies a power
  of `AlgebraicGeometry.Scheme.Hom.ker` with the corresponding power of `RingHom.ker` on global
  sections. Over an affine target, ideal sheaves are determined by their ideal of global
  sections — `AlgebraicGeometry.Scheme.IdealSheafData.ext_of_isAffine` — and the ideal of
  global sections of the kernel ideal sheaf of a quasi-compact morphism is the kernel of the
  map on global sections, by `AlgebraicGeometry.Scheme.Hom.ker_apply`.

Going from a ring surjection to a thickening also needs the kernel of
`(Spec.map φ).appTop`, which is the kernel of `φ` pulled back along the unit isomorphism
`AlgebraicGeometry.Scheme.ΓSpecIso`; this is `DCAG.Smooth.ker_specMap_appTop`. Transporting
the vanishing of a power through that pullback uses only the inequality `Ideal.le_comap_pow`,
which holds for any ring map: a power of a pullback is contained in the pullback of the power,
which here is the pullback of `⊥` along an injective map and so is `⊥`. The reverse inequality,
which would need surjectivity, is not required.

The direction `FormallySmooth f → AlgebraicGeometry.FormallySmooth f` replaces an affine thickening
`i : T ⟶ T'` by `Spec.map i.appTop` using the canonical isomorphisms
`AlgebraicGeometry.Scheme.isoSpec` and their naturality, rather than
`DCAG.Smooth.FormallySmooth.of_iso`, because the source and target of the thickening are
transported simultaneously with the lift.

## References

* [Stacks Project, Tag 02H0](https://stacks.math.columbia.edu/tag/02H0)
* [Stacks Project, Tag 02H6](https://stacks.math.columbia.edu/tag/02H6)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace DCAG.Smooth

/-- Over an affine target, a power of the kernel ideal sheaf of a quasi-compact morphism
vanishes exactly when the corresponding power of the kernel of the map on global sections
vanishes. Ideal sheaves on an affine scheme are determined by their ideal of global sections,
and that ideal of the kernel ideal sheaf is the kernel on global sections. -/
theorem ker_pow_eq_bot_iff_of_isAffine {T T' : Scheme.{u}} [IsAffine T'] (i : T ⟶ T')
    [QuasiCompact i] (n : ℕ) : i.ker ^ n = ⊥ ↔ RingHom.ker i.appTop.hom ^ n = ⊥ := by
  have key : (i.ker ^ n).ideal ⟨⊤, isAffineOpen_top T'⟩ = RingHom.ker i.appTop.hom ^ n :=
    congrArg (· ^ n) (Scheme.Hom.ker_apply i ⟨⊤, isAffineOpen_top T'⟩)
  exact ⟨fun h => by rw [← key, h]; simp, fun h => Scheme.IdealSheafData.ext_of_isAffine
    (by rw [key, h]; simp)⟩

/-- The kernel of the map on global sections induced by `Spec.map φ` is the kernel of `φ`
pulled back along the unit isomorphism `AlgebraicGeometry.Scheme.ΓSpecIso`. -/
theorem ker_specMap_appTop {R A : CommRingCat.{u}} (φ : R ⟶ A) :
    RingHom.ker (Spec.map φ).appTop.hom =
      (RingHom.ker φ.hom).comap (Scheme.ΓSpecIso R).hom.hom := by
  rw [RingHom.comap_ker, ← CommRingCat.hom_comp, ← Scheme.ΓSpecIso_naturality,
    CommRingCat.hom_comp]
  exact (RingHom.ker_equiv_comp _ (Scheme.ΓSpecIso A).commRingCatIsoToRingEquiv).symm

/-- If a power of the kernel of `φ` vanishes, so does the same power of the kernel of the map
on global sections induced by `Spec.map φ`. -/
theorem ker_specMap_appTop_pow_eq_bot {R A : CommRingCat.{u}} (φ : R ⟶ A) {n : ℕ}
    (h : RingHom.ker φ.hom ^ n = ⊥) : RingHom.ker (Spec.map φ).appTop.hom ^ n = ⊥ :=
  le_bot_iff.mp (ker_specMap_appTop φ ▸ (Ideal.le_comap_pow _ n).trans
    (h ▸ (Ideal.comap_bot_of_injective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).hom).1).le))

/-- A surjection of rings with square-zero kernel presents a first-order thickening of affine
schemes. -/
theorem isFirstOrderThickening_specMap {R A : CommRingCat.{u}} (φ : R ⟶ A)
    (hφ : Function.Surjective φ.hom) (hφ2 : RingHom.ker φ.hom ^ 2 = ⊥) :
    Thickenings.IsFirstOrderThickening (Spec.map φ) :=
  ⟨IsClosedImmersion.spec_of_surjective φ hφ,
    (ker_pow_eq_bot_iff_of_isAffine (Spec.map φ) 2).mpr (ker_specMap_appTop_pow_eq_bot φ hφ2)⟩

/-- The geometric lifting property implies the ring-theoretic one: a surjection of rings with
square-zero kernel is an affine first-order thickening. -/
theorem formallySmooth_of_formallySmoothScheme {X S : Scheme.{u}} {f : X ⟶ S}
    (hf : AlgebraicGeometry.FormallySmooth f) : FormallySmooth f := by
  intro R A φ hφ hφ2 g h hcomm
  obtain ⟨g', hg1, hg2⟩ := hf (T := Spec A) (T' := Spec R) inferInstance inferInstance
    (Spec.map φ) (isFirstOrderThickening_specMap φ hφ hφ2) g h hcomm
  exact ⟨g', hg2, hg1⟩

/-- The ring-theoretic lifting property implies the geometric one: an affine first-order
thickening `i : T ⟶ T'` is isomorphic, as an arrow, to `Spec.map i.appTop`, which is the
spectrum of a surjection with square-zero kernel. -/
theorem formallySmoothScheme_of_formallySmooth {X S : Scheme.{u}} {f : X ⟶ S}
    (hf : FormallySmooth f) : AlgebraicGeometry.FormallySmooth f := by
  rintro T T' hT hT' i ⟨hci, hker⟩ g h hcomm
  obtain ⟨g₀, hg1, hg2⟩ := hf Γ(T', ⊤) Γ(T, ⊤) i.appTop
    (IsClosedImmersion.isAffine_surjective_of_isAffine i).2
    ((ker_pow_eq_bot_iff_of_isAffine i 2).mp hker) (T.isoSpec.inv ≫ g) (T'.isoSpec.inv ≫ h)
    (by rw [Category.assoc, hcomm, ← Category.assoc, ← Category.assoc,
      Scheme.isoSpec_inv_naturality])
  refine ⟨T'.isoSpec.hom ≫ g₀, ?_, ?_⟩
  · rw [Category.assoc, hg2, Iso.hom_inv_id_assoc]
  · rw [← Category.assoc, ← Scheme.isoSpec_hom_naturality, Category.assoc, hg1,
      Iso.hom_inv_id_assoc]

/-- **The two presentations of formal smoothness agree.** The geometric lifting property
against affine first-order thickenings is the same condition as the ring-theoretic lifting
property against spectra of ring surjections with square-zero kernel. -/
theorem formallySmoothScheme_iff {X S : Scheme.{u}} (f : X ⟶ S) :
    AlgebraicGeometry.FormallySmooth f ↔ FormallySmooth f :=
  ⟨formallySmooth_of_formallySmoothScheme, formallySmoothScheme_of_formallySmooth⟩

end DCAG.Smooth

end
