/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Unramified/Examples/OverField.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.RingTheory.Etale.Finite
public import SchemeTheory.EtaleCohomology.Morphisms.Etale.OverField
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Unramified
public import SchemeTheory.MorphismsOfSchemes.Etale.Defs
public import SchemeTheory.MorphismsOfSchemes.Unramified.Fibers
public import SchemeTheory.Schemes.Immersion.Monomorphism

/-!
# Unramified schemes over a field

A scheme unramified over a field is a disjoint union of spectra of finite separable extensions of
that field. If in addition the structure morphism is quasi-compact, the index set of that disjoint
union is finite, so the scheme is affine, and its coordinate ring is a finite product of finite
separable field extensions. A connected such scheme is the spectrum of a single finite separable
extension.

## Main results

* `AlgebraicGeometry.unramified_iff_stalkwiseUnramified`: for a morphism locally of finite type to a
  locally Noetherian scheme, the stalkwise notion of unramifiedness agrees with the affine-local
  one.
* `AlgebraicGeometry.stalkwiseUnramified_iff_iso_coproduct_spectra_finite_separable`: a morphism to
  the spectrum of a field is locally of finite type and stalkwise unramified exactly when its source
  decomposes, over that spectrum, as a coproduct of spectra of finite separable field extensions.
* `AlgebraicGeometry.isAffine_of_unramified_quasiCompact`: a quasi-compact unramified scheme over a
  field is affine.
* `AlgebraicGeometry.etale_iff_unramified_over_field`: over a field, a morphism is étale exactly
  when it is locally of finite type and unramified.

## References

* [Stacks Project, Tag 024X](https://stacks.math.columbia.edu/tag/024X)
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry

/-- For a morphism locally of finite type to a locally Noetherian scheme, the stalkwise notion of
unramifiedness agrees with the affine-local one. -/
theorem unramified_iff_stalkwiseUnramified {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsLocallyNoetherian Y] [LocallyOfFiniteType f] :
    StalkwiseUnramified f ↔ Unramified f :=
  ⟨fun h ↦ ⟨fun x ↦ (unramifiedAt_iff_morphisms_unramifiedAt f x).mp (h.unramifiedAt x)⟩,
    fun h ↦ ⟨fun x ↦ (unramifiedAt_iff_morphisms_unramifiedAt f x).mpr (h.unramifiedAt x)⟩⟩

/-- A compact scheme isomorphic to a coproduct of nonempty schemes has a finite index set. -/
private theorem finite_of_compactSpace_of_iso_coproduct {I : Type u} {X : Scheme.{u}}
    (Y : I → Scheme.{u}) [∀ i, Nonempty (Y i)] [CompactSpace X] (e : X ≅ ∐ Y) : Finite I := by
  let : TopologicalSpace I := ⊥
  let : DiscreteTopology I := ⟨rfl⟩
  let g : X → I := fun x ↦ ((sigmaMk Y).symm (e.hom x)).1
  have hg : Continuous g := by
    refine (continuous_sigma fun _ ↦ continuous_const).comp
      ((sigmaMk Y).symm.continuous.comp ?_)
    fun_prop
  have hsurj : Function.Surjective g := fun i ↦ by
    obtain ⟨x⟩ := (inferInstance : Nonempty ↥(Y i))
    exact ⟨e.inv (sigmaMk Y ⟨i, x⟩), by simp [g, -sigmaMk_mk]⟩
  have hfinite : (Set.range g).Finite := by
    simpa only [Set.image_univ] using (isCompact_univ.image hg).finite_of_discrete
  exact Set.finite_univ_iff.mp (hsurj.range_eq ▸ hfinite)

/-- A morphism to the spectrum of a field that is locally of finite type and stalkwise unramified
decomposes, over that spectrum, as a coproduct of spectra of finite separable field extensions. -/
private theorem exists_iso_coproduct_spectra_finite_separable_of_stalkwiseUnramified
    (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [StalkwiseUnramified f] :
    ∃ (I : Type u) (K : I → Type u) (_ : ∀ i, Field (K i))
      (_ : ∀ i, Algebra k (K i)) (_ : ∀ i, Module.Finite k (K i))
      (_ : ∀ i, Algebra.IsSeparable k (K i))
      (e : X ≅ ∐ fun i ↦ Spec (.of (K i))),
      e.hom ≫ Sigma.desc (fun i ↦ Spec.map (CommRingCat.ofHom (algebraMap k (K i)))) = f :=
  (unramified_iff_iso_coproduct_spectra_finite_separable k f).mp
    ((unramified_iff_stalkwiseUnramified f).mp inferInstance)

/-- A morphism to the spectrum of a field is locally of finite type and stalkwise unramified exactly
when its source decomposes, over that spectrum, as a coproduct of spectra of finite separable field
extensions. -/
theorem stalkwiseUnramified_iff_iso_coproduct_spectra_finite_separable
    (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) :
    (∃ h : LocallyOfFiniteType f, letI := h; StalkwiseUnramified f) ↔
      ∃ (I : Type u) (K : I → Type u) (_ : ∀ i, Field (K i))
        (_ : ∀ i, Algebra k (K i)) (_ : ∀ i, Module.Finite k (K i))
        (_ : ∀ i, Algebra.IsSeparable k (K i))
        (e : X ≅ ∐ fun i ↦ Spec (.of (K i))),
        e.hom ≫ Sigma.desc (fun i ↦ Spec.map (CommRingCat.ofHom (algebraMap k (K i)))) = f := by
  constructor
  · rintro ⟨hft, hU⟩
    exact exists_iso_coproduct_spectra_finite_separable_of_stalkwiseUnramified k f
  · intro h
    have hU : Unramified f := (unramified_iff_iso_coproduct_spectra_finite_separable k f).mpr h
    have hft := ((unramified_iff_locallyOfFiniteType_and_formallyUnramified f).mp hU).1
    exact ⟨hft, (unramified_iff_stalkwiseUnramified f).mpr hU⟩

/-- A quasi-compact scheme unramified over a field is a coproduct of spectra of finite separable
field extensions indexed by a finite set. -/
private theorem exists_finite_iso_coproduct_spectra_finite_separable
    (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [StalkwiseUnramified f] [QuasiCompact f] :
    ∃ (I : Type u) (_ : Finite I) (K : I → Type u) (_ : ∀ i, Field (K i))
      (_ : ∀ i, Algebra k (K i)) (_ : ∀ i, Module.Finite k (K i))
      (_ : ∀ i, Algebra.IsSeparable k (K i))
      (e : X ≅ ∐ fun i ↦ Spec (.of (K i))),
      e.hom ≫ Sigma.desc (fun i ↦ Spec.map (CommRingCat.ofHom (algebraMap k (K i)))) = f := by
  obtain ⟨I, K, hK, hA, hF, hS, e, he⟩ :=
    exists_iso_coproduct_spectra_finite_separable_of_stalkwiseUnramified k f
  let (i : I) : Field (K i) := hK i
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  exact ⟨I, finite_of_compactSpace_of_iso_coproduct _ e, K, hK, hA, hF, hS, e, he⟩

/-- A quasi-compact unramified scheme over a field is affine. -/
@[stacks 024X "affineness", ega "IV 17.15.11" "affineness in c)"]
theorem isAffine_of_unramified_quasiCompact
    (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [StalkwiseUnramified f] [QuasiCompact f] : IsAffine X := by
  obtain ⟨I, hI, K, hK, hA, hF, hS, e, he⟩ :=
    exists_finite_iso_coproduct_spectra_finite_separable k f
  exact IsAffine.of_isIso e.hom

/-- Over a field, a morphism is étale exactly when it is locally of finite type and unramified. -/
@[stacks 024X "étale iff unramified", ega "IV 17.15.11" "a) <=> b)"]
theorem etale_iff_unramified_over_field
    (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) :
    Etale f ↔ ∃ h : LocallyOfFiniteType f, letI := h; StalkwiseUnramified f :=
  (etale_iff_iso_coproduct_spectra_finite_separable k f).trans
    (stalkwiseUnramified_iff_iso_coproduct_spectra_finite_separable k f).symm

end AlgebraicGeometry
