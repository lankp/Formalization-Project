/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Etale/OverField.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Preliminaries.Tags.EgaSgaAttribute
import SchemeTheory.MorphismsOfSchemes.Unramified.Fibers

/-!
# Étale schemes over a field

## Main results

* `AlgebraicGeometry.etale_iff_iso_coproduct_spectra_finite_separable`: a scheme over a field is
  étale if and only if it is a disjoint union of spectra of finite separable field extensions.
* `AlgebraicGeometry.isFinite_of_isAffine_of_etale_over_field`: an affine étale scheme over a field
  is finite.

## References

* [Stacks Project, Tag 02GL](https://stacks.math.columbia.edu/tag/02GL)
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry

/-- A morphism to the spectrum of a field `k` is étale if and only if its source is a disjoint union
of spectra of finite separable field extensions of `k`. -/
@[stacks 03PC "over a field", stacks 03II "étale over a field",
  ega "IV 17.6.2" "base = Spec k", sga "4½ Arcata 2.1.2" "a)"]
theorem etale_iff_iso_coproduct_spectra_finite_separable
    (k : Type u) [Field k] {U : Scheme.{u}} (f : U ⟶ Spec (.of k)) :
    Etale f ↔
      ∃ (I : Type u) (K : I → Type u) (_ : ∀ i, Field (K i))
        (_ : ∀ i, Algebra k (K i)) (_ : ∀ i, Module.Finite k (K i))
        (_ : ∀ i, Algebra.IsSeparable k (K i))
        (e : U ≅ ∐ fun i ↦ Spec (.of (K i))),
        e.hom ≫ Sigma.desc (fun i ↦ Spec.map (CommRingCat.ofHom (algebraMap k (K i)))) = f := by
  constructor
  · intro hf
    exact (unramified_iff_iso_coproduct_spectra_finite_separable k f).mp
      ((unramified_iff_locallyOfFiniteType_and_formallyUnramified f).mpr
        ⟨inferInstance, inferInstance⟩)
  · rintro ⟨I, K, hK, hAlg, hFin, hSep, e, he⟩
    let (i : I) : Field (K i) := hK i
    let (i : I) : Algebra k (K i) := hAlg i
    let (i : I) : Module.Finite k (K i) := hFin i
    let (i : I) : Algebra.IsSeparable k (K i) := hSep i
    let : IsZariskiLocalAtSource (@Etale : MorphismProperty Scheme.{u}) :=
      HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Etale)
    let : Etale (Sigma.desc fun i ↦ Spec.map (CommRingCat.ofHom (algebraMap k (K i)))) :=
      IsZariskiLocalAtSource.sigmaDesc (fun i ↦ by
        rw [HasRingHomProperty.Spec_iff (P := @Etale)]
        change (algebraMap k (K i)).Etale
        rw [RingHom.etale_algebraMap]
        exact ⟨Algebra.FormallyEtale.of_isSeparable k (K i),
          Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩)
    rw [← he]
    infer_instance

add_to_stacks 02GL "part (1)"
  AlgebraicGeometry.etale_iff_iso_coproduct_spectra_finite_separable

section Affine

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- The ring of functions on a scheme over `Spec k` is a `k`-algebra. -/
noncomputable abbrev globalSectionsAlgebra : Algebra k Γ(X, ⊤) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom.toAlgebra

/-- The ring of functions on an affine étale scheme over a field is an étale algebra. -/
theorem algebra_etale_globalSections [IsAffine X] [Etale f] :
    letI := globalSectionsAlgebra k f
    Algebra.Etale k Γ(X, ⊤) := by
  let := globalSectionsAlgebra k f
  have happ : RingHom.Etale f.appTop.hom :=
    (HasRingHomProperty.iff_of_isAffine (P := @Etale)).mp inferInstance
  have hφ : RingHom.Etale ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom :=
    (RingHom.Etale.respectsIso.cancel_left_isIso (Scheme.ΓSpecIso (.of k)).inv f.appTop).2 happ
  rw [← RingHom.etale_algebraMap]
  exact hφ

/-- An affine étale scheme over a field is finite. -/
theorem isFinite_of_isAffine_of_etale_over_field [IsAffine X] [Etale f] : IsFinite f := by
  let := globalSectionsAlgebra k f
  let : Algebra.Etale k Γ(X, ⊤) := algebra_etale_globalSections k f
  have hmod : Module.Finite k Γ(X, ⊤) := Algebra.FormallyUnramified.finite_of_free k Γ(X, ⊤)
  have hspec : IsFinite (Spec.map ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop)) :=
    (IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.2 hmod)
  have hf : X.isoSpec.hom ≫ Spec.map ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop) = f := by
    calc
      X.isoSpec.hom ≫ Spec.map ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop) =
          X.isoSpec.hom ≫ Spec.map f.appTop ≫ Spec.map (Scheme.ΓSpecIso (.of k)).inv := by
        rw [Spec.map_comp]
      _ = (f ≫ (Spec (.of k)).isoSpec.hom) ≫ Spec.map (Scheme.ΓSpecIso (.of k)).inv := by
        rw [← Category.assoc, Scheme.isoSpec_hom_naturality f]
      _ = f := by
        change (f ≫ (Spec (.of k)).toSpecΓ) ≫ Spec.map (Scheme.ΓSpecIso (.of k)).inv = f
        rw [Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  have : IsFinite (X.isoSpec.hom ≫ Spec.map ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop)) :=
    inferInstance
  rwa [hf] at this

end Affine

end AlgebraicGeometry
