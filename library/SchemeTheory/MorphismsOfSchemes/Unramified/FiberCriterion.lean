/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Unramified/FiberCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.RingTheory.Etale.Finite
public import SchemeTheory.Descent.EtaleLocal.Fiber
public import SchemeTheory.EtaleCohomology.Morphisms.Etale.OverField
public import SchemeTheory.MorphismsOfSchemes.Etale.Defs
public import SchemeTheory.MorphismsOfSchemes.Etale.FiberMaximalIdeal
public import SchemeTheory.MorphismsOfSchemes.Unramified.Fibers
public import SchemeTheory.MorphismsOfSchemes.Unramified.Properties
public import SchemeTheory.Schemes.Immersion.Monomorphism
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Unramified morphisms in terms of their fibres

## Main results

* `AlgebraicGeometry.unramified_of_fibres`: a morphism locally of finite type whose fibres are
  disjoint unions of spectra of finite separable field extensions is unramified.
* `AlgebraicGeometry.formallyUnramified_of_fibres`: it is formally unramified.

## References

* [Stacks Project, Tag 02G8](https://stacks.math.columbia.edu/tag/02G8)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- A morphism locally of finite type whose fibres are disjoint unions of spectra of finite
separable extensions of the residue fields is formally unramified. -/
@[ega "IV 17.4.2" "Implication d′ ⇒ a", sga "3 XI 1.3" "(i) e) ⇒ a)"]
public theorem formallyUnramified_of_fibres {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f]
    (h : ∀ s : S,
      ∃ (I : Type u) (K : I → Type u) (_ : ∀ i, Field (K i))
        (_ : ∀ i, Algebra (S.residueField s) (K i))
        (_ : ∀ i, Module.Finite (S.residueField s) (K i))
        (_ : ∀ i, Algebra.IsSeparable (S.residueField s) (K i))
        (e : f.fiber s ≅ ∐ fun i ↦ Spec (.of (K i))),
        e.hom ≫ Sigma.desc (fun i ↦
          Spec.map (CommRingCat.ofHom (algebraMap (S.residueField s) (K i)))) =
            f.fiberToSpecResidueField s) :
    FormallyUnramified f := by
  have hfib : ∀ s : S, Etale (f.fiberToSpecResidueField s) := fun s ↦
    (etale_iff_iso_coproduct_spectra_finite_separable
      (S.residueField s) (f.fiberToSpecResidueField s)).2 (h s)
  have hstalk : ∀ x : X, (f.stalkMap x).hom.FormallyUnramified := by
    intro x
    algebraize [(f.stalkMap x).hom]
    have : Algebra.EssFiniteType (S.presheaf.stalk (f x)) (X.presheaf.stalk x) := by
      rw [← RingHom.essFiniteType_algebraMap, RingHom.algebraMap_toAlgebra]
      exact LocallyOfFiniteType.stalkMap f x
    have : IsLocalHom (algebraMap (S.presheaf.stalk (f x)) (X.presheaf.stalk x)) :=
      inferInstanceAs <| IsLocalHom (f.stalkMap x).hom
    let : Algebra (S.residueField (f x)) (X.residueField x) :=
      (f.residueFieldMap x).hom.toAlgebra
    have : Algebra.IsSeparable
        (IsLocalRing.ResidueField <| S.presheaf.stalk (f x))
        (IsLocalRing.ResidueField <| X.presheaf.stalk x) := by
      convert! isSeparable_residueField_of_etale_fibers f hfib x
      refine Algebra.algebra_ext _ _ fun y ↦ ?_
      obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective y
      rfl
    exact Algebra.FormallyUnramified.of_map_maximalIdeal
      (map_maximalIdeal_eq_of_etale_fibers f hfib x)
  exact HasRingHomProperty.of_stalkMap RingHom.FormallyUnramified.ofLocalizationPrime hstalk

/-- **Stacks 02G8 (2).** A morphism locally of finite type whose fibres are disjoint unions of
spectra of finite separable extensions of the residue fields is unramified. -/
@[stacks 02G8 "(2)", ega "IV 17.4.2" "Implication d′ ⇒ a", sga "3 XI 1.3" "(i)(e)⇒(a)"]
public theorem unramified_of_fibres {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f]
    (h : ∀ s : S,
      ∃ (I : Type u) (K : I → Type u) (_ : ∀ i, Field (K i))
        (_ : ∀ i, Algebra (S.residueField s) (K i))
        (_ : ∀ i, Module.Finite (S.residueField s) (K i))
        (_ : ∀ i, Algebra.IsSeparable (S.residueField s) (K i))
        (e : f.fiber s ≅ ∐ fun i ↦ Spec (.of (K i))),
        e.hom ≫ Sigma.desc (fun i ↦
          Spec.map (CommRingCat.ofHom (algebraMap (S.residueField s) (K i)))) =
            f.fiberToSpecResidueField s) :
    Unramified f :=
  (unramified_iff_locallyOfFiniteType_and_formallyUnramified f).mpr
    ⟨inferInstance, formallyUnramified_of_fibres f h⟩

end AlgebraicGeometry
