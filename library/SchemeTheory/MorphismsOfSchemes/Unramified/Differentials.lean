/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Unramified/Differentials.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.AffineDifferentialsIso.Surjective
public import SchemeTheory.MorphismsOfSchemes.Differentials.FormallyUnramified
public import SchemeTheory.MorphismsOfSchemes.Unramified.Properties
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Unramified morphisms and relative differentials

## Main results

* `AlgebraicGeometry.Scheme.Hom.formallyUnramified_iff_isZero_relativeDifferentials`: a morphism is
  formally unramified if and only if its module of relative differentials is zero.
* `AlgebraicGeometry.unramified_iff_locallyOfFiniteType_and_isZero_relativeDifferentials`: it is
  unramified if and only if it is also locally of finite type.

## References

* [Stacks Project, Tag 02H9](https://stacks.math.columbia.edu/tag/02H9)
* [Stacks Project, Tag 02G5](https://stacks.math.columbia.edu/tag/02G5)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.AlgebraicGeometry.AffineDifferentialsIso

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}}

/-- A morphism with `Ω_{X/S} = 0` is formally unramified. -/
@[ega "IV 17.4.2" "c) ⇒ a)"]
theorem formallyUnramified_of_isZero_relativeDifferentials (f : X ⟶ S)
    (hz : IsZero (relativeDifferentials f)) : FormallyUnramified f := by
  refine ⟨fun {V} hV {U} hU hUV ↦ ?_⟩
  obtain ⟨e, -, -⟩ := existsUnique_affineDifferentialsIso f hU hUV hV
  have hsec : IsZero ((relativeDifferentials f).val.obj (.op U)) :=
    Functor.map_isZero (PresheafOfModules.evaluation X.ringCatSheaf.obj (.op U))
      (Functor.map_isZero (Scheme.Modules.toPresheafOfModules X) hz)
  let : Algebra Γ(S, V) Γ(X, U) := (f.appLE V U hUV).hom.toAlgebra
  rw [show (f.appLE V U hUV).hom = algebraMap Γ(S, V) Γ(X, U) from rfl,
    RingHom.formallyUnramified_algebraMap, Algebra.formallyUnramified_iff]
  exact ModuleCat.isZero_iff_subsingleton.mp (hsec.of_iso e.symm)

/-- **Stacks 02H9.** A morphism `X ⟶ S` is formally unramified if and only if `Ω_{X/S} = 0`. -/
@[stacks 02H9, ega "IV 17.2.1", ega "IV 17.2.2" "case Z = Y", ega "IV 17.4.2" "a) ⇔ c)"]
theorem formallyUnramified_iff_isZero_relativeDifferentials (f : X ⟶ S) :
    FormallyUnramified f ↔ IsZero (relativeDifferentials f) :=
  ⟨fun _ ↦ isZero_relativeDifferentials_of_formallyUnramified f,
    formallyUnramified_of_isZero_relativeDifferentials f⟩

/-- The sheaf of relative differentials of a monomorphism of schemes is a zero object. -/
@[stacks 01UY]
theorem isZero_relativeDifferentials_of_mono (f : X ⟶ S) [Mono f] :
    IsZero (relativeDifferentials f) :=
  (formallyUnramified_iff_isZero_relativeDifferentials f).mp inferInstance

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry

variable {X S : Scheme.{u}}

/-- **Stacks 02G5 (1).** A morphism `X ⟶ S` is unramified if and only if it is locally of finite
type and `Ω_{X/S} = 0`. -/
@[stacks 02G5 "part (1)",
  stacks 02GD "first sentence: an unramified morphism is locally of finite type",
  ega "IV 17.4.1.2" "Omega = 0 criterion", sga "1 II 4.1" "S=Y, unramified clause"]
theorem unramified_iff_locallyOfFiniteType_and_isZero_relativeDifferentials (f : X ⟶ S) :
    Unramified f ↔
      (LocallyOfFiniteType f ∧ IsZero (Scheme.Hom.relativeDifferentials f)) := by
  rw [unramified_iff_locallyOfFiniteType_and_formallyUnramified,
    Scheme.Hom.formallyUnramified_iff_isZero_relativeDifferentials]

end AlgebraicGeometry

end
