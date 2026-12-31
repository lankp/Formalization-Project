/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/EtaleLocal/EtaleLocalAtSource.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.Syntomic.OpenImmersion
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Comp
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import AlgebraicSpaceTheory.AlgebraicSpaces.Topologies.Fppf.QuasiCompactLocal
public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.EtaleFpqcLocalAtTarget
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.FlatLocalAtSource
public import SchemeTheory.Descent.EtaleLocal.FinitePresentationLocalAtSource
public import SchemeTheory.Descent.EtaleLocal.UnramifiedLocalAtSource

/-!
# Étale morphisms are étale local on the source and target

## Main results

* `AlgebraicGeometry.etale_isEtaleLocalOnSourceAndTarget`: being étale is étale local on the source
  and target.

## References

* [Stacks Project, Tag 04R3](https://stacks.math.columbia.edu/tag/04R3)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- **Stacks 04R3, étale morphisms.** Being an étale morphism of schemes is étale local on the
source and target. See also [EGA, IV 17.3.2]. -/
@[stacks 04R3 "etale"]
theorem etale_isEtaleLocalOnSourceAndTarget :
    IsEtaleLocalOnSourceAndTarget (@Etale.{u} : MorphismProperty Scheme.{u}) where
  precomp := { precomp := fun i (_ : Etale i) f (_ : Etale f) ↦ (inferInstance : Etale (i ≫ f)) }
  pullbackSnd_of_etale f hf g _ :=
    have := Etale.etale_isStableUnderBaseChange.{u}
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback f g) hf
  iff_forall_exists_etale_neighborhood {X Y} f := by
    refine ⟨fun hf x ↦ ⟨X, Y, 𝟙 X, 𝟙 Y, f, x, inferInstance, inferInstance, by simp, by simp,
      hf⟩, fun hloc ↦ ?_⟩
    choose U V a b h u ha hb hu hsq hP using hloc
    have key {P : MorphismProperty Scheme.{u}} (hP' : IsEtaleLocalOnSourceAndTarget P)
        (hPh : ∀ x, P (h x)) : P f :=
      (hP'.iff_forall_exists_etale_neighborhood f).mpr fun x ↦
        ⟨U x, V x, a x, b x, h x, u x, ha x, hb x, hu x, hsq x, hPh x⟩
    have : Flat f :=
      key Flat.isEtaleLocalOnSourceAndTarget fun x ↦ by have := hP x; infer_instance
    have : LocallyOfFinitePresentation f :=
      key LocallyOfFinitePresentation.isEtaleLocalOnSourceAndTarget fun x ↦ by
        have := hP x; infer_instance
    have : Unramified f :=
      key Unramified.isEtaleLocalOnSourceAndTarget fun x ↦ unramified_of_etale (h x)
    have := ((unramified_iff_locallyOfFiniteType_and_formallyUnramified f).mp this).2
    exact Etale.of_formallyUnramified_of_flat f

end AlgebraicGeometry

end
