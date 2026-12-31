/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/HenselianRings/
StrictHenselizationComponentLift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import SchemeTheory.EtaleCohomology.HenselianRings.StrictHenselization
public import SchemeTheory.EtaleCohomology.StrictlyHenselianVanishing
public import SchemeTheory.ProEtaleCohomology.ProEtale.Site.GeometricPointStalk
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Morphisms from strictly henselian local schemes to étale neighbourhoods

## Main results

* `AlgebraicGeometry.exists_hom_of_strictlyHenselian`: a morphism from the spectrum of a strictly
  henselian local ring lifts to étale neighbourhoods of a geometric point of the closed point.
* `AlgebraicGeometry.geometricPointToStrictHenselization_base_default`: the lift of a geometric
  point to the strict henselization maps to the closed point.

## References

* [Stacks Project, Tag 03QO](https://stacks.math.columbia.edu/tag/03QO)
* [Stacks Project, Tag 04GG](https://stacks.math.columbia.edu/tag/04GG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace AlgebraicGeometry

/-- Let `R` be a strictly henselian local ring, `c : Spec R ⟶ X` a morphism, and `x` a geometric
point of `X` that factors through the closed point of `Spec R`. Then `c` lifts to every étale
neighbourhood of `x`. -/
@[sga "4 VIII 4.2" "(i)"]
theorem exists_hom_of_strictlyHenselian {X : Scheme.{u}} (x : GeometricPoint X)
    {R : Type u} [CommRing R] [StrictlyHenselianLocalRing R]
    (c : Spec (.of R) ⟶ X) (p : x.source ⟶ Spec (.of R)) (hp : p ≫ c = x.hom)
    (hcl : p (default : x.source) = IsLocalRing.closedPoint R)
    {W : Scheme.{u}} (w : W ⟶ X) [Etale w] (v : x.source ⟶ W) (hv : v ≫ w = x.hom) :
    ∃ t : Spec (.of R) ⟶ W, t ≫ w = c ∧ p ≫ t = v := by
  let s : GeometricPoint (Spec (.of R)) := { residueField := x.residueField, hom := p }
  have hs : s.LiesOver (IsLocalRing.closedPoint R) := hcl
  let z : x.source ⟶ pullback w c := pullback.lift v p (hv.trans hp.symm)
  have hz : z ≫ pullback.snd w c = s.hom := pullback.lift_snd _ _ _
  obtain ⟨t, ht, htp⟩ := DCAG.StrictlyHenselian.exists_etale_section s hs
    (pullback w c) (pullback.snd w c) z hz
  refine ⟨t ≫ pullback.fst w c, ?_, ?_⟩
  · calc t ≫ pullback.fst w c ≫ w = t ≫ pullback.snd w c ≫ c := by rw [pullback.condition]
      _ = c := by rw [← Category.assoc, ht, Category.id_comp]
  · calc p ≫ t ≫ pullback.fst w c = z ≫ pullback.fst w c := by rw [← Category.assoc, htp]
      _ = v := pullback.lift_fst _ _ _

/-- The inclusion of a component of a finite disjoint union of affine schemes is a closed immersion.
-/
instance isClosedImmersion_sigmaι_spec {ι : Type u} [Finite ι] (A : ι → CommRingCat.{u})
    (i : ι) : IsClosedImmersion (Sigma.ι (fun j ↦ Spec (A j)) i) := by
  have hcl : IsClosedImmersion
      (Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun j ↦ (A j : Type u)) i))) :=
    IsClosedImmersion.spec_of_surjective _ (Function.surjective_eval i)
  have hι : Sigma.ι (fun j ↦ Spec (A j)) i =
      Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun j ↦ (A j : Type u)) i)) ≫
        inv (sigmaSpec A) := by
    rw [← ι_sigmaSpec A i, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rw [hι]
  infer_instance

/-- The inclusion of a component of a finite disjoint union of affine schemes is integral. -/
instance isIntegralHom_sigmaι_spec {ι : Type u} [Finite ι] (A : ι → CommRingCat.{u})
    (i : ι) : IsIntegralHom (Sigma.ι (fun j ↦ Spec (A j)) i) :=
  inferInstance

variable (B : BigEtaleSite.{u}) (X : Scheme.{u}) (hX : B.Contains X)

/-- The lift of a geometric point to the strict henselization maps to the closed point. -/
theorem geometricPointToStrictHenselization_base_default (s : GeometricPoint X) :
    (geometricPointToStrictHenselization B X hX s) (default : s.source) =
      IsLocalRing.closedPoint ↥(etaleLocalRing B X hX s) := by
  have hloc : IsLocalHom (structureSheafStalkToGeometricField B X hX s) :=
    isLocalHom_structureSheafStalkToGeometricField B X hX s
  have hker : RingHom.ker (structureSheafStalkToGeometricField B X hX s) =
      IsLocalRing.maximalIdeal ↥(etaleLocalRing B X hX s) := by
    refine le_antisymm (IsLocalRing.le_maximalIdeal fun htop ↦ ?_) fun a ha ↦ ?_
    · have h1 : (1 : ↥(etaleLocalRing B X hX s)) ∈
          RingHom.ker (structureSheafStalkToGeometricField B X hX s) := htop ▸ Submodule.mem_top
      exact one_ne_zero ((map_one _).symm.trans (RingHom.mem_ker.mp h1))
    · refine RingHom.mem_ker.mpr ?_
      by_contra hzero
      exact (IsLocalRing.notMem_maximalIdeal.mpr
        (hloc.map_nonunit a (isUnit_iff_ne_zero.mpr hzero))) ha
  refine PrimeSpectrum.ext ?_
  change Ideal.comap (structureSheafStalkToGeometricField B X hX s)
      (default : s.source).asIdeal = IsLocalRing.maximalIdeal ↥(etaleLocalRing B X hX s)
  rw [show (default : s.source).asIdeal = ⊥ from rfl, ← RingHom.ker_eq_comap_bot, hker]

end AlgebraicGeometry
