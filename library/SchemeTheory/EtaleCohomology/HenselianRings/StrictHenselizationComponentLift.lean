/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/HenselianRings/StrictHenselizationComponentLift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.RingTheory.Henselian
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CommutativeAlgebra.Henselian.QuasiFinite
public import SchemeTheory.EtaleCohomology.HenselianRings.StrictHenselization
public import Preliminaries.MoreOnAlgebra.EtaleCohomology.HenselianRings.StrictlyHenselianFiniteAlgebras
public import Preliminaries.MoreOnAlgebra.Variety.CompleteLocal.StrictlyHenselian
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.BaseChange
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.QuasiFinite
public import SchemeTheory.EtaleCohomology.StrictlyHenselianVanishing
import all SchemeTheory.EtaleCohomology.StrictlyHenselianVanishing
import Preliminaries.Tags.EgaSgaAttribute
public import SchemeTheory.ProEtaleCohomology.ProEtale.Site.GeometricPointStalk

/-!
# Lifting a geometric point from a strictly henselian local scheme into its étale neighborhoods

Let `x` be a geometric point of a scheme `X` which factors through a strictly henselian local
scheme, say `x = p ≫ c` with `c : Spec R ⟶ X` and `p` hitting the closed point of `R`. Then every
étale neighborhood of `x` receives a morphism from `Spec R` over `X` carrying `p` to the chosen
lift: an étale scheme over `Spec R` with a point over the closed point has a section, because `R`
is henselian with separably closed residue field.

Applied to the components of the decomposition of `X ×_Y Spec(𝒪^{sh}_{Y,y})` for a finite morphism
`f : X ⟶ Y` — the decomposition of
`AlgebraicGeometry.finite_baseChange_strictHenselization_decomposition` — this says that the
component at a lift `x` of `y` maps into *every* étale neighborhood of `x`.

## Main results

* `AlgebraicGeometry.exists_hom_of_strictlyHenselian` — the lifting property above, for an
  arbitrary étale morphism and compatible point.
* `AlgebraicGeometry.isClosedImmersion_sigmaι_spec` — the inclusion of a component of a finite
  coproduct of affine schemes is a closed immersion, with
  `AlgebraicGeometry.isIntegralHom_sigmaι_spec` its integrality.
* `AlgebraicGeometry.geometricPointToStrictHenselization_base_default` — the canonical point of
  the strict henselization lies over the closed point.

## References

* [Stacks Project, Tag 03QP](https://stacks.math.columbia.edu/tag/03QP)
* [Stacks Project, Tag 03QO](https://stacks.math.columbia.edu/tag/03QO)
* [Stacks Project, Tag 04GG](https://stacks.math.columbia.edu/tag/04GG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace AlgebraicGeometry

/-! ### Lifting a geometric point into an étale neighborhood -/

/-- **A strictly henselian local scheme through which a geometric point factors maps into every
étale neighborhood of that point.** Here `c : Spec R ⟶ X` and `p` exhibit the geometric point `x`
as factoring through the strictly henselian local scheme `Spec R`, with `p` hitting the closed
point, and `w : W ⟶ X` is étale with a lift `v` of `x`. -/
@[sga "4 VIII 4.2" "(i)"]
public theorem exists_hom_of_strictlyHenselian {X : Scheme.{u}} (x : GeometricPoint X)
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

/-! ### Étale neighborhoods in the small étale site -/

variable (B : BigEtaleSite.{u}) (X : Scheme.{u}) (hX : B.Contains X) (x : GeometricPoint X)

/-! ### The components of the decomposition over the strict henselization -/

/-- The inclusion of a component of a finite coproduct of affine schemes is a closed
immersion. -/
public instance isClosedImmersion_sigmaι_spec {ι : Type u} [Finite ι] (A : ι → CommRingCat.{u})
    (i : ι) : IsClosedImmersion (Sigma.ι (fun j => Spec (A j)) i) := by
  have hcl : IsClosedImmersion
      (Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun j => (A j : Type u)) i))) :=
    IsClosedImmersion.spec_of_surjective _ (Function.surjective_eval i)
  have hι : Sigma.ι (fun j => Spec (A j)) i =
      Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun j => (A j : Type u)) i)) ≫
        inv (sigmaSpec A) := by
    rw [← ι_sigmaSpec A i, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rw [hι]
  infer_instance

/-- The inclusion of a component of a finite coproduct of affine schemes is integral. -/
public instance isIntegralHom_sigmaι_spec {ι : Type u} [Finite ι] (A : ι → CommRingCat.{u})
    (i : ι) : IsIntegralHom (Sigma.ι (fun j => Spec (A j)) i) :=
  inferInstance

/-- The canonical point of the strict henselization at a geometric point lies over the closed
point of the étale local ring. -/
public theorem geometricPointToStrictHenselization_base_default (s : GeometricPoint X) :
    (geometricPointToStrictHenselization B X hX s) (default : s.source) =
      IsLocalRing.closedPoint ↥(etaleLocalRing B X hX s) := by
  have hloc : IsLocalHom (structureSheafStalkToGeometricField B X hX s) :=
    structureSheafStalkToGeometricField_isLocalHom B X hX s
  have hker : RingHom.ker (structureSheafStalkToGeometricField B X hX s) =
      IsLocalRing.maximalIdeal ↥(etaleLocalRing B X hX s) := by
    refine le_antisymm (IsLocalRing.le_maximalIdeal fun htop => ?_) fun a ha => ?_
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

end
