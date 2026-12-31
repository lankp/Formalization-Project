/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/LocalProperties/Noetherian.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Descent
public import SchemeTheory.Descent.LocalProperties.Criterion
public import SchemeTheory.TopologiesOnSchemes.Fppf.Coverings

/-!
# Being locally Noetherian is local in the fppf topology

## Main results

* `AlgebraicGeometry.isLocallyNoetherian_isLocal_fppf`,
  `AlgebraicGeometry.isLocallyNoetherian_isLocal_etale`: being locally Noetherian is local in the
  fppf and in the étale topology.
* `AlgebraicGeometry.isNoetherianRing_Γ_of_isLocallyNoetherian`: the global sections of an affine
  locally Noetherian scheme are a Noetherian ring.

## References

* [Stacks Project, Tag 034C](https://stacks.math.columbia.edu/tag/034C)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- The ring of global sections of an affine locally Noetherian scheme is Noetherian. -/
theorem isNoetherianRing_Γ_of_isLocallyNoetherian (X : Scheme.{u}) (hX : IsAffine X)
    (hXN : IsLocallyNoetherian X) : IsNoetherianRing (Scheme.Γ.obj (Opposite.op X)) :=
  have := hX
  have := hXN
  IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top X⟩

private instance isLocallyNoetherian_isClosedUnderIsomorphisms :
    ObjectProperty.IsClosedUnderIsomorphisms (fun X : Scheme.{u} ↦ IsLocallyNoetherian X) :=
  ⟨fun e _ ↦ isLocallyNoetherian_of_isOpenImmersion e.inv⟩

private instance isLocallyNoetherian_isLocal_zariski :
    ObjectProperty.IsLocal (fun X : Scheme.{u} ↦ IsLocallyNoetherian X)
      Scheme.zariskiPrecoverage :=
  ObjectProperty.IsLocal.mk_of_zeroHypercover fun _ 𝒰 ↦ isLocallyNoetherian_iff_openCover 𝒰

/-- Being locally Noetherian is local for fppf coverings of
schemes. -/
@[stacks 034C]
instance isLocallyNoetherian_isLocal_fppf :
    ObjectProperty.IsLocal (fun X : Scheme.{u} ↦ IsLocallyNoetherian X)
      Scheme.fppfPrecoverage := by
  refine isLocal_fppfPrecoverage_of_affine
    (fun X : Scheme.{u} ↦ IsLocallyNoetherian X) ?_ ?_
  · intro X S _ _ f _ hfp hSNoeth
    let : IsLocallyNoetherian S := hSNoeth
    let : LocallyOfFinitePresentation f := hfp.1
    exact LocallyOfFiniteType.isLocallyNoetherian f
  · intro X S hX hS f hflat _ hsurj hXNoeth
    let : IsAffine X := hX
    let : IsAffine S := hS
    exact isLocallyNoetherian_of_isNoetherianRing_Γ S
      (RingHom.FaithfullyFlat.isNoetherianRing (f.appTop).hom
      ((Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine f).mp ⟨hflat, hsurj⟩)
      (isNoetherianRing_Γ_of_isLocallyNoetherian X hX hXNoeth))

/-- Being locally Noetherian is local for étale coverings of schemes. -/
instance isLocallyNoetherian_isLocal_etale :
    ObjectProperty.IsLocal (fun X : Scheme.{u} ↦ IsLocallyNoetherian X)
      Scheme.etalePrecoverage :=
  ObjectProperty.IsLocal.of_le Scheme.etalePrecoverage_le_fppfPrecoverage

end AlgebraicGeometry
