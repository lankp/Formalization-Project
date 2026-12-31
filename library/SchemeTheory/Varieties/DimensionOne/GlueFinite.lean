/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/DimensionOne/GlueFinite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; proofs, docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.Ideal.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Localization.LocalizationLocalization
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.Spectrum.Maximal.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Varieties.DimensionOne.GlueTwo
public import SchemeTheory.Varieties.DimensionOne.Intersection

/-!
# Gluing finitely many semilocal one-dimensional subrings of a field

Let finitely many Noetherian one-dimensional semilocal subrings of a field have this field as
fraction field, and let the multiplication map from the tensor product of any two of them be
surjective. The spectra of the subrings are open subschemes of the spectrum of their intersection
and cover it.

## Main definitions

* `Subring.gluedSubring`: the intersection of the subrings.
* `Subring.gluedSubringInclusion`: the inclusion of the intersection into a member of the family.

## Main results

* `Subring.isOpenImmersion_specMap_gluedSubringInclusion`: the morphisms of spectra are open
  immersions.
* `Subring.iUnion_range_comap_gluedSubringInclusion`: these morphisms cover the spectrum of the
  intersection.

## References

* [Stacks Project, Tag 09N4](https://stacks.math.columbia.edu/tag/09N4)
-/

@[expose] public section

namespace Subring

open CategoryTheory

universe u v

/-- The intersection of a family of subrings of a common ring. -/
abbrev gluedSubring {K : Type u} [CommRing K] {ι : Type v} (B : ι → Subring K) : Subring K :=
  ⨅ i, B i

/-- The inclusion of the intersection into one member of the family. -/
abbrev gluedSubringInclusion {K : Type u} [CommRing K] {ι : Type v}
    (B : ι → Subring K) (i : ι) : gluedSubring B →+* B i :=
  Subring.inclusion (iInf_le B i)

variable {K : Type u} [Field K] {ι : Type v} [Finite ι]
  (B : ι → Subring K)
  [∀ i, IsFractionRing (B i) K]
  [∀ i, IsNoetherianRing (B i)]
  [∀ i, Finite (MaximalSpectrum (B i))]
  (h_dim : ∀ i, ringKrullDim (B i) = 1)
  (h_surj : ∀ i j, i ≠ j → Function.Surjective
    (Algebra.TensorProduct.lift (B := B j) (B i).subtype.toIntAlgHom
      (B j).subtype.toIntAlgHom (fun _ _ ↦ Commute.all _ _)))

include h_dim h_surj

/-- The inclusion of the intersection into each member of the family induces an open immersion on
spectra. -/
@[stacks 09N4 "part (1)"]
lemma isOpenImmersion_specMap_gluedSubringInclusion (i : ι) :
    AlgebraicGeometry.IsOpenImmersion
      (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (gluedSubringInclusion B i))) := by
  exact isOpenImmersion_specMap_of_forall_mem_iff B h_dim h_surj (fun _ ↦ Subring.mem_iInf) i

/-- The images of the spectra of the members cover the spectrum of the intersection. -/
@[stacks 09N4 "part (2)"]
lemma iUnion_range_comap_gluedSubringInclusion [Nonempty ι] :
    (⋃ i, Set.range (PrimeSpectrum.comap (gluedSubringInclusion B i))) = Set.univ := by
  exact iUnion_range_comap_of_forall_mem_iff B h_dim h_surj fun _ ↦ Subring.mem_iInf

end Subring
