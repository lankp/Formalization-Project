/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/StalkEquivalence/FieldFiber.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.CategoryTheory.Sites.Point.Basic
public import SchemeTheory.EtaleCohomology.PullbackStalk.SitePoint
public import SchemeTheory.TopologiesOnSchemes.Etale.Sites
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.Action.Concrete
public import Mathlib.CategoryTheory.Action.Continuous
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.Galois.Profinite
public import SchemeTheory.EtaleCohomology.Morphisms.Etale.OverField
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.AlgebraicGeometry.Sites.MorphismProperty
public import Mathlib.AlgebraicGeometry.Cover.MorphismProperty
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.RingTheory.TotallySplit
public import Preliminaries.SetTheory.FiniteType
public import SchemeTheory.TopologiesOnSchemes.Etale.Precoverage
public import Preliminaries.SitesAndSheaves.Density
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The fibre of a geometric point of the spectrum of a field

Let `K` be a field, let `sbar` be a geometric point of `Spec K` with algebraically closed field
`Ω`, and let `L` be the separable closure of the residue field `κ` at the image of `sbar` inside
`Ω`. Since `Spec K` has a unique point, the canonical morphism `Spec κ ⟶ Spec K` is an
isomorphism, so every object of the small étale site of `Spec K` is also étale over `Spec κ` and
is therefore a disjoint union of spectra of finite separable extensions of `κ`.

This file proves four consequences of that description: every lift of `sbar` has an open
stabilizer, the pointed neighborhoods whose fibre is a single Galois orbit are cofinal, every point
of an object of the site is the image of a lift, and every open subgroup of the absolute Galois
group contains the stabilizer of a lift.

## Main results

* `AlgebraicGeometry.isIso_fromSpecResidueField_of_field` — for a field, the canonical
  morphism from the spectrum of a residue field is an isomorphism.

## References

* [Stacks Project, Tag 03QT](https://stacks.math.columbia.edu/tag/03QT)
* [Stacks Project, Tag 03PC](https://stacks.math.columbia.edu/tag/03PC)
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
universe u v
namespace AlgebraicGeometry
attribute [local instance] GeometricPoint.residueFieldAlgebra

/-- For a field `K`, the canonical morphism from the spectrum of the residue field at any point
of `Spec K` to `Spec K` is an isomorphism. -/
public theorem isIso_fromSpecResidueField_of_field (K : Type u) [Field K]
    (x : Spec (CommRingCat.of K)) :
    IsIso ((Spec (CommRingCat.of K)).fromSpecResidueField x) := by
  obtain rfl : x = (𝟙 (Spec (CommRingCat.of K)) : _ ⟶ _).base
      (IsLocalRing.closedPoint K) := Subsingleton.elim _ _
  set h := (Spec (CommRingCat.of K)).descResidueField
    (Scheme.stalkClosedPointTo (𝟙 (Spec (CommRingCat.of K))))
  have key : Spec.map h ≫ (Spec (CommRingCat.of K)).fromSpecResidueField _ = 𝟙 _ :=
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K
      (Spec (CommRingCat.of K)) (𝟙 _)
  set ι := (Spec (CommRingCat.of K)).fromSpecResidueField
    ((𝟙 (Spec (CommRingCat.of K)) : _ ⟶ _).base (IsLocalRing.closedPoint K))
  set ψ := Spec.preimage ι
  have key3 : ψ ≫ h = 𝟙 _ :=
    Spec.map_inj.mp (by rw [Spec.map_comp, Spec.map_preimage, Spec.map_id]; exact key)
  have hcomp : ∀ a : K, h.hom (ψ.hom a) = a := fun a =>
    congrArg (fun f : CommRingCat.of K ⟶ CommRingCat.of K => f.hom a) key3
  have hIso : IsIso h := (ConcreteCategory.isIso_iff_bijective h).mpr
    ⟨h.hom.injective, fun a => ⟨ψ.hom a, hcomp a⟩⟩
  have : IsIso (Spec.map h) := inferInstance
  have : IsIso (Spec.map h ≫ ι) := by rw [key]; infer_instance
  exact IsIso.of_isIso_comp_left (Spec.map h) ι

end AlgebraicGeometry
end
