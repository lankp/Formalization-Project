/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForMathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import StacksFrontier.Algebra.Homology.DerivedCategory.ExactFunctorExtendHomology

/-!
# Homology classes and restriction of scalars

For a complex `K` of `S`-modules and a ring homomorphism `f : R →+* S`, AxiomMath's comparison
`Stacks.DerivedIndexing.mapExactHomologyIso` of the homology of the restriction of `K` to `R`
with the restriction of the homology of `K` sends the class of a cycle to its class.

## Main results

* `HomologicalComplex.mapExactHomologyIso_restrictScalars_moduleCatHomologyClass`.
-/

public section

open CategoryTheory Stacks.DerivedIndexing

universe u

namespace HomologicalComplex

variable {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) {ι : Type*} {c : ComplexShape ι}
  (K : HomologicalComplex (ModuleCat.{u} S) c) (i j k : ι) (hi : c.prev j = i) (hk : c.next j = k)

/-- The comparison of the homology of the restriction of scalars of a complex with the
restriction of its homology sends the class of a cycle to its class. -/
lemma mapExactHomologyIso_restrictScalars_moduleCatHomologyClass
    (x : LinearMap.ker
      ((((ModuleCat.restrictScalars.{u, u, u} f).mapHomologicalComplex c).obj K).d j k).hom)
    (hx : K.d j k (show K.X j from x.1) = 0) :
    (mapExactHomologyIso (ModuleCat.restrictScalars.{u, u, u} f) K j).hom
        ((((ModuleCat.restrictScalars.{u, u, u} f).mapHomologicalComplex c).obj
          K).moduleCatHomologyClass i j k hi hk x) =
      K.moduleCatHomologyClass i j k hi hk ⟨x.1, hx⟩ := by
  let G := ModuleCat.restrictScalars.{u, u, u} f
  let L := (G.mapHomologicalComplex c).obj K
  let z : L.cycles j := L.cyclesMk x.1 k hk x.2
  have hz : L.iCycles j z = x.1 := L.i_cyclesMk _ _ _ _
  let z' : K.cycles j := (mapExactCyclesIso G K j).hom z
  have hz' : K.iCycles j z' = x.1 :=
    (congrArg (fun φ : L.cycles j ⟶ L.X j ↦ φ z) (mapExactCyclesIso_hom_iCycles G K j)).trans hz
  exact (congrArg (mapExactHomologyIso G K j).hom
    (L.moduleCatHomologyClass_eq_homologyπ i j k hi hk x z hz)).trans
      ((congrArg (fun φ : L.cycles j ⟶ G.obj (K.homology j) ↦ φ z)
        (homologyπ_mapExactHomologyIso_hom G K j)).trans
          (K.moduleCatHomologyClass_eq_homologyπ i j k hi hk ⟨x.1, hx⟩ z' hz').symm)

end HomologicalComplex
