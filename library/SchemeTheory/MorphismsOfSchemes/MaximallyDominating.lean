/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Tags.Attribute
public import SchemeTheory.MorphismsOfSchemes.AlgebraicGeometry.Morphisms.Birational.Basic
import SchemeTheory.MorphismsOfSchemes.Normalization.FlatCodimensionZero

/-!
# Maximally dominating morphisms

A morphism of schemes is maximally dominating if it maps every generic point of an irreducible
component of the source to such a point of the target.  Rational functions can be pulled back along
such a morphism.

## Main definitions

* `AlgebraicGeometry.IsMaximallyDominating`: maximally dominating morphisms.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definition 9.21.
* [Stacks Project, Tag 0GMC](https://stacks.math.columbia.edu/tag/0GMC)
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

variable {X Y Z : Scheme.{u}}

/-- **Definition 9.21** (`def:maximally-dominating`), maximally dominating morphisms.

Source statement: "A morphism of Noetherian schemes is maximally dominating if it maps every generic
point of the source to a generic point of the target."

The generic points are those of the irreducible components, and the schemes need not be
Noetherian. -/
@[mk_iff, paper Lan26m "def:maximally-dominating"]
class IsMaximallyDominating (f : X ⟶ Y) : Prop where
  /-- Generic points are mapped to generic points. -/
  mapsTo (f) : Set.MapsTo f (genericPoints X) (genericPoints Y)

/-- A flat morphism is maximally dominating, by AxiomMath's
`AlgebraicGeometry.mem_genericPoints_of_flat` ([Stacks, Tag 0GMC]). -/
instance (priority := low) isMaximallyDominating_of_flat (f : X ⟶ Y) [Flat f] :
    IsMaximallyDominating f := ⟨fun _ ↦ mem_genericPoints_of_flat f⟩

/-- A birational morphism is maximally dominating. -/
theorem IsBirational.isMaximallyDominating {f : X ⟶ Y} (hf : IsBirational f) :
    IsMaximallyDominating f := ⟨hf.bijOn.mapsTo⟩

/-- A maximally dominating morphism of integral schemes is dominant. -/
instance (priority := low) isDominant_of_isMaximallyDominating (f : X ⟶ Y) [IsIntegral X]
    [IsIntegral Y] [IsMaximallyDominating f] : IsDominant f := by
  have h : f (genericPoint X) = genericPoint Y := by
    have := IsMaximallyDominating.mapsTo f (x := genericPoint X)
    simpa only [genericPoints_eq_singleton, Set.mem_singleton_iff, forall_const] using this
  refine ⟨dense_iff_closure_eq.2 (Set.eq_univ_of_univ_subset ?_)⟩
  rw [← genericPoint_closure (α := Y), ← h]
  exact closure_mono (Set.singleton_subset_iff.2 ⟨_, rfl⟩)

/-- The composition of maximally dominating morphisms is maximally dominating. -/
theorem IsMaximallyDominating.comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsMaximallyDominating f)
    (hg : IsMaximallyDominating g) : IsMaximallyDominating (f ≫ g) :=
  ⟨by
    rw [Scheme.Hom.comp_base]
    exact hg.mapsTo.comp hf.mapsTo⟩

instance (f : X ⟶ Y) (g : Y ⟶ Z) [hf : IsMaximallyDominating f] [hg : IsMaximallyDominating g] :
    IsMaximallyDominating (f ≫ g) := hf.comp hg

end AlgebraicGeometry
