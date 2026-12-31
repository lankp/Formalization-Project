/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Decent/ElementaryEtaleNeighborhood.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Points

/-!
# Elementary étale neighbourhoods

An elementary étale neighbourhood of a point `x` of an algebraic space `F` is an étale morphism
`U ⟶ F` from a scheme with a point `u` of `U` above `x` such that `Spec κ(u) ⟶ F` is a monomorphism.

## Main definitions

* `AlgebraicGeometry.Space.residueFieldObject` and `AlgebraicGeometry.Space.residueFieldMap`: the
  morphism `Spec κ(u) ⟶ U` in the big fppf site of `S`
* `AlgebraicGeometry.Space.presheafPoint`: the point of `h_U` given by a point of `U`
* `AlgebraicGeometry.Space.ElementaryEtaleNeighborhood`: elementary étale neighbourhoods, a category

## References

* [Stacks Project, Tag 0BGU](https://stacks.math.columbia.edu/tag/0BGU)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The spectrum of the residue field at a point of a scheme `U` over `S`, as an object of the big
fppf site of `S`. -/
def residueFieldObject (U : BigFppfOver B S hS) (u : U.left.1)
    (hu : B.Contains (Spec (.of (U.left.1.residueField u)))) :
    BigFppfOver B S hS :=
  Over.mk (⟨U.left.1.fromSpecResidueField u ≫ U.hom.1⟩ : B.obj hu ⟶ B.obj hS)

/-- The canonical morphism `Spec κ(u) ⟶ U` in the big fppf site of `S`. -/
def residueFieldMap (U : BigFppfOver B S hS)
    (u : U.left.1) (hu : B.Contains (Spec (.of (U.left.1.residueField u)))) :
    residueFieldObject B S hS U u hu ⟶ U :=
  Over.homMk (⟨U.left.1.fromSpecResidueField u⟩ : B.obj hu ⟶ U.left)

/-- The point of the presheaf `h_U` given by a point `u` of the scheme `U`. -/
def presheafPoint (U : BigFppfOver B S hS) (u : U.left.1)
    (hu : B.Contains (Spec (.of (U.left.1.residueField u)))) :
    points B S hS (yoneda.obj U) :=
  (⟨U.left.1.residueField u, hu, U.left.1.fromSpecResidueField u ≫ U.hom.1,
      residueFieldMap B S hS U u hu⟩ :
      FieldValuedPoint B S hS (yoneda.obj U)).class B S hS (yoneda.obj U)

/-- An elementary étale neighbourhood of a point `x` of an algebraic space `F`: an étale morphism
`U ⟶ F` from a scheme and a point `u` of `U` above `x` such that `Spec κ(u) ⟶ F` is a monomorphism.
-/
@[stacks 0BGU "elementary étale neighborhoods"]
structure ElementaryEtaleNeighborhood (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hF : IsAlgebraicSpace B S hS F) (x : points B S hS F) where
  /-- The scheme over the base. -/
  scheme : BigFppfOver B S hS
  /-- The distinguished point of the scheme. -/
  point : scheme.left.1
  /-- Its residue-field spectrum belongs to the chosen big site. -/
  residueField_contained : B.Contains (Spec (.of (scheme.left.1.residueField point)))
  /-- The morphism from the scheme to the algebraic space. -/
  toSpace : yoneda.obj scheme ⟶ F
  /-- The morphism is étale. -/
  etale_toSpace : IsEtale B S hS toSpace
  /-- The distinguished point lies above `x`. -/
  map_point : pointsMap B S hS (yoneda.obj scheme) toSpace
    (presheafPoint B S hS scheme point residueField_contained) = x
  /-- The canonical map from the residue-field point into the space is monic. -/
  mono_residueField : Mono
    (yoneda.map (residueFieldMap B S hS scheme point residueField_contained) ≫ toSpace)

namespace ElementaryEtaleNeighborhood

variable {B S hS} {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {hF : IsAlgebraicSpace B S hS F} {x : points B S hS F}

/-- A morphism `(V, v) ⟶ (W, w)` of elementary étale neighbourhoods: a morphism `V ⟶ W` over the
algebraic space that maps `v` to `w`. -/
@[ext, stacks 0BGU "morphisms of elementary étale neighborhoods"]
structure Hom (V W : ElementaryEtaleNeighborhood B S hS F hF x) where
  /-- The map of schemes over `S`. -/
  hom : V.scheme ⟶ W.scheme
  /-- The map is over the algebraic space. -/
  over : yoneda.map hom ≫ W.toSpace = V.toSpace
  /-- The chosen point is preserved. -/
  map_point : hom.left.1 V.point = W.point

/-- The elementary étale neighbourhoods of `x` form a category. -/
instance : Category (ElementaryEtaleNeighborhood B S hS F hF x) where
  Hom := Hom
  id V := { hom := 𝟙 V.scheme, over := by simp, map_point := by simp }
  comp f g :=
    { hom := f.hom ≫ g.hom
      over := by simp only [yoneda.map_comp, Category.assoc, g.over, f.over]
      map_point := by simp [f.map_point, g.map_point] }
  id_comp f := by ext; simp
  comp_id f := by ext; simp
  assoc f g h := by ext; simp

/-- The morphism of schemes underlying the identity of a neighbourhood is the identity. -/
@[simp]
theorem id_hom (V : ElementaryEtaleNeighborhood B S hS F hF x) :
    Hom.hom (𝟙 V) = 𝟙 V.scheme := rfl

/-- The morphism of schemes underlying a composition is the composition of the underlying morphisms.
-/
@[simp]
theorem comp_hom {V W Z : ElementaryEtaleNeighborhood B S hS F hF x}
    (f : V ⟶ W) (g : W ⟶ Z) :
    Hom.hom (f ≫ g) = f.hom ≫ g.hom := rfl

end ElementaryEtaleNeighborhood

end AlgebraicGeometry.Space

end
