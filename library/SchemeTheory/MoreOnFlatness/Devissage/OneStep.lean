/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Devissage/OneStep.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Preliminaries.Fields.PurelyTranscendental
public import Preliminaries.SheavesOfModules.Morphisms.Support.Defs
public import Preliminaries.Topology.Dimension.Krull
public import SchemeTheory.MorphismsOfSchemes.FinitePresentationPoint

/-!
# One-step dévissage of a module

A one-step dévissage of a quasi-coherent module `F` of finite type on `X`, relative to `f : X ⟶ S`
over a point `s` of `S`, consists of affine schemes and morphisms `X ⟵ Z ⟶ Y ⟶ S` over `S` and a
module `G` on `Z`: the first is a closed immersion of finite presentation, the second is finite, the
third is smooth with geometrically irreducible fibres of the dimension of the support of `F` on
`X_s`, and `F` is the direct image of `G`.

## Main definitions

* `AlgebraicGeometry.OneStepDevissage`: a one-step dévissage of `F/X/S` over `s`
* `AlgebraicGeometry.OneStepDevissageAt`: a one-step dévissage of `F/X/S` at a point `x`
* `AlgebraicGeometry.OneStepDevissageAt.StandardShrinking`: a standard shrinking of a one-step
  dévissage at `x`

## References

* [Stacks Project, Tag 05H4](https://stacks.math.columbia.edu/tag/05H4)
* [Stacks Project, Tag 05H5](https://stacks.math.columbia.edu/tag/05H5)
* [Stacks Project, Tag 05H9](https://stacks.math.columbia.edu/tag/05H9)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- The two images of a point under the composites of a commutative square agree. -/
lemma Scheme.apply_eq_of_comp_eq {A B C D : Scheme.{u}} {a : A ⟶ B} {b : B ⟶ D} {c : A ⟶ C}
    {d : C ⟶ D} (w : a ≫ b = c ≫ d) (z : A) : b (a z) = d (c z) := by
  rw [← Scheme.Hom.comp_apply, w, Scheme.Hom.comp_apply]

/-- A one-step dévissage of `F/X/S` over `s`. -/
@[stacks 05H4]
structure OneStepDevissage {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules) (s : S)
    [LocallyOfFiniteType f] [F.IsQuasicoherent] [F.IsFiniteType] where
  /-- The closed subscheme supporting the module. -/
  Z : Scheme.{u}
  /-- The smooth scheme finite under `Z`. -/
  Y : Scheme.{u}
  /-- The closed immersion. -/
  i : Z ⟶ X
  /-- The finite morphism. -/
  π : Z ⟶ Y
  /-- The smooth structure morphism. -/
  g : Y ⟶ S
  /-- The module on the closed subscheme. -/
  G : Z.Modules
  quasi_coherent_G : G.IsQuasicoherent
  finite_type_G : G.IsFiniteType
  /-- All three displayed maps are over `S`. -/
  over_base : i ≫ f = π ≫ g
  affine_X : IsAffine X
  affine_S : IsAffine S
  affine_Z : IsAffine Z
  affine_Y : IsAffine Y
  closed_immersion : IsClosedImmersion i
  finite_presentation : AlgebraicGeometry.FinitePresentation i
  /-- The module `F` is the direct image of `G` under the closed immersion. -/
  module_iso : F ≅ (Scheme.Modules.pushforward i).obj G
  finite : IsFinite π
  smooth : Smooth g
  geometrically_irreducible : GeometricallyIrreducible g
  fiber_dimension : ∀ t : S, topologicalKrullDim (g.fiber t) =
    topologicalKrullDim (SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι s)).obj F))

attribute [instance] OneStepDevissage.quasi_coherent_G OneStepDevissage.finite_type_G
  OneStepDevissage.affine_Z OneStepDevissage.affine_Y OneStepDevissage.closed_immersion
  OneStepDevissage.finite OneStepDevissage.smooth OneStepDevissage.geometrically_irreducible

/-- A one-step dévissage of `F/X/S` at `x`. -/
@[stacks 05H5]
structure OneStepDevissageAt {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules) (x : X)
    [LocallyOfFiniteType f] [F.IsQuasicoherent] [F.IsFiniteType] where
  /-- The one-step dévissage over the image of `x`. -/
  toOneStepDevissage : OneStepDevissage f F (f x)
  /-- The point `x` belongs to the support of the fibre module. -/
  mem_fiber_support : f.asFiber x ∈
    SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι (f x))).obj F)
  /-- The local dimension of the support at `x` is its dimension. -/
  dimension :
    topologicalKrullDimAt
        (SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι (f x))).obj F))
        ⟨f.asFiber x, mem_fiber_support⟩ =
      topologicalKrullDim (SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι (f x))).obj F))
  /-- The chosen point of the closed subscheme. -/
  z : toOneStepDevissage.Z
  /-- The image of `z` on the smooth scheme. -/
  y : toOneStepDevissage.Y
  /-- The distinguished point of the closed subscheme lies over `x`. -/
  i_z : toOneStepDevissage.i z = x
  /-- The distinguished points are related by the finite map. -/
  π_z : toOneStepDevissage.π z = y
  /-- The chosen point on the smooth scheme lies above the image of `x`. -/
  g_y : toOneStepDevissage.g y = f x
  /-- The fibre of the finite map above `y` consists only of `z`. -/
  fiber_eq_singleton : toOneStepDevissage.π ⁻¹' {y} = {z}
  /-- The residue field at `y` is purely transcendental over the residue field at `f x`. -/
  residueField_purelyTranscendental :
    letI : Algebra (S.residueField (f x)) (toOneStepDevissage.Y.residueField y) :=
      ((S.residueFieldCongr g_y).inv ≫ toOneStepDevissage.g.residueFieldMap y).hom.toAlgebra
    PurelyTranscendental (S.residueField (f x)) (toOneStepDevissage.Y.residueField y)

namespace OneStepDevissageAt

/-- A standard shrinking of a one-step dévissage at `x`. -/
@[stacks 05H9]
structure StandardShrinking {X S : Scheme.{u}} (f : X ⟶ S)
    (F : X.Modules) (x : X) [LocallyOfFiniteType f]
    [F.IsQuasicoherent] [F.IsFiniteType]
    (D : OneStepDevissageAt f F x) where
  /-- The smaller open subscheme of `S`, a neighbourhood of the image of `x`. -/
  S' : S.Opens
  /-- The smaller open subscheme of `X`, a neighbourhood of `x`. -/
  X' : X.Opens
  /-- The smaller open subscheme of the closed subscheme `Z` of the dévissage, a neighbourhood of
  its chosen point `z`. -/
  Z' : D.toOneStepDevissage.Z.Opens
  /-- The smaller open subscheme of the smooth scheme `Y` of the dévissage, a neighbourhood of its
  chosen point `y`. -/
  Y' : D.toOneStepDevissage.Y.Opens
  /-- The function on `S` whose nonvanishing locus is `S'`. -/
  base_section : Γ(S, ⊤)
  /-- The function on `X` whose nonvanishing locus is `X'`. -/
  source_section : Γ(X, ⊤)
  /-- The function on `Z` whose nonvanishing locus is `Z'`. -/
  closed_section : Γ(D.toOneStepDevissage.Z, ⊤)
  /-- The function on `Y` whose nonvanishing locus is `Y'`. -/
  smooth_section : Γ(D.toOneStepDevissage.Y, ⊤)
  base_standard : S' = S.basicOpen base_section
  source_standard : X' = X.basicOpen source_section
  closed_standard : Z' = D.toOneStepDevissage.Z.basicOpen closed_section
  smooth_standard : Y' = D.toOneStepDevissage.Y.basicOpen smooth_section
  mem_base : f x ∈ S'
  mem_source : x ∈ X'
  mem_closed : D.z ∈ Z'
  mem_smooth : D.y ∈ Y'
  source_over_base : X' ≤ f ⁻¹ᵁ S'
  closed_over_source : Z' ≤ D.toOneStepDevissage.i ⁻¹ᵁ X'
  closed_over_smooth : Z' ≤ D.toOneStepDevissage.π ⁻¹ᵁ Y'
  smooth_over_base : Y' ≤ D.toOneStepDevissage.g ⁻¹ᵁ S'
  /-- The morphism `X' ⟶ S'` that `f` induces. -/
  restricted_morphism : X'.toScheme ⟶ S'.toScheme
  restricted_morphism_eq : restricted_morphism = f.resLE S' X' source_over_base
  locally_finite_type : LocallyOfFiniteType restricted_morphism
  quasi_coherent : (F.restrict X'.ι).IsQuasicoherent
  finite_type : (F.restrict X'.ι).IsFiniteType
  /-- The one-step dévissage at `x` of the restriction of `F` to `X'`, over `S'`. Its data are those
  of the given dévissage, restricted to `Z'` and `Y'`. -/
  restricted_devissage :
    @OneStepDevissageAt _ _ restricted_morphism (F.restrict X'.ι)
      ⟨x, mem_source⟩ locally_finite_type quasi_coherent finite_type
  restricted_closed : HEq restricted_devissage.toOneStepDevissage.Z Z'.toScheme
  restricted_smooth : HEq restricted_devissage.toOneStepDevissage.Y Y'.toScheme
  restricted_closed_map : HEq restricted_devissage.toOneStepDevissage.i
    (D.toOneStepDevissage.i.resLE X' Z' closed_over_source)
  restricted_finite_map : HEq restricted_devissage.toOneStepDevissage.π
    (D.toOneStepDevissage.π.resLE Y' Z' closed_over_smooth)
  restricted_smooth_map : HEq restricted_devissage.toOneStepDevissage.g
    (D.toOneStepDevissage.g.resLE S' Y' smooth_over_base)
  restricted_closed_module : HEq restricted_devissage.toOneStepDevissage.G
    (D.toOneStepDevissage.G.restrict Z'.ι)
  restricted_z : HEq restricted_devissage.z (⟨D.z, mem_closed⟩ : Z'.toScheme)
  restricted_y : HEq restricted_devissage.y (⟨D.y, mem_smooth⟩ : Y'.toScheme)

end OneStepDevissageAt

end AlgebraicGeometry

end
