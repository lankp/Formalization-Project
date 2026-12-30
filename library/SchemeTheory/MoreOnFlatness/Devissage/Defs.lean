/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Devissage/ElementaryDevissage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: split in two; reduced to the declarations that this library needs; names of
modules.
-/
module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Scheme
public import Preliminaries.Fields.PurelyTranscendental
public import Preliminaries.SheavesOfModules.Morphisms.Support.Defs
public import Preliminaries.Topology.Dimension.Krull
public import SchemeTheory.MoreOnMorphisms.Flatness.EtaleNeighborhood
public import SchemeTheory.MorphismsOfSchemes.FinitePresentationPoint

/-!
# Elementary dévissages
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- **Stacks Project, Tag 057S.** An *elementary dévissage* of a finite-type quasi-coherent
module `F` along `f : X ⟶ S` at a point `x` of the support of its fibre: elementary étale
neighbourhoods `U` of `(X, x)` and `V` of `(S, f x)`, a finitely presented closed immersion
`i : Z ⟶ U` with a module `G` whose direct image is the pullback of `F`, and a factorisation of
`Z ⟶ V` as a finite morphism to a smooth `V`-scheme `Y` with geometrically integral fibres.

The data are recorded as a structure rather than existentially quantified so that later
statements can refer to one chosen construction. -/
structure ElementaryDevissage {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules) (x : X)
    (hx : f.asFiber x ∈
      SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι (f x))).obj F)) where
  /-- The relative dimension of the smooth morphism. -/
  n : ℕ
  /-- It is the local dimension of the support of the fibre module at `x`. -/
  dimension : topologicalKrullDimAt
    (SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι (f x))).obj F))
      ⟨f.asFiber x, hx⟩ = n
  /-- The elementary étale neighbourhood of the source. -/
  U : EtaleNeighborhood X x
  /-- The elementary étale neighbourhood of the base. -/
  V : EtaleNeighborhood S (f x)
  elementary_U : U.IsElementary
  elementary_V : V.IsElementary
  /-- The closed subscheme of the source neighbourhood carrying the module. -/
  Z : Scheme.{u}
  /-- The smooth scheme over the base neighbourhood. -/
  Y : Scheme.{u}
  /-- The structure morphism of the source neighbourhood over the base neighbourhood. -/
  toBase : U.scheme ⟶ V.scheme
  /-- The closed immersion. -/
  i : Z ⟶ U.scheme
  /-- The finite morphism. -/
  π : Z ⟶ Y
  /-- The smooth morphism. -/
  h : Y ⟶ V.scheme
  /-- The distinguished point of the closed subscheme. -/
  z : Z
  /-- The module on the closed subscheme. -/
  G : Z.Modules
  commutes_base : U.toBase ≫ f = toBase ≫ V.toBase
  commutes_closed : i ≫ toBase = π ≫ h
  point_closed : i z = U.point
  point_base : h (π z) = V.point
  affine_U : IsAffine U.scheme
  affine_V : IsAffine V.scheme
  affine_Z : IsAffine Z
  affine_Y : IsAffine Y
  closedImmersion : IsClosedImmersion i
  finitePresentation : FinitePresentation i
  /-- The direct image of the module is the pullback of `F`. -/
  sheafIso : (Scheme.Modules.pushforward i).obj G ≅
    (Scheme.Modules.pullback U.toBase).obj F
  finiteType_G : G.IsFiniteType
  quasicoherent_G : G.IsQuasicoherent
  finite_π : IsFinite π
  singleton_fiber : ∀ z' : Z, π z' = π z ↔ z' = z
  /-- The residue field of `Y` at `π z` is purely transcendental over the residue field of the
  base neighbourhood at its point. -/
  pureTranscendental :
    letI : Algebra (V.scheme.residueField V.point) (Y.residueField (π z)) :=
      ((V.scheme.residueFieldCongr point_base).inv ≫ h.residueFieldMap (π z)).hom.toAlgebra
    PurelyTranscendental (V.scheme.residueField V.point) (Y.residueField (π z))
  /-- The morphism `h : Y ⟶ V` is smooth of relative dimension `n`. -/
  smooth : SmoothOfRelativeDimension n h
  /-- Every fibre of `h : Y ⟶ V` is geometrically integral. -/
  integral_fibers : ∀ s' : V.scheme, GeometricallyIntegral (h.fiberToSpecResidueField s')

end AlgebraicGeometry

end
