/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/PureModules/Purity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Images
public import SchemeTheory.Divisors.AssociatedPoints.Quasicoherent
public import SchemeTheory.MoreOnFlatness.PureModules.Impurities
public import SchemeTheory.MoreOnMorphisms.Flatness.EtaleNeighborhood
public import SchemeTheory.MorphismsOfSchemes.AffineQcohPushforward.Basic

/-!
# Purity along a fibre and relative purity

Let `ℱ` be a quasi-coherent module of finite type on a scheme `X` of finite type over `S`.
It is pure along the fibre over `s` if there is no impurity over an elementary étale neighbourhood
of `s`, and universally pure if there is no impurity over any base change.

## Main definitions

* `AlgebraicGeometry.IsPureAlong`, `AlgebraicGeometry.IsUniversallyPureAlong`: purity along the
  fibre over a point.
* `AlgebraicGeometry.IsPureRelative`, `AlgebraicGeometry.IsUniversallyPureRelative`: purity along
  all fibres.
* `AlgebraicGeometry.IsSchemePureAlong`, `AlgebraicGeometry.IsSchemePureRelative`: purity of the
  structure sheaf.

## Main results

* `AlgebraicGeometry.structureSheaf_isFiniteType`: the structure sheaf is a module of finite type.

## References

* [Stacks Project, Tag 05J4](https://stacks.math.columbia.edu/tag/05J4)
-/

@[expose] public noncomputable section

open CategoryTheory

namespace AlgebraicGeometry

universe u

/-- The structure sheaf, as a module over itself, is free on one generator. -/
noncomputable abbrev structureSheafFreeIso (X : Scheme.{u}) :
    SheafOfModules.free (R := X.ringCatSheaf) PUnit.{u + 1} ≅
      SheafOfModules.unit.{u} X.ringCatSheaf :=
  Limits.coproductUniqueIso (fun _ : PUnit.{u + 1} ↦ SheafOfModules.unit.{u} X.ringCatSheaf)

/-- The forward morphism of `structureSheafFreeIso X` is an isomorphism. -/
instance (X : Scheme.{u}) : IsIso (structureSheafFreeIso X).hom :=
  (structureSheafFreeIso X).isIso_hom

/-- The forward morphism of `structureSheafFreeIso X` is an epimorphism. -/
instance (X : Scheme.{u}) : Epi (structureSheafFreeIso X).hom := by infer_instance

/-- The generating section of the structure sheaf as a module over itself. -/
noncomputable abbrev structureSheafGenerators (X : Scheme.{u}) :
    (SheafOfModules.unit.{u} X.ringCatSheaf).GeneratingSections :=
  (SheafOfModules.free.generatingSections (R := X.ringCatSheaf) PUnit.{u + 1}).ofEpi
    (structureSheafFreeIso X).hom

/-- The canonical generating sections of the structure sheaf are of finite type. -/
instance (X : Scheme.{u}) : (structureSheafGenerators X).IsFiniteType where
  finite := by
    change Finite PUnit.{u + 1}
    infer_instance

/-- The structure sheaf of a scheme is a module of finite type over itself. -/
theorem structureSheaf_isFiniteType (X : Scheme.{u}) :
    (SheafOfModules.unit.{u} X.ringCatSheaf).IsFiniteType := by
  let G := structureSheafGenerators X
  have _ : G.IsFiniteType := inferInstance
  let q := G.localGeneratorsData
  refine { exists_localGeneratorsData := ⟨q, ?_⟩ }
  constructor
  intro i
  constructor
  dsimp only [q, SheafOfModules.GeneratingSections.localGeneratorsData]
  change Finite G.I
  infer_instance

/-- The module is pure along the fibre over the chosen point: there is no impurity over an
elementary étale neighbourhood of that point. -/
@[stacks 05J4 "part (1)"]
abbrev IsPureAlong (P : PrePureSituation.{u}) : Prop :=
  ∀ (D : ImpurityDiagram P) (h : Etale D.g),
    EtaleNeighborhood.IsElementary
        ({ scheme := D.T
           point := D.t
           toBase := D.g
           etale_toBase := h
           map_point := D.mapsToChosenPoint } : EtaleNeighborhood P.S P.s) →
      ¬ IsImpurity P D

/-- A module is pure along the fibre over the chosen point if and only if there is no impurity over
an étale morphism that is trivial on the residue fields at the chosen points. -/
theorem isPureAlong_iff {P : PrePureSituation.{u}} :
    IsPureAlong P ↔ ∀ D : ImpurityDiagram P, Etale D.g → IsIso (D.g.residueFieldMap D.t) →
      ¬ IsImpurity P D :=
  forall_congr' fun D ↦ forall_congr' fun h ↦ imp_congr_left <|
    EtaleNeighborhood.isElementary_iff
      { scheme := D.T, point := D.t, toBase := D.g, etale_toBase := h,
        map_point := D.mapsToChosenPoint }

/-- The module is universally pure along the fibre over the chosen point: there is no impurity over
any base change. -/
@[stacks 05J4 "part (2)"]
abbrev IsUniversallyPureAlong (P : PrePureSituation.{u}) : Prop :=
  ∀ D : ImpurityDiagram P, ¬ IsImpurity P D

/-- The scheme `X` is pure along the fibre over `s`: its structure sheaf is. -/
@[stacks 05J4 "part (3)"]
abbrev IsSchemePureAlong {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] [QuasiCompact f] (s : S) : Prop :=
  IsPureAlong
    ({ S := S
       X := X
       f := f
       F := SheafOfModules.unit.{u} X.ringCatSheaf
       isFiniteType := structureSheaf_isFiniteType X
       isQuasicoherent := DCAG.AlgebraicGeometry.AffineQcohPushforward.isQuasicoherent_unit X
       s := s } : PrePureSituation)

/-- The module is universally pure relative to `S`: it is so along every fibre. -/
@[stacks 05J4 "part (4)"]
abbrev IsUniversallyPureRelative {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] [QuasiCompact f] (F : X.Modules)
    [F.IsFiniteType] [F.IsQuasicoherent] : Prop :=
  ∀ s : S, IsUniversallyPureAlong
    ({ S := S
       X := X
       f := f
       F := F
       s := s } : PrePureSituation)

/-- The module is pure relative to `S`: it is so along every fibre. -/
@[stacks 05J4 "part (5)"]
abbrev IsPureRelative {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] [QuasiCompact f] (F : X.Modules)
    [F.IsFiniteType] [F.IsQuasicoherent] : Prop :=
  ∀ s : S, IsPureAlong
    ({ S := S
       X := X
       f := f
       F := F
       s := s } : PrePureSituation)

/-- The scheme `X` is pure relative to `S`: its structure sheaf is. -/
@[stacks 05J4 "part (6)"]
abbrev IsSchemePureRelative {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] [QuasiCompact f] : Prop :=
  ∀ s : S, IsSchemePureAlong f s

end AlgebraicGeometry
