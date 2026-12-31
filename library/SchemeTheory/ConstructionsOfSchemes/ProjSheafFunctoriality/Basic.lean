/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjSheafFunctoriality/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Ideal.IdempotentFG
public import Preliminaries.CommutativeAlgebra.Spectrum.Prime.Topology
public import Preliminaries.CommutativeAlgebra.ProjectiveSpectrum.Topology
public import Preliminaries.CommutativeAlgebra.Module.Localization.Exactness
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.DegreeZero.AtPrime
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.ENatToNat
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Module.LocalizedModule.Away
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjStructureSheaf
public import SchemeTheory.ConstructionsOfSchemes.GradedLocalization.ModuleMaps

/-!
# Functoriality of the sheaf associated to a graded module

Let `𝒮` be a nonnegatively graded ring. A linear map `φ : M →ₗ[S] N` of `ℤ`-graded modules which
preserves degrees induces a morphism `M̃ ⟶ Ñ` of the associated sheaves on `Proj`, on each fibre the
localization of `φ`. This is a functor on the category of graded modules.

## Main definitions

* `GradedModuleCat`: the `ℤ`-graded modules over a nonnegatively graded ring, with a decomposition
  into homogeneous pieces.
* `moduleSectionsMap`: the map on sections of the associated sheaves induced by a degree-preserving
  linear map `φ`.
* `associatedModuleSheafMap`: the morphism of associated sheaves on `Proj(S)` induced by a
  degree-preserving linear map `φ`.
* `associatedModuleSheafFunctor`: the functor `M ↦ M̃` from graded `S`-modules to sheaves of modules
  on `Proj(S)`.

## Main results

* `associatedModuleSheafMap_id`: the identity induces the identity of the associated sheaf.
* `associatedModuleSheafMap_comp`: a composite of degree-preserving maps induces the composite of
  the morphisms of associated sheaves.

## References

* [Stacks Project, Tag 01M7](https://stacks.math.columbia.edu/tag/01M7)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite TopCat DirectSum
open AlgebraicGeometry
open DCAG.GradedLocalization

namespace DCAG.AlgebraicGeometry.ProjSheafFunctoriality

universe u v w t t'

attribute [local instance] ProjectiveSpectrum.isPrime
attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
attribute [local instance_reducible] ProjectiveSpectrum.top

/-- The `ℤ`-graded modules over a nonnegatively graded ring, with a decomposition into homogeneous
pieces. -/
structure GradedModuleCat {S : Type u} {σ : Type w} [CommRing S]
    [SetLike σ S] [AddSubgroupClass σ S] (𝒮 : ℕ → σ) [GradedRing 𝒮] where
  /-- The underlying `S`-module. -/
  carrier : Type v
  [addCommGroup : AddCommGroup carrier]
  [module : Module S carrier]
  /-- The chosen grading of the carrier by the integers. -/
  grade : ℤ → AddSubgroup carrier
  [decomposition : Decomposition grade]
  [gradedSMul : SetLike.GradedSMul 𝒮 grade]

namespace GradedModuleCat

attribute [instance] addCommGroup module decomposition gradedSMul

/-- A morphism of graded modules: a linear map which sends each homogeneous piece into the piece of
the same degree. -/
structure Hom {S : Type u} {σ : Type w} [CommRing S]
    [SetLike σ S] [AddSubgroupClass σ S] {𝒮 : ℕ → σ} [GradedRing 𝒮]
    (M N : GradedModuleCat.{u, v, w} 𝒮) where
  /-- The underlying linear map. -/
  toLinearMap : M.carrier →ₗ[S] N.carrier
  /-- The map preserves every degree. -/
  map_grade : ∀ i (m : M.carrier), m ∈ M.grade i → toLinearMap m ∈ N.grade i

/-- The category of graded modules and degree-preserving linear maps. -/
instance {S : Type u} {σ : Type w} [CommRing S]
    [SetLike σ S] [AddSubgroupClass σ S] {𝒮 : ℕ → σ} [GradedRing 𝒮] :
    Category (GradedModuleCat.{u, v, w} 𝒮) where
  Hom := Hom
  id M := ⟨LinearMap.id, fun _ _ hm ↦ hm⟩
  comp f g := ⟨g.toLinearMap.comp f.toLinearMap,
    fun i m hm ↦ g.map_grade i _ (f.map_grade i m hm)⟩
  id_comp := by intro X Y f; cases f; rfl
  comp_id := by intro X Y f; cases f; rfl
  assoc := by intro W X Y Z f g h; cases f; cases g; cases h; rfl

end GradedModuleCat

variable {S : Type u} {M N : Type v} {σ : Type w} {τ : Type t} {υ : Type t'}
  [CommRing S] [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
  [SetLike σ S] [AddSubgroupClass σ S] (𝒮 : ℕ → σ) [GradedRing 𝒮]
  [SetLike τ M] [AddSubgroupClass τ M] (𝒨 : ℤ → τ) [Decomposition 𝒨]
  [SetLike.GradedSMul 𝒮 𝒨]
  [SetLike υ N] [AddSubgroupClass υ N] (𝒩 : ℤ → υ) [Decomposition 𝒩]
  [SetLike.GradedSMul 𝒮 𝒩]

/-- The map on sections of the associated sheaves induced by a degree-preserving linear map `φ`: at
each point it is the localization of `φ`. -/
noncomputable def moduleSectionsMap (φ : M →ₗ[S] N) (hφ : ∀ i (m : M), m ∈ 𝒨 i → φ m ∈ 𝒩 i)
    (U : Opens (ProjectiveSpectrum.top 𝒮)) (a : ProjectiveSpectrum.Proj.moduleSections 𝒮 𝒨 U) :
    ProjectiveSpectrum.Proj.moduleSections 𝒮 𝒩 U :=
  ⟨fun x ↦ LocalizedModule.map x.1.asHomogeneousIdeal.toIdeal.primeCompl φ (a.1 x), fun x ↦ by
    obtain ⟨V, hxV, i, n, m, s, hm, hs, hn, ha⟩ := a.2 x
    exact ⟨V, hxV, i, n, φ m, s, hφ n m hm, hs, hn, fun y ↦
      (congrArg (LocalizedModule.map y.1.asHomogeneousIdeal.toIdeal.primeCompl φ) (ha y)).trans
        (LocalizedModule.map_mk _ φ m ⟨s, hn y⟩)⟩⟩

/-- The morphism of associated sheaves on `Proj(S)` induced by a degree-preserving linear map `φ`.
On the fibre at a homogeneous prime it is the localization of `φ`. -/
noncomputable def associatedModuleSheafMap (φ : M →ₗ[S] N)
    (hφ : ∀ i (m : M), m ∈ 𝒨 i → φ m ∈ 𝒩 i) :
    ProjectiveSpectrum.Proj.associatedModuleSheaf 𝒮 𝒨 ⟶
      ProjectiveSpectrum.Proj.associatedModuleSheaf 𝒮 𝒩 := by
  refine ⟨{ app := fun U ↦ ?_, naturality := ?_ }⟩
  · letI : Module (((ProjectiveSpectrum.Proj.structureSheaf 𝒮).obj ⋙
        forget₂ CommRingCat.{u} RingCat.{u}).obj U)
        ((ProjectiveSpectrum.Proj.modulePresheaf 𝒮 𝒨).obj U) :=
      ProjectiveSpectrum.Proj.modulePresheafModule 𝒮 𝒨 U
    letI : Module (((ProjectiveSpectrum.Proj.structureSheaf 𝒮).obj ⋙
        forget₂ CommRingCat.{u} RingCat.{u}).obj U)
        ((ProjectiveSpectrum.Proj.modulePresheaf 𝒮 𝒩).obj U) :=
      ProjectiveSpectrum.Proj.modulePresheafModule 𝒮 𝒩 U
    exact ModuleCat.ofHom
      { toFun := moduleSectionsMap 𝒮 𝒨 𝒩 φ hφ U.unop
        map_add' := fun a b ↦ Subtype.ext (funext fun x ↦ map_add _ (a.1 x) (b.1 x))
        map_smul' := fun r a ↦ Subtype.ext (funext fun x ↦
          (LocalizedModule.map x.1.asHomogeneousIdeal.toIdeal.primeCompl φ).map_smul
            (HomogeneousLocalization.val (r.1 x)) (a.1 x)) }
  · intro U V i
    rfl

omit [Decomposition 𝒨] [Decomposition 𝒩] in
/-- The value of the image of a section `a` under `associatedModuleSheafMap` at a point is the image
of the value of `a` under the localization of `φ`. -/
theorem associatedModuleSheafMap_val_app_apply (φ : M →ₗ[S] N)
    (hφ : ∀ i (m : M), m ∈ 𝒨 i → φ m ∈ 𝒩 i) (U : Opens (ProjectiveSpectrum.top 𝒮))
    (a : (ProjectiveSpectrum.Proj.associatedModuleSheaf 𝒮 𝒨).val.obj (op U)) (x : U) :
    ((associatedModuleSheafMap 𝒮 𝒨 𝒩 φ hφ).val.app (op U) a).1 x =
      LocalizedModule.map x.1.asHomogeneousIdeal.toIdeal.primeCompl φ (a.1 x) :=
  rfl

omit [Decomposition 𝒨] in
/-- [Stacks, Tag 01M7] The identity induces the identity of the associated sheaf. -/
theorem associatedModuleSheafMap_id :
    associatedModuleSheafMap 𝒮 𝒨 𝒨 (LinearMap.id : M →ₗ[S] M)
      (fun _ _ hm ↦ hm) = 𝟙 _ := by
  ext U a
  apply Subtype.ext
  funext x
  exact DFunLike.congr_fun (IsLocalizedModule.map_id x.1.asHomogeneousIdeal.toIdeal.primeCompl
    (LocalizedModule.mkLinearMap x.1.asHomogeneousIdeal.toIdeal.primeCompl M)) (a.1 x)

omit [Decomposition 𝒨] [Decomposition 𝒩] in
/-- [Stacks, Tag 01M7] A composite of degree-preserving maps induces the composite of the morphisms
of associated sheaves. -/
theorem associatedModuleSheafMap_comp
    {P : Type v} [AddCommGroup P] [Module S P]
    {ρ : Type*} [SetLike ρ P] [AddSubgroupClass ρ P]
    (𝒬 : ℤ → ρ) [SetLike.GradedSMul 𝒮 𝒬]
    (φ : M →ₗ[S] N) (hφ : ∀ i (m : M), m ∈ 𝒨 i → φ m ∈ 𝒩 i)
    (ψ : N →ₗ[S] P) (hψ : ∀ i (n : N), n ∈ 𝒩 i → ψ n ∈ 𝒬 i) :
    associatedModuleSheafMap 𝒮 𝒨 𝒬 (ψ.comp φ)
      (fun i m hm ↦ hψ i (φ m) (hφ i m hm)) =
    associatedModuleSheafMap 𝒮 𝒨 𝒩 φ hφ ≫
      associatedModuleSheafMap 𝒮 𝒩 𝒬 ψ hψ := by
  ext U a
  apply Subtype.ext
  funext x
  exact DFunLike.congr_fun
    (IsLocalizedModule.map_comp' x.1.asHomogeneousIdeal.toIdeal.primeCompl
      (LocalizedModule.mkLinearMap x.1.asHomogeneousIdeal.toIdeal.primeCompl M)
      (LocalizedModule.mkLinearMap x.1.asHomogeneousIdeal.toIdeal.primeCompl N)
      (LocalizedModule.mkLinearMap x.1.asHomogeneousIdeal.toIdeal.primeCompl P)
      φ ψ) _

/-- [Stacks, Tag 01M7] The functor `M ↦ M̃` from graded `S`-modules to sheaves of modules on
`Proj(S)`. -/
noncomputable def associatedModuleSheafFunctor :
    GradedModuleCat.{u, v, w} 𝒮 ⥤
      SheafOfModules.{max u v}
        ((sheafCompose (Opens.grothendieckTopology (ProjectiveSpectrum.top 𝒮))
          (forget₂ CommRingCat.{u} RingCat.{u})).obj
            (ProjectiveSpectrum.Proj.structureSheaf 𝒮)) where
  obj X := ProjectiveSpectrum.Proj.associatedModuleSheaf 𝒮 X.grade
  map {X Y} f := associatedModuleSheafMap 𝒮 X.grade Y.grade f.toLinearMap f.map_grade
  map_id X := associatedModuleSheafMap_id 𝒮 X.grade
  map_comp {X Y Z} f g := associatedModuleSheafMap_comp 𝒮
    X.grade Y.grade Z.grade f.toLinearMap f.map_grade g.toLinearMap g.map_grade

end DCAG.AlgebraicGeometry.ProjSheafFunctoriality

end
