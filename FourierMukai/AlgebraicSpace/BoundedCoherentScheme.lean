/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.Noetherian
public import FourierMukai.BaseChange.BoundedCoherent.Coherent
public import FourierMukai.BaseChange.BoundedCoherent.Triangulated
public import FourierMukai.Equivalence.Generation
public import FourierMukai.ForMathlib.CategoryTheory.ObjectProperty.Linear
public import FourierMukai.ForStacks.AlgebraicGeometry.Duality.BoundedCoherent
public import FourierMukai.ForStacks.AlgebraicGeometry.Spaces.RepresentedAssociatedModuleLinear
public import StacksFrontier.AlgebraicGeometry.Duality.CompactGeneration.SupportedQuasiCoherent
public import StacksFrontier.AlgebraicGeometry.Duality.ExtensionZeroCoherent.BoundedCoherentTriangulated
public import StacksFrontier.AlgebraicGeometry.Spaces.FiniteEtaleAtlasQuasiSeparated
public import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.RepresentedAffineLiftStep
public import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.SupportedPerfectGeneratorAffine
public import StacksFrontier.AlgebraicGeometry.Spaces.RepresentedCoherentEquivalence
public import StacksFrontier.AlgebraicGeometry.Spaces.RepresentedQuasicoherentDerived
public import StacksFrontier.AlgebraicGeometry.Spaces.SheafOfDifferentialsRepresented

/-!
# `D^b_coh` of a Noetherian scheme and of the algebraic space it represents

Let `T` be a scheme of the big fppf site and `h_T` the algebraic space it represents. The derived
associated-module functor `ε^* : D(𝒪_T) ⥤ D(𝒪_{h_T})`, from the Zariski site of `T` to the small
étale site of `h_T`, is an equivalence on the complexes with quasi-coherent cohomology: this is
[Stacks, Tag 071Q], the small étale site of `h_T` being that of `T`. For `T` Noetherian it restricts
to an equivalence `D^b_coh(T) ⥤ D^b_coh(h_T)` of triangulated categories, which is linear over a
commutative ring `k` when `T` is a scheme over `Spec k`.

## Main definitions

* `FourierMukai.AlgebraicSpace.schemeAssociated`: the functor `ε^* : D(𝒪_T) ⥤ D(𝒪_{h_T})`.
* `FourierMukai.AlgebraicSpace.boundedCoherentAssociated`: the induced functor
  `D^b_coh(T) ⥤ D^b_coh(h_T)`.

## Main results

* `FourierMukai.AlgebraicSpace.dbCoh_schemeAssociated_obj_iff`: an object `E` of `D_qc(T)` is in
  `D^b_coh(T)` if and only if `ε^*E` is in `D^b_coh(h_T)`.
* `FourierMukai.AlgebraicSpace.isEquivalenceOn_schemeAssociated`,
  `FourierMukai.AlgebraicSpace.isEquivalence_boundedCoherentAssociated`,
  `FourierMukai.AlgebraicSpace.isTriangulated_boundedCoherentAssociated`: `ε^*` restricts to an
  equivalence `D^b_coh(T) ⥤ D^b_coh(h_T)`, and the restriction is triangulated.
* `FourierMukai.AlgebraicSpace.linear_schemeAssociated`,
  `FourierMukai.AlgebraicSpace.linear_boundedCoherentAssociated`: the two functors are `k`-linear.

## Implementation notes

`D^b_coh` of a scheme is AxiomMath's `AlgebraicGeometry.BoundedCoherentDerived`, on the Zariski
site; its triangulated structure is AxiomMath's
`AlgebraicGeometry.isTriangulated_boundedCoherentDerived`.

## References

* [Stacks Project, Tag 071Q](https://stacks.math.columbia.edu/tag/071Q)
* [Stacks Project, Tag 08IK](https://stacks.math.columbia.edu/tag/08IK)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open FourierMukai.BaseChange FourierMukai.Equivalence
open FourierMukai.CategoricalPreliminaries

namespace FourierMukai.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} (T : BigFppfOver B S hS)

/-! ### The comparison functor -/

/-- The associated-module functor `ε^*` from the `𝒪_T`-modules to the modules on the small étale
site of `h_T`: AxiomMath's `representedAssociatedModule`, with values in the category whose derived
category is the library's `D`. -/
def schemeAssociatedModule : ((BigFppfOver.toScheme B S hS).obj T).Modules ⥤
    SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS (schemeSpace T)) :=
  representedAssociatedModule B S hS T (schemeSpace T).property

instance : PreservesFiniteLimits (schemeAssociatedModule T) :=
  preservesFiniteLimits_representedAssociatedModule B S hS T (schemeSpace T).property

instance : PreservesFiniteColimits (schemeAssociatedModule T) :=
  preservesFiniteColimits_representedAssociatedModule B S hS T (schemeSpace T).property

instance : (schemeAssociatedModule T).Additive :=
  additive_representedAssociatedModule B S hS T (schemeSpace T).property

/-- The derived associated-module functor `ε^* : D(𝒪_T) ⥤ D(𝒪_{h_T})` of the algebraic space
represented by a scheme `T`: AxiomMath's `representedDerivedAssociatedModule`, with values in the
library's `D`. -/
def schemeAssociated : DerivedCategory ((BigFppfOver.toScheme B S hS).obj T).Modules ⥤
    D B S hS (schemeSpace T) :=
  representedDerivedAssociatedModule B S hS T

instance : (schemeAssociated T).CommShift ℤ :=
  commShift_representedDerivedAssociatedModule B S hS T

instance : (schemeAssociated T).IsTriangulated :=
  isTriangulated_representedDerivedAssociatedModule B S hS T

/-- The cohomology sheaves of `ε^*E` are the associated modules of those of `E`: AxiomMath's
`CategoryTheory.Functor.mapDerivedCategoryHomologyIso` for the exact functor `ε^*`. -/
def schemeAssociatedHomologyIso (n : ℤ) :
    schemeAssociated T ⋙ DerivedCategory.homologyFunctor
        (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS (schemeSpace T))) n ≅
      DerivedCategory.homologyFunctor _ n ⋙ schemeAssociatedModule T :=
  (schemeAssociatedModule T).mapDerivedCategoryHomologyIso n

/-- **`ε^* : D(𝒪_T) ⥤ D(𝒪_{h_T})` is `k`-linear**, for a commutative ring `k` and a scheme `T` over
a scheme `P` over `Spec k` (`AlgebraicGeometry.Space.linear_representedAssociatedModule`). -/
theorem linear_schemeAssociated (k : Type u) [CommRing k] {P : BigFppfOver B S hS}
    (p : (BigFppfOver.toScheme B S hS).obj P ⟶ Spec (.of k)) (q : T ⟶ P) :
    letI : Linear k ((BigFppfOver.toScheme B S hS).obj T).Modules :=
      AlgebraicGeometry.modulesLinear k (Over.mk ((BigFppfOver.toScheme B S hS).map q ≫ p))
    letI := modulesLinearOver k p (schemeSpaceMap q)
    (schemeAssociated T).Linear k :=
  letI : Linear k ((BigFppfOver.toScheme B S hS).obj T).Modules :=
    AlgebraicGeometry.modulesLinear k (Over.mk ((BigFppfOver.toScheme B S hS).map q ≫ p))
  letI := modulesLinearOver k p (schemeSpaceMap q)
  have : (schemeAssociatedModule T).Linear k := linear_representedAssociatedModule T k p q
  inferInstanceAs ((schemeAssociatedModule T).mapDerivedCategory.Linear k)

/-! ### Bounded complexes with coherent cohomology -/

/-- The equivalence `D_qc(T) ≌ D_qc(h_T)` of [Stacks, Tag 071Q], AxiomMath's
`representedQuasicoherentDerivedEquivalence`, is `ε^*` on underlying objects. -/
def representedQuasicoherentEquivalenceFunctorCompιIso :
    (representedQuasicoherentDerivedEquivalence B S hS T).functor ⋙ (Dqc (schemeSpace T)).ι ≅
      (DerivedCategoryB.derivedCategoryB (SheafOfModules.isQuasicoherent
        ((BigFppfOver.toScheme B S hS).obj T).ringCatSheaf)).ι ⋙ schemeAssociated T :=
  Functor.isoWhiskerLeft
    (DerivedCategoryB.derivedCategoryB (SheafOfModules.isQuasicoherent
      ((BigFppfOver.toScheme B S hS).obj T).ringCatSheaf)).ι
    (Stacks.DerivedQCoh.mapDerivedCategoryCompIso
      (SmallEtale.associatedModuleOfSheaf (associatedBigEtaleSite B)
        ((BigFppfOver.toScheme B S hS).obj T) T.left.property)
      (representedSmallEtaleModuleEquivalence B S hS T).functor
      (SmallEtale.associatedModuleOfSheaf (associatedBigEtaleSite B)
        ((BigFppfOver.toScheme B S hS).obj T) T.left.property ⋙
          (representedSmallEtaleModuleEquivalence B S hS T).functor)
      (Iso.refl _))

variable [IsNoetherian ((BigFppfOver.toScheme B S hS).obj T)]

/-- **An object `E` of `D_qc(T)` is in `D^b_coh(T)` if and only if `ε^*E` is in `D^b_coh(h_T)`**,
for a Noetherian scheme `T`. By [Stacks, Tag 08IK] (`BaseChange.dbCoh_iff_of_isNoetherian`),
`D^b_coh(h_T)` consists of the bounded complexes with coherent cohomology sheaves. On cohomology
sheaves the statement is AxiomMath's
`AlgebraicGeometry.Space.isZero_representedAssociatedModule_iff` and
`AlgebraicGeometry.Space.isCoherent_representedQuasicoherentSchemeEquivalence_iff`. -/
theorem dbCoh_schemeAssociated_obj_iff
    (E : DerivedCategory ((BigFppfOver.toScheme B S hS).obj T).Modules)
    (hE : Stacks.Duality.derivedQuasiCoherent ((BigFppfOver.toScheme B S hS).obj T) E) :
    DbCoh (schemeSpace T) ((schemeAssociated T).obj E) ↔
      boundedCoherentDerived ((BigFppfOver.toScheme B S hS).obj T) E := by
  have hzero (n : ℤ) :=
    have : ((DerivedCategory.homologyFunctor ((BigFppfOver.toScheme B S hS).obj T).Modules n).obj
      E).IsQuasicoherent := hE n
    ((schemeAssociatedHomologyIso T n).app E).isZero_iff.trans
      (isZero_representedAssociatedModule_iff B S hS T _)
  have hcoh (n : ℤ) := ((isCoherent.{u, u} B S hS (schemeSpace T).1
    (schemeSpace T).2).prop_iff_of_iso ((schemeAssociatedHomologyIso T n).app E)).trans
      (isCoherent_representedQuasicoherentSchemeEquivalence_iff B S hS T ⟨_, hE n⟩)
  exact (dbCoh_iff_of_isNoetherian
    (isNoetherian_yoneda_of_isNoetherian T) _).trans <|
      and_congr (and_congr (exists_congr fun _ ↦ forall₂_congr fun n _ ↦ hzero n)
        (exists_congr fun _ ↦ forall₂_congr fun n _ ↦ hzero n)) (forall_congr' hcoh)

/-- **`ε^*` restricts to an equivalence `D^b_coh(T) ⥤ D^b_coh(h_T)`**, for a Noetherian scheme `T`:
the restriction of the equivalence `D_qc(T) ≌ D_qc(h_T)` of [Stacks, Tag 071Q], AxiomMath's
`AlgebraicGeometry.Space.representedQuasicoherentDerivedEquivalence`, to the bounded complexes with
coherent cohomology (`dbCoh_schemeAssociated_obj_iff`). -/
theorem isEquivalenceOn_schemeAssociated :
    IsEquivalenceOn (boundedCoherentDerived ((BigFppfOver.toScheme B S hS).obj T))
      (DbCoh (schemeSpace T)) (schemeAssociated T) := by
  let e := representedQuasicoherentDerivedEquivalence B S hS T
  have hle := boundedCoherentDerived_le_isQuasicoherent ((BigFppfOver.toScheme B S hS).obj T)
  let i : ObjectProperty.ιOfLE hle ⋙ e.functor ⋙ (Dqc (schemeSpace T)).ι ≅
      (boundedCoherentDerived ((BigFppfOver.toScheme B S hS).obj T)).ι ⋙ schemeAssociated T :=
    Functor.isoWhiskerLeft (ObjectProperty.ιOfLE hle)
      (representedQuasicoherentEquivalenceFunctorCompιIso T)
  let hi : (ObjectProperty.ιOfLE hle ⋙ e.functor ⋙ (Dqc (schemeSpace T)).ι).FullyFaithful :=
    (ObjectProperty.fullyFaithfulιOfLE hle).comp
      (e.fullyFaithfulFunctor.comp (Dqc (schemeSpace T)).fullyFaithfulι)
  have := (hi.ofIso i).faithful
  have := (hi.ofIso i).full
  refine isEquivalenceOn_iff.2 ⟨⟨fun E hE ↦
    (dbCoh_schemeAssociated_obj_iff T E (hle E hE)).2 hE, inferInstance, inferInstance⟩,
      fun N hN ↦ ?_⟩
  let E := e.inverse.obj ⟨N, dbCoh_le_dqc N hN⟩
  let a : N ≅ (schemeAssociated T).obj E.obj :=
    (Dqc (schemeSpace T)).ι.mapIso (e.counitIso.app ⟨N, dbCoh_le_dqc N hN⟩).symm ≪≫
      (representedQuasicoherentEquivalenceFunctorCompιIso T).app E
  exact ⟨E.obj, (dbCoh_schemeAssociated_obj_iff T E.obj E.property).1
    ((DbCoh (schemeSpace T)).prop_of_iso a hN), ⟨a⟩⟩

/-- The functor `D^b_coh(T) ⥤ D^b_coh(h_T)` induced by `ε^*`, for a Noetherian scheme `T`. -/
def boundedCoherentAssociated : BoundedCoherentDerived ((BigFppfOver.toScheme B S hS).obj T) ⥤
    (DbCoh (schemeSpace T)).FullSubcategory :=
  (DbCoh (schemeSpace T)).lift
    ((boundedCoherentDerived ((BigFppfOver.toScheme B S hS).obj T)).ι ⋙ schemeAssociated T)
    fun E ↦ (isEquivalenceOn_schemeAssociated T).fullyFaithfulOn.1 E.obj E.property

/-- **`D^b_coh(T) ⥤ D^b_coh(h_T)` is an equivalence**, for a Noetherian scheme `T`
(`isEquivalenceOn_schemeAssociated`). -/
instance isEquivalence_boundedCoherentAssociated : (boundedCoherentAssociated T).IsEquivalence :=
  (isEquivalenceOn_schemeAssociated T).2

/-- The functor `D^b_coh(T) ⥤ D^b_coh(h_T)` commutes with the shifts, as `ε^*` does. -/
instance instCommShiftBoundedCoherentAssociated : (boundedCoherentAssociated T).CommShift ℤ :=
  ObjectProperty.commShiftLift _ _ _

/-- The functor `D^b_coh(T) ⥤ D^b_coh(h_T)` is triangulated, as `ε^*` is. -/
instance isTriangulated_boundedCoherentAssociated :
    (boundedCoherentAssociated T).IsTriangulated :=
  ObjectProperty.isTriangulated_lift _ _ _

/-- **The equivalence `D^b_coh(T) ⥤ D^b_coh(h_T)` is `k`-linear**, for a commutative ring `k` and a
Noetherian scheme `T` over a scheme `P` over `Spec k`. -/
theorem linear_boundedCoherentAssociated (k : Type u) [CommRing k] {P : BigFppfOver B S hS}
    (p : (BigFppfOver.toScheme B S hS).obj P ⟶ Spec (.of k)) (q : T ⟶ P) :
    letI : Linear k ((BigFppfOver.toScheme B S hS).obj T).Modules :=
      AlgebraicGeometry.modulesLinear k (Over.mk ((BigFppfOver.toScheme B S hS).map q ≫ p))
    letI := modulesLinearOver k p (schemeSpaceMap q)
    (boundedCoherentAssociated T).Linear k :=
  letI : Linear k ((BigFppfOver.toScheme B S hS).obj T).Modules :=
    AlgebraicGeometry.modulesLinear k (Over.mk ((BigFppfOver.toScheme B S hS).map q ≫ p))
  letI := modulesLinearOver k p (schemeSpaceMap q)
  have := linear_schemeAssociated T k p q
  ObjectProperty.linear_lift _ _ _ k

end FourierMukai.AlgebraicSpace
