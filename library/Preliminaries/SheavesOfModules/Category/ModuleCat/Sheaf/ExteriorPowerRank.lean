/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ExteriorPowerRank.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerStalk
public import Preliminaries.ModulesOnSites.Sheaf.FreePowerSheafify
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Preliminaries.ModulesOnSites.Sheaf.FreePowerArbitraryIndex
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.LocallyTrivialInvertible.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SlicePowerRestriction
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorInvertible
public import Preliminaries.SheavesOfModules.DeRham.Complex.DifferentialForms
public import Preliminaries.SheavesOfModules.LocallyFree

/-!
# The rank of an exterior power

## Main definitions

* `DCAG.SheafOfModules.exteriorPowerOverFreeIsoOfIsoFree`: if the restriction of `F` to `U` is free
  on `γ`, then that of the exterior power of degree `n` is free on the subsets of `γ` with `n`
  elements.

## Main results

* `DCAG.SheafOfModules.isFiniteLocallyFreeOfRank_exteriorPower`: the exterior power of degree `n` of
  a finite locally free module of rank `r` is finite locally free of rank `r.choose n`.
* `AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFreeOfRank_exteriorPower`: the exterior power of
  degree `n` of a finite locally free module of rank `r` is finite locally free of rank `r.choose
  n`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe v u₁ u

namespace DCAG.SheafOfModules

variable {C : Type u₁} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  {Osharp : Sheaf J CommRingCat.{u}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}] [HasWeakSheafify J AddCommGrpCat.{u}]
  [∀ U : C, (J.over U).HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [∀ U : C, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ U : C, HasWeakSheafify (J.over U) AddCommGrpCat.{u}]
  {F : _root_.SheafOfModules.{u} (Sheaf.toRingCat J Osharp)}

/-- If the restriction of `F` to `U` is free on `γ`, then that of the exterior power of degree `n`
is free on the subsets of `γ` with `n` elements. -/
noncomputable def exteriorPowerOverFreeIsoOfIsoFree
    (A : _root_.SheafOfModules.TensorExteriorSymmetricAlgebras J F) (U : C) (n : ℕ)
    (γ : Type u) [LinearOrder γ]
    (e : F.over U ≅ _root_.SheafOfModules.free (R := (Sheaf.toRingCat J Osharp).over U) γ) :
    (A.exteriorPower n).over U ≅
      _root_.SheafOfModules.free (R := (Sheaf.toRingCat J Osharp).over U)
        ↥(Set.powersetCard γ n) :=
  let B := _root_.SheafOfModules.algebras (Osharp := Osharp.over U) (J.over U)
    (show _root_.SheafOfModules.{u} (Sheaf.toRingCat (J.over U) (Osharp.over U)) from F.over U)
  (exteriorPowerOverIso F U n A.exterior A.exteriorGenerator A.exterior_isExteriorAlgebra
      B.exterior B.exteriorGenerator B.exterior_isExteriorAlgebra).trans
    (exteriorPowerFreeIsoOfIsoAnyIndex (J.over U) γ n B e)

/-- The exterior power of degree `n` of a finite locally free module of rank `r` is finite locally
free of rank `r.choose n`. -/
@[ega "0 5.5.4" "more general"]
theorem isFiniteLocallyFreeOfRank_exteriorPower
    (A : _root_.SheafOfModules.TensorExteriorSymmetricAlgebras J F) (r n : ℕ)
    [hF : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, v, u₁} F r] :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, v, u₁}
      (A.exteriorPower n) (r.choose n) := by
  classical
  obtain ⟨q, hq, hr⟩ := hF.exists_isFiniteLocallyFreeOfRankData
  let : ∀ i : q.I, LinearOrder ((q.generators i).I) :=
    fun _ ↦ IsWellOrder.linearOrder WellOrderingRel
  have E : ∀ i : q.I, _root_.SheafOfModules.free
      (R := (Sheaf.toRingCat J Osharp).over (q.X i)) ↥(Set.powersetCard ((q.generators i).I) n) ≅
      (A.exteriorPower n).over (q.X i) := fun i ↦
    (exteriorPowerOverFreeIsoOfIsoFree A (q.X i) n ((q.generators i).I)
      (asIso (q.generators i).π).symm).symm
  have hcard : ∀ i : q.I,
      Nonempty (↥(Set.powersetCard ((q.generators i).I) n) ≃ Fin (r.choose n)) := fun i ↦ by
    obtain ⟨e⟩ := hr i
    have : Finite ((q.generators i).I) := Finite.of_equiv _ e.symm
    exact ⟨Finite.equivFinOfCardEq
      (by rw [Set.powersetCard.card, Nat.card_eq_of_equiv_fin e])⟩
  exact ⟨⟨q.I, q.X, q.coversTop, fun i ↦
      ⟨↥(Set.powersetCard ((q.generators i).I) n),
        ((A.exteriorPower n).over (q.X i)).freeHomEquiv (E i).hom,
        by rw [Equiv.symm_apply_apply]; infer_instance⟩⟩,
    ⟨fun i ↦ by
      dsimp only [_root_.SheafOfModules.GeneratingSections.π]
      rw [Equiv.symm_apply_apply]
      infer_instance⟩,
    hcard⟩

end DCAG.SheafOfModules

namespace AlgebraicGeometry.Scheme.Modules

/-- On a scheme, the exterior power of degree `n` of a finite locally free module of rank `r` is
finite locally free of rank `r.choose n`. -/
theorem isFiniteLocallyFreeOfRank_exteriorPower {X : Scheme.{u}} (F : X.Modules) (r n : ℕ)
    [hF : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} F r] :
    SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
      (Scheme.Modules.exteriorPower F n) (r.choose n) :=
  have : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
      (R := Sheaf.toRingCat (_root_.Opens.grothendieckTopology X) X.sheaf) F r := hF
  DCAG.SheafOfModules.isFiniteLocallyFreeOfRank_exteriorPower
    (J := _root_.Opens.grothendieckTopology X) (Osharp := X.sheaf)
    (_root_.SheafOfModules.algebras _ F) r n

/-- **The determinant line bundle.** The top exterior power `⋀^r F` of a sheaf of modules on a
scheme that is finite locally free of rank `r` is invertible: its rank is `binom(r, r) = 1`, and a
sheaf of modules of rank one on a ringed space is invertible
(`DCAG.InvertibleRankOneIff.isInvertible_of_isFiniteLocallyFreeOfRank_one`, [Stacks, Tag 0B8M]). -/
@[ega "0 5.5.4" "Case p=n", sga "6 X 5.1" "special case", sga "6 X 6.2" "special case"]
theorem isInvertible_exteriorPower_self {X : Scheme.{u}} (F : X.Modules) (r : ℕ)
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} F r] :
    DCAG.SheafOfModules.IsInvertible X.sheaf.obj (structureSheaf X.sheaf).property
      (Scheme.Modules.exteriorPower F r) :=
  have : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
      (Scheme.Modules.exteriorPower F r) 1 := by
    simpa only [Nat.choose_self] using isFiniteLocallyFreeOfRank_exteriorPower F r r
  DCAG.RingedSpace.isInvertible_of_isFiniteLocallyFreeOfRank_one X.toRingedSpace _

end AlgebraicGeometry.Scheme.Modules

end
