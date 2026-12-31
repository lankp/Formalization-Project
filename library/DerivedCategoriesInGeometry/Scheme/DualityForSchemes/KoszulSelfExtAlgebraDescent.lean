/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RegularSequence/KoszulSelfExtAlgebraDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.KoszulQuotientDescent
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.KoszulQuotientStructureStalk
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.KoszulSelfExtSquareZero
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraDescent

/-!
# The self-Ext algebra of a Koszul-regular quotient over the quotient

Let `O♯` be a sheaf of commutative rings on a space, `φ : (O♯)ʳ ⟶ O♯` a morphism of sheaves of
modules that generates the sheaf of ideals `𝓘`, `O_X = O♯/𝓘`, and `K` a Koszul complex that resolves
the quotient. The self-Ext sheaves `Ext^n_{O♯}(O_X, O_X)` are annihilated by `𝓘`, so they form a
sheaf of graded `O_X`-algebras under composition. Its degree-one sections have square zero, which
gives the comparison map `⋀ⁱ_{O_X}(Ext^1_{O♯}(O_X, O_X)) ⟶ Ext^i_{O♯}(O_X, O_X)`.

## Main definitions

* `DCAG.RegularSequence.KoszulChainData.homIso`: the `n`-th piece of the self-Ext algebra as an
  internal Hom sheaf to the quotient.
* `DCAG.RegularSequence.KoszulChainData.extSelfAlgebra`: the self-Ext algebra over `O_X`.
* `DCAG.RegularSequence.KoszulChainData.extSelfExteriorAlgebra`: the exterior algebra of its
  degree-one piece.
* `DCAG.RegularSequence.KoszulChainData.extComparison`: the comparison map.

## Main results

* `DCAG.RegularSequence.KoszulChainData.smul_homologyPiece_eq_zero`: `𝓘` annihilates the self-Ext
  algebra.
* `DCAG.RegularSequence.KoszulChainData.squareZero_extSelfAlgebra`: degree-one sections have square
  zero.

## References

* [Stacks Project, Tag 0BQY](https://stacks.math.columbia.edu/tag/0BQY)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite TopologicalSpace
open AlgebraicGeometry HomologicalComplex DCAG.ChainComplex

universe u

namespace DCAG.RegularSequence.KoszulChainData

open DCAG.Sites DCAG.SheafOfModules DCAG.RegularSequence

attribute [local instance] HasDerivedCategory.standard

variable {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X)
  [HasSheafify (Opens.grothendieckTopology ↥X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology ↥X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasWeakSheafify (Opens.grothendieckTopology ↥X) CommRingCat.{u}]
  {r : ℕ}
  {A : SheafOfModules.TensorExteriorSymmetricAlgebras (Opens.grothendieckTopology ↥X)
    (koszulFreeSheaf Rc r)}
  {φ : koszulFreeSheaf Rc r ⟶
    SheafOfModules.unit (toRingCat (Opens.grothendieckTopology ↥X) Rc)}
  (K : KoszulChainData.{u, u, u} A φ) [QuasiIso K.augmentation]

omit [HasSheafify (Opens.grothendieckTopology ↥X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology ↥X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasWeakSheafify (Opens.grothendieckTopology ↥X) CommRingCat.{u}] in
/-- If a section of the structure sheaf annihilates a sheaf of modules, it annihilates every
isomorphic one. -/
theorem smul_eq_zero_of_iso {M N : SheafOfModules.{u} (structureSheaf Rc)} (e : M ≅ N)
    {Y : (Opens ↥X)ᵒᵖ} {a : (structureSheaf Rc).obj.obj Y}
    (h : ∀ n : N.val.obj Y, a • n = 0) (m : M.val.obj Y) : a • m = 0 := by
  have hrt : e.inv.val.app Y (e.hom.val.app Y m) = m :=
    congrFun (congrArg (fun g ↦ ⇑(ConcreteCategory.hom
      ((SheafOfModules.Hom.val g).app Y))) e.hom_inv_id) m
  calc a • m = e.inv.val.app Y (a • e.hom.val.app Y m) := by rw [map_smul, hrt]
    _ = 0 := by rw [h, map_zero]

/-- The `n`-th piece `H^n(SheafHom(K, K))` of the self-Ext algebra is `SheafHom(Kₙ, O_X)`. -/
def homIso (n : ℤ) :=
  (derivedSheafExtIsoHomologyCochain Rc K (cochain Rc K) n).symm ≪≫
    derivedSheafExtMapIso Rc n (Iso.refl _)
      (asIso (DerivedCategory.Q.map (cochainAugmentation Rc K)) ≪≫
        DerivedCategory.Q.mapIso (quotientSingleIso Rc (φ := φ))) ≪≫
    extIsoInternalHom Rc K n

/-- The sheaf of ideals annihilates every piece of the self-Ext algebra. -/
theorem smul_homologyPiece_eq_zero (n : ℤ) (Y : (Opens ↥X)ᵒᵖ)
    (a : (structureSheaf Rc).obj.obj Y)
    (ha : a ∈ RingHom.ker ((quotientRingHom (quotientIdeal Rc φ)).hom.app Y).hom)
    (m : ((homologyGradedAlgebra Rc (cochain Rc K)).piece n).val.obj Y) : a • m = 0 :=
  smul_eq_zero_of_iso Rc (homIso Rc K n)
    (fun t ↦ smulHom_eq_zero_of_mem_idealOfHom φ (K.chain.X n) (quotient Rc (φ := φ))
      (smul_koszulQuotient_eq_zero_of_mem_idealOfHom φ) Y.unop a
      (mem_idealOfHom_of_mem_ker φ Y a ha) t) m

/-- The self-Ext algebra of a Koszul-regular quotient, as a sheaf of graded `O_X`-algebras under
composition. -/
def extSelfAlgebra :=
  haveI : Presheaf.IsLocallySurjective (Opens.grothendieckTopology ↥X)
      (quotientRingHom (quotientIdeal Rc φ)).hom :=
    isLocallySurjective_quotientRingHom_idealOfHom φ
  SheafOfModules.GradedAlgebra.descend (quotientRingHom (quotientIdeal Rc φ))
    (homologyGradedAlgebra Rc (cochain Rc K)) (smul_homologyPiece_eq_zero Rc K)

/-- The degree-one local sections of the self-Ext algebra over `O_X` have square zero. -/
theorem squareZero_extSelfAlgebra :
    SheafOfModules.GradedAlgebra.SquareZero
      (A := extSelfAlgebra Rc K) (𝟙 ((extSelfAlgebra Rc K).piece 1)) :=
  squareZero_id_homologyGradedAlgebra Rc K

/-- The exterior algebra over `O_X` of the first self-Ext sheaf. -/
def extSelfExteriorAlgebra :=
  SheafOfModules.algebras (Opens.grothendieckTopology ↥X) ((extSelfAlgebra Rc K).piece 1)

/-- The comparison map `⋀ⁱ_{O_X}(Ext^1_{O♯}(O_X, O_X)) ⟶ Ext^i_{O♯}(O_X, O_X)` of [Stacks, Tag
0BQY], which takes a wedge of degree-one classes to their composition product. -/
def extComparison (i : ℤ) :=
  ((extSelfExteriorAlgebra Rc K).exterior_isExteriorAlgebra.desc (extSelfAlgebra Rc K)
    (𝟙 ((extSelfAlgebra Rc K).piece 1)) (squareZero_extSelfAlgebra Rc K)).app i

end DCAG.RegularSequence.KoszulChainData
