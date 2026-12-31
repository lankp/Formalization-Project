/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/ExtFromStrictlyPerfectResolution.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedSheafExt
public import Preliminaries.CohomologyOfSheaves.InternalHom.StrictlyPerfectHomRepresentation

/-!
# Ext sheaves from a strictly perfect resolution

Let `P ⟶ K` be a quasi-isomorphism of complexes of modules on a ringed space, with `P` strictly
perfect. For every complex `M`, the Ext sheaf `Ext^n(K, M)` is the cohomology sheaf of degree `n` of
the internal Hom complex `SheafHom^•(P, M)`.

## Main definitions

* `DCAG.SheafOfModules.derivedSheafExtIsoHomologyOfResolution`: the isomorphism.

## References

* [Stacks Project, Tag 08DM](https://stacks.math.columbia.edu/tag/08DM)
* [Stacks Project, Tag 08DI](https://stacks.math.columbia.edu/tag/08DI)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace

universe u

attribute [local implicit_reducible] CategoryTheory.sheafCompose

namespace DCAG.SheafOfModules

attribute [local instance] HasDerivedCategory.standard

variable {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X)
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The isomorphism of Ext sheaves `Ext^n_{O_X}(K, L) ≅ Ext^n_{O_X}(K', L')` induced
contravariantly by an isomorphism `k : K' ≅ K` and covariantly by an isomorphism `l : L ≅ L'`.
Its inverse is the map induced by the two inverse isomorphisms. -/
def derivedSheafExtMapIso (n : ℤ) {K K' L L' : DerivedCategory (StructureSheafModules Rc)}
    (k : K' ≅ K) (l : L ≅ L') :
    derivedSheafExt Rc K L n ≅ derivedSheafExt Rc K' L' n where
  hom := derivedSheafExtMap Rc n k.hom l.hom
  inv := derivedSheafExtMap Rc n k.inv l.inv
  hom_inv_id := by
    rw [derivedSheafExtMap_comp, Iso.inv_hom_id, Iso.hom_inv_id, derivedSheafExtMap_id]
  inv_hom_id := by
    rw [derivedSheafExtMap_comp, Iso.hom_inv_id, Iso.inv_hom_id, derivedSheafExtMap_id]

/-- The forward map of the isomorphism `derivedSheafExtMapIso` is `derivedSheafExtMap` of
`k.hom` and `l.hom`. -/
@[simp]
theorem derivedSheafExtMapIso_hom (n : ℤ)
    {K K' L L' : DerivedCategory (StructureSheafModules Rc)} (k : K' ≅ K) (l : L ≅ L') :
    (derivedSheafExtMapIso Rc n k l).hom = derivedSheafExtMap Rc n k.hom l.hom :=
  rfl

/-- The inverse of the isomorphism `derivedSheafExtMapIso` is `derivedSheafExtMap` of `k.inv`
and `l.inv`. -/
@[simp]
theorem derivedSheafExtMapIso_inv (n : ℤ)
    {K K' L L' : DerivedCategory (StructureSheafModules Rc)} (k : K' ≅ K) (l : L ≅ L') :
    (derivedSheafExtMapIso Rc n k l).inv = derivedSheafExtMap Rc n k.inv l.inv :=
  rfl

/-- A map of Ext sheaves induced by an isomorphism of the source and an isomorphism of the
target is an isomorphism. -/
theorem isIso_derivedSheafExtMap (n : ℤ)
    {K K' L L' : DerivedCategory (StructureSheafModules Rc)}
    (k : K' ⟶ K) (l : L ⟶ L') [IsIso k] [IsIso l] :
    IsIso (derivedSheafExtMap Rc n k l) :=
  (derivedSheafExtMapIso Rc n (asIso k) (asIso l)).isIso_hom

variable (P M : CochainComplex (StructureSheafModules Rc) ℤ)

/-- Let `P` have finitely many nonzero terms, all direct summands of finite free modules, and
represent `A`. Then `Ext^n(A, M)` is the cohomology sheaf of degree `n` of `SheafHom^•(P, M)`. -/
def derivedSheafExtIsoHomologySheafHomComplex (n : ℤ)
    (hbdd : {i : ℤ | ¬ IsZero (P.X i)}.Finite)
    (hterm : ∀ i : ℤ, RingedSite.IsFiniteFreeSummand (ringedSite Rc) (P.X i))
    (A : DerivedCategory (StructureSheafModules Rc))
    (e : DerivedCategory.Q.obj P ≅ A) :
    derivedSheafExt Rc A (DerivedCategory.Q.obj M) n ≅
      (RingedSite.sheafHomComplex (ringedSite Rc) P M).obj.homology n :=
  derivedSheafExtMapIso Rc n e (Iso.refl _) ≪≫
    ((DerivedCategory.homologyFunctor (StructureSheafModules Rc) n).mapIso
      (@asIso _ _ _ _ (strictlyPerfectHomComparison Rc P M)
        (strictlyPerfectHomComparison_isIso Rc P M hbdd hterm))).symm ≪≫
    (DerivedCategory.homologyFunctorFactors (StructureSheafModules Rc) n).app
      (RingedSite.sheafHomComplex (ringedSite Rc) P M).obj

/-- Let `π : P ⟶ K` be a quasi-isomorphism, and let `P` have finitely many nonzero terms, all direct
summands of finite free modules. Then `Ext^n(K, M)` is the cohomology sheaf of degree `n` of
`SheafHom^•(P, M)`. -/
def derivedSheafExtIsoHomologyOfResolution (n : ℤ)
    (hbdd : {i : ℤ | ¬ IsZero (P.X i)}.Finite)
    (hterm : ∀ i : ℤ, RingedSite.IsFiniteFreeSummand (ringedSite Rc) (P.X i))
    {K : CochainComplex (StructureSheafModules Rc) ℤ} (π : P ⟶ K) [QuasiIso π] :
    derivedSheafExt Rc (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj M) n ≅
      (RingedSite.sheafHomComplex (ringedSite Rc) P M).obj.homology n :=
  have : IsIso (DerivedCategory.Q.map π) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ π).2 inferInstance
  derivedSheafExtIsoHomologySheafHomComplex Rc P M n hbdd hterm _
    (asIso (DerivedCategory.Q.map π))

end DCAG.SheafOfModules

end
