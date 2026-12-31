/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/
ExtFromStrictlyPerfectResolutionNaturality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.InternalHom.ExtFromStrictlyPerfectResolution
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.HomComplexComparison

/-!
# Naturality of Ext sheaves from a strictly perfect resolution

Let `P ⟶ K` be a quasi-isomorphism of complexes of modules on a ringed space, with `P` strictly
perfect. The isomorphism of `Ext^n(K, M)` with the cohomology sheaf of `SheafHom^•(P, M)` is natural
in `M`.

## Main results

* `DCAG.SheafOfModules.derivedSheafExtIsoHomologyOfResolution_naturality_target`: the statement
  above.

## References

* [Stacks Project, Tag 08DM](https://stacks.math.columbia.edu/tag/08DM)
* [Stacks Project, Tag 08I5](https://stacks.math.columbia.edu/tag/08I5)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace

universe u

namespace DCAG.SheafOfModules

/-- Three commuting squares laid end to end paste to a commuting rectangle. -/
private lemma paste_three_squares {C : Type*} [Category C] {E E' F F' G G' L L' : C}
    (f₁ : E ⟶ E') (f₂ : E ⟶ F) (f₂' : E' ⟶ F') (d : F ⟶ F') (b : F ⟶ G) (b' : F' ⟶ G')
    (g : G ⟶ G') (v : G ⟶ L) (v' : G' ⟶ L') (w : L ⟶ L')
    (h₁ : f₁ ≫ f₂' = f₂ ≫ d) (h₂ : d ≫ b' = b ≫ g) (h₃ : g ≫ v' = v ≫ w) :
    f₁ ≫ f₂' ≫ b' ≫ v' = (f₂ ≫ b ≫ v) ≫ w := by
  simp only [Category.assoc]
  rw [← h₃, ← Category.assoc b, ← h₂, Category.assoc d, ← Category.assoc f₂, ← h₁,
    Category.assoc f₁]

attribute [local instance] HasDerivedCategory.standard

variable {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X)
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  (P M : CochainComplex (StructureSheafModules Rc) ℤ)

/-- The comparison of `SheafHom^•(P, M)` with `RSheafHom(P, M)` on cohomology sheaves is natural in
`M`. -/
private theorem homologyMap_strictlyPerfectHomComparison_inv_naturality (n : ℤ)
    (hbdd : {i : ℤ | ¬ IsZero (P.X i)}.Finite)
    (hterm : ∀ i : ℤ, RingedSite.IsFiniteFreeSummand (ringedSite Rc) (P.X i))
    {M' : CochainComplex (StructureSheafModules Rc) ℤ} (α : M ⟶ M') :
    derivedSheafExtMap Rc n (𝟙 (DerivedCategory.Q.obj P)) (DerivedCategory.Q.map α) ≫
        ((DerivedCategory.homologyFunctor (StructureSheafModules Rc) n).mapIso
          (@asIso _ _ _ _ _ (strictlyPerfectHomComparison_isIso Rc P M' hbdd hterm))).inv =
      ((DerivedCategory.homologyFunctor (StructureSheafModules Rc) n).mapIso
          (@asIso _ _ _ _ _ (strictlyPerfectHomComparison_isIso Rc P M hbdd hterm))).inv ≫
        (DerivedCategory.homologyFunctor (StructureSheafModules Rc) n).map
          (DerivedCategory.Q.map (RingedSite.homMap (ringedSite Rc) (𝟙 P) α)) := by
  have hcmp : DerivedCategory.Q.map (RingedSite.homMap (ringedSite Rc) (𝟙 P) α) ≫
        strictlyPerfectHomComparison Rc P M' =
      strictlyPerfectHomComparison Rc P M ≫
        derivedSheafHomMap Rc (𝟙 (DerivedCategory.Q.obj P)) (DerivedCategory.Q.map α) :=
    (RingedSite.strictlyPerfectHomComparison_naturality
        (ringedSite Rc) (derivedInternalHom Rc) P P M M' (𝟙 P) α).trans
      (congrArg (fun u : DerivedCategory.Q.obj P ⟶ DerivedCategory.Q.obj P ↦
          strictlyPerfectHomComparison Rc P M ≫
            derivedSheafHomMap Rc u (DerivedCategory.Q.map α))
        (DerivedCategory.Q.map_id P))
  have hA : (DerivedCategory.homologyFunctor (StructureSheafModules Rc) n).map
          (DerivedCategory.Q.map (RingedSite.homMap (ringedSite Rc) (𝟙 P) α)) ≫
        (DerivedCategory.homologyFunctor (StructureSheafModules Rc) n).map
          (strictlyPerfectHomComparison Rc P M') =
      (DerivedCategory.homologyFunctor (StructureSheafModules Rc) n).map
          (strictlyPerfectHomComparison Rc P M) ≫
        derivedSheafExtMap Rc n (𝟙 (DerivedCategory.Q.obj P)) (DerivedCategory.Q.map α) :=
    (((DerivedCategory.homologyFunctor (StructureSheafModules Rc) n).map_comp
          (DerivedCategory.Q.map (RingedSite.homMap (ringedSite Rc) (𝟙 P) α))
          (strictlyPerfectHomComparison Rc P M')).symm.trans
      (congrArg (fun u ↦ (DerivedCategory.homologyFunctor (StructureSheafModules Rc) n).map u)
        hcmp)).trans
      ((DerivedCategory.homologyFunctor (StructureSheafModules Rc) n).map_comp
        (strictlyPerfectHomComparison Rc P M)
        (derivedSheafHomMap Rc (𝟙 (DerivedCategory.Q.obj P)) (DerivedCategory.Q.map α)))
  rw [Iso.comp_inv_eq, Category.assoc]
  exact (Iso.eq_inv_comp _).mpr hA.symm

/-- Let `P` have finitely many nonzero terms, all direct summands of finite free modules, and
represent `A`. The isomorphism of `Ext^n(A, M)` with the cohomology sheaf of `SheafHom^•(P, M)` is
natural in `M`. -/
theorem derivedSheafExtIsoHomologySheafHomComplex_naturality_target (n : ℤ)
    (hbdd : {i : ℤ | ¬ IsZero (P.X i)}.Finite)
    (hterm : ∀ i : ℤ, RingedSite.IsFiniteFreeSummand (ringedSite Rc) (P.X i))
    (A : DerivedCategory (StructureSheafModules Rc))
    (e : DerivedCategory.Q.obj P ≅ A)
    {M' : CochainComplex (StructureSheafModules Rc) ℤ} (α : M ⟶ M') :
    derivedSheafExtMap Rc n (𝟙 A) (DerivedCategory.Q.map α) ≫
        (derivedSheafExtIsoHomologySheafHomComplex Rc P M' n hbdd hterm A e).hom =
      (derivedSheafExtIsoHomologySheafHomComplex Rc P M n hbdd hterm A e).hom ≫
        HomologicalComplex.homologyMap (RingedSite.homMap (ringedSite Rc) (𝟙 P) α) n := by
  have hsplit : derivedSheafExtMap Rc n (𝟙 A) (DerivedCategory.Q.map α) ≫
        derivedSheafExtMap Rc n e.hom (𝟙 (DerivedCategory.Q.obj M')) =
      derivedSheafExtMap Rc n e.hom (𝟙 (DerivedCategory.Q.obj M)) ≫
        derivedSheafExtMap Rc n (𝟙 (DerivedCategory.Q.obj P)) (DerivedCategory.Q.map α) := by
    rw [derivedSheafExtMap_comp, derivedSheafExtMap_comp]
    simp only [Category.comp_id, Category.id_comp]
  have hfac := DerivedCategory.homologyFunctorFactors_hom_naturality
    (C := StructureSheafModules Rc) (RingedSite.homMap (ringedSite Rc) (𝟙 P) α) n
  dsimp only [derivedSheafExtIsoHomologySheafHomComplex, Iso.trans_hom]
  exact paste_three_squares _ _ _ _ _ _ _ _ _ _ hsplit
    (homologyMap_strictlyPerfectHomComparison_inv_naturality Rc P M n hbdd hterm α) hfac

/-- Let `P ⟶ K` be a quasi-isomorphism, and let `P` have finitely many nonzero terms, all direct
summands of finite free modules. The isomorphism of `Ext^n(K, M)` with the cohomology sheaf of
`SheafHom^•(P, M)` is natural in `M`. -/
theorem derivedSheafExtIsoHomologyOfResolution_naturality_target (n : ℤ)
    (hbdd : {i : ℤ | ¬ IsZero (P.X i)}.Finite)
    (hterm : ∀ i : ℤ, RingedSite.IsFiniteFreeSummand (ringedSite Rc) (P.X i))
    {K : CochainComplex (StructureSheafModules Rc) ℤ} (π : P ⟶ K) [QuasiIso π]
    {M' : CochainComplex (StructureSheafModules Rc) ℤ} (α : M ⟶ M') :
    derivedSheafExtMap Rc n (𝟙 (DerivedCategory.Q.obj K)) (DerivedCategory.Q.map α) ≫
        (derivedSheafExtIsoHomologyOfResolution Rc P M' n hbdd hterm π).hom =
      (derivedSheafExtIsoHomologyOfResolution Rc P M n hbdd hterm π).hom ≫
        HomologicalComplex.homologyMap (RingedSite.homMap (ringedSite Rc) (𝟙 P) α) n := by
  have : IsIso (DerivedCategory.Q.map π) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ π).2 inferInstance
  exact derivedSheafExtIsoHomologySheafHomComplex_naturality_target Rc P M n hbdd hterm
    (DerivedCategory.Q.obj K) (asIso (DerivedCategory.Q.map π)) α

end DCAG.SheafOfModules

end
