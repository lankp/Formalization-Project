/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/QuadrupleChartGlue.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.SitesAndSheaves.Descent.SingletonCoalgebraObj
public import Preliminaries.Stacks.Sites.Descent.OfRefinement
public import SchemeTheory.Descent.FpqcHomSheafRefinement
public import SchemeTheory.Descent.QuasiCoherent.TopologyComparison
public import SchemeTheory.EtaleCohomology.Topologies.Fpqc.FinerTopologies
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.QuadrupleGlueInputs
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.RestrictPullbackBridge
public import SchemeTheory.Descent.ModuleGlueChartHom
public import SchemeTheory.Descent.ModuleGlueChartPullback
public import SchemeTheory.ConstructionsOfSchemes.Invertible

/-!
# Glueing the invertible sheaves of quadruples

Let `f : T ⟶ S` be a morphism, `𝒜` a graded algebra on `S` and `W_i` opens of `T`. Let quadruples
`P_i` over the restrictions of `f` to `W_i` be strictly equivalent on the intersections. Their
invertible sheaves glue to an invertible sheaf on `T`.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.chartGlueIso`: the isomorphism of the invertible
  sheaves of `P_i` and `P_j` on the intersection.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.quadrupleGlueData`: the glueing datum of these
  isomorphisms.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.compComparison_eq_pullbackComp_inv`: the two
  descriptions of the comparison for an iterated inverse image agree.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.chartGlueIso_cocycle`: the cocycle condition.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.isInvertibleModule_quadrupleGlueData_glued`: the
  glued sheaf is invertible.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.quadrupleGlueData_restrictFunctor_map_chartAdjunct`:
  the compatibility of the glued sheaf with the sheaves of `P_i` and `P_j`.

## References

* [Stacks Project, Tag 01NV](https://stacks.math.columbia.edu/tag/01NV)
* [Stacks Project, Tag 01NS](https://stacks.math.columbia.edu/tag/01NS)
* [Stacks Project, Tag 00AM](https://stacks.math.columbia.edu/tag/00AM)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

@[expose] public noncomputable section

open CategoryTheory

open AlgebraicGeometry DCAG.RingedSpace

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentAlgebraCongr
open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentComposition

/-! ### The comparison for an iterated inverse image -/

/-- The comparison `(f ∘ g)^*M ⟶ g^*(f^*M)` given by the universal property of the inverse image is
the inverse of the isomorphism `AlgebraicGeometry.Scheme.Modules.pullbackComp`. -/
theorem compComparison_eq_pullbackComp_inv {T' T S : Scheme.{u}} (g : T' ⟶ T) (f : T ⟶ S)
    (M : SheafOfModules.{u} (structureRingSheaf S.toRingedSpace)) :
    compComparison g f M = (Scheme.Modules.pullbackComp g f).inv.app M :=
  (DCAG.PullbackPseudofunctor.modulePullbackCompIso_hom_app
    (ringedSpaceHom f) (ringedSpaceHom g) M).symm

/-- The isomorphism `AlgebraicGeometry.Scheme.Modules.pullbackComp` is the inverse of the comparison
`(f ∘ g)^*M ⟶ g^*(f^*M)`. -/
theorem pullbackComp_hom_app_eq_inv_compComparison {T' T S : Scheme.{u}} (g : T' ⟶ T) (f : T ⟶ S)
    (M : SheafOfModules.{u} (structureRingSheaf S.toRingedSpace)) :
    (Scheme.Modules.pullbackComp g f).hom.app M = inv (compComparison g f M) := by
  symm
  apply IsIso.inv_eq_of_hom_inv_id
  rw [compComparison_eq_pullbackComp_inv]
  exact (Scheme.Modules.pullbackComp g f).inv_hom_id_app M

/-- The isomorphism `AlgebraicGeometry.Scheme.Modules.pullbackComp` is the isomorphism
`g^*(f^*M) ≅ (f ∘ g)^*M` of the composition law. -/
theorem pullbackComp_hom_app_eq_compCmp {T' T S : Scheme.{u}} (g : T' ⟶ T) (f : T ⟶ S)
    (M : SheafOfModules.{u} (structureRingSheaf S.toRingedSpace)) :
    (Scheme.Modules.pullbackComp g f).hom.app M = (compCmp g f M).hom :=
  (pullbackComp_hom_app_eq_inv_compComparison g f M).trans
    (IsIso.inv_eq_of_hom_inv_id (compComparison_comp_compCmp g f M))

namespace Quadruple

variable {T T' T'' S : Scheme.{u}}
  {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)} {d : ℤ}

/-! ### Iterated inverse images of quadruples -/

/-- The isomorphism of the invertible sheaves for the strict equivalence of an iterated inverse
image of a quadruple with the inverse image along the composite is that of the composition law. -/
theorem witness_strictlyEquivalent_pullback_comp {f : T ⟶ S} (P : Quadruple f A d)
    (g : T' ⟶ T) (g' : T'' ⟶ T') :
    witness (strictlyEquivalent_pullback_comp P g g') = compCmp g' g P.L :=
  witness_eq _ (γ := laurentCongrIso (compCmp g' g P.L))
    (laurentCongrIso_app_one _) (fun n ↦ Twisting.pullbackApp_comp P.twisting g g' n)

/-- The isomorphism of the inverse images of the invertible sheaves of two quadruples along `c ≫ a`
and `c ≫ b` is the inverse image along `c` of that along `a` and `b`, up to the isomorphisms of the
composition law. -/
theorem witnessOver_pullback_comp {Y Y' : Scheme.{u}} {f : T ⟶ S} {f' : T' ⟶ S}
    {a : Y ⟶ T} {b : Y ⟶ T'} {h : a ≫ f = b ≫ f'}
    {P : Quadruple f A d} {P' : Quadruple f' A d}
    (e : StrictlyEquivalentOver h (P.pullback a) (P'.pullback b)) (c : Y' ⟶ Y)
    {h'' : (c ≫ a) ≫ f = (c ≫ b) ≫ f'}
    (e'' : StrictlyEquivalentOver h'' (P.pullback (c ≫ a)) (P'.pullback (c ≫ b))) :
    pullbackWitness e'' = (compCmp c a P.L).symm ≪≫
      (pullbackFunctor (ringedSpaceHom c)).mapIso (pullbackWitness e) ≪≫ compCmp c b P'.L := by
  have E1 : StrictlyEquivalentOver (rfl : (c ≫ a) ≫ f = (c ≫ a) ≫ f)
      (P.pullback (c ≫ a)) ((P.pullback a).pullback c) :=
    (strictlyEquivalentOver_rfl_iff _ _).mpr
      (strictlyEquivalent_equivalence.symm (strictlyEquivalent_pullback_comp P a c))
  have E2 := e.pullback c
  have E3 : StrictlyEquivalentOver (rfl : c ≫ (b ≫ f') = c ≫ (b ≫ f'))
      ((P'.pullback b).pullback c) (P'.pullback (c ≫ b)) :=
    (strictlyEquivalentOver_rfl_iff _ _).mpr (strictlyEquivalent_pullback_comp P' b c)
  have hE1 : witnessOver E1 = (compCmp c a P.L).symm :=
    (witnessOver_rfl E1).trans
      ((witness_symm (strictlyEquivalent_pullback_comp P a c) _).trans
        (congrArg Iso.symm (witness_strictlyEquivalent_pullback_comp P a c)))
  have hE3 : witnessOver E3 = compCmp c b P'.L :=
    (witnessOver_rfl E3).trans (witness_strictlyEquivalent_pullback_comp P' b c)
  refine Eq.trans (witnessOver_trans (E1.trans E2) E3 e'').symm ?_
  refine Eq.trans (congrArg (fun z ↦ z ≪≫ witnessOver E3)
    (witnessOver_trans E1 E2 (E1.trans E2)).symm) ?_
  refine Eq.trans (Iso.trans_assoc _ _ _) ?_
  have inner : witnessOver E2 ≪≫ witnessOver E3 =
      (pullbackFunctor (ringedSpaceHom c)).mapIso (witnessOver e) ≪≫ compCmp c b P'.L :=
    (congrArg (fun z ↦ z ≪≫ witnessOver E3) (witnessOver_pullback e E2)).trans
      (congrArg (fun z ↦ (pullbackFunctor (ringedSpaceHom c)).mapIso (witnessOver e) ≪≫ z) hE3)
  exact (congrArg (fun z ↦ z ≪≫ witnessOver E2 ≪≫ witnessOver E3) hE1).trans
    (congrArg (fun z ↦ (compCmp c a P.L).symm ≪≫ z) inner)

/-- The restriction to a smaller open of the isomorphism of the inverse images of the invertible
sheaves of two quadruples is the isomorphism there. -/
theorem pullbackChartRestrict_pullbackWitness {X : Scheme.{u}} {V W : X.Opens} (hV : V ≤ W)
    {p : W.toScheme ⟶ T} {q : V.toScheme ⟶ T} (hpq : X.homOfLE hV ≫ p = q)
    {p' : W.toScheme ⟶ T'} {q' : V.toScheme ⟶ T'} (hpq' : X.homOfLE hV ≫ p' = q')
    {f : T ⟶ S} {f' : T' ⟶ S} {P : Quadruple f A d} {P' : Quadruple f' A d}
    {h : p ≫ f = p' ≫ f'} (e : StrictlyEquivalentOver h (P.pullback p) (P'.pullback p'))
    {h' : q ≫ f = q' ≫ f'} (e' : StrictlyEquivalentOver h' (P.pullback q) (P'.pullback q')) :
    ModuleHomGlue.pullbackChartRestrict hV hpq hpq' (pullbackWitness e).hom =
      (pullbackWitness e').hom := by
  subst hpq hpq'
  have hw := congrArg Iso.hom (witnessOver_pullback_comp e (X.homOfLE hV) e')
  simp only [ModuleHomGlue.pullbackChartRestrict, ModuleHomGlue.pullbackCongr_rfl, Iso.refl_inv,
    Iso.refl_hom, pullbackComp_hom_app_eq_compCmp, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom] at hw ⊢
  exact hw.symm

end Quadruple

/-! ### The cocycle condition -/

section Glue

variable {T S : Scheme.{u}}
  {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)} {d : ℤ}

open DCAG.SheafOfModules in
/-- The restriction to a smaller open of the isomorphism of the invertible sheaves of `P_i` and
`P_j` is the isomorphism there. -/
theorem chartPullbackRestrict_chartWitness (f : T ⟶ S) {ι : Type u}
    (W : ι → T.Opens) (P : (a : ι) → Quadruple ((W a).ι ≫ f) A d)
    (hP : ∀ a b, Quadruple.StrictlyEquivalentOver (overlapBase_eq f W a b)
      ((P a).pullback (T.homOfLE (inf_le_left : W a ⊓ W b ≤ W a)))
      ((P b).pullback (T.homOfLE (inf_le_right : W a ⊓ W b ≤ W b))))
    {V V' : T.Opens} (hV' : V' ≤ V) (i j : ι)
    (hi : V ≤ ((W i).ι).opensRange) (hj : V ≤ ((W j).ι).opensRange) :
    chartPullbackRestrict (fun a ↦ (W a).ι) (fun a ↦ (P a).L) (hi := hi) (hj := hj) hV'
        (Quadruple.chartWitness f W P hP i j (chartOpenLift ((W i).ι) hi)
          (chartOpenLift ((W j).ι) hj) (by rw [chartOpenLift_fac, chartOpenLift_fac])).hom =
      (Quadruple.chartWitness f W P hP i j (chartOpenLift ((W i).ι) (hV'.trans hi))
          (chartOpenLift ((W j).ι) (hV'.trans hj))
          (by rw [chartOpenLift_fac, chartOpenLift_fac])).hom :=
  Quadruple.pullbackChartRestrict_pullbackWitness hV'
    (homOfLE_comp_chartOpenLift ((W i).ι) hi hV')
    (homOfLE_comp_chartOpenLift ((W j).ι) hj hV') _ _

open DCAG.SheafOfModules in
/-- The isomorphism of the invertible sheaves of `P_i` and `P_j` on the intersection of `W_i` and
`W_j`. -/
def chartGlueIso (f : T ⟶ S) {ι : Type u}
    (W : ι → T.Opens) (P : (a : ι) → Quadruple ((W a).ι ≫ f) A d)
    (hP : ∀ a b, Quadruple.StrictlyEquivalentOver (overlapBase_eq f W a b)
      ((P a).pullback (T.homOfLE (inf_le_left : W a ⊓ W b ≤ W a)))
      ((P b).pullback (T.homOfLE (inf_le_right : W a ⊓ W b ≤ W b))))
    (i j : ι) :
    chartPullbackModule (fun a ↦ (W a).ι) (fun a ↦ (P a).L) i
        (inf_le_left : chartOverlap (fun a ↦ (W a).ι) i j ≤ ((W i).ι).opensRange) ≅
      chartPullbackModule (fun a ↦ (W a).ι) (fun a ↦ (P a).L) j
        (inf_le_right : chartOverlap (fun a ↦ (W a).ι) i j ≤ ((W j).ι).opensRange) :=
  Quadruple.chartWitness f W P hP i j (chartOpenLift ((W i).ι) inf_le_left)
    (chartOpenLift ((W j).ι) inf_le_right) (by rw [chartOpenLift_fac, chartOpenLift_fac])

open DCAG.SheafOfModules in
/-- The isomorphisms of the invertible sheaves of `P_i` and `P_j` satisfy the cocycle condition on
the intersections of three of the opens. -/
theorem chartGlueIso_cocycle (f : T ⟶ S) {ι : Type u}
    (W : ι → T.Opens) (P : (a : ι) → Quadruple ((W a).ι ≫ f) A d)
    (hP : ∀ a b, Quadruple.StrictlyEquivalentOver (overlapBase_eq f W a b)
      ((P a).pullback (T.homOfLE (inf_le_left : W a ⊓ W b ≤ W a)))
      ((P b).pullback (T.homOfLE (inf_le_right : W a ⊓ W b ≤ W b))))
    (i j k : ι) :
    chartPullbackRestrict (fun a ↦ (W a).ι) (fun a ↦ (P a).L)
          (chartTripleOverlap_le_fst (fun a ↦ (W a).ι) i j k)
          (chartGlueIso f W P hP i j).hom ≫
        chartPullbackRestrict (fun a ↦ (W a).ι) (fun a ↦ (P a).L)
          (chartTripleOverlap_le_snd (fun a ↦ (W a).ι) i j k)
          (chartGlueIso f W P hP j k).hom =
      chartPullbackRestrict (fun a ↦ (W a).ι) (fun a ↦ (P a).L)
        (chartTripleOverlap_le_out (fun a ↦ (W a).ι) i j k)
        (chartGlueIso f W P hP i k).hom := by
  have h1 := chartPullbackRestrict_chartWitness f W P hP
    (chartTripleOverlap_le_fst (fun a ↦ (W a).ι) i j k) i j inf_le_left inf_le_right
  have h2 := chartPullbackRestrict_chartWitness f W P hP
    (chartTripleOverlap_le_snd (fun a ↦ (W a).ι) i j k) j k inf_le_left inf_le_right
  have h3 := chartPullbackRestrict_chartWitness f W P hP
    (chartTripleOverlap_le_out (fun a ↦ (W a).ι) i j k) i k inf_le_left inf_le_right
  refine Eq.trans (congrArg (fun z ↦ z ≫ _) h1) (Eq.trans (congrArg (fun z ↦ _ ≫ z) h2) ?_)
  refine Eq.trans ?_ h3.symm
  exact congrArg Iso.hom (Quadruple.chartWitness_trans f W P hP i j k _ _ _ _ _)

/-! ### The glued sheaf -/

open DCAG.SheafOfModules in
/-- The glueing datum of the invertible sheaves of the quadruples `P_i`. -/
def quadrupleGlueData (f : T ⟶ S) {ι : Type u}
    (W : ι → T.Opens) (P : (a : ι) → Quadruple ((W a).ι ≫ f) A d)
    (hP : ∀ a b, Quadruple.StrictlyEquivalentOver (overlapBase_eq f W a b)
      ((P a).pullback (T.homOfLE (inf_le_left : W a ⊓ W b ≤ W a)))
      ((P b).pullback (T.homOfLE (inf_le_right : W a ⊓ W b ≤ W b)))) :
    ModulesGlueData T (fun a ↦ (W a).ι) :=
  ModulesGlueData.ofChartIso (fun a ↦ (W a).ι) (fun a ↦ (P a).L)
    (ModulesGlueData.ofChartPullbackIsoFamily _ _ (chartGlueIso f W P hP))
    (ModulesGlueData.ofChartPullbackIso_cocycle _ _ (chartGlueIso f W P hP)
      (chartGlueIso_cocycle f W P hP))

open DCAG.SheafOfModules in
/-- If the opens `W_i` cover `T`, then the glued sheaf is invertible. -/
theorem isInvertibleModule_quadrupleGlueData_glued (f : T ⟶ S) {ι : Type u}
    (W : ι → T.Opens) (hW : ∀ x : T, ∃ a, x ∈ W a)
    (P : (a : ι) → Quadruple ((W a).ι ≫ f) A d)
    (hP : ∀ a b, Quadruple.StrictlyEquivalentOver (overlapBase_eq f W a b)
      ((P a).pullback (T.homOfLE (inf_le_left : W a ⊓ W b ≤ W a)))
      ((P b).pullback (T.homOfLE (inf_le_right : W a ⊓ W b ≤ W b)))) :
    DCAG.Ample.IsInvertibleModule T (quadrupleGlueData f W P hP).glued :=
  (quadrupleGlueData f W P hP).isInvertibleModule_glued (iSup_opensRange_ι_eq_top W hW)
    fun a ↦ (P a).isInvertible

open DCAG.SheafOfModules in
/-- On an open contained in `W_i` and `W_j`, the morphism from the glued sheaf to the invertible
sheaf of `P_i`, followed by the isomorphism with that of `P_j`, is the morphism from the glued sheaf
to that of `P_j`. -/
theorem quadrupleGlueData_restrictFunctor_map_chartAdjunct (f : T ⟶ S) {ι : Type u}
    (W : ι → T.Opens) (P : (a : ι) → Quadruple ((W a).ι ≫ f) A d)
    (hP : ∀ a b, Quadruple.StrictlyEquivalentOver (overlapBase_eq f W a b)
      ((P a).pullback (T.homOfLE (inf_le_left : W a ⊓ W b ≤ W a)))
      ((P b).pullback (T.homOfLE (inf_le_right : W a ⊓ W b ≤ W b))))
    (i j : ι) {V : T.Opens} (hV : V ≤ chartOverlap (fun a ↦ (W a).ι) i j) :
    (Scheme.Modules.restrictFunctor V.ι).map
          ((quadrupleGlueData f W P hP).chartAdjunct i) ≫
        restrictLocal (ofChartIsoHom (fun a ↦ (W a).ι) (fun a ↦ (P a).L) i j
          (ModulesGlueData.ofChartPullbackIsoFamily _ _ (chartGlueIso f W P hP) i j)).hom hV =
      (Scheme.Modules.restrictFunctor V.ι).map
        ((quadrupleGlueData f W P hP).chartAdjunct j) :=
  ModulesGlueData.ofChartIso_restrictFunctor_map_chartAdjunct _ _ _ _ i j hV

end Glue

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

end
