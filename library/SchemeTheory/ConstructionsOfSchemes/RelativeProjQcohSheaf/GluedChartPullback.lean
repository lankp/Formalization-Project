/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/GluedChartPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.ChartLocalRefinement

/-!
# A glued sheaf and its inverse images on a covering

Sheaves of modules on the members `Y_i` of an open covering of `S` with a glueing datum give a sheaf
on `S`. The isomorphisms of its inverse images on `Y_i` with the given sheaves are compatible on the
intersections. For the invertible sheaves of quadruples that are strictly equivalent on the
intersections, the isomorphisms differ by those of the strict equivalences.

## Main definitions

* `DCAG.SheafOfModules.ModulesGlueData.gluedPullbackIso`: the isomorphism of the inverse image of
  the glued sheaf on `Y_i` with the given sheaf.

## Main results

* `DCAG.AlgebraicGeometry.ModuleHomGlue.isoPullback_congr_comp`: the restriction and the inverse
  image along a composite of open immersions.
* `DCAG.AlgebraicGeometry.ModuleHomGlue.ofPullbackChart_injective`: a morphism of inverse images is
  determined by the morphism of restrictions.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.refineChartIso_trans_chartWitness`: the statement
  for quadruples.

## References

* [Stacks Project, Tag 00AM](https://stacks.math.columbia.edu/tag/00AM)
* [Stacks Project, Tag 01NV](https://stacks.math.columbia.edu/tag/01NV)
* [Stacks Project, Tag 01XL](https://stacks.math.columbia.edu/tag/01XL)
-/

@[expose] public noncomputable section

open CategoryTheory

open AlgebraicGeometry DCAG.RingedSpace

universe u

namespace DCAG.AlgebraicGeometry.ModuleHomGlue

open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf
open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentComposition

/-- If `i ∘ x = y` and `j` is a left inverse of `i`, then `x = j ∘ y`. -/
private theorem rightCancelInv {C : Type*} [Category C] {X Y Z : C}
    (x : X ⟶ Y) (i : Y ⟶ Z) (j : Z ⟶ Y) (y : X ⟶ Z)
    (hij : i ≫ j = CategoryStruct.id Y) (h : x ≫ i = y) : x = y ≫ j := by
  rw [← h, Category.assoc, hij, Category.comp_id]

/-- A composite of four morphisms rewritten with two commutative squares and a commutative
triangle. -/
private theorem naturalityCollapse {C : Type*} [Category C] {X₁ X₂ X₃ X₄ Y₁ Y₂ Y₃ : C}
    (fb : X₁ ⟶ X₂) (cg : X₂ ⟶ X₃) (cp : X₃ ⟶ X₄) (fkc : X₄ ⟶ Y₃)
    (cg' : X₁ ⟶ Y₁) (fkg : Y₁ ⟶ X₃) (cp' : Y₁ ⟶ Y₂) (fkfi : Y₂ ⟶ X₄) (fkchart : Y₂ ⟶ Y₃)
    (h1 : fb ≫ cg = cg' ≫ fkg) (h2 : fkg ≫ cp = cp' ≫ fkfi) (h3 : fkfi ≫ fkc = fkchart) :
    fb ≫ cg ≫ cp ≫ fkc = cg' ≫ cp' ≫ fkchart := by
  rw [← Category.assoc, h1, Category.assoc, ← Category.assoc fkg, h2, Category.assoc, h3]

/-- A composite of morphisms rewritten with one commutative square. -/
private theorem reassocNat {C : Type*} [Category C] {X A B D E F G : C}
    (ib : X ⟶ A) (cg : A ⟶ B) (cc : B ⟶ D) (fke : D ⟶ E) (ikn : E ⟶ F)
    (ikm : D ⟶ G) (fkre : G ⟶ F) (h : fke ≫ ikn = ikm ≫ fkre) :
    ib ≫ (cg ≫ cc ≫ fke) ≫ ikn = (ib ≫ cg ≫ cc ≫ ikm) ≫ fkre := by
  simp only [Category.assoc]
  rw [h]

/-- A composite of morphisms rewritten with a pair of morphisms whose composite is the identity. -/
private theorem insertUnitCollapse {C : Type*} [Category C] {X A B B' D E F G : C}
    (ib : X ⟶ A) (cg : A ⟶ B) (cc : B ⟶ D) (ikm : D ⟶ E)
    (u : E ⟶ F) (v : F ⟶ E) (w : E ⟶ G) (p : X ⟶ B') (q : B' ⟶ F) (t : F ⟶ G)
    (huv : u ≫ v = CategoryStruct.id E)
    (hA : ib ≫ cg ≫ cc ≫ ikm ≫ u = p ≫ q) (ht : v ≫ w = t) :
    (ib ≫ cg ≫ cc ≫ ikm) ≫ w = p ≫ q ≫ t := by
  rw [rightCancelInv (ib ≫ cg ≫ cc ≫ ikm) u v _ huv (by simpa only [Category.assoc] using hA)]
  simp only [Category.assoc, ht]

/-! ### Restriction and inverse image along a composite -/

section Refine

variable {T Z₁ Z : Scheme.{u}} (g : Z₁ ⟶ T) [IsOpenImmersion g] (k : Z ⟶ Z₁)
  [IsOpenImmersion k] {b : Z ⟶ T} [IsOpenImmersion b] (hk : k ≫ g = b)

/-- For a composite `b` of open immersions, the isomorphism of the restriction with the inverse
image along `b`, followed by the isomorphisms for the two immersions, is the isomorphism of the
restriction along `b` with the iterated restriction. -/
theorem isoPullback_congr_comp (M : T.Modules) :
    (Scheme.Modules.restrictFunctorIsoPullback b).hom.app M ≫
          (Scheme.Modules.pullbackCongr hk).inv.app M ≫
          (Scheme.Modules.pullbackComp k g).inv.app M ≫
          (Scheme.Modules.restrictFunctorIsoPullback k).inv.app
            ((Scheme.Modules.pullback g).obj M) ≫
          (Scheme.Modules.restrictFunctor k).map
            ((Scheme.Modules.restrictFunctorIsoPullback g).inv.app M) =
      (Scheme.Modules.restrictFunctorCongr hk).inv.app M ≫
        (Scheme.Modules.restrictFunctorComp k g).hom.app M := by
  subst hk
  have hpc : (Scheme.Modules.pullbackCongr (rfl : k ≫ g = k ≫ g)).inv.app M =
      CategoryStruct.id ((Scheme.Modules.pullback (k ≫ g)).obj M) :=
    congrArg (fun i : Scheme.Modules.pullback (k ≫ g) ≅ Scheme.Modules.pullback (k ≫ g) ↦
      i.inv.app M) pullbackCongr_rfl
  have hrc : (Scheme.Modules.restrictFunctorCongr (rfl : k ≫ g = k ≫ g)).inv.app M =
      CategoryStruct.id (Scheme.Modules.restrict M (k ≫ g)) :=
    congrArg (fun i ↦ i.inv.app M) (show Scheme.Modules.restrictFunctorCongr
      (rfl : k ≫ g = k ≫ g) = Iso.refl _ from Iso.ext (ModuleLimits.restrictFunctorCongr_rfl _))
  rw [hpc, hrc, Category.id_comp, Category.id_comp]
  have key' : (Scheme.Modules.restrictFunctorIsoPullback k).inv.app
          ((Scheme.Modules.pullback g).obj M) ≫
        (Scheme.Modules.restrictFunctor k).map
          ((Scheme.Modules.restrictFunctorIsoPullback g).inv.app M) =
      ((Scheme.Modules.pullbackComp k g).hom.app M ≫
          (Scheme.Modules.restrictFunctorIsoPullback (k ≫ g)).inv.app M) ≫
        (Scheme.Modules.restrictFunctorComp k g).hom.app M :=
    rightCancelInv _ _ _ _ ((Scheme.Modules.restrictFunctorComp k g).inv_hom_id_app M)
      ((Category.assoc _ _ _).trans (isoPullback_inv_comp_restrictFunctorComp_inv g k M))
  rw [key']
  simp only [Category.assoc]
  rw [Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_app_assoc]

end Refine

/-- Let `b` be the composite of open immersions `k` and `g` and let `g^*M ≅ N`. The isomorphism
`b^*M ≅ k^*N`, as a morphism of restrictions, is the isomorphism with the iterated restriction
followed by the restriction along `k` of the given one. -/
theorem ofPullbackChart_refineChartIso {T Z₁ Z : Scheme.{u}} (g : Z₁ ⟶ T)
    [IsOpenImmersion g] (k : Z ⟶ Z₁) [IsOpenImmersion k] {b : Z ⟶ T} [IsOpenImmersion b]
    (hk : k ≫ g = b) (M : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace))
    [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) M]
    {N : SheafOfModules.{u} (structureRingSheaf Z₁.toRingedSpace)}
    (e : (pullbackFunctor (ringedSpaceHom g)).obj M ≅ N) :
    ofPullbackChart
        ((RelativeProjQcohSheaf.refineChartIso g k hk M e).hom) =
      (Scheme.Modules.restrictFunctorCongr hk).inv.app M ≫
        (Scheme.Modules.restrictFunctorComp k g).hom.app M ≫
        (Scheme.Modules.restrictFunctor k).map
          (((Scheme.Modules.restrictFunctorIsoPullback g).app M ≪≫ e).hom) := by
  have hcc : (compCmp k g M).inv =
      (Scheme.Modules.pullbackComp k g).inv.app M :=
    (RelativeProjQcohSheaf.compComparison_eq_compCmp_inv k g M).symm.trans
      (RelativeProjQcohSheaf.compComparison_eq_pullbackComp_inv k g M)
  have hstep1 : ofPullbackChart ((RelativeProjQcohSheaf.refineChartIso g k hk M e).hom) =
      (Scheme.Modules.restrictFunctorIsoPullback b).hom.app M ≫
        ((Scheme.Modules.pullbackCongr hk).inv.app M ≫
          (Scheme.Modules.pullbackComp k g).inv.app M ≫
          (Scheme.Modules.pullback k).map e.hom) ≫
        (Scheme.Modules.restrictFunctorIsoPullback k).inv.app N :=
    congrArg (fun z ↦ (Scheme.Modules.restrictFunctorIsoPullback b).hom.app M ≫
      ((Scheme.Modules.pullbackCongr hk).inv.app M ≫ z ≫
        (Scheme.Modules.pullback k).map e.hom) ≫
      (Scheme.Modules.restrictFunctorIsoPullback k).inv.app N) hcc
  refine hstep1.trans ?_
  refine (reassocNat _ _ _ _ _ _ _
    ((Scheme.Modules.restrictFunctorIsoPullback k).inv.naturality e.hom)).trans ?_
  exact insertUnitCollapse _ _ _ _
    ((Scheme.Modules.restrictFunctor k).map
      ((Scheme.Modules.restrictFunctorIsoPullback g).inv.app M))
    ((Scheme.Modules.restrictFunctor k).map
      ((Scheme.Modules.restrictFunctorIsoPullback g).hom.app M))
    _ _ _ _
    (((Scheme.Modules.restrictFunctor k).map_comp _ _).symm.trans
      ((congrArg (Scheme.Modules.restrictFunctor k).map
          ((Scheme.Modules.restrictFunctorIsoPullback g).inv_hom_id_app M)).trans
        ((Scheme.Modules.restrictFunctor k).map_id _)))
    (isoPullback_congr_comp g k hk M)
    ((Scheme.Modules.restrictFunctor k).map_comp _ _).symm

/-- A morphism of inverse images along open immersions is determined by the morphism of restrictions
that it gives. -/
theorem ofPullbackChart_injective {W Y Z : Scheme.{u}} {p : W ⟶ Y} [IsOpenImmersion p]
    {p' : W ⟶ Z} [IsOpenImmersion p'] {N : Y.Modules} {M : Z.Modules}
    {φ₁ φ₂ : (Scheme.Modules.pullback p).obj N ⟶ (Scheme.Modules.pullback p').obj M}
    (h : ofPullbackChart φ₁ = ofPullbackChart φ₂) : φ₁ = φ₂ := by
  rw [ofPullbackChart, ofPullbackChart] at h
  exact (cancel_mono ((Scheme.Modules.restrictFunctorIsoPullback p').app M).inv).mp
    ((cancel_epi ((Scheme.Modules.restrictFunctorIsoPullback p).app N).hom).mp h)


end DCAG.AlgebraicGeometry.ModuleHomGlue

namespace DCAG.SheafOfModules.ModulesGlueData

open AlgebraicGeometry DCAG.AlgebraicGeometry.ModuleHomGlue

variable {S : Scheme.{u}} {ι : Type u} {Y : ι → Scheme.{u}} {f : ∀ i, Y i ⟶ S}
  [∀ i, IsOpenImmersion (f i)]

/-- The isomorphism of the inverse image of the glued sheaf on `Y_i` with the given sheaf. -/
def gluedPullbackIso (D : ModulesGlueData S f) (i : ι) :
    (Scheme.Modules.pullback (f i)).obj D.glued ≅ D.mod i :=
  ((Scheme.Modules.restrictFunctorIsoPullback (f i)).app D.glued).symm ≪≫ D.chartIso i

/-- Let `b` be the composite of `k : Z ⟶ Y_i` with the morphism to `S`. The restriction along `b` of
the morphism from the glued sheaf to the direct image of the sheaf on `Y_i` is, up to the
isomorphisms of restrictions, the restriction along `k` of the isomorphism on `Y_i`. -/
theorem restrictFunctor_map_chartAdjunct_comp_restrictPushforwardIso (D : ModulesGlueData S f)
    (i : ι) {Z : Scheme.{u}} (k : Z ⟶ Y i) [IsOpenImmersion k] {b : Z ⟶ S} [IsOpenImmersion b]
    (hk : k ≫ f i = b) :
    (Scheme.Modules.restrictFunctor b).map (D.chartAdjunct i) ≫
        (restrictPushforwardIso (f i) k hk (D.mod i)).hom =
      (Scheme.Modules.restrictFunctorCongr hk).inv.app D.glued ≫
        (Scheme.Modules.restrictFunctorComp k (f i)).hom.app D.glued ≫
        (Scheme.Modules.restrictFunctor k).map (D.chartIso i).hom := by
  have hnat1 := (Scheme.Modules.restrictFunctorCongr hk).inv.naturality (D.chartAdjunct i)
  have hnat2 := (Scheme.Modules.restrictFunctorComp k (f i)).hom.naturality (D.chartAdjunct i)
  have htri : (Scheme.Modules.restrictFunctor k).map
        ((Scheme.Modules.restrictFunctor (f i)).map (D.chartAdjunct i)) ≫
      (Scheme.Modules.restrictFunctor k).map
        ((Scheme.Modules.restrictFunctorAdjCounitIso (f i)).hom.app (D.mod i)) =
      (Scheme.Modules.restrictFunctor k).map (D.chartIso i).hom :=
    ((Scheme.Modules.restrictFunctor k).map_comp _ _).symm.trans
      (congrArg (Scheme.Modules.restrictFunctor k).map
        (D.restrictFunctor_map_chartAdjunct i))
  rw [restrictPushforwardIso]
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv, Functor.mapIso_hom]
  exact DCAG.AlgebraicGeometry.ModuleHomGlue.naturalityCollapse _ _ _ _ _ _ _ _ _
    hnat1 hnat2 htri


/-- Let `b` be the composite of `k : Z ⟶ Y_i` with the morphism to `S`. The isomorphism of the
inverse image of the glued sheaf along `b` with that of the sheaf on `Y_i` along `k`, as a morphism
of restrictions, is the restriction of the morphism from the glued sheaf to the direct image. -/
theorem ofPullbackChart_refineChartIso_gluedPullbackIso (D : ModulesGlueData S f)
    [DCAG.SheafOfModules.IsInvertible S.toRingedSpace.presheaf
      (DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.isSheafStruct S) D.glued]
    (i : ι) {Z : Scheme.{u}} (k : Z ⟶ Y i) [IsOpenImmersion k] {b : Z ⟶ S}
    [IsOpenImmersion b] (hk : k ≫ f i = b) :
    ofPullbackChart
        ((DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.refineChartIso (f i) k hk D.glued
          (D.gluedPullbackIso i)).hom) =
      (Scheme.Modules.restrictFunctor b).map (D.chartAdjunct i) ≫
        (restrictPushforwardIso (f i) k hk (D.mod i)).hom := by
  have hself : (Scheme.Modules.restrictFunctorIsoPullback (f i)).app D.glued ≪≫
      D.gluedPullbackIso i = D.chartIso i := by
    rw [gluedPullbackIso, ← Iso.trans_assoc, Iso.self_symm_id, Iso.refl_trans]
  refine (ofPullbackChart_refineChartIso (f i) k hk D.glued (D.gluedPullbackIso i)).trans ?_
  refine Eq.trans (congrArg (fun z ↦ (Scheme.Modules.restrictFunctorCongr hk).inv.app D.glued ≫
      (Scheme.Modules.restrictFunctorComp k (f i)).hom.app D.glued ≫
      (Scheme.Modules.restrictFunctor k).map (Iso.hom z)) hself) ?_
  exact (D.restrictFunctor_map_chartAdjunct_comp_restrictPushforwardIso i k hk).symm

end DCAG.SheafOfModules.ModulesGlueData

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

open DCAG.SheafOfModules DCAG.AlgebraicGeometry.ModuleHomGlue

variable {T S : Scheme.{u}}
  {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)} {d : ℤ}

/-- On an open contained in `W_i` and `W_j`, the isomorphism of the strict equivalence of `P_i` and
`P_j`, as a morphism of restrictions, is the restriction of the one in the glueing datum. -/
private theorem ofPullbackChart_chartWitness
    (f : T ⟶ S) {ι : Type u} (W : ι → T.Opens) (P : (a : ι) → Quadruple ((W a).ι ≫ f) A d)
    (hP : ∀ a b, Quadruple.StrictlyEquivalentOver (overlapBase_eq f W a b)
      ((P a).pullback (T.homOfLE (inf_le_left : W a ⊓ W b ≤ W a)))
      ((P b).pullback (T.homOfLE (inf_le_right : W a ⊓ W b ≤ W b))))
    (i j : ι) {V : T.Opens} (hV : V ≤ chartOverlap (fun a ↦ (W a).ι) i j) :
    ofPullbackChart (p := chartOpenLift ((W i).ι) (hV.trans inf_le_left))
      (p' := chartOpenLift ((W j).ι) (hV.trans inf_le_right))
      ((Quadruple.chartWitness f W P hP i j
      (chartOpenLift ((W i).ι) (hV.trans inf_le_left))
      (chartOpenLift ((W j).ι) (hV.trans inf_le_right))
      (by rw [chartOpenLift_fac, chartOpenLift_fac])).hom) =
    chartModuleRestrict (fun a ↦ (W a).ι) (fun a ↦ (P a).L) hV
      (ModulesGlueData.ofChartPullbackIsoFamily _ _ (chartGlueIso f W P hP) i j).hom :=
  (congrArg (ofPullbackChart (p := chartOpenLift ((W i).ι) (hV.trans inf_le_left))
        (p' := chartOpenLift ((W j).ι) (hV.trans inf_le_right)) (N := (P i).L) (M := (P j).L))
      (chartPullbackRestrict_chartWitness f W P hP hV i j inf_le_left inf_le_right).symm).trans
    ((chartModuleRestrict_ofPullbackChart (fun a ↦ (W a).ι) (fun a ↦ (P a).L) hV
          ((chartGlueIso f W P hP i j).hom)).symm.trans
      (congrArg (chartModuleRestrict (fun a ↦ (W a).ι) (fun a ↦ (P a).L) hV)
        (ModulesGlueData.ofChartPullbackIsoFamily_hom (fun a ↦ (W a).ι) (fun a ↦ (P a).L)
          (chartGlueIso f W P hP) i j).symm))

/-- On an open contained in `W_i` and `W_j`, the morphisms from the glued sheaf to the direct images
of the invertible sheaves of `P_i` and `P_j` correspond under the isomorphism in the glueing
datum. -/
private theorem restrictFunctor_map_chartAdjunct_comp_chartModuleRestrict
    (f : T ⟶ S) {ι : Type u} (W : ι → T.Opens) (P : (a : ι) → Quadruple ((W a).ι ≫ f) A d)
    (hP : ∀ a b, Quadruple.StrictlyEquivalentOver (overlapBase_eq f W a b)
      ((P a).pullback (T.homOfLE (inf_le_left : W a ⊓ W b ≤ W a)))
      ((P b).pullback (T.homOfLE (inf_le_right : W a ⊓ W b ≤ W b))))
    (i j : ι) {V : T.Opens} (hV : V ≤ chartOverlap (fun a ↦ (W a).ι) i j) :
    (Scheme.Modules.restrictFunctor V.ι).map
        ((quadrupleGlueData f W P hP).chartAdjunct i) ≫
      (restrictPushforwardIso ((W i).ι) (chartOpenLift ((W i).ι) (hV.trans inf_le_left))
        (chartOpenLift_fac _ _) ((P i).L)).hom ≫
      chartModuleRestrict (fun a ↦ (W a).ι) (fun a ↦ (P a).L) hV
        (ModulesGlueData.ofChartPullbackIsoFamily _ _ (chartGlueIso f W P hP) i j).hom ≫
      (restrictPushforwardIso ((W j).ι) (chartOpenLift ((W j).ι) (hV.trans inf_le_right))
        (chartOpenLift_fac _ _) ((P j).L)).inv =
    (Scheme.Modules.restrictFunctor V.ι).map
      ((quadrupleGlueData f W P hP).chartAdjunct j) :=
  Eq.trans (congrArg (fun z ↦ (Scheme.Modules.restrictFunctor V.ι).map
      ((quadrupleGlueData f W P hP).chartAdjunct i) ≫ z)
    (restrictLocal_ofChartIsoHom (fun a ↦ (W a).ι) (fun a ↦ (P a).L) i j
      (ModulesGlueData.ofChartPullbackIsoFamily _ _ (chartGlueIso f W P hP) i j) hV).symm)
    (quadrupleGlueData_restrictFunctor_map_chartAdjunct f W P hP i j hV)

/-- On an open contained in `W_i` and `W_j`, the isomorphism of the glued sheaf with the invertible
sheaf of `P_i`, followed by that of the strict equivalence of `P_i` and `P_j`, is the isomorphism
with the invertible sheaf of `P_j`. -/
theorem refineChartIso_trans_chartWitness (f : T ⟶ S) {ι : Type u} (W : ι → T.Opens)
    (P : (a : ι) → Quadruple ((W a).ι ≫ f) A d)
    (hP : ∀ a b, Quadruple.StrictlyEquivalentOver (overlapBase_eq f W a b)
      ((P a).pullback (T.homOfLE (inf_le_left : W a ⊓ W b ≤ W a)))
      ((P b).pullback (T.homOfLE (inf_le_right : W a ⊓ W b ≤ W b))))
    [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T)
      (quadrupleGlueData f W P hP).glued]
    (i j : ι) {V : T.Opens} (hV : V ≤ chartOverlap (fun a ↦ (W a).ι) i j) :
    refineChartIso ((W i).ι) (chartOpenLift ((W i).ι) (hV.trans inf_le_left))
          (chartOpenLift_fac _ _) (quadrupleGlueData f W P hP).glued
          ((quadrupleGlueData f W P hP).gluedPullbackIso i) ≪≫
        Quadruple.chartWitness f W P hP i j
          (chartOpenLift ((W i).ι) (hV.trans inf_le_left))
          (chartOpenLift ((W j).ι) (hV.trans inf_le_right))
          (by rw [chartOpenLift_fac, chartOpenLift_fac]) =
      refineChartIso ((W j).ι) (chartOpenLift ((W j).ι) (hV.trans inf_le_right))
        (chartOpenLift_fac _ _) (quadrupleGlueData f W P hP).glued
        ((quadrupleGlueData f W P hP).gluedPullbackIso j) := by
  refine Iso.ext (ofPullbackChart_injective (p := V.ι)
    (p' := chartOpenLift ((W j).ι) (hV.trans inf_le_right)) ?_)
  have h1 := (quadrupleGlueData f W P hP).ofPullbackChart_refineChartIso_gluedPullbackIso i
    (chartOpenLift ((W i).ι) (hV.trans inf_le_left)) (chartOpenLift_fac _ _)
  have h2 := (quadrupleGlueData f W P hP).ofPullbackChart_refineChartIso_gluedPullbackIso j
    (chartOpenLift ((W j).ι) (hV.trans inf_le_right)) (chartOpenLift_fac _ _)
  refine (ofPullbackChart_comp (p := V.ι)
    (p' := chartOpenLift ((W i).ι) (hV.trans inf_le_left))
    (p'' := chartOpenLift ((W j).ι) (hV.trans inf_le_right)) _ _).trans ?_
  refine Eq.trans (congrArg (fun z ↦ z ≫ ofPullbackChart
    (p := chartOpenLift ((W i).ι) (hV.trans inf_le_left))
    (p' := chartOpenLift ((W j).ι) (hV.trans inf_le_right))
    ((Quadruple.chartWitness f W P hP i j
      (chartOpenLift ((W i).ι) (hV.trans inf_le_left))
      (chartOpenLift ((W j).ι) (hV.trans inf_le_right))
      (by rw [chartOpenLift_fac, chartOpenLift_fac])).hom)) h1) ?_
  refine Eq.trans (congrArg (fun z ↦
    ((Scheme.Modules.restrictFunctor V.ι).map ((quadrupleGlueData f W P hP).chartAdjunct i) ≫
      (restrictPushforwardIso ((W i).ι) (chartOpenLift ((W i).ι) (hV.trans inf_le_left))
        (chartOpenLift_fac _ _) ((P i).L)).hom) ≫ z)
    (ofPullbackChart_chartWitness f W P hP i j hV)) ?_
  exact (rightCancelInv _ _ _ _
    ((restrictPushforwardIso ((W j).ι) (chartOpenLift ((W j).ι) (hV.trans inf_le_right))
      (chartOpenLift_fac _ _) ((P j).L)).inv_hom_id)
    (((Category.assoc _ _ _).trans (Category.assoc _ _ _)).trans
      (restrictFunctor_map_chartAdjunct_comp_chartModuleRestrict f W P hP i j hV))).trans h2.symm

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf


end
