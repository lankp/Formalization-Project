/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/ModuleGlueChartPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ModuleHomGlue.Pullback
public import SchemeTheory.Descent.ModuleGlueChartIso
public import SchemeTheory.LimitsOfSchemes.RestrictPullbackCoherence

/-!
# Gluing data of modules from isomorphisms of inverse images

Restriction and inverse image along an open immersion are canonically isomorphic.  A morphism
between the inverse images of two modules along liftings of an open therefore gives one between
their restrictions, compatibly with smaller opens, and a family of isomorphisms of inverse images
which satisfies the cocycle condition gives a family of isomorphisms of restrictions which satisfies
it.

## Main definitions

* `DCAG.AlgebraicGeometry.ModuleHomGlue.ofPullbackChart`: the morphism of restrictions given by a
  morphism of inverse images.
* `DCAG.AlgebraicGeometry.ModuleHomGlue.pullbackChartRestrict`: the restriction to a smaller open of
  a morphism of inverse images along liftings.
* `DCAG.SheafOfModules.chartPullbackModule`: the inverse image of the `i`-th module along the
  lifting of an open.
* `DCAG.SheafOfModules.ModulesGlueData.ofChartPullbackIsoFamily`: the isomorphisms of restrictions
  given by isomorphisms of inverse images.

## Main results

* `DCAG.AlgebraicGeometry.ModuleHomGlue.restrictChart_ofPullbackChart`: compatibility with smaller
  opens.
* `DCAG.SheafOfModules.ModulesGlueData.ofChartPullbackIso_cocycle`: the cocycle condition.

## References

* [Stacks Project, Tag 00AM](https://stacks.math.columbia.edu/tag/00AM)
-/

@[expose] public noncomputable section

open CategoryTheory

open AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.ModuleHomGlue

/-! ### From inverse images to restrictions -/

section OfPullbackChart

variable {W Y Z Z' : Scheme.{u}} {p : W ⟶ Y} [IsOpenImmersion p] {p' : W ⟶ Z}
  [IsOpenImmersion p'] {p'' : W ⟶ Z'} [IsOpenImmersion p'']
  {N : Y.Modules} {M : Z.Modules} {M' : Z'.Modules}

/-- The morphism of restrictions along two open immersions given by a morphism of inverse images. -/
def ofPullbackChart
    (φ : (Scheme.Modules.pullback p).obj N ⟶ (Scheme.Modules.pullback p').obj M) :
    Scheme.Modules.restrict N p ⟶ Scheme.Modules.restrict M p' :=
  (Scheme.Modules.restrictFunctorIsoPullback p).hom.app N ≫ φ ≫
    (Scheme.Modules.restrictFunctorIsoPullback p').inv.app M

/-- `ofPullbackChart` of a composite is the composite. -/
lemma ofPullbackChart_comp
    (φ : (Scheme.Modules.pullback p).obj N ⟶ (Scheme.Modules.pullback p').obj M)
    (χ : (Scheme.Modules.pullback p').obj M ⟶ (Scheme.Modules.pullback p'').obj M') :
    ofPullbackChart (φ ≫ χ) = ofPullbackChart φ ≫ ofPullbackChart χ := by
  simp only [ofPullbackChart, Category.assoc, Iso.inv_hom_id_app_assoc]

/-- The isomorphism of restrictions given by an isomorphism of inverse images. -/
def ofPullbackChartIso
    (e : (Scheme.Modules.pullback p).obj N ≅ (Scheme.Modules.pullback p').obj M) :
    Scheme.Modules.restrict N p ≅ Scheme.Modules.restrict M p' :=
  ((Scheme.Modules.restrictFunctorIsoPullback p).app N) ≪≫ e ≪≫
    ((Scheme.Modules.restrictFunctorIsoPullback p').app M).symm

/-- The morphism of `ofPullbackChartIso e` is `ofPullbackChart e.hom`. -/
@[simp]
lemma ofPullbackChartIso_hom
    (e : (Scheme.Modules.pullback p).obj N ≅ (Scheme.Modules.pullback p').obj M) :
    (ofPullbackChartIso e).hom = ofPullbackChart e.hom :=
  rfl

end OfPullbackChart

/-! ### Restriction to a smaller open -/

section PullbackChartRestrict

variable {X Y Z : Scheme.{u}} {V W : X.Opens}

/-- The restriction to a smaller open of a morphism between inverse images along morphisms from
an open. -/
def pullbackChartRestrict (hV : V ≤ W)
    {p : W.toScheme ⟶ Y} {q : V.toScheme ⟶ Y} (hpq : X.homOfLE hV ≫ p = q)
    {p' : W.toScheme ⟶ Z} {q' : V.toScheme ⟶ Z} (hpq' : X.homOfLE hV ≫ p' = q')
    {N : Y.Modules} {M : Z.Modules}
    (φ : (Scheme.Modules.pullback p).obj N ⟶ (Scheme.Modules.pullback p').obj M) :
    (Scheme.Modules.pullback q).obj N ⟶ (Scheme.Modules.pullback q').obj M :=
  (Scheme.Modules.pullbackCongr hpq).inv.app N ≫
    (Scheme.Modules.pullbackComp (X.homOfLE hV) p).inv.app N ≫
      (Scheme.Modules.pullback (X.homOfLE hV)).map φ ≫
        (Scheme.Modules.pullbackComp (X.homOfLE hV) p').hom.app M ≫
          (Scheme.Modules.pullbackCongr hpq').hom.app M

/-- The passage from inverse images to restrictions is compatible with smaller opens. -/
lemma restrictChart_ofPullbackChart (hV : V ≤ W)
    {p : W.toScheme ⟶ Y} [IsOpenImmersion p] {q : V.toScheme ⟶ Y} [IsOpenImmersion q]
    (hpq : X.homOfLE hV ≫ p = q)
    {p' : W.toScheme ⟶ Z} [IsOpenImmersion p'] {q' : V.toScheme ⟶ Z} [IsOpenImmersion q']
    (hpq' : X.homOfLE hV ≫ p' = q')
    {N : Y.Modules} {M : Z.Modules}
    (φ : (Scheme.Modules.pullback p).obj N ⟶ (Scheme.Modules.pullback p').obj M) :
    restrictChart hV hpq hpq' (ofPullbackChart φ) =
      ofPullbackChart (pullbackChartRestrict hV hpq hpq' φ) := by
  subst hpq
  subst hpq'
  have hcongr : ∀ {A B : Scheme.{u}} {k : A ⟶ B} (_ : IsOpenImmersion k),
      Scheme.Modules.restrictFunctorCongr (rfl : k = k) = Iso.refl _ :=
    fun _ ↦ Iso.ext (ModuleLimits.restrictFunctorCongr_rfl _)
  simp only [pullbackChartRestrict, pullbackCongr_rfl, Iso.refl_inv, Iso.refl_hom,
    NatTrans.id_app, Category.id_comp, Category.comp_id]
  simp only [restrictChart, restrictChartIsoOfLE, hcongr, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, Iso.app_hom, Iso.app_inv, Iso.refl_hom, Iso.refl_inv,
    NatTrans.id_app, Category.id_comp, Category.comp_id]
  simp only [ofPullbackChart, Functor.map_comp, Category.assoc]
  rw [← ofPullback_pullback_map (X.homOfLE hV) φ]
  simp only [ofPullback, Category.assoc]
  rw [restrictFunctorComp_hom_comp_isoPullback_assoc,
    isoPullback_inv_comp_restrictFunctorComp_inv]

end PullbackChartRestrict

end DCAG.AlgebraicGeometry.ModuleHomGlue

namespace DCAG.SheafOfModules

open AlgebraicGeometry DCAG.AlgebraicGeometry.ModuleHomGlue

variable {S : Scheme.{u}} {ι : Type u} {Y : ι → Scheme.{u}} (f : ∀ i, Y i ⟶ S)
  [∀ i, IsOpenImmersion (f i)] (mod : ∀ i, (Y i).Modules)

/-- The inverse image of the `i`-th module along the lifting of an open contained in the `i`-th
image. -/
abbrev chartPullbackModule (i : ι) {V : S.Opens} (hV : V ≤ (f i).opensRange) :
    V.toScheme.Modules :=
  (Scheme.Modules.pullback (chartOpenLift (f i) hV)).obj (mod i)

/-- The restriction to a smaller open of a morphism between inverse images of the `i`-th and the
`j`-th module. -/
def chartPullbackRestrict {i j : ι} {V V' : S.Opens} {hi : V ≤ (f i).opensRange}
    {hj : V ≤ (f j).opensRange} (hV' : V' ≤ V)
    (φ : chartPullbackModule f mod i hi ⟶ chartPullbackModule f mod j hj) :
    chartPullbackModule f mod i (hV'.trans hi) ⟶ chartPullbackModule f mod j (hV'.trans hj) :=
  pullbackChartRestrict hV' (homOfLE_comp_chartOpenLift (f i) hi hV')
    (homOfLE_comp_chartOpenLift (f j) hj hV') φ

/-- The passage from inverse images to restrictions of the `i`-th and the `j`-th module is
compatible with smaller opens. -/
lemma chartModuleRestrict_ofPullbackChart {i j : ι} {V V' : S.Opens}
    {hi : V ≤ (f i).opensRange} {hj : V ≤ (f j).opensRange} (hV' : V' ≤ V)
    (φ : chartPullbackModule f mod i hi ⟶ chartPullbackModule f mod j hj) :
    chartModuleRestrict f mod hV' (ofPullbackChart φ) =
      ofPullbackChart (chartPullbackRestrict f mod hV' φ) :=
  restrictChart_ofPullbackChart hV' _ _ φ

namespace ModulesGlueData

/-- The isomorphisms between restrictions over the pairwise overlaps given by isomorphisms
between inverse images. -/
def ofChartPullbackIsoFamily
    (β : ∀ i j : ι,
      chartPullbackModule f mod i (inf_le_left : chartOverlap f i j ≤ (f i).opensRange) ≅
        chartPullbackModule f mod j (inf_le_right : chartOverlap f i j ≤ (f j).opensRange))
    (i j : ι) :
    chartModule f mod i (inf_le_left : chartOverlap f i j ≤ (f i).opensRange) ≅
      chartModule f mod j (inf_le_right : chartOverlap f i j ≤ (f j).opensRange) :=
  ofPullbackChartIso (β i j)

/-- The morphism of `ofChartPullbackIsoFamily f mod β i j` is `ofPullbackChart (β i j).hom`. -/
@[simp]
lemma ofChartPullbackIsoFamily_hom
    (β : ∀ i j : ι,
      chartPullbackModule f mod i (inf_le_left : chartOverlap f i j ≤ (f i).opensRange) ≅
        chartPullbackModule f mod j (inf_le_right : chartOverlap f i j ≤ (f j).opensRange))
    (i j : ι) :
    (ofChartPullbackIsoFamily f mod β i j).hom = ofPullbackChart (β i j).hom :=
  rfl

/-- If the restrictions to the triple overlaps of isomorphisms between inverse images compose, so
do those of the isomorphisms between restrictions. -/
lemma ofChartPullbackIso_cocycle
    (β : ∀ i j : ι,
      chartPullbackModule f mod i (inf_le_left : chartOverlap f i j ≤ (f i).opensRange) ≅
        chartPullbackModule f mod j (inf_le_right : chartOverlap f i j ≤ (f j).opensRange))
    (hcoc : ∀ i j k : ι,
      chartPullbackRestrict f mod (chartTripleOverlap_le_fst f i j k) (β i j).hom ≫
          chartPullbackRestrict f mod (chartTripleOverlap_le_snd f i j k) (β j k).hom =
        chartPullbackRestrict f mod (chartTripleOverlap_le_out f i j k) (β i k).hom)
    (i j k : ι) :
    chartModuleRestrict f mod (chartTripleOverlap_le_fst f i j k)
          (ofChartPullbackIsoFamily f mod β i j).hom ≫
        chartModuleRestrict f mod (chartTripleOverlap_le_snd f i j k)
          (ofChartPullbackIsoFamily f mod β j k).hom =
      chartModuleRestrict f mod (chartTripleOverlap_le_out f i j k)
        (ofChartPullbackIsoFamily f mod β i k).hom := by
  rw [ofChartPullbackIsoFamily_hom, ofChartPullbackIsoFamily_hom, ofChartPullbackIsoFamily_hom,
    chartModuleRestrict_ofPullbackChart, chartModuleRestrict_ofPullbackChart,
    chartModuleRestrict_ofPullbackChart, ← ofPullbackChart_comp, hcoc i j k]

end ModulesGlueData

end DCAG.SheafOfModules

end
