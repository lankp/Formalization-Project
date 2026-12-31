/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/ModuleGlueChartIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.ModuleGlueOverlapCocycle

/-!
# Gluing data of modules from isomorphisms on the members of a covering

Let `f i : Y i ⟶ S` be a family of open immersions with a sheaf of modules on each `Y i`.  Two of
these modules are compared over the overlap of the images, lifted to `Y i` and to `Y j`.  A family
of isomorphisms of the restrictions along these liftings, whose restrictions to the triple overlaps
compose, is a gluing datum.

## Main definitions

* `AlgebraicGeometry.restrictChart`: the restriction to a smaller open of a morphism between
  restrictions of modules along liftings of an open.
* `AlgebraicGeometry.chartOpenLift`: the lifting through an open immersion of an open contained in
  its image.
* `DCAG.SheafOfModules.chartModule`: the restriction of the `i`-th module along such a lifting.
* `DCAG.SheafOfModules.ModulesGlueData.ofChartIso`: the gluing datum of a family of isomorphisms.

## Main results

* `AlgebraicGeometry.restrictChart_restrictPushforwardIso_hom`: the isomorphism between the
  restriction of `f_* N` and the restriction of `N` is compatible with smaller opens.

## References

* [Stacks Project, Tag 00AM](https://stacks.math.columbia.edu/tag/00AM)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry

universe u

namespace AlgebraicGeometry

variable {X : Scheme.{u}}

/-! ### Restriction of a morphism of restrictions along arbitrary liftings -/

/-- For opens `V ≤ W` and compatible morphisms `p` from `W` and `q` from `V` to `Y`, the
restriction of `N` along `q` is the restriction to `V` of the restriction of `N` along `p`. -/
def restrictChartIsoOfLE {Y : Scheme.{u}} {V W : X.Opens} (hV : V ≤ W) {p : W.toScheme ⟶ Y}
    [IsOpenImmersion p] {q : V.toScheme ⟶ Y} [IsOpenImmersion q] (hpq : X.homOfLE hV ≫ p = q)
    (N : Y.Modules) :
    Scheme.Modules.restrict N q ≅
      Scheme.Modules.restrict (Scheme.Modules.restrict N p) (X.homOfLE hV) :=
  ((Scheme.Modules.restrictFunctorCongr hpq).app N).symm ≪≫
    (Scheme.Modules.restrictFunctorComp (X.homOfLE hV) p).app N

/-- The restriction to a smaller open `V` of a morphism between the restrictions of `N` and `M`
along open immersions `p` and `p'` from `W`. -/
def restrictChart {Y Z : Scheme.{u}} {V W : X.Opens} (hV : V ≤ W)
    {p : W.toScheme ⟶ Y} [IsOpenImmersion p] {q : V.toScheme ⟶ Y} [IsOpenImmersion q]
    (hpq : X.homOfLE hV ≫ p = q)
    {p' : W.toScheme ⟶ Z} [IsOpenImmersion p'] {q' : V.toScheme ⟶ Z} [IsOpenImmersion q']
    (hpq' : X.homOfLE hV ≫ p' = q')
    {N : Y.Modules} {M : Z.Modules}
    (β : Scheme.Modules.restrict N p ⟶ Scheme.Modules.restrict M p') :
    Scheme.Modules.restrict N q ⟶ Scheme.Modules.restrict M q' :=
  (restrictChartIsoOfLE hV hpq N).hom ≫
    (Scheme.Modules.restrictFunctor (X.homOfLE hV)).map β ≫ (restrictChartIsoOfLE hV hpq' M).inv

/-- `restrictLocal` is `restrictChart` for the inclusions of the two opens. -/
lemma restrictLocal_eq_restrictChart {A B : X.Modules} {V W : X.Opens} (hV : V ≤ W)
    (φ : Scheme.Modules.restrict A W.ι ⟶ Scheme.Modules.restrict B W.ι) :
    restrictLocal φ hV =
      restrictChart hV (Scheme.homOfLE_ι X hV) (Scheme.homOfLE_ι X hV) φ :=
  rfl

/-- `restrictChart` of a composite is the composite. -/
lemma restrictChart_comp {Y Z Z' : Scheme.{u}} {V W : X.Opens} (hV : V ≤ W)
    {p : W.toScheme ⟶ Y} [IsOpenImmersion p] {q : V.toScheme ⟶ Y} [IsOpenImmersion q]
    (hpq : X.homOfLE hV ≫ p = q)
    {p' : W.toScheme ⟶ Z} [IsOpenImmersion p'] {q' : V.toScheme ⟶ Z} [IsOpenImmersion q']
    (hpq' : X.homOfLE hV ≫ p' = q')
    {p'' : W.toScheme ⟶ Z'} [IsOpenImmersion p''] {q'' : V.toScheme ⟶ Z'} [IsOpenImmersion q'']
    (hpq'' : X.homOfLE hV ≫ p'' = q'')
    {N : Y.Modules} {M : Z.Modules} {M' : Z'.Modules}
    (β : Scheme.Modules.restrict N p ⟶ Scheme.Modules.restrict M p')
    (γ : Scheme.Modules.restrict M p' ⟶ Scheme.Modules.restrict M' p'') :
    restrictChart hV hpq hpq'' (β ≫ γ) =
      restrictChart hV hpq hpq' β ≫ restrictChart hV hpq' hpq'' γ := by
  simp [restrictChart, Functor.map_comp]

/-- `restrictChart` of the identity is the identity. -/
@[simp]
lemma restrictChart_id {Y : Scheme.{u}} {V W : X.Opens} (hV : V ≤ W) {p : W.toScheme ⟶ Y}
    [IsOpenImmersion p] {q : V.toScheme ⟶ Y} [IsOpenImmersion q] (hpq : X.homOfLE hV ≫ p = q)
    (N : Y.Modules) :
    restrictChart hV hpq hpq (𝟙 (Scheme.Modules.restrict N p)) = 𝟙 _ := by
  simp [restrictChart]

/-! ### The restriction of a pushforward to nested opens -/

/-- The counit of the adjunction between restriction and pushforward is a restriction map on
sections. -/
private lemma restrictFunctorAdjCounitIso_hom_app_app {Y : Scheme.{u}} (g : Y ⟶ X)
    [IsOpenImmersion g] (M : Y.Modules) (U : Y.Opens) :
    ((Scheme.Modules.restrictFunctorAdjCounitIso g).hom.app M).app U =
      M.presheaf.map (eqToHom (g.preimage_image_eq U).symm).op :=
  rfl

/-- Two composites of restriction maps of a module with the same source and target agree. -/
private lemma presheaf_map_collapse {Y : Scheme.{u}} (N : Y.Modules)
    {P₀ P₁ P₂ P₃ P₄ P₅ P₆ P₇ : (Y.Opens)ᵒᵖ}
    (a₁ : P₀ ⟶ P₁) (a₂ : P₁ ⟶ P₂) (a₃ : P₂ ⟶ P₃) (a₄ : P₃ ⟶ P₄) (a₅ : P₄ ⟶ P₅)
    (a₆ : P₅ ⟶ P₆) (a₇ : P₆ ⟶ P₇) {Q₁ Q₂ : (Y.Opens)ᵒᵖ}
    (b₁ : P₀ ⟶ Q₁) (b₂ : Q₁ ⟶ Q₂) (b₃ : Q₂ ⟶ P₇) :
    (N.presheaf.map a₁ ≫ N.presheaf.map a₂) ≫
        (N.presheaf.map a₃ ≫ N.presheaf.map a₄ ≫ N.presheaf.map a₅) ≫
          N.presheaf.map a₆ ≫ N.presheaf.map a₇ =
      N.presheaf.map b₁ ≫ N.presheaf.map b₂ ≫ N.presheaf.map b₃ := by
  simp only [← Functor.map_comp, ← Category.assoc]
  exact presheaf_map_eq N _ _

/-- For an open immersion `f : Y ⟶ X` and liftings `a`, `a'` through `f` of opens `V ≤ W` of `X`,
the restriction to `V` of `restrictPushforwardIso` for `W` is the one for `V`. -/
lemma restrictChart_restrictPushforwardIso_hom {Y : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f]
    {V W : X.Opens} (hV : V ≤ W) {a : W.toScheme ⟶ Y} [IsOpenImmersion a]
    {a' : V.toScheme ⟶ Y} [IsOpenImmersion a'] (haa' : X.homOfLE hV ≫ a = a')
    (ha : a ≫ f = W.ι) (ha' : a' ≫ f = V.ι) (N : Y.Modules) :
    restrictChart hV (Scheme.homOfLE_ι X hV) haa'
        (DCAG.SheafOfModules.restrictPushforwardIso f a ha N).hom =
      (DCAG.SheafOfModules.restrictPushforwardIso f a' ha' N).hom := by
  refine Scheme.Modules.hom_ext _ _ fun U ↦ ?_
  simp only [restrictChart, restrictChartIsoOfLE, DCAG.SheafOfModules.restrictPushforwardIso,
    restrictFunctor_map_app, restrictFunctorAdjCounitIso_hom_app_app, Iso.trans_hom, Iso.symm_hom,
    Iso.trans_inv, Iso.symm_inv, Iso.app_hom, Iso.app_inv, Functor.mapIso_hom,
    Scheme.Modules.Hom.comp_app, Scheme.Modules.restrictFunctorCongr_hom_app_app,
    Scheme.Modules.restrictFunctorCongr_inv_app_app,
    Scheme.Modules.restrictFunctorComp_hom_app_app,
    Scheme.Modules.restrictFunctorComp_inv_app_app,
    Scheme.Modules.pushforward_obj_presheaf_map]
  exact presheaf_map_collapse N _ _ _ _ _ _ _ _ _ _

/-- The restriction to `V` of the inverse of `restrictPushforwardIso` for `W` is the one for `V`. -/
lemma restrictChart_restrictPushforwardIso_inv {Y : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f]
    {V W : X.Opens} (hV : V ≤ W) {a : W.toScheme ⟶ Y} [IsOpenImmersion a]
    {a' : V.toScheme ⟶ Y} [IsOpenImmersion a'] (haa' : X.homOfLE hV ≫ a = a')
    (ha : a ≫ f = W.ι) (ha' : a' ≫ f = V.ι) (N : Y.Modules) :
    restrictChart hV haa' (Scheme.homOfLE_ι X hV)
        (DCAG.SheafOfModules.restrictPushforwardIso f a ha N).inv =
      (DCAG.SheafOfModules.restrictPushforwardIso f a' ha' N).inv := by
  rw [← Category.comp_id (restrictChart hV haa' (Scheme.homOfLE_ι X hV) _),
    ← Iso.hom_inv_id (DCAG.SheafOfModules.restrictPushforwardIso f a' ha' N),
    ← restrictChart_restrictPushforwardIso_hom f hV haa' ha ha' N, ← Category.assoc,
    ← restrictChart_comp, Iso.inv_hom_id, restrictChart_id, Category.id_comp]

/-! ### The lifting of an open through an open immersion -/

section ChartLift

variable {Y : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f]

/-- The underlying set of an open contained in the image of an open immersion is contained in its
range. -/
lemma range_ι_subset_range {V : X.Opens} (hV : V ≤ f.opensRange) :
    Set.range (V.ι).base ⊆ Set.range f.base := by
  rw [Scheme.Opens.range_ι, ← Scheme.Hom.coe_opensRange]
  exact hV

/-- The lifting through an open immersion `f` of the inclusion of an open contained in the image
of `f`. -/
def chartOpenLift {V : X.Opens} (hV : V ≤ f.opensRange) : V.toScheme ⟶ Y :=
  IsOpenImmersion.lift f V.ι (range_ι_subset_range f hV)

/-- The lifting of `V` through `f`, followed by `f`, is the inclusion of `V`. -/
@[simp]
lemma chartOpenLift_fac {V : X.Opens} (hV : V ≤ f.opensRange) : chartOpenLift f hV ≫ f = V.ι :=
  IsOpenImmersion.lift_fac _ _ _

/-- The lifting of an open of the base through an open immersion is an open immersion. -/
instance {V : X.Opens} (hV : V ≤ f.opensRange) : IsOpenImmersion (chartOpenLift f hV) :=
  inferInstanceAs (IsOpenImmersion (IsOpenImmersion.lift f V.ι (range_ι_subset_range f hV)))

/-- The liftings of two nested opens are compatible with the inclusion. -/
lemma homOfLE_comp_chartOpenLift {V V' : X.Opens} (hV : V ≤ f.opensRange) (hV' : V' ≤ V) :
    X.homOfLE hV' ≫ chartOpenLift f hV = chartOpenLift f (hV'.trans hV) := by
  rw [← cancel_mono f, Category.assoc, chartOpenLift_fac, chartOpenLift_fac, Scheme.homOfLE_ι]

end ChartLift

end AlgebraicGeometry

namespace DCAG.SheafOfModules

open AlgebraicGeometry

variable {S : Scheme.{u}} {ι : Type u} {Y : ι → Scheme.{u}} (f : ∀ i, Y i ⟶ S)
  [∀ i, IsOpenImmersion (f i)] (mod : ∀ i, (Y i).Modules)

/-- The restriction of the `i`-th module along the lifting of an open contained in the `i`-th
image. -/
abbrev chartModule (i : ι) {V : S.Opens} (hV : V ≤ (f i).opensRange) : V.toScheme.Modules :=
  Scheme.Modules.restrict (mod i) (chartOpenLift (f i) hV)

/-- The restriction to a smaller open of a morphism between restrictions of the `i`-th and the
`j`-th module. -/
def chartModuleRestrict {i j : ι} {V V' : S.Opens} {hi : V ≤ (f i).opensRange}
    {hj : V ≤ (f j).opensRange} (hV' : V' ≤ V)
    (β : chartModule f mod i hi ⟶ chartModule f mod j hj) :
    chartModule f mod i (hV'.trans hi) ⟶ chartModule f mod j (hV'.trans hj) :=
  restrictChart hV' (homOfLE_comp_chartOpenLift (f i) hi hV')
    (homOfLE_comp_chartOpenLift (f j) hj hV') β

/-- The isomorphism over the overlap of two images between the pushforwards of two modules, given
by one between the restrictions of the modules themselves. -/
def ofChartIsoHom (i j : ι)
    (β : chartModule f mod i (inf_le_left : chartOverlap f i j ≤ (f i).opensRange) ≅
      chartModule f mod j (inf_le_right : chartOverlap f i j ≤ (f j).opensRange)) :
    Scheme.Modules.restrict (pushforwardChart f mod i) (chartOverlap f i j).ι ≅
      Scheme.Modules.restrict (pushforwardChart f mod j) (chartOverlap f i j).ι :=
  restrictPushforwardIso (f i) (chartOpenLift (f i) inf_le_left) (chartOpenLift_fac _ _) (mod i) ≪≫
    β ≪≫ (restrictPushforwardIso (f j) (chartOpenLift (f j) inf_le_right)
      (chartOpenLift_fac _ _) (mod j)).symm

/-- The restriction of `ofChartIsoHom` to a smaller open is given by the restriction of the
isomorphism of modules. -/
lemma restrictLocal_ofChartIsoHom (i j : ι)
    (β : chartModule f mod i (inf_le_left : chartOverlap f i j ≤ (f i).opensRange) ≅
      chartModule f mod j (inf_le_right : chartOverlap f i j ≤ (f j).opensRange))
    {V' : S.Opens} (hT : V' ≤ chartOverlap f i j) :
    restrictLocal (ofChartIsoHom f mod i j β).hom hT =
      (restrictPushforwardIso (f i) (chartOpenLift (f i) (hT.trans inf_le_left))
          (chartOpenLift_fac _ _) (mod i)).hom ≫
        chartModuleRestrict f mod hT β.hom ≫
          (restrictPushforwardIso (f j) (chartOpenLift (f j) (hT.trans inf_le_right))
            (chartOpenLift_fac _ _) (mod j)).inv := by
  rw [restrictLocal_eq_restrictChart, ofChartIsoHom, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom,
    restrictChart_comp (hpq' := homOfLE_comp_chartOpenLift (f i) inf_le_left hT),
    restrictChart_comp (hpq' := homOfLE_comp_chartOpenLift (f j) inf_le_right hT),
    restrictChart_restrictPushforwardIso_hom, restrictChart_restrictPushforwardIso_inv]
  rfl

namespace ModulesGlueData

/-- The gluing datum given by isomorphisms of the restrictions of the modules `mod i` to the
pairwise overlaps whose restrictions to the triple overlaps compose. -/
def ofChartIso
    (β : ∀ i j : ι,
      chartModule f mod i (inf_le_left : chartOverlap f i j ≤ (f i).opensRange) ≅
        chartModule f mod j (inf_le_right : chartOverlap f i j ≤ (f j).opensRange))
    (hcoc : ∀ i j k : ι,
      chartModuleRestrict f mod (chartTripleOverlap_le_fst f i j k) (β i j).hom ≫
          chartModuleRestrict f mod (chartTripleOverlap_le_snd f i j k) (β j k).hom =
        chartModuleRestrict f mod (chartTripleOverlap_le_out f i j k) (β i k).hom) :
    ModulesGlueData S f :=
  ofOverlapIsoOfCocycle f mod (fun i j ↦ ofChartIsoHom f mod i j (β i j)) (fun i j k ↦ by
    rw [restrictLocal_ofChartIsoHom f mod i j (β i j) (chartTripleOverlap_le_fst f i j k),
      restrictLocal_ofChartIsoHom f mod j k (β j k) (chartTripleOverlap_le_snd f i j k),
      restrictLocal_ofChartIsoHom f mod i k (β i k) (chartTripleOverlap_le_out f i j k),
      Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc _ _
        (restrictPushforwardIso (f k) (chartOpenLift (f k) _) (chartOpenLift_fac _ _) (mod k)).inv,
      hcoc i j k])

/-- The modules of `ofChartIso` are the given ones. -/
@[simp]
lemma ofChartIso_mod
    (β : ∀ i j : ι,
      chartModule f mod i (inf_le_left : chartOverlap f i j ≤ (f i).opensRange) ≅
        chartModule f mod j (inf_le_right : chartOverlap f i j ≤ (f j).opensRange))
    (hcoc : ∀ i j k : ι,
      chartModuleRestrict f mod (chartTripleOverlap_le_fst f i j k) (β i j).hom ≫
          chartModuleRestrict f mod (chartTripleOverlap_le_snd f i j k) (β j k).hom =
        chartModuleRestrict f mod (chartTripleOverlap_le_out f i j k) (β i k).hom) :
    (ofChartIso f mod β hcoc).mod = mod :=
  rfl

end ModulesGlueData

end DCAG.SheafOfModules

end
