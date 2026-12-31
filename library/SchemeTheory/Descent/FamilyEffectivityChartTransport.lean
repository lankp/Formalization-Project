/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/FamilyEffectivityChartTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.FamilyEffectivityBaseLocal
public import SchemeTheory.Descent.FamilyEffectivityZariskiGlue

/-!
# Charts of descent data under isomorphisms and base change

A chart of a descent datum on a scheme `W` over the base amounts to an isomorphism with the
canonical descent datum of `W`.  So charts are carried along isomorphisms of descent data and along
morphisms of families, and a descent datum is effective if and only if it has a chart.  Two charts
of a descent datum for an fpqc covering are isomorphic by a unique isomorphism over the base.

## Main definitions

* `AlgebraicGeometry.DescentData.Chart.isoCanonicalDatum`,
  `AlgebraicGeometry.DescentData.Chart.ofIsoCanonicalDatum`: charts and isomorphisms with canonical
  descent data.
* `AlgebraicGeometry.DescentData.Chart.ofIso`: the image of a chart under an isomorphism.
* `AlgebraicGeometry.DescentData.Chart.pulledBack`: the chart of the pullback of a descent datum.

## Main results

* `AlgebraicGeometry.DescentData.nonempty_chart_of_isFamilyEffective`: an effective descent datum
  has a chart.
* `AlgebraicGeometry.DescentData.Chart.existsUnique_hom_comp_proj_eq_of_fpqc`: for an fpqc covering
  there is a unique morphism between two charts.

## References

* [Stacks Project, Tag 02VU](https://stacks.math.columbia.edu/tag/02VU)
* [Stacks Project, Tag 02W0](https://stacks.math.columbia.edu/tag/02W0)
* [Stacks Project, Tag 02W3](https://stacks.math.columbia.edu/tag/02W3)
-/

@[expose] public section

noncomputable section

universe u v

namespace AlgebraicGeometry

open CategoryTheory CategoryTheory.Limits

namespace DescentData

variable {ι : Type v} {S : Scheme.{u}} {X : ι → Scheme.{u}} {f : ∀ i, X i ⟶ S}

section ChartTransport

attribute [local implicit_reducible] CanonicalDatum.datum CanonicalDatum.functor

namespace Chart

/-- A descent datum with a chart is isomorphic to the canonical descent datum of the scheme of
the chart. -/
def isoCanonicalDatum {D : DescentData f} (C : D.Chart) :
    D ≅ (canonicalFamilyDescentFunctor f).functor.obj C.base :=
  D.isoCanonicalDatum C.base C.objIso fun i j ↦ by
    simpa only [C.objIso_hom_left_fst] using C.compat i j

/-- The components of `C.isoCanonicalDatum`. -/
lemma isoCanonicalDatum_hom_hom {D : DescentData f} (C : D.Chart) (i : ι) :
    C.isoCanonicalDatum.hom.hom i = (C.objIso i).hom := rfl

/-- The chart on `W` given by an isomorphism with the canonical descent datum of `W`. -/
def ofIsoCanonicalDatum {D : DescentData f} (W : Over S)
    (e : D ≅ (canonicalFamilyDescentFunctor f).functor.obj W) : D.Chart := by
  set K := canonicalFamilyDescentFunctor f with hK
  have hwν (i : ι) :
      ((e.hom.hom i).left ≫ (eqToHom (K.obj W i)).left) ≫ pullback.snd W.hom (f i) =
        (D.obj i).hom := by
    simpa only [Over.comp_left, Category.assoc, Over.pullback_obj_hom] using
      Over.w (e.hom.hom i ≫ eqToHom (K.obj W i))
  have hiso (i : ι) : IsIso ((e.hom.hom i).left ≫ (eqToHom (K.obj W i)).left) := by
    have h₁ : IsIso (e.hom.hom i) := by
      simpa only [evaluation_map] using (evaluation (f := f) i).map_isIso e.hom
    have h₂ : IsIso (e.hom.hom i).left := (Over.forget (X i)).map_isIso (e.hom.hom i)
    have h₃ : IsIso (eqToHom (K.obj W i)).left :=
      (Over.forget (X i)).map_isIso (eqToHom (K.obj W i))
    infer_instance
  refine ⟨W, fun i ↦ (e.hom.hom i).left ≫ (eqToHom (K.obj W i)).left ≫ pullback.fst W.hom (f i),
    fun i ↦ ?_, fun i j ↦ ?_⟩
  · refine IsPullback.of_iso_pullback ⟨?_⟩
      (asIso ((e.hom.hom i).left ≫ (eqToHom (K.obj W i)).left)) ?_ ?_
    · rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc,
        ← Category.assoc, hwν i]
    · simp
    · simpa using hwν i
  · have hkey := congrArg (fun q ↦ q ≫
      pullback.snd (f i) (((K.functor.obj W).obj j).hom ≫ f j) ≫
        (eqToHom (K.obj W j)).left ≫ pullback.fst W.hom (f j))
      (gluingPullback_naturality e.hom i j)
    simp only [Category.assoc, K.gluing W i j,
      reassoc_of% (srcGluingMap_fst e.hom.hom i j),
      reassoc_of% (tgtGluingMap_snd e.hom.hom i j)] at hkey
    simpa only [Category.assoc] using hkey.symm

/-- The scheme of the chart `ofIsoCanonicalDatum W e` is `W`. -/
@[simp]
lemma ofIsoCanonicalDatum_base {D : DescentData f} (W : Over S)
    (e : D ≅ (canonicalFamilyDescentFunctor f).functor.obj W) :
    (ofIsoCanonicalDatum W e).base = W := rfl

/-- The chart of `E` on the same scheme given by a chart of `D` and an isomorphism `D ≅ E`. -/
def ofIso {D E : DescentData f} (e : D ≅ E) (C : D.Chart) : E.Chart :=
  ofIsoCanonicalDatum C.base (e.symm ≪≫ C.isoCanonicalDatum)

/-- The scheme of the chart `ofIso e C` is that of `C`. -/
@[simp]
lemma ofIso_base {D E : DescentData f} (e : D ≅ E) (C : D.Chart) :
    (ofIso e C).base = C.base := rfl

/-- An effective descent datum has a chart. -/
theorem _root_.AlgebraicGeometry.DescentData.nonempty_chart_of_isFamilyEffective
    (D : DescentData f) (h : D.IsFamilyEffective) : Nonempty D.Chart :=
  let ⟨W, ⟨e⟩⟩ := h
  ⟨ofIsoCanonicalDatum W e.symm⟩

/-! ### Charts along a morphism of families -/

/-- The chart of the pullback of a descent datum along a morphism of families, on the base change
of the scheme of a chart. -/
def pulledBack (F : MorphismOfSchemeFamilies.{u}) {E : DescentData F.targetFamily.f}
    (C : E.Chart) :
    ((MorphismOfSchemeFamilies.pullbackFunctor F).functor.obj E).Chart :=
  ofIsoCanonicalDatum ((Over.pullback F.baseHom).obj C.base)
    ((MorphismOfSchemeFamilies.pullbackFunctor F).functor.mapIso C.isoCanonicalDatum ≪≫
      pullbackFunctorCanonicalObjIsoOver F C.base)

/-- The scheme of the chart `pulledBack F C` is the base change of that of `C`. -/
@[simp]
lemma pulledBack_base (F : MorphismOfSchemeFamilies.{u}) {E : DescentData F.targetFamily.f}
    (C : E.Chart) : (pulledBack F C).base = (Over.pullback F.baseHom).obj C.base := rfl

/-! ### Two charts of one datum -/

variable {D : DescentData f}

/-- A morphism between the schemes of two charts is compatible with the isomorphisms `objIso` if
and only if it is compatible with the projections. -/
lemma objIso_comp_pullback_map_iff (C C' : D.Chart) (e : C.base ⟶ C'.base) (i : ι) :
    (C.objIso i).hom ≫ (Over.pullback (f i)).map e = (C'.objIso i).hom ↔
      C.proj i ≫ e.left = C'.proj i := by
  have key : ((C.objIso i).hom ≫ (Over.pullback (f i)).map e).left ≫
      pullback.fst C'.base.hom (f i) = C.proj i ≫ e.left := by
    simp only [Over.comp_left, Over.pullback_map_left, Category.assoc, pullback.lift_fst,
      reassoc_of% (C.objIso_hom_left_fst i)]
  constructor
  · intro h
    rw [← key, h, C'.objIso_hom_left_fst]
  · intro h
    refine Over.OverMorphism.ext (pullback.hom_ext ?_ ?_)
    · rw [key, h, C'.objIso_hom_left_fst]
    · simpa using (Over.w ((C.objIso i).hom ≫ (Over.pullback (f i)).map e)).trans
        (Over.w (C'.objIso i).hom).symm

/-- A morphism between the schemes of two charts is compatible with the projections if and only
if its canonical morphism of descent data is the comparison of the isomorphisms
`isoCanonicalDatum`. -/
lemma map_eq_iff_proj_comp_eq (C C' : D.Chart) (e : C.base ⟶ C'.base) :
    (canonicalFamilyDescentFunctor f).functor.map e =
        (C.isoCanonicalDatum.symm ≪≫ C'.isoCanonicalDatum).hom ↔
      ∀ i, C.proj i ≫ e.left = C'.proj i := by
  have hcomp : ∀ i : ι, ((C.isoCanonicalDatum.symm ≪≫ C'.isoCanonicalDatum).hom).hom i =
      (C.objIso i).inv ≫ (C'.objIso i).hom := fun _ ↦ rfl
  have hmap : ∀ i : ι, ((canonicalFamilyDescentFunctor f).functor.map e).hom i =
      (Over.pullback (f i)).map e := fun _ ↦ rfl
  constructor
  · intro h i
    rw [← C.objIso_comp_pullback_map_iff C' e i, ← hmap i, h, hcomp i]
    simp
  · intro h
    refine DescentData.hom_ext fun i ↦ ?_
    rw [hmap i, hcomp i, ← (C.objIso_comp_pullback_map_iff C' e i).mpr (h i)]
    simp

/-- If the canonical descent functor is fully faithful, there is a unique morphism between the
schemes of two charts which is compatible with the projections. -/
theorem existsUnique_hom_comp_proj_eq
    (hff : (canonicalFamilyDescentFunctor f).functor.FullyFaithful) (C C' : D.Chart) :
    ∃! e : C.base ⟶ C'.base, ∀ i, C.proj i ≫ e.left = C'.proj i := by
  have hfaith := hff.faithful
  exact ⟨hff.preimage (C.isoCanonicalDatum.symm ≪≫ C'.isoCanonicalDatum).hom,
    (C.map_eq_iff_proj_comp_eq C' _).mp (hff.map_preimage _), fun e he ↦
      (canonicalFamilyDescentFunctor f).functor.map_injective
        (((C.map_eq_iff_proj_comp_eq C' e).mpr he).trans (hff.map_preimage _).symm)⟩

/-- For an fpqc covering family there is a unique morphism between the schemes of two charts
which is compatible with the projections. -/
theorem existsUnique_hom_comp_proj_eq_of_fpqc {𝒰 : PreZeroHypercover.{u} S}
    (h𝒰 : Presieve.ofArrows 𝒰.X 𝒰.f ∈ Scheme.fpqcPrecoverage S) {D : DescentData 𝒰.f}
    (C C' : D.Chart) : ∃! e : C.base ⟶ C'.base, ∀ i, C.proj i ≫ e.left = C'.proj i :=
  (canonicalFamilyDescentFunctor_fullyFaithful_of_fpqc h𝒰).elim fun hff ↦
    existsUnique_hom_comp_proj_eq hff C C'

end Chart

end ChartTransport

end DescentData

end AlgebraicGeometry

end

end
