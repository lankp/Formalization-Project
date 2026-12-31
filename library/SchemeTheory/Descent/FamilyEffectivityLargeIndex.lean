/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/FamilyEffectivityLargeIndex.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.DescentDataReindex
public import SchemeTheory.Descent.FamilyEffectivityChartRigidity

/-!
# Coverings indexed in an arbitrary universe

An fpqc covering family of a scheme in `Scheme.{u}` has a covering subfamily indexed by a type in
`Type u`.  A descent datum for the family is effective if its restrictions to these subfamilies are.

## Main definitions

* `AlgebraicGeometry.DescentData.Chart.reindex`: the restriction of a chart along a map of index
  types.

## Main results

* `AlgebraicGeometry.hom_ext_of_mem_fpqcPrecoverage`: fpqc covering families are epimorphic.
* `AlgebraicGeometry.exists_small_subfamily`: small covering subfamilies.
* `AlgebraicGeometry.DescentData.isFamilyEffective_of_forall_reindex`: effectivity from the small
  covering subfamilies.

## References

* [Stacks Project, Tag 0245](https://stacks.math.columbia.edu/tag/0245)
* [Stacks Project, Tag 023Z](https://stacks.math.columbia.edu/tag/023Z)
* [Stacks Project, Tag 02VU](https://stacks.math.columbia.edu/tag/02VU)
-/

@[expose] public section

noncomputable section

universe u v w

namespace AlgebraicGeometry

open CategoryTheory CategoryTheory.Limits

/-- Two morphisms from the target of an fpqc covering family agree if they agree on the members. -/
theorem hom_ext_of_mem_fpqcPrecoverage {T Z : Scheme.{u}} {J : Type w} {Y : J → Scheme.{u}}
    (g : ∀ j, Y j ⟶ T) (hg : Presieve.ofArrows Y g ∈ Scheme.fpqcPrecoverage T)
    {a b : T ⟶ Z} (h : ∀ j, g j ≫ a = g j ≫ b) : a = b := by
  have hs : Presieve.IsSheafFor (yoneda.obj Z) (Presieve.ofArrows Y g) :=
    (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _).isSheafFor _
      (Precoverage.generate_mem_toGrothendieck hg)
  refine hs.isSeparatedFor.ext ?_
  rintro W p ⟨j⟩
  exact h j

/-- A covering family for the quasi-compact precoverage of a property of morphisms has a covering
subfamily indexed in the universe of the schemes. -/
theorem exists_small_subfamily_propQC {P : MorphismProperty Scheme.{u}} {S : Scheme.{u}}
    {I : Type v} {X : I → Scheme.{u}} (f : ∀ i, X i ⟶ S)
    (hf : Presieve.ofArrows X f ∈ Scheme.propQCPrecoverage P S) :
    ∃ (I' : Type u) (r : I' → I),
      Presieve.ofArrows (fun i' ↦ X (r i')) (fun i' ↦ f (r i')) ∈
        Scheme.propQCPrecoverage P S := by
  let E : (Scheme.propQCPrecoverage P).ZeroHypercover.{v} S := ⟨⟨I, X, f⟩, hf⟩
  have hES : Precoverage.ZeroHypercover.Small.{u} E := inferInstance
  exact ⟨Precoverage.ZeroHypercover.Small.Index E,
    Precoverage.ZeroHypercover.Small.restrictFun E,
    Precoverage.ZeroHypercover.Small.mem₀ E⟩

/-- An fpqc covering family has a covering subfamily indexed in the universe of the schemes. -/
theorem exists_small_subfamily {S : Scheme.{u}} {I : Type v} {X : I → Scheme.{u}}
    (f : ∀ i, X i ⟶ S) (hf : Presieve.ofArrows X f ∈ Scheme.fpqcPrecoverage S) :
    ∃ (I' : Type u) (r : I' → I),
      Presieve.ofArrows (fun i' ↦ X (r i')) (fun i' ↦ f (r i')) ∈ Scheme.fpqcPrecoverage S :=
  exists_small_subfamily_propQC f hf

namespace DescentData

variable {ι : Type v} {S : Scheme.{u}} {X : ι → Scheme.{u}} {f : ∀ i, X i ⟶ S}

/-- The restriction of a chart along a map of index types. -/
def Chart.reindex {D : DescentData f} (C : D.Chart) {J : Type w} (m : J → ι) :
    (D.reindex m).Chart where
  base := C.base
  proj j := C.proj (m j)
  isPullback j := C.isPullback (m j)
  compat j j' := C.compat (m j) (m j')

/-- The scheme of the restriction of a chart. -/
@[simp]
lemma Chart.reindex_base {D : DescentData f} (C : D.Chart) {J : Type w} (m : J → ι) :
    (C.reindex m).base = C.base := rfl

/-- The projections of the restriction of a chart. -/
@[simp]
lemma Chart.reindex_proj {D : DescentData f} (C : D.Chart) {J : Type w} (m : J → ι) (j : J) :
    (C.reindex m).proj j = C.proj (m j) := rfl

section Extension

variable (hf : Presieve.ofArrows X f ∈ Scheme.fpqcPrecoverage S) (D : DescentData f)
  {I' K : Type u} (r : I' → ι)
  (hr : Presieve.ofArrows (fun i ↦ X (r i)) (fun i ↦ f (r i)) ∈ Scheme.fpqcPrecoverage S)

include hf hr in
/-- A family of members of an fpqc covering family which contains a covering subfamily is an fpqc
covering family. -/
private lemma ofArrows_sumElim_mem_fpqcPrecoverage (k : K → ι) :
    Presieve.ofArrows (fun x ↦ X (Sum.elim r k x)) (fun x ↦ f (Sum.elim r k x)) ∈
      Scheme.fpqcPrecoverage S := by
  refine ⟨?_, ?_⟩
  · have : QuasiCompactCover (⟨I', fun i ↦ X (r i), fun i ↦ f (r i)⟩ :
        PreZeroHypercover.{u} S) := Scheme.presieve₀_mem_qcPrecoverage_iff.1 hr.1
    exact Scheme.presieve₀_mem_qcPrecoverage_iff.2 (QuasiCompactCover.of_hom
      (𝒰 := (⟨I' ⊕ K, fun x ↦ X (Sum.elim r k x), fun x ↦ f (Sum.elim r k x)⟩ :
        PreZeroHypercover.{u} S))
      (𝒱 := (⟨I', fun i ↦ X (r i), fun i ↦ f (r i)⟩ : PreZeroHypercover.{u} S))
      ⟨Sum.inl, fun _ ↦ 𝟙 _, by simp⟩)
  · refine (Scheme.ofArrows_mem_precoverage_iff _).2 ⟨fun x ↦ ?_, fun x ↦
      ((Scheme.ofArrows_mem_precoverage_iff _).1 hf.2).2 _⟩
    obtain ⟨i, hi⟩ := ((Scheme.ofArrows_mem_precoverage_iff _).1 hr.2).1 x
    exact ⟨Sum.inl i, hi⟩

variable {D r}

include hr in
/-- Let `C` be a chart of the restriction of `D` to a covering subfamily. A morphism from the `i`-th
component of `D` to the scheme of `C` is determined by its compatibility with the projections of
`C`. -/
private lemma hom_ext_of_gluing (C : (D.reindex r).Chart) {i : ι}
    {p q : (D.obj i).left ⟶ C.base.left}
    (hp : ∀ j, (D.gluingPullbackIso i (r j)).hom ≫
      pullback.snd (f i) ((D.obj (r j)).hom ≫ f (r j)) ≫ C.proj j =
        pullback.fst ((D.obj i).hom ≫ f i) (f (r j)) ≫ p)
    (hq : ∀ j, (D.gluingPullbackIso i (r j)).hom ≫
      pullback.snd (f i) ((D.obj (r j)).hom ≫ f (r j)) ≫ C.proj j =
        pullback.fst ((D.obj i).hom ≫ f i) (f (r j)) ≫ q) : p = q :=
  hom_ext_of_mem_fpqcPrecoverage (fun j ↦ pullback.fst ((D.obj i).hom ≫ f i) (f (r j)))
    (Precoverage.mem_coverings_of_isPullback (fun j ↦ f (r j)) hr ((D.obj i).hom ≫ f i)
      _ (fun _ ↦ pullback.snd _ _) fun _ ↦ IsPullback.of_hasPullback _ _)
    fun j ↦ (hp j).symm.trans (hq j)

include hr in
/-- The projections of a chart `C` of the restriction of `D` to a covering subfamily extend to
further members of the family if the restriction of `D` to the larger subfamily is effective. -/
private lemma exists_extension (C : (D.reindex r).Chart) (k : K → ι)
    (h : (D.reindex (Sum.elim r k)).IsFamilyEffective) :
    ∃ p : ∀ x, (D.obj (k x)).left ⟶ C.base.left,
      (∀ x, IsPullback (p x) (D.obj (k x)).hom C.base.hom (f (k x))) ∧
      (∀ x j, (D.gluingPullbackIso (k x) (r j)).hom ≫
        pullback.snd (f (k x)) ((D.obj (r j)).hom ≫ f (r j)) ≫ C.proj j =
          pullback.fst ((D.obj (k x)).hom ≫ f (k x)) (f (r j)) ≫ p x) ∧
      ∀ x y, (D.gluingPullbackIso (k x) (k y)).hom ≫
        pullback.snd (f (k x)) ((D.obj (k y)).hom ≫ f (k y)) ≫ p y =
          pullback.fst ((D.obj (k x)).hom ≫ f (k x)) (f (k y)) ≫ p x := by
  obtain ⟨E⟩ := nonempty_chart_of_isFamilyEffective _ h
  let e : E.base ≅ C.base := Chart.isoOfCharts
    (𝒰 := ⟨I', fun i ↦ X (r i), fun i ↦ f (r i)⟩) hr (E.reindex Sum.inl) C
  have he (j : I') : E.proj (Sum.inl j) ≫ e.hom.left = C.proj j :=
    Chart.proj_comp_isoOfCharts_hom (𝒰 := ⟨I', fun i ↦ X (r i), fun i ↦ f (r i)⟩) hr
      (E.reindex Sum.inl) C j
  have hcomp (u v : I' ⊕ K) : (D.gluingPullbackIso (Sum.elim r k u) (Sum.elim r k v)).hom ≫
      pullback.snd (f (Sum.elim r k u)) ((D.obj (Sum.elim r k v)).hom ≫ f (Sum.elim r k v)) ≫
        E.proj v ≫ e.hom.left =
      pullback.fst ((D.obj (Sum.elim r k u)).hom ≫ f (Sum.elim r k u)) (f (Sum.elim r k v)) ≫
        E.proj u ≫ e.hom.left := by
    have h1 := congrArg (· ≫ e.hom.left) (E.compat u v)
    simp only [Category.assoc] at h1
    exact h1
  have : IsIso e.hom.left := (Over.forget S).map_isIso e.hom
  refine ⟨fun x ↦ E.proj (Sum.inr x) ≫ e.hom.left, fun x ↦ ?_, fun x j ↦ ?_,
    fun x y ↦ hcomp (Sum.inr x) (Sum.inr y)⟩
  · have h1 := (E.isPullback (Sum.inr x)).paste_horiz
      (IsPullback.of_horiz_isIso ⟨by simp⟩ : IsPullback e.hom.left E.base.hom C.base.hom (𝟙 S))
    rwa [Category.comp_id] at h1
  · exact (congrArg (fun q ↦ (D.gluingPullbackIso (k x) (r j)).hom ≫
      pullback.snd (f (k x)) ((D.obj (r j)).hom ≫ f (r j)) ≫ q) (he j)).symm.trans
        (hcomp (Sum.inr x) (Sum.inl j))

end Extension

/-- A descent datum for an fpqc covering family is effective if its restrictions to the covering
subfamilies indexed by types in the universe of the schemes are. -/
theorem isFamilyEffective_of_forall_reindex {I : Type v} {S : Scheme.{u}} {X : I → Scheme.{u}}
    (f : ∀ i, X i ⟶ S) (hf : Presieve.ofArrows X f ∈ Scheme.fpqcPrecoverage S)
    (D : DescentData f)
    (H : ∀ (J : Type u) (m : J → I),
      Presieve.ofArrows (fun j ↦ X (m j)) (fun j ↦ f (m j)) ∈ Scheme.fpqcPrecoverage S →
        (D.reindex m).IsFamilyEffective) :
    D.IsFamilyEffective := by
  obtain ⟨I', r, hr⟩ := exists_small_subfamily f hf
  obtain ⟨C⟩ := nonempty_chart_of_isFamilyEffective _ (H I' r hr)
  have hext {K : Type u} (k : K → I) := exists_extension hr C k
    (H _ (Sum.elim r k) (ofArrows_sumElim_mem_fpqcPrecoverage hf r hr k))
  choose p hp hpr _ using fun i ↦ hext (fun _ : PUnit.{u + 1} ↦ i)
  refine Chart.isFamilyEffective
    ⟨C.base, fun i ↦ p i ⟨⟩, fun i ↦ hp i ⟨⟩, fun i j ↦ ?_⟩
  obtain ⟨q, -, hq, hqq⟩ := hext (fun b : ULift.{u} Bool ↦ cond b.down j i)
  rw [hom_ext_of_gluing hr C (hpr i ⟨⟩) (hq ⟨false⟩), hom_ext_of_gluing hr C (hpr j ⟨⟩) (hq ⟨true⟩)]
  exact hqq ⟨false⟩ ⟨true⟩

end DescentData

end AlgebraicGeometry

end

end
